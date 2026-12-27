import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s33648 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 115461874925636) (lf 90117)) (node (lf 1826959) (lf 138548935098396) (lf 1826959) (lf 1826959)) (node (lf 47833655336967) (lf 778276) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315742795) (lf 7748299120674179547148) (lf 7315742795) (lf 7315742795))) (node (node (lf 92368641532036) (lf 3375473) (lf 1098979471933440056) (lf 92368641532036)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771784) (lf 1564752) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852679219) (lf 6567806583544469602324) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 1080966176089964602) (lf 88520417976457) (lf 88520417976457)) (node (lf 837769598262853778) (lf 1135024762163740744) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430134423) (lf 945864786217418822) (lf 14430134423) (lf 14430134423)) (node (lf 114852675792889672658419772) (lf 828755793682972708) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 774711497837576216) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 105012755988492) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 909801896485879816) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 1098999263142838308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 852048) (lf 7158066364012550996100)) (node (lf 123156108116112) (lf 95668786282536) (lf 123156108116112) (lf 123156108116112)) (node (lf 57729796874311) (lf 14965932068) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429734148749317144620) (lf 747674510937079820) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 9003002003250161090620) (lf 7453250302387237781643)) (node (lf 1417261) (lf 119858445107246) (lf 1417261) (lf 1417261)) (node (lf 120410819158163) (lf 882810542271004722) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936101522781798484) (lf 6936777493816350752788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 1080987066810892384) (lf 12013723795) (lf 12013723795)) (node (lf 4094107669) (lf 138552693194836) (lf 4094107669) (lf 4094107669)) (node (lf 121510733439179) (lf 1099000918181838922) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527037) (lf 852004) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 1080963973643681816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 122604942393356) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 107761266884616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 9002902911963730853926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 7231970451485188653106) (lf 13221601413)) (node (lf 96218610196615) (lf 1080956277062434856) (lf 96218610196615) (lf 96218610196615)) (node (lf 129206509461643) (lf 860288695038050342) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399366828) (lf 6789203536828359393292) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 6346382602072256233604) (lf 774708756574732316) (lf 108858631127110) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 123157516910646) (lf 130304812884109) (lf 130304812884109)) (node (lf 46734814781461) (lf 882810542673657912) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 7748515297854340235284) (lf 16577880247) (lf 16577880247))) (node (node (lf 954848892909928580) (lf 92368640737296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 630578720997998600) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 1099008064269221996) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 1062950674377408548) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 954876376337989656) (lf 121506572181645) (lf 121506572181645)) (node (lf 138551150198956) (lf 860285395295158292) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852597349) (lf 8117414143935113560072) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 9002902914162754109482) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 9003074055346641010738) (lf 13745036271623)) (node (lf 31338833174537) (lf 100067101294636) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 1062972119015325738) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 9003074034455920082956) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 11544059948) (lf 1098993765584797778) (lf 11745222795)) (node (lf 131403384938639) (lf 9298167921729048674362) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832803989) (lf 891820484734795844) (lf 14832803989) (lf 14832803989)) (node (lf 16980599027) (lf 945837292588253204) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 1008885487811231760) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 466985) (lf 891787499385962504) (lf 466985) (lf 466985)) (node (lf 123709890928797) (lf 7231790284410349322248) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056881) (lf 1098986069003108388) (lf 1056881) (lf 1056881))) (node (node (lf 188431) (lf 102265050841116) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 1004418175557320724) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1098953083654373384) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 12348686392) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 134153572876356) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 8265096193911231774748) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 105015708942372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 747674506507878412) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3539313) (lf 882808886426894396) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 138550008840236) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396716473473078722576) (lf 14967079004) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577896691) (lf 97866467393556) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170764) (lf 1597512) (lf 87970662170764) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 1135030259721961544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 990900776048754758) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245805) (lf 990885382684229668) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 954855485616750616) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 12818939916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 74773770305544) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 93469628776486) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 14093713490) (lf 2483101701)) (node (lf 417827) (lf 7600878305864728363048) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 120959097602084) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091627) (lf 9002776796880513089548) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 89619861536784) (lf 891820485338775620) (lf 9887580933094851559428)) (node (lf 33538124898317) (lf 7896161322331974303790) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605092909203) (lf 1004411580500721714) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549861) (lf 801722104512135188) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 819734300642705424) (lf 14161436819) (lf 14161436819)) (node (lf 7852204053) (lf 138552827412566) (lf 7852204053) (lf 7852204053)) (node (lf 138003542139035) (lf 129757338239056) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345131196) (lf 846774590507466788) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186389) (lf 116553870278680) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094009373) (lf 1062926485121916940) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 115457848393736) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 97867943788586) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 882803388868755506) (lf 4764803079)) (node (lf 127004935774343) (lf 119858042454056) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053962173196812426) (lf 1004411579695415334) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960527) (lf 846753701128798220) (lf 7449960527) (lf 7449960527))) (node (node (lf 774704907278172292) (lf 1134996726765027356) (lf 9003002008747719229510) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 8855364996966898057270) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327672045589) (lf 1062954527768805432) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023669) (lf 891794095449096212) (lf 2023669) (lf 2023669))) (node (node (lf 116558702747780) (lf 8855193839290336739344) (lf 116558702747780) (lf 116558702747780)) (node (lf 100617327796375) (lf 74773166325768) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 6124949611188743929864) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 909830483788398628) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 1080987063388209176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564855) (lf 860290892853379092) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 882780299124572168) (lf 7315693637) (lf 7315693637)) (node (lf 3424553) (lf 103366038880306) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 846777891995222072) (lf 40134926082057)) (node (lf 57728185999397) (lf 102266124582956) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998018190) (lf 12819300408) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279995991999184976) (lf 846758097832935444) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892968591) (lf 1135001675037114412) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664227982) (lf 14630469704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 945863686705791044) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315739) (lf 1098959680724336660) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 117657408552976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416639145) (lf 1004413776705437704) (lf 12416639145) (lf 12416639145)) (node (lf 1008927827197329564) (lf 7748299118475156291592) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050849) (lf 108858631045156) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 10469572636) (lf 1319063) (lf 1319063)) (node (lf 11953940565910847266882) (lf 105013293416468) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577781927) (lf 1062924286098735112) (lf 16577781927) (lf 16577781927)) (node (lf 3440955) (lf 129754720993336) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 129755660517446) (lf 1335429)) (node (lf 270361) (lf 774711499716657192) (lf 270361) (lf 270361)) (node (lf 1035945575865442498) (lf 107758515421220) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 828739301008506892) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3449251) (lf 891816085681651772) (lf 10403029131)) (node (lf 102815948431499) (lf 8043735273822407524396) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033618214931) (lf 15839256684) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 108861583835156) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 14228414548) (lf 5570207763) (lf 5570207763)) (node (lf 7852204083) (lf 119860592590926) (lf 7852204083) (lf 7852204083)) (node (lf 1761493) (lf 1062972120894373958) (lf 1761493) (lf 1761493)) (node (lf 139105067180221) (lf 12348489764) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1286173) (lf 11543085080) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 860288693293219852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 6936723444023752441864) (lf 15101304993) (lf 15101304993)) (node (lf 3326221) (lf 108862791794726) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 129757136912476) (lf 4630618117)) (node (lf 3020234789) (lf 837761894499958824) (lf 3020234789) (lf 3020234789)) (node (lf 1663051) (lf 129755190755364) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 107761535320076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652997286160605188) (lf 927831143100301328) (lf 8117513256112264724548) (lf 9887652997286160605188)) (node (lf 59927477723173) (lf 12214403126) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929188018558074372242) (lf 990896933328093234) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 828743700665794580) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1946361877) (lf 1008885487810838544) (lf 1946361877) (lf 1946361877)) (node (lf 7852040213) (lf 131956428636256) (lf 7852040213) (lf 7852040213)) (node (lf 9224371956933029675162) (lf 1062972121699680338) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872510601273245884) (lf 945853783786012708) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730843) (lf 138546787188760) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107757) (lf 105013292859412) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 134149546344456) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 108863060230186) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 9002902918560800620594) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 8265069178910537269288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028331806795) (lf 1062972118746890278) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194319) (lf 9002893890470824935436) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973575) (lf 11275624488) (lf 1062964968028782672) (lf 1140973575)) (node (lf 25841409253391) (lf 12482838586) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443416787) (lf 891817742196850748) (lf 16443416787) (lf 16443416787)) (node (lf 17248985273) (lf 8707773011286746021908) (lf 17248985273) (lf 17248985273))) (node (node (lf 5838675991) (lf 7600833256674315042832) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 1004396184519131144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788973043740) (lf 9002641686692668473352) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023615) (lf 103361072824356) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615890572) (lf 6862963500321660567580) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1441222253529727008) (lf 1004410478975811604) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 6778560549) (lf 891787498379329544) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 120958225186866) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605869320014209028) (lf 3309929) (lf 882806689014251576) (lf 79791760605869320014209028)) (node (lf 10920940896786378424328) (lf 11543314476) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535523123217) (lf 13154115652) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663541484) (lf 945837291111481364) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 18143082815497) (lf 963870386754863158) (lf 18143082815497) (lf 18143082815497)) (node (lf 7717969971) (lf 954876376337989704) (lf 7717969971) (lf 7717969971)) (node (lf 9003002017000365523092) (lf 107764958167108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846119099) (lf 801731996492808228) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 138548129792016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 32439015923739) (lf 74773770788872) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232471708) (lf 747672307484622856) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3162371) (lf 115454224498724) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 1080949679992668188) (lf 1269911) (lf 1269911)) (node (lf 125908377182341) (lf 1062972117538930708) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129453998121) (lf 6272559594774731063308) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408193) (lf 111063291478076) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 129755928952906) (lf 1204363)) (node (lf 794657) (lf 7895981175048344272936) (lf 794657) (lf 794657)) (node (lf 8486466157489704943750) (lf 122608834625572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 76972793561100) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3416479) (lf 990895278289190972) (lf 13624270987)) (node (lf 8633913991695816810658) (lf 8855446056262632734764) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 16376389748) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 120956211920916) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 16107462768) (lf 10134659219) (lf 10134659219)) (node (lf 3422855189) (lf 117661971955796) (lf 3422855189) (lf 3422855189)) (node (lf 1794139) (lf 945866978798223434) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 13556596772) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569877) (lf 954858784151683096) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124061) (lf 891789698409218060) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 9002776794681489833992) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 134151559610406) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 134156257230956) (lf 9463472261)) (node (lf 56627600613383) (lf 927833887450136616) (lf 56627600613383) (lf 56627600613383)) (node (lf 12175328513094792527882) (lf 134155384815652) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9298240007368016167084) (lf 120955675049996) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321394720901) (lf 94568939094040) (lf 1062957271447568452) (lf 86321394720901)) (node (lf 11068532865973856059404) (lf 1008906378532159542) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132995625029) (lf 1098983324385181746) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023655) (lf 846758100785922068) (lf 2023655) (lf 2023655))) (node (node (lf 5704491029) (lf 85771570872336) (lf 5704491029) (lf 5704491029)) (node (lf 65424633258023) (lf 9298239993616737894484) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 120953259155548) (lf 53332555817045) (lf 53332555817045)) (node (lf 14093889000144529899614) (lf 846777889042399268) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 103914654638221) (lf 14630469656) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021037) (lf 860280997248581652) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990819) (lf 9002839845076273135624) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 129753781469226) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 9002956961756329164850) (lf 11208417415)) (node (lf 1384489) (lf 8855446054063609479208) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 14966669354) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 1098955282677628940) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 1080956277062393896) (lf 129749620686928) (lf 9731956875)) (node (lf 1360147563759845390) (lf 116560715481146) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 117112149942421) (lf 1004418178241675324) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 81370840432660) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 8855211853688846254096) (lf 14429642899) (lf 14429642899)) (node (lf 466999) (lf 1004406080123928584) (lf 466999) (lf 466999)) (node (lf 139103053766869) (lf 81372987424776) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067569) (lf 107757508788260) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 9297933718055750565916) (lf 778273) (lf 778273)) (node (lf 581699) (lf 909832138022010900) (lf 581699) (lf 581699)) (node (lf 134156258156740) (lf 945830694042075144) (lf 134156258156740) (lf 134156258156740)) (node (lf 3359023) (lf 103366441533496) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79174032212100) (lf 3244397) (lf 9002920936257845018680) (lf 79174032212100)) (node (lf 11342758024) (lf 1008900880974020652) (lf 11342758024) (lf 11342758024)) (node (lf 62128917192777) (lf 14966898758) (lf 62128917192777) (lf 62128917192777)) (node (lf 17181843694) (lf 1098959680723779604) (lf 17181843694) (lf 17181843694))) (node (node (lf 10035389081661512728588) (lf 1135007172595253302) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 102816619585683) (lf 1080980466318344264) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248672278) (lf 1098986074036666436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366109) (lf 1062940778772611108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 10469212184) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 1098983321566609416) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 828737101985251336) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 990907372917112868) (lf 3227907) (lf 3227907))) (node (node (lf 1237135) (lf 117658213859356) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 122606686879780) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282128667113555558440) (lf 7231790286609372577804) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522881) (lf 129754989428796) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 120959433146436) (lf 90119)) (node (lf 8191210140627507527822) (lf 7822347314543632957468) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 1826852) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 666609717644263436) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3457393) (lf 1098979471933636664) (lf 1138699)) (node (lf 32438747504683) (lf 119858310889516) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396644407632502259728) (lf 778320) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986896947) (lf 765693307493105684) (lf 7986896947) (lf 7986896947))) (node (node (lf 720655664502898824) (lf 1135009371618508858) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376620322978) (lf 1008926169741606984) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16577650887) (lf 945864779774967878) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658288700) (lf 846770192460890148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 92363808899096) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393243) (lf 76972189581324) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827023) (lf 74772159692808) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 129749620686884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3490127) (lf 15838576720) (lf 1089541)) (node (lf 303139) (lf 8855220874082240544808) (lf 303139) (lf 303139)) (node (lf 44535120453641) (lf 115461539381284) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788193594314407980) (lf 9002758782482003574796) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1155085) (lf 3408255) (lf 1098981670956892220) (lf 1155085)) (node (lf 33538124898341) (lf 123156980039726) (lf 33538124898341) (lf 33538124898341)) (node (lf 133604958691475) (lf 882803389875388466) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980549875) (lf 7231925398996240449556) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161207443) (lf 1135030262339436640) (lf 14161207443) (lf 14161207443)) (node (lf 7852236857) (lf 119861129461846) (lf 7852236857) (lf 7852236857)) (node (lf 138003542139091) (lf 122609640030288) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664395965) (lf 15838576676) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280076) (lf 12482723864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499757) (lf 945832893937762316) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 9002920926362240368678) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 846774591849726002) (lf 13221666949)) (node (lf 127005338443943) (lf 1134999473396187176) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173398212802) (lf 1004403883113906214) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 801717706465624076) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 819744752848519196) (lf 1062958370958999622) (lf 702640716170477700)) (node (lf 103365704237196) (lf 131953610063926) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327135158293) (lf 1004411580903374904) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 8117450179329202356244) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 7600815242275805528080) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802102669491) (lf 860268901815189512) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 1099008066416705644) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 1098979471933243428) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730837) (lf 1008919572671741976) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150198940) (lf 1004400583371014164) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 846751503716155400) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 1098971775352242218) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 7231970454783723536440) (lf 22541666230281)) (node (lf 57728185999399) (lf 7822239236948668891180) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998051014) (lf 1098983323848310826) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856913489) (lf 765693303332306964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892706443) (lf 981879287706239020) (lf 1098999263142936668) (lf 13892706443)) (node (lf 855780147877691534) (lf 13825065032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416773) (lf 1004411581708681284) (lf 16443416773) (lf 16443416773)) (node (lf 16980599019) (lf 9002956945263654748180) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 1134986279256653840) (lf 13745439023113) (lf 13745439023113)) (node (lf 466969) (lf 1004411577682149384) (lf 466969) (lf 466969)) (node (lf 139103322218653) (lf 7305577260705321746440) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056865) (lf 909835981346619428) (lf 1056865) (lf 1056865))) (node (node (lf 778255) (lf 8264979100320919928860) (lf 778255) (lf 778255)) (node (lf 1663171) (lf 990896931314827284) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 945830695518486536) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 115461069619256) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 13288210502) (lf 1106053)) (node (lf 270365) (lf 8855392004271011168284) (lf 270365) (lf 270365)) (node (lf 98531217821732469624815622) (lf 105015977410596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 765688905285795852) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885902347) (lf 3277173) (lf 8117450201319434911804) (lf 2885902347)) (node (lf 102816082665643) (lf 8265069181109560524844) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 1564776) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 101165002326036) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 123156241842248) (lf 87970662170760) (lf 87970662170760)) (node (lf 4094107699) (lf 1135039055815114824) (lf 4094107699) (lf 4094107699)) (node (lf 118211661586583) (lf 1004423676470984774) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245789) (lf 93465468026916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 1008898681950502936) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 9396019212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 1062924286098178056) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178765) (lf 97867675353126) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 129756465823826) (lf 4630585349)) (node (lf 1368227) (lf 7822239234749645635624) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 120952655151140) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873069) (lf 97865930522636) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652990688889487364) (lf 774708755769425936) (lf 9002902928456405270596) (lf 9887652990688889487364)) (node (lf 59927477723179) (lf 8265096203806836424750) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361344659) (lf 909832140035276850) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980549845) (lf 8707664924895688933396) (lf 16980549845) (lf 16980549845))) (node (node (lf 7748434236364146507923) (lf 79169669234704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4093943829) (lf 123159932829786) (lf 4093943829) (lf 4093943829)) (node (lf 138003407855819) (lf 990907373118521426) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 882803388063301668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230805) (lf 117653516124184) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107757) (lf 1062972117002059788) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 120955406614536) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 101166478721066) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 9002893911361545863218) (lf 4765048839)) (node (lf 100617059360903) (lf 123156577386536) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 1004413778718703654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 8707709956493916209164) (lf 7449731119) (lf 7449731119))) (node (node (lf 774704907479523460) (lf 774711505823563816) (lf 1062958370959196230) (lf 774704907479523460)) (node (lf 1062952877763674252) (lf 8265096208204882935862) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 1098983324787834936) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896633) (lf 8707754996888236507156) (lf 16577896633) (lf 16577896633))) (node (node (lf 1237015) (lf 6862963493724590800912) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 122604673597448) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556701) (lf 76974940848136) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 103359462211620) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 756690504137375772) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564847) (lf 1004406080929234964) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 7748515291257270468616) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 107764085456946) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 9002857885863061717048) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 7822257251347178405932) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 14966784056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 882786895388770324) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 11678277678) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 15033172040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 945863680263340100) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315707) (lf 9003074038853966594068) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330320810210796666888) (lf 119856431841296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416630952) (lf 945830694914506760) (lf 12416630952) (lf 12416630952)) (node (lf 9298167940976811344028) (lf 666607518621007880) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105585) (lf 1062958370958917668) (lf 2105585) (lf 2105585))) (node (node (lf 1319055) (lf 927827290380369948) (lf 1319055) (lf 1319055)) (node (lf 11953940559313576148996) (lf 81370840555540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 1098953083654569992) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 134152767569976) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 134153707094086) (lf 1138823)) (node (lf 6509830169) (lf 94569274638376) (lf 6509830169) (lf 6509830169)) (node (lf 963883583311200390) (lf 122608700391460) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 846753699786424332) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3187075) (lf 8117459208518689669180) (lf 11476770955)) (node (lf 129205167038635) (lf 8265096202707324796972) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020456222141603906) (lf 15838576735) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 111060607123476) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570224147) (lf 14362632278) (lf 5570224147) (lf 5570224147)) (node (lf 4094058533) (lf 123159127523406) (lf 4094058533) (lf 4094058533)) (node (lf 1843415) (lf 1098987173548294214) (lf 1843415) (lf 1843415)) (node (lf 139105067049149) (lf 12616957988) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129505521677) (lf 954857684640038936) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 1004406080392364044) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 9002758780282980319240) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 11140726822) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 134155183489116) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 102265856147496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979639883) (lf 129749620613156) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091565) (lf 108861046964236) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86321394720907) (lf 1008895936393117712) (lf 945863680867319876) (lf 86321394720907)) (node (lf 59926403915789) (lf 927841584031531062) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206032956583854226) (lf 105015306682418) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 828743702276407316) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 1080943082922508304) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950966112276) (lf 138553498501216) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9224371956933029609626) (lf 1098993770618060882) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 990889780730806308) (lf 1056863) (lf 1056863))) (node (node (lf 88521223348365) (lf 13825064984) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389107741) (lf 81370236092436) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 8117369107938839773192) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 11409162282) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 9002920932959310135346) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 8855364989270316662824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139599) (lf 1098983323579875366) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194287) (lf 9002902897670079692812) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 11274838056) (lf 1098993765584617552) (lf 3154255887)) (node (lf 61026049810471) (lf 954865381221662778) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916693) (lf 1004411581171810364) (lf 14295916693) (lf 14295916693)) (node (lf 2007225) (lf 9002920916466635718676) (lf 2007225) (lf 2007225))) (node (node (lf 5838659603) (lf 7822194185559232315408) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 12818907144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890978005) (lf 666607514057605128) (lf 123709890978005) (lf 123709890978005)) (node (lf 1958111) (lf 1062952873400696868) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 774704902646890524) (lf 270363) (lf 270363)) (node (lf 175930450870304) (lf 891817739512496148) (lf 175930450870304) (lf 175930450870304)) (node (lf 16443613413) (lf 7748524298456525225992) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 11946229810) (lf 3375405) (lf 3375405)))) (node (node (node (lf 92918464454791) (lf 3342697) (lf 891813886658396216) (lf 92918464454791)) (node (lf 101716168335497) (lf 954857684640268332) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192783) (lf 14966882372) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541484) (lf 990873288056274964) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44531361882121) (lf 981884785264377910) (lf 44531361882121) (lf 44531361882121)) (node (lf 7718002739) (lf 963886874261880904) (lf 7718002739) (lf 7718002739)) (node (lf 1761367) (lf 107759119622212) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 846767993437601828) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345582600) (lf 756690501989793816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 67623924949035) (lf 1062954524547579912) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 765686706262540296) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 120952453726244) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 1134992876326420508) (lf 1269903) (lf 1269903)) (node (lf 125358554259650) (lf 1098983322371915796) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282160193960349040712) (lf 81373255860236) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440961) (lf 12617121852) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335435) (lf 3293515) (lf 134153975529546) (lf 1335435)) (node (lf 10805813393) (lf 8043555127638289121320) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453701) (lf 111063492804644) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1062926485121433612) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3506557) (lf 103361072988220) (lf 11476885643)) (node (lf 8633859947400709554314) (lf 11677532206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222074355730) (lf 1004403883919212594) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 9932963860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (node (lf 7852154917) (lf 119860995244116) (lf 7852154917) (lf 7852154917)) (node (lf 51133398278219) (lf 1004418179181199434) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653501) (lf 655396) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569869) (lf 100060390408216) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107771) (lf 1004411577950584844) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 97865662087176) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 6936777503711955402790) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 6936804531906789441586) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 954855485617012776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 14966636582) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1080994218402152620) (lf 9396092940) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95117487743109) (lf 1335320) (lf 1098986069003403332) (lf 95117487743109)) (node (lf 103915460059277) (lf 1080963973643829302) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672045651) (lf 1099000916571226162) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023639) (lf 8707709960891962720276) (lf 2023639) (lf 2023639))) (node (node (lf 117108525670547) (lf 7822122127965194256400) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512781245968695318) (lf 9298167937122211463254) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057755) (lf 1099000919389798492) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 891813885987192868) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682637) (lf 15033171992) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 12819005460) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 7231970428395444469768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 134151828045866) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 990889781536456754) (lf 13355901063)) (node (lf 31338833174565) (lf 9298167911833444024360) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 860285396771553322) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 945832894541742092) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 1134999476013858856) (lf 134148204068944) (lf 9731956871)) (node (lf 96218744414351) (lf 119859250413626) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 1062972120223285308) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615707) (lf 1062930883168305172) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 95667175669776) (lf 12282159239) (lf 12282159239)) (node (lf 3825655849) (lf 882810539452432392) (lf 3825655849) (lf 3825655849)) (node (lf 121510733455517) (lf 6567707497755597504520) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067553) (lf 945863679390810148) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 95667980976156) (lf 221207) (lf 221207)) (node (lf 614467) (lf 909808494965243924) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 990866690986868744) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 107764488110136) (lf 3506479) (lf 3506479)))) (node (node (node (lf 756683911430455428) (lf 3260781) (lf 990893079265935416) (lf 756683911430455428)) (node (lf 101166412513416) (lf 1135001672419442732) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750363153) (lf 13557555274) (lf 53331750363153) (lf 53331750363153)) (node (lf 17181843692) (lf 91269397528596) (lf 17181843692) (lf 17181843692))) (node (node (lf 10035389081661512728584) (lf 12483584058) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133603213631667) (lf 1135023662652096584) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248573974) (lf 1099000917779185732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 1098969576328445988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 954848888546885656) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 1099000913752653832) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 846751500763168776) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 115455700910116) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 119857237147676) (lf 1564823) (lf 1564823)) (node (lf 1026937276495052932) (lf 105014769303588) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960348811304) (lf 7305577262904345001996) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3547567) (lf 134153036005436) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 13154189380) (lf 155655)) (node (lf 1318945) (lf 8265069172313467502620) (lf 1318945) (lf 1318945)) (node (lf 56630687883271) (lf 105015306240036) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 8707529812508821061644) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3482023) (lf 9003074058645175894072) (lf 2885787659)) (node (lf 58827026554891) (lf 123156845821996) (lf 58827026554891) (lf 58827026554891)) (node (lf 12396716465226540187664) (lf 14093639762) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8255332403) (lf 8707628896098669903892) (lf 8255332403) (lf 8255332403))) (node (node (lf 720655664502898824) (lf 1335368) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089971177395601554) (lf 1135026961187029064) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14430036119) (lf 1004418178912763974) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672121417788) (lf 891806189405683748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 11274616856) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 122604942032908) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 945830694041714696) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 134148204068900) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3539279) (lf 16375513168) (lf 872488965)) (node (lf 319523) (lf 819747495990444072) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 115455096930340) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590572) (lf 93467883945996) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 3506559) (lf 9003074060844199149628) (lf 24740957921293)) (node (lf 24741897609229) (lf 131953073193006) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361377491) (lf 1004410480989077554) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662549) (lf 7305712375291212873748) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013756563) (lf 702640708586242064) (lf 12013756563) (lf 12013756563)) (node (lf 3825508373) (lf 123159664394326) (lf 3825508373) (lf 3825508373)) (node (lf 138003542139083) (lf 122610311200848) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104127525053) (lf 16375513124) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736230924) (lf 589848) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499741) (lf 1004418175020449804) (lf 499741) (lf 499741)) (node (lf 1925349) (lf 111059801817096) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 1098969576328986662) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8117414167024857743410) (lf 1105927)) (node (lf 100616656707719) (lf 113260972589096) (lf 100616656707719) (lf 100616656707719)) (node (lf 981897982089117834) (lf 1004406082137194534) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 9002812825677532119052) (lf 7584211023) (lf 7584211023))) (node (node (lf 774698310208405636) (lf 837759151358033948) (lf 1098987168514834502) (lf 774698310208405636)) (node (lf 129754989961386) (lf 138550679928886) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045637) (lf 105015709139000) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 882786897804951572) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 7822176171160722800656) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107859607) (lf 666607518017028104) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 5460866824533992112136) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 882808885621522468) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 1008922871206674456) (lf 121508719730829) (lf 121508719730829)) (node (lf 138551150084252) (lf 860288693830090772) (lf 138551150084252) (lf 138551150084252)) (node (lf 7047258149) (lf 9002857859474782650376) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 9003074050948594499626) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 846777890384609336) (lf 40133852274697)) (node (lf 57727112241161) (lf 8264961094718503436332) (lf 57727112241161) (lf 57727112241161)) (node (lf 999912930287337614) (lf 1099000916034355242) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695761) (lf 9932406804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 1008900885470511148) (lf 1099008059235991656) (lf 11745222791)) (node (lf 1071961176664260774) (lf 14227767368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295802005) (lf 909834883244310596) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 9003001981259928535060) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143619751945) (lf 113259361976336) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825541145) (lf 909832137216704520) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 7453151213295266594824) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105597) (lf 108857020432420) (lf 2105597) (lf 2105597))) (node (node (lf 10551960966120767406094) (lf 8855274910680699322396) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1728707) (lf 990873288258060308) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 9002956938666584981512) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 120958627840056) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 120959567364166) (lf 1138821)) (node (lf 6509830173) (lf 8855446047466539712540) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 122608163455012) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 9395535884) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3309941) (lf 882808888037507132) (lf 5033517067)) (node (lf 96218878664843) (lf 8855364991469339918380) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618231379) (lf 852063) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 103364025614356) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662154376) (lf 13825761358) (lf 87970662154376) (lf 87970662154376)) (node (lf 3825623077) (lf 116562057658446) (lf 3825623077) (lf 3825623077)) (node (lf 9076798001593970114710) (lf 108858631249990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 1098971775351734308) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373275) (lf 1134999473395925016) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 860285394758287372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450596896) (lf 1098953083654012936) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3244301) (lf 101166210285606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 134154512400466) (lf 1409392645)) (node (lf 1400995) (lf 8264961092519480180776) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 122610311200804) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639725) (lf 101164465455116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652997286160605194) (lf 837759150552727568) (lf 107759119499332) (lf 9887652997286160605194)) (node (lf 59926403964941) (lf 8855392014166615818286) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056162730178) (lf 1004413779524010034) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443547861) (lf 9002812830075578630164) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 9663873040) (lf 1220629) (lf 1220629)) (node (lf 7852236837) (lf 131956025983066) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956933029675210) (lf 115461539561554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513899808129212) (lf 891810587452260388) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386186381) (lf 123151745351704) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107741) (lf 1098983321835044876) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 9127657480) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 103365502009386) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3195229) (lf 891810588123512882) (lf 9597689991)) (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 1004418176765280294) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 9002857861673805905932) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 837761900606865448) (lf 1098987168515031110) (lf 1171471)) (node (lf 129754989961356) (lf 8855446061760190873654) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832804051) (lf 1099000916973879352) (lf 14832804051) (lf 14832804051)) (node (lf 2023609) (lf 9002902902068126203924) (lf 2023609) (lf 2023609))) (node (node (lf 1677910023) (lf 774698305577123856) (lf 1677910023) (lf 1677910023)) (node (lf 7010591510958326464662) (lf 1004393985495842824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861204) (lf 7748263089678137262088) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023663) (lf 945859281344233508) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 92369446043676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175925887434784) (lf 882810540257738772) (lf 175925887434784) (lf 175925887434784)) (node (lf 7852564549) (lf 882780300735184904) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 11946033202) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 7305793459875714990136) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 8043618180232095678508) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 12617244732) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380161132323242064) (lf 891794094777729044) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1187857) (lf 837769597188259894) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 16107044936) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 990899676537126980) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 765703198936973348) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 123154966773776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 1004418174752014344) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 8707529810309797806088) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105569) (lf 1098987168514752548) (lf 2105569) (lf 2105569))) (node (node (lf 1564833) (lf 954848888547246108) (lf 1564833) (lf 1564833)) (node (lf 97926681115941660810297348) (lf 1062954525352886292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 9003074032256896827400) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3350935) (lf 107764756545596) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 13556645962) (lf 1204359)) (node (lf 270353) (lf 7600833269868454576168) (lf 270353) (lf 270353)) (node (lf 1035941177349128326) (lf 108864469516324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 945832893064970252) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3219847) (lf 891816087292264508) (lf 13624254603)) (node (lf 102816082649227) (lf 8855392013067104190508) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 16376127604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 9932767252) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570256915) (lf 14631067738) (lf 5570256915) (lf 5570256915)) (node (lf 4094058517) (lf 131955220676686) (lf 4094058517) (lf 4094058517)) (node (lf 1843413) (lf 1099000917913403462) (lf 1843413) (lf 1843413)) (node (lf 141304224719085) (lf 13153894436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537050976269) (lf 1008900880973791256) (lf 33537050976269) (lf 33537050976269)) (node (lf 499771) (lf 882810539720867852) (lf 499771) (lf 499771)) (node (lf 843877) (lf 93467615510536) (lf 843877) (lf 843877)) (node (lf 3408145) (lf 11140923430) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 15838576744) (lf 4630683653)) (node (lf 1368103) (lf 8264979106917989695528) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 129757338239012) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104127590573) (lf 111060070252556) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743115) (lf 1080953530431176720) (lf 9002956971651933814852) (lf 95117487743115)) (node (lf 59927477723149) (lf 954863182198407222) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 1062954527366152242) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 846758099175309332) (lf 7986667575) (lf 7986667575))) (node (node (lf 46730922074117) (lf 6862891436130552741904) (lf 46730922074117) (lf 46730922074117)) (node (lf 1499191) (lf 138554572243056) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1099000918718709842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 97863514603556) (lf 1007711) (lf 1007711))) (node (node (lf 103914654638229) (lf 14227767320) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570745373) (lf 122605478903828) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 9002812823478508863496) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 115460130095146) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 97863514849330) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 8265096200508301541416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 1099000915765919782) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 9002920912068589207564) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 981877088682983464) (lf 120953259130960) (lf 5301739535)) (node (lf 1360147563759878182) (lf 1008908577555415098) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 134705007206611) (lf 1004413780195098684) (lf 134705007206611) (lf 134705007206611)) (node (lf 2105529) (lf 945837291111841812) (lf 2105529) (lf 2105529))) (node (node (lf 5838921751) (lf 8043555114444149587984) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 860285394489851912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 6124985639985762959368) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 1098981670956531748) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 94568469331996) (lf 270359) (lf 270359)) (node (lf 175930450837536) (lf 891794096455729172) (lf 175930450837536) (lf 175930450837536)) (node (lf 15906676933) (lf 891787499989942280) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 129754318340146) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454789) (lf 3178861) (lf 891813888269008952) (lf 92918464454789)) (node (lf 101166412513416) (lf 963864884029227052) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750412305) (lf 13289119814) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175186156) (lf 81370840072212) (lf 16175186156) (lf 16175186156))) (node (node (lf 10035172900632860393480) (lf 1008906383028650038) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 63225610002451) (lf 981901273039798344) (lf 63225610002451) (lf 63225610002451)) (node (lf 65426781003847) (lf 1062957277017636932) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 891803990382395428) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 774704900767711256) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446281242) (lf 1062924286098661384) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 794719) (lf 9127100424) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 6979977252) (lf 3195139) (lf 3195139))) (node (node (lf 1564827) (lf 113260167282716) (lf 1564827) (lf 1564827)) (node (lf 116561454579844) (lf 1099000914557960212) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282160193960349040680) (lf 6567707499954620760076) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473729) (lf 120958896275516) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 14093533264) (lf 1335443)) (node (lf 15100813469) (lf 8264916056523206393896) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 111057050353700) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930605) (lf 1098955282677268492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 3539325) (lf 1098981670956695612) (lf 13624369291)) (node (lf 8633913990596238000266) (lf 954858784151896110) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953392339) (lf 860290894866645042) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 129752305074196) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1008919577168183374) (lf 12013707411) (lf 12013707411)) (node (lf 7852154901) (lf 123159530176596) (lf 7852154901) (lf 7852154901)) (node (lf 104576584825608357357961242) (lf 990902975072010314) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 14093533220) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85835946946058649289785356) (lf 12214255640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 909804096918732812) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 101164197019656) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 6936804525309719674918) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 828760193340211250) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 981877083783888936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 860285396503117862) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399415980) (lf 129751768203276) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95118293082253) (lf 123156241842200) (lf 945864778902536262) (lf 95118293082253)) (node (lf 130304812884139) (lf 1135007169977581622) (lf 130304812884139) (lf 130304812884139)) (node (lf 51132995624981) (lf 860290895269298232) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023607) (lf 9002857866071852417044) (lf 2023607) (lf 2023607))) (node (node (lf 117108525670533) (lf 6346436645261274316816) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512781245968597014) (lf 107764958093380) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332555816989) (lf 129749620686943) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 101160438923300) (lf 2105591) (lf 2105591))) (node (node (lf 121508719763613) (lf 16107044888) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905906333) (lf 9932890132) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876069) (lf 7305757404690416893960) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 9002812842170206535722) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 9003001997752602951730) (lf 13356032135)) (node (lf 22542605918217) (lf 95669054717996) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 860288695306485802) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 9002956940865608237068) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 819749701120606252) (lf 1099008059235991632) (lf 11745239183)) (node (lf 131403384971431) (lf 123157785346106) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804037) (lf 1099000917242314812) (lf 14832804037) (lf 14832804037)) (node (lf 8389615675) (lf 1098959680724140052) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 9664266256) (lf 14429642887) (lf 14429642887)) (node (lf 3825655849) (lf 882780300131205128) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766813) (lf 6789068426640514777096) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056893) (lf 107759119400996) (lf 1056893) (lf 1056893))) (node (node (lf 221199) (lf 100066027552796) (lf 221199) (lf 221199)) (node (lf 680003) (lf 1004413777510744084) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 74773770665992) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 108863999754296) (lf 3522863) (lf 3522863)))) (node (node (node (lf 92368171745412) (lf 3342701) (lf 101162049732664) (lf 92368171745412)) (node (lf 101166412513416) (lf 113261241024556) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843385361) (lf 13556768842) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 747678908983590932) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512712200) (lf 927843788759089210) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 133602945163411) (lf 1008923970718318664) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134471) (lf 1004413780866187334) (lf 14430134471) (lf 14430134471)) (node (lf 68727329235005) (lf 11408850980) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 1008892084880637976) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 860268902083624972) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 882780298319003656) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 1098993765584617508) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 123155772080156) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 122606955348004) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 7453151215494289850380) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178821) (lf 108864805060676) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155659) (lf 3342661) (lf 129755526299716) (lf 155659)) (node (lf 2214830105) (lf 8855364982673246896156) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768226848834) (lf 122607492284452) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 9002677717688710758412) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3506545) (lf 7305793462074738245692) (lf 5033271307)) (node (lf 90068884478223274941366282) (lf 131952938975276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771728) (lf 14966997074) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 9002776801278559600660) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724123619464) (lf 589891) (lf 79724123619464) (lf 79724123619464)) (node (lf 1089973376418857106) (lf 1080987063388209224) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16577650839) (lf 990900782491205702) (lf 16577650839) (lf 16577650839)) (node (lf 114852675792886373586534460) (lf 93463857414180) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 927833887449874456) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 1004393985764278284) (lf 138001260109995) (lf 138001260109995)) (node (lf 70925010313297) (lf 990866690986508296) (lf 70925010313297) (lf 70925010313297)) (node (lf 3293449) (lf 1099008059235991588) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 120960372670546) (lf 1409359877)) (node (lf 352291) (lf 100066832859176) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 122609640030244) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788193594314358828) (lf 6936741460621285212172) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 891820483728162884) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 7822347324439237607470) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953375891) (lf 891817741525762098) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 801722102901522452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 774698303697911824) (lf 14161240211) (lf 14161240211)) (node (lf 7852204069) (lf 131955757547606) (lf 7852204069) (lf 7852204069)) (node (lf 121510733373595) (lf 12818645072) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345131228) (lf 828760191729549348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86322065875085) (lf 113254932742168) (lf 86322065875085) (lf 86322065875085)) (node (lf 1024061) (lf 76972794044428) (lf 1024061) (lf 1024061)) (node (lf 1990885) (lf 9127460872) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 9003074048749571244070) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 9002857882564526833714) (lf 2617319431)) (node (lf 127005875314855) (lf 116559507521576) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053955576127045770) (lf 1004410480183771174) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 9002839847275296391180) (lf 7584210991) (lf 7584210991))) (node (node (lf 774704907479523466) (lf 10940022812) (lf 945864780378947654) (lf 774704907479523466)) (node (lf 129753983303820) (lf 8265069186607118663734) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995510293) (lf 105015709335608) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 9002893894868871446548) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 8264898028930557345808) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 105012487553032) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 630578717038575624) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 891816085010481188) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 1080980466318344216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564859) (lf 1004403881905946644) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 7305793433487435923464) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 101167015591986) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 7748479288848530505784) (lf 40134926016521)) (node (lf 31338833158153) (lf 837764093523214380) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998050958) (lf 12819251250) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926084153425) (lf 801722100888141844) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 13892706439) (lf 1080958479508570156) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664260750) (lf 14362001480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416725) (lf 107764957970500) (lf 16443416725) (lf 16443416725)) (node (lf 16980598971) (lf 1062930883168501780) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759285257) (lf 116557896908816) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 909801897895477256) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 666607517010395144) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050865) (lf 990900775847247908) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 9297996768450533867548) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 1004423673115541524) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 9003001974662858768392) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 12348883000) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 13288407110) (lf 1204357)) (node (lf 2214797329) (lf 6862963506918730334248) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 107764957872164) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 801717702841630732) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3252619) (lf 9002893916859104002108) (lf 9597722763)) (node (lf 129204361732267) (lf 7896161321232462676012) (lf 129204361732267) (lf 129204361732267)) (node (lf 63228026216531) (lf 1826920) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 107762072190996) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 14227767331) (lf 1204243) (lf 1204243)) (node (lf 3825623061) (lf 117661569302606) (lf 3825623061) (lf 3825623061)) (node (lf 15101255893) (lf 1062958376529264710) (lf 15101255893) (lf 15101255893)) (node (lf 139105067180253) (lf 11945787428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 94562832187416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 1004400582834143244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821469) (lf 91268592222216) (lf 17248821469) (lf 17248821469)) (node (lf 3293453) (lf 103365233573926) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 14764802140) (lf 2483134469)) (node (lf 1466531) (lf 9297978760649094119464) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077023240) (lf 12818645028) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 139104396091621) (lf 103363488743436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997285959254020) (lf 10939924496) (lf 1098986069003206724) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 102266795671606) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 1004418177570586674) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 6936804515414115024916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46730922074131) (lf 954842291477086224) (lf 46730922074131) (lf 46730922074131)) (node (lf 7852236821) (lf 138553095848026) (lf 7852236821) (lf 7852236821)) (node (lf 8191345281055680184474) (lf 115455701016658) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9335178535360133824700) (lf 97861903990820) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572230797) (lf 131948912115736) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094009373) (lf 1099000914021089292) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 129751499767816) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 107763548586026) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3244381) (lf 8117459203021131530290) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 138549740404776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523139655) (lf 1004423674323501094) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 7748515293456293724172) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973579) (lf 11274616867) (lf 115455700910160) (lf 1140973579)) (node (lf 1433647) (lf 9298167919530025418806) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 882810542942093372) (lf 14295916741) (lf 14295916741)) (node (lf 2105589) (lf 909808493958610964) (lf 2105589) (lf 2105589))) (node (node (lf 3691192343) (lf 94567664025616) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 860280996443275272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839366271999406669852) (lf 630578721601978376) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023647) (lf 990895278289027108) (lf 2023647) (lf 2023647))) (node (node (lf 8117414155484147122316) (lf 7822176177757792567324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175930450870328) (lf 882786897200971796) (lf 175930450870328) (lf 175930450870328)) (node (lf 7852564517) (lf 9002893888271801679880) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 115460666966066) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605869319544422404) (lf 3228009) (lf 882806687403638840) (lf 79791760605869319544422404)) (node (lf 10920940896786378440712) (lf 8264979109117012951084) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62127843434569) (lf 13154902084) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161132323209296) (lf 81369229459476) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9346855575561) (lf 12215148598) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959873587) (lf 16912449608) (lf 3959873587) (lf 3959873587)) (node (lf 134704470204565) (lf 1004423676336767044) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 11140382756) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428896601853558792) (lf 131951059927056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 990866691188293640) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 9002677715489687502856) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17248952545) (lf 990902974870536228) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826977) (lf 1008892084880998428) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 1062930883168428052) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243913) (lf 666609713080860684) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375425) (lf 108864268189756) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 13556842570) (lf 1335431)) (node (lf 6509830161) (lf 7822194198753371848744) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575395639430) (lf 108858027065380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 990868890009763852) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3391869) (lf 9002902924058358759484) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 9298113870836938735660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438002440724053245970) (lf 16375513183) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 115458653700116) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 15033720928) (lf 5570453523) (lf 5570453523)) (node (lf 7852236851) (lf 138552290541646) (lf 7852236851) (lf 7852236851)) (node (lf 15034138836) (lf 122609103142986) (lf 15034138836) (lf 15034138836)) (node (lf 141304224719037) (lf 13288128548) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 11677319192) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124077) (lf 891817738975625228) (lf 4094124077) (lf 4094124077)) (node (lf 876645) (lf 7231889363602151653384) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 129753513033766) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 16375513192) (lf 4630814725)) (node (lf 30239724216359) (lf 11274879016) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 134153237332004) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 9395896332) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95118293049483) (lf 89620666875928) (lf 9003002007648207601732) (lf 95118293049483)) (node (lf 11068316684945203691532) (lf 963870381587365942) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1744981) (lf 1062972119552196658) (lf 1744981) (lf 1744981)) (node (lf 2023667) (lf 8117414150532183326740) (lf 2023667) (lf 2023667))) (node (node (lf 5704458261) (lf 702640711539064848) (lf 5704458261) (lf 5704458261)) (node (lf 30239992635415) (lf 8855446078252865290324) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 120959097700444) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 1098976173398310948) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 14362001432) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399599773) (lf 860278798225293332) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990851) (lf 6936804508817045258248) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 11409358890) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 1098976173398556722) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 9298113868637915480104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 12819185706) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 990868890010124300) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 1080956280485314600) (lf 1098999263142838352) (lf 5301985295)) (node (lf 1360147563759878158) (lf 1135009369000837178) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 121510330785941) (lf 122608163618876) (lf 121510330785941) (lf 121510330785941)) (node (lf 140753999134904) (lf 990873288056635412) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12282159251) (lf 8264916043329066860560) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 1004400582565707784) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 6272559592575707807752) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 891820483057057828) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 7822194192156302082076) (lf 270351) (lf 270351)) (node (lf 565315) (lf 1004411578487455764) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 8707754990291166740488) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 134152364916786) (lf 3457325) (lf 3457325)))) (node (node (node (lf 756683911430455428) (lf 3195245) (lf 9002902921859335503928) (lf 756683911430455428)) (node (lf 12349415590) (lf 981879282807144492) (lf 12349415590) (lf 12349415590)) (node (lf 62127843434513) (lf 13288333382) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541484) (lf 1062930883167944724) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035389073414974177288) (lf 1080963977066709046) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 63225878437907) (lf 1008922871206674504) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426780905495) (lf 1062957271447494724) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926889558109) (lf 91266444738596) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3959660571) (lf 85766739034136) (lf 3959660571) (lf 3959660571)) (node (lf 11585104750433446215706) (lf 1062972116733624328) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778331) (lf 801715503818375176) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 134148203872292) (lf 3219847) (lf 3219847))) (node (node (lf 1826971) (lf 116558702215196) (lf 1826971) (lf 1826971)) (node (lf 125357547602052) (lf 105014500835364) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807456308923179341512744) (lf 6936642381429482881036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506497) (lf 12617318460) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 14764703824) (lf 1597587)) (node (lf 15100813457) (lf 783718698971414568) (lf 15100813457) (lf 15100813457)) (node (lf 40136939708425) (lf 122609103093796) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 91268860657676) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3359103) (lf 990895279094595644) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 116559910174766) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361361107) (lf 1004406082942500914) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389566549) (lf 134150351650836) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 1080977171206242382) (lf 14161191059) (lf 14161191059)) (node (lf 4094107685) (lf 131955623329876) (lf 4094107685) (lf 4094107685)) (node (lf 104576584825608357357895706) (lf 1062972121162809418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527069) (lf 14764703780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127537679366701088780) (lf 954863182198259736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107771) (lf 1004413776973873164) (lf 8389107771) (lf 8389107771)) (node (lf 876579) (lf 103363220307976) (lf 876579) (lf 876579)) (node (lf 3408153) (lf 846767996390572070) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 9002839868166017318962) (lf 10000375941)) (node (lf 100617059377319) (lf 1008898681950765096) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439435) (lf 1004400584578973734) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135037413930598572) (lf 134149814779916) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049477) (lf 756694358065217564) (lf 990900775847329862) (lf 95118293049477)) (node (lf 130303739125901) (lf 116560447045686) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158341) (lf 1004406083345154104) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 882786896194338836) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 756683907067609104) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 12818645087) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 134153237332072) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 101162049536036) (lf 2105583) (lf 2105583))) (node (node (lf 103914386137229) (lf 16912449560) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916332482716) (lf 14966489108) (lf 103916332482716) (lf 103916332482716)) (node (lf 7315726437) (lf 846751502105542664) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 8707709972986590625834) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1098976173398753330) (lf 1122313)) (node (lf 57727112241189) (lf 7822203208151649861676) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 882810541734133802) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 1098955282677825548) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 837764099630121004) (lf 9003002015344788996178) (lf 13892722831)) (node (lf 131403384971407) (lf 138550948364346) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443482325) (lf 891820491177246788) (lf 16443482325) (lf 16443482325)) (node (lf 8255135803) (lf 8117513229723985657876) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 954842291477479440) (lf 14429905047) (lf 14429905047)) (node (lf 3825655833) (lf 891817738707189768) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218709) (lf 6936642379230459625480) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657969249) (lf 1062957271447273508) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 837755297430192156) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 122605479264276) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1062924286098538504) (lf 7047274535) (lf 7047274535)) (node (lf 3391797) (lf 111063023042616) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92368641532038) (lf 3285391) (lf 1062950674377605176) (lf 92368641532038)) (node (lf 12349415560) (lf 116559775957036) (lf 12349415560) (lf 12349415560)) (node (lf 62128917192721) (lf 14966931530) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 93468420816916) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 1008908582051905594) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213598867) (lf 1080981565829988424) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650899) (lf 108864469598278) (lf 16577650899) (lf 16577650899)) (node (lf 68726792364093) (lf 801734195516096548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 1080949679992307736) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 666609717040283660) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 891787497707962376) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 120953259130916) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 131951865233436) (lf 1564815) (lf 1564815)) (node (lf 47834058006599) (lf 1564708) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 666609716033650700) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 13153992772) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p33648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e63298678a46f042c02a8252a46b21643d0c8910f4148ce79286f91e3d48c608f8146a45f00d41f647c991221f22421c85f10851f8e44887e2a45b0154101522b8302071a914c8051119489e2708080a44b17a436b43fb8baa0fea911c6290c5e16ea910c18b0285487e3ab82e10405487602e85eb0831486e11786e70dc20c2290cc0e501c200821f6c3d707d9485e2ba87630b113fd674c8ff5032a38e28f5d1eb13060d7c51251eb86ce47aa90ac6e50aba1caa258c3e50961484e1d4854723f948461e580dd0291483e105839902ee0682858c4c3216142ce26584c3216548360c580d904051eb63fd87aca3fb08648fe520b82f61b7c246851ca4131b9c1c5458d8aea16321fcc03d07f1481e327864d0b75437e2ba820d0a8e162203bc051007601da85bcee5216e130486f52058e7a1d1439344b18d3212c2901c17f016e071a900d0091d3e130481644b1825212c28ffc76722d647dc2dd51fd8aea1d8c2c4917507a50e361e3838c8fa31fb43e851fb823e12ca8fcc57f0b0212b28fbc5e90bca1d5a8fac28b071547ce15a8e0ca3e30f9408f84b0a3df1b9c1c6516b8ece45aa8f6c3e5096147ae1ae899aa3d321c43c3c8530f0d479e01d807c9103404c80d844f20491f6644087d8a3cb034c16c51e38b4208f43c08868871f0f1c1c751e1878e1b9c1c751df830207328eec617013e0a728edc21b017a0422174c3cb05d147667128e2f055638f28ebc5c30bf1475617291d38cb6195c2dd4289844e021414451d192ba27a40528a70a37f0ab48df51cf8856170c1f651cd906e1e2a8e5cb2d166a14ec59851c9878e1a2c34783908eff0f6c302877f2385471e01891c0a38b0f1c345868f0715470e113808d051147062e483eea37f172430183d7044e021401882890f960fba402c853100946f62d685af0de546ee2d285a70de5444e2f59112a37304e40d044678afa037c23351b78c8e034c16b51b581ba04228d9c75b043246c61d583d2a35f1d741e851ad8aea1d7c23f858a8e6302f405b873100aa00828d5c3d70b920faa8d4c8370f6d469e8c387650ead46961f085830b0210628d1c21f23094686175809901d2111a8cfc08d050d0436542861d1665041e08681eb020d467606f8104a33716ec3518636a33304a425a47858f0a1ffa8cbc02b07d54656010911905fa0d428c9c095088946462c08641004205f4101518f88fe11cc4b2518d8fde462e45087d8a313215c3d3c8990f4d461e37186e10b75461606e810a8197183c32f40c7818e003406542538456094a8c1c095088d444e1159112a303077407c517f8dca1574396517d82f2147a898c58301d244c28bdc0950891127e374849f0a6145e62ae83bd0e5d45de2ba821922e6162c8bac7f710bb217c42e517384320f528b8c03f226600828b7c6df02f60dd28b6c3c70dde45ae3268756a2d315fc1e386f10ead0fde02183f6a2cf1aac39541d18d3204a418241cf839e079c0e85165a1fe458e03691618f721e1644a8784a2bf194c33b515d8dce1d5a8adc7670e4d45562169154a2b3165c8abc8790f75455607986650909454e13590fea2a31be4312514f804a03cc055514d8ee61ff28a5c5a90b4610528a4c37f0405451e1f58625228b200443cc88f10f144fe0dc810101811f2e89f87caa2871b1c0af8350a28343fc2f88620902b205489fc8930ff908ce0188227054a1744119513d8b9a00d426583eea2771a5c3788306a26f065c058462789ce02020a4c65305d1050e372853081030524007814280ff0204005807e8c470f8c89b45978c4e165c311467ba26604fa33ac6750e7e19ea89cc6010c4944de30b809f088d44d62cc85f6a267046c08c8202a263197423342e787960b9a879c5830cba11aa398c1a7036602dc101811921e51cbe397873b0e6143ce11580c30042069c0d990f2a21308bc88447c78b06119a3c0c7810f8d203e429880e90eb21d43e5488191422202404c89310291dce3b98808a25f2024449886a90370f7c40d483791261f2a405c80b102d1dee3bd883690db177420447778eee21b2405c777101544b61ef84e507e944ae40c888f10691dfe21c877f0f9d44a640a8875912621d23e2c8950f89206e2eb84ef07f10b8e1e582e28eff1dfc40d512787be0fe23e1c8930f8544961ef83f68f9b223c3e651238bbe17e2890c11f09a6051a88fc0fd223b216c3cbc8850f2d446e10d80b9039119060ac815d004118f632085a50c7944660ad81570041445e37281830a61445606980faa227017412a5111823a0c12887c07300ea0082886ce2505663ee2885ce0d1e460ab477e4a6f856638fa536c3a3072a29b4537853914d5442608e868f0609441e0f481f1039944160bf81830891440e0f581f3039943fe11182329e8708ac2d782fb04ad3c9e7938f4321fe3d5418690469e4f3c9c191830b063e3cda880d10106460c7c79250ff86220c9c794503f9e260c6c7e44f43a1fe3c9e7a18317065a3c9a7a1cf43062640fa880cf11065a3faa87fcf3920760c6c83550fd9ff219947fb50f7a1ee43e487dcaeb08fe257287cc47908de2c4a87bcb3112de11ec57650f580aa43ce02c8202a1e301041fd50ef807e051a876d0ed21de00940148deea1df43b46a9802f1a8943b6013802d0066351a875c2b505563892874c2ab05623bf2873c21907a1) (ReplayFast.packedGroup 6 0x82976c18504054b261d092c8a5d7053c0b852e986920c123d8c7970f611e6e2f880670f354b9e0c091e0a5cb05f409d81ca90fb18943c8887ca5c7047c2698144a5c30a0c7d652df8d7e1d5a96ec64b08a94b6e375838d0d271a4c3ab52d98c960b5a96bc7770f714b560298078a5a71bbc1c752d181a6191c8ff52cf85164a2c0f991e0a59b034c07c52cb8e8e0e3a964c6dd06ed4b1e3b78592a58b183414c52c38bae449a960c2190ec6163295fc75d257b0f4c95dc7052573222c3f852b7908213ea932c06501f5077606681dd24c948d62c6923502e14ad602083f4a50f1d8494352b385c60ba432b829ca5631f0440352afa23a1632956c28f0c314aae03a80bb020d4aa61e892a78f4605c2952d11906a54a8e06b8456a5431bc429a529f8cea0b04083529d8c6216ea94dc0bb016a0082944d2890a194a661ff92978d6a055427d458b88fe162a94ac0d508ae109433752938b4e0c12948c03f01854a3e375818505fe0e42946c647250d4a2e14582e6a51307441c85287a4c6222433647a98f521e840b64845908a1e92942c7050f5b1eb444e5283843e4a0606f810aa4ff05ec36f83768a3f05ec28f527d81ba476a93dc05104a549e61538f88a30346040d152778baa0fca93ac15102e149ce10e85630b2549c60c18532a4df17ac20b526d83e60412935c1790a861b6c28f489b8fda226a934d1570c49221e443866ca4cf06343788532a4cb0ddc14082e6a4c7082c92e5261a4ae497e3fb885d0b1949763b083d2a4b71e643fb525981ba0b9a92bc76307a549560cb8e9aa4a70374925458b8ec60f4c8ba858aa4a3220c337524f812a0322926c64507fe115a444c7f911111e7e3d3879e910f221c2c647a38f461fda443c85d110d492e32982e6a493197417352478c960b623cdc0fb0f3619ba922c77b1005147636d851c90d3222c43452439116215a920c2651e4148fe3fb885d242d487e3e887b4a41b01340278202a35b00243d9511f88fe447c8d6520b83ca219a8ffc0f90cda1e6e3cd8888a3eb194423451f38ca219c28eac0d501f5473e3288678a3833c542e68f24a34312fc747519f9aa6130c6c6519b8ca60b928cbc7e506e946560948699060d45f60058015028d45ae0518106a2cf08ac8ff4731807e1cc28a8c3cb243d451e1e49194a27f174c8cd513787ae451a88ac3cb23a9229e1f191a0914b00b489b48a38b8e4542450c57f2419227e2bb920a913300ac8e748978dc645aa3bfc08d0efd225615891f291270f2c8fa489187ae4702447c3d7232d2216302919e90db15dc8be485f87b221b2429c039227d21263b29166850f089c14347fb842a44522c5c5750b15101e1ec840688170f64205423d844a08f211dc225047510e61ed843887d70f5c1f543e987ae0fa21f7c3d707dd125e1ee849688130f64204449387ba124a24dc3dd093512561ee84948a3f15dc28f44558af611523d7c7fb0f5d1fe63fd87f88fbb1fec3ee479b8ff61e6a0f2c85f03c91eae42f87aa9047217c41147ed90be21223ccc85f0f311e8e42f87a28f831fb43e047918fda1e423c4c7ed0f1100264298008905f214c417478f90a61e3a41cc8531071220e44288828faf22143eb484191222102409c8911025222e44c8896908f226442347e791321f9a3efc8990fbd1f5644c87d490cb2284432477d91421df2422c8a1108920f6450883c903f228440f47e591421f923f0c8a10fc121fe43f888a90a321fc428484f911e213a415c88f1055206644788188f1b223c3c64829912a20a2431c89310c51dc644987709063224c4184739914e1ce2434c8a30e71219e452873890cb227c39c45a190ca1682431c8630b411ed643485a08f67219c2d041e58f6607923d8c7b103c91ebe3da81e48efb1ebc0f240098efa00223bcc77900111dd63ba80088ee31dc400444eb808613ac893451d8aee147227cc57909f113ee2bc84fa88b315ec22c44578af6115a21bc3db086d10ee1ed843a886b0f6c21a449987ba12622c4c5750b110fee1ef83faa44315fc91052178432485a904c3c724110fe61ef83f8828715fc0a150f187be43c28f7c3c723dd47ee1f291faa35b085c8d651738ec645ca8e1c6052385464e1f19192a3331a648cc517b87c645ea89ec3d7227944ee117913aa3070f8c8c143f787be0fda24fc57f093d05261e58148a47b010489251178aba445a896c04322590b961e582e485d70f2c175446b8b0611aa14bc22d052d0a6e116829a853308b414c523b87c643c2296c57f0a590fd61ef83f487e70f7c1f9444b87c6112a222c3e30889110e1f18442a22308bc88844658b061192231c58308c511a62c18468869f0f241a7435387920d4a1aac3c906a912b61f284ac87230f1c1c8438b878e0e2a1c4c3c707110956115825484a308ac12842578456095a14ec22d05390c061178300860b08bc18244b587ca12d2257c3e5095d093e115824e882f0f8420b450d8b0214321a6c3c906990d461e48350861308bc1844303845e0c0a183c22f060d0a7e116829e88330f8420c441587c21052208c3e10821104e1f08412888f0f8c223444987c61122259c3e5096514d62bf85348a6315fc298452f8afe14ba299c57f0a6544161f191048b2715f42c9521d87c248728fcc3e523f1477611691dc83a308bc0e851438792450a40dc0431035)) (q (ReplayFast.packedGroup 6 0xa7c5fd82f51836111c226885f0ee61ff444742f58c060f5c11483c7079202341f587fd10c61dc417b82f5155d2e5e9f683c719ce337c60a8d0f006e10ac1f588070f8243fc18c831305420acc5e98cd1278a2e5a673cce71a5a303a699c66515d933d62d6825699cf17742128049005234b467a8d330f6e1efc3dc87730f0e1ddc42f806d0bee11dc6734d33878e43fc18c831305422f3466783bf056606fc5ca4d2d9a5a10944474d2d8bba109498d4d07878e0f2c680c617013e0a7a631d31b111d07ee5db93ed03f616f42eb85d507960f242d1825104b2095c02883c70b4a004c2d380150612340400583f51a0e318c60a8ca70636344a683cc2f1a7e0c6c6594c63878e0f2c14f8d0717f6318c18d8c5a9a0f341c61b8c0509ca0c745d84d07844e17741ec80291a0e32e46a084cf0c060a9c69990ff0d0e4df2683c31b09ca0cc45e04d0196f22d1c18d8b549687180c43141fb83f60fdc89283f3007a138c5a18b4706622de25ecc60508711f6e007912683f707ec5db93ed078e1d540ff81ed03ea0f241e583f7247a44941f9800b001a003c26784dd27de095c0e485ad0b5e1124184846b17b234046968ad115362ac457489e915c605540bd820b0c96035c9fb87db05b134060f681f50392341c68093f91a6f146c4fd4d2d87fe10945888d2d0a3634da0fdc3f300be2edc9f681fb03fe07b43a884cf0a1a26dc91e8ae700ca040c4b453f9972e2f4c0cb8d06a2c3458487f53f78af6035c0f253f58f6e1dcc42f53f3810a045c9f890fe99571a1c4314bd997b2306c18c8caaa7e300243df53ef8e9607d426784dd0a614fb61e483cb27d717ac02e8256a7d316b40098256a7cf182c8bd53e580f24f8e00980c2a7c34bf40d053df89fa105a9eec0870f7e1e3c05744078bba101a9edc52122f54f66079806ca7af13f49eac053082d4f4e046860508754f462eb83f2a79b175c9e653cf89ba0fea9e6c4e921e14f2e1e383c902521a6418453c98c1618da9e3c6f50c6d4ee61e383cb27712fde1e383cb25892ede5db8bf6a78b06fc1df53c38d1e0c0a9e0c085015d314e27681c10101310600c8144987b1e343dd4bb7976e30f41868c4106361b4c62953bf80764eba9dec1c121dd4eee346871f0d614ee60498296881710942ee804908154ede2eb83f8a76b10742ee91d6a76713f48f853b18d0e045c24b53af823e05129d6c5d709c60fe25dbc3c707920c0c99b868f176e0cc462953ab8dea06441e153a9807a44929d3c72107814e963a183c90ea24e8e1b586d6a7430f241e58051049d4e7e323866ca73b1b74432433b8736055435a82ef06b20cec8d787e10fdd4ac695890fe895316bc20a84a8a73708b411582e4895312a428653998ed619ca349c6970d254e5e758908106623cf2993c02124324c9a9cac5d724794e4e3b79391843e164a9c7c6a70d5e474a9c6c2e705d20a3c12185baa717183431b52dd81ae4b729c4c73d0e9a19ca9c3c18d0de214c2921c75b24854e1606c80db0041496e92d83d4a70705dc36e8374a7030ee48f0537f8ec64dfa97dc21708ea4bea9bfc21708f6163219ec6b502aa0cf20d1c54903451fa63f187e8a6fb1f043da537b84ce3c82942c3a125094de66ce8fe704d63c428b8c093045a45c29bbc0930191281e23c846d140d4dd623989f0a6e738ec1598f20a6e338b41598f10821b0434598536f82be14320bec17d038d048e0938123040510be2f8842ea6db00f403e536b937e15244bc5369839a477c0bf829ca6cf0034009807ca46b084c91a53658016004c064536384220e9c3ae836307a14d861e3818104054d7e2ab8592a6bb06041c752e99e864ba2983c29b0caa4c1a9adc65d01d211a2914d2290d414d661528bfea6af3c4c71782a51f594cc60aa9330a6ab06d4899525785060e5c36f817b24ae0ddc3f3c7e70fe14d4e04987d6a6a34c6c1f547d78c1a0a6a16bc647072e0a0c15c87d30fae462c3fa82d703ae4972973c3bb25cd4d3e10c92568a3f1b7c28f534d830247ba8dbc215236e1d848c587ef07a947fe0bc85412371460610487990f5646023d8c75f042e47fa07cc7b101f14abe10b92af01f54cfe99f818706014d2e023823ca6930af431e53338cba4cca9a3c2e303f20d529a2c06502e14cfe0e8933f06054d0e30a829c8f531b6c38241a58f5206923f5c7eb03414d0618d8db0a67f1a5c298533d807601e21a6c15706994cee0be813b03914ce6177916ea66f047418052438b12490c3815335a4320ba2999c0e905d14cc635a833aa65f44c48ee9248a56f005409f4821a56e2082412c7af10494cb60c38202a65707cc3e347ad8f5a068a3f5c7ab0fd54a160bb86dd250a068a994c03f01814c9e14682e6a64b07cc2995323846e0d6c7c6524981d24922990c3eb01564c7e3c88806a63b00243e7531b8bf24c663bb87fea62f0874963531580820fea989d13302894b6e1e392daa62300ec9068020a61f490c2c4530d83e6042a985c03d07e94c263d087f307a94c1e30b87c6a60b016c28285e7082d1e7e3198676833f081c09981730f3e067a981c1830aae0732980c11d02894bfe1e981a325fb1eac3fb52fb81aa03e28ffc64501aa47fa97cd02305623c6a939c76924e54bde3a3928aa5eb092c17c8020a5e705f40bf910ea5e302e48c852c982ee4b22977c17d02fe) (q (ReplayFast.packedGroup 6 0x16942de85a3092a32c2659c4f30a2d32c67bb8c9d885a2b9224ac1110046003c006800b04460acc13590ff064a1edc404883106320cac64e8003008e01246598415082e11342798497092a167428c8449087232c2659d07720a232847d04cb1a0f2414c7d18ca1867e0c1264ec8310f861dcc011800f001a002c1ee8771010a021c64e8305060e0cd457284251942105c2798497092a166c28c823d08923e8c19f907899433f041bc9096993b003400590530892111c28c844d092a13cc20b90511817109442f4b478b4e16f4011800f07ba30a40888c9d21ca3e1472f8deb0566088c011800f06320cac1928c0b20be428c841833f060e3e941bc825d008e3f0c5a390fe993b008c0078c9d06623e0a64ec5a7193a0cc470c4c9d82220f741988d89063a0cbc1948f351ea23cfc1828307067e0db41bc8ef71e1608940238603055a021498e828898533b9c7748e751ad6380c159831b065a0c9c6148ea91d723acc183833f06da0de473e8e8304ba316e30190ff23520a22614c31b060a3aa2605c319060a417a5f9c6c726dd2fb6148818907112f8e01f8147172300640644b8d971a0c345c84bcda48a0fba5e4c7c50f712e463698b90978b14848fd4b7d97fe22345be8ca106322f325dcc01901892df65e48bff111a2ee45c6831916f92f0600c829e97732ee45e28bc1098e132c6588c9d19712f165dc8319178a2f8c18d8c9d17e52f162628bf30da60c345e24be984164bfa5dccbed17d22ee45f6831918b52fb615d93b897d32fb45f48bc1066232e25f6cbe906360c645f94be98ba200dc1e38c0b07de201c3e08be905420a9c1e0872117d9302e6598319078e302c65a4117822e30a25f4c5d1006e011487f825f17d132ce15383190ba200dc02283ef100e1f0487f825f196532761e381c50e460f0a614c68709312f265ff888d1852327418c8bc8986f174c3584c2997fe22346144c318c1618fa614c31306562f02611c6030c49303e2e993ba98171c8416083c097631e04403488d997a33a45c093cb1846303c1e383c9266e0c0c5d8867d0d1e30dc6058cf107860f040e282c1111a30a437c8c3099e330dc6118c0f17621bd4446c4c119e222343504cf1900a44f2605cc3717620cbc6054ce9997a33a42e68c0e99d332f41e383c9278630da673c0130189337e01c93e499a3003c00c80c2999f0f1c1e493c2999700641804cc9878e0f2499b4cbd878e0f2499b8cbd177533062d98302997b0f1c1e4833106061a3c64a4ca7856643fa631c6031145317e28d843a98bb107463a4c2f885a177402485f700da11dc2044c15a2ae18825e9c04917a530162ee866518093026216914f01e6000c0364c05884217da5fdc06d23d217da5e9c44f08112ede2ee85f6972b014499e480b901610e25bcc7cf0f1e4f023bfc44f0efd2d961e383cb16b52d7e0df80c88f0b00ac1f6878500d92d6e16682c30c1a0a7a5aac605243e470a3e5c7cb07d52abe2d6863e8fb300ac3c4880707d51ed6301862083f70f1c1e483cb05324fa414b404583f601143da85c50b86303a3daccf10ba230ba022c1fb008a2eda3d9c5ad0c6d17d63bb85f489b74e7c3ec91e485ef182c8c1404585ee01121ecc3c906d50bde9f683c70f660bdc66f8c0f19422abc1ec822306260c641868cf9199e1ed45e68cc10ba61c845b28bd307860f045ad84db037e0a8415e8029009233a45ca93f318bd2d1e04293f085ef1ecc9f682f7185e3054602841d16be30245b28b4700562de461b8681063a0c5c5d88c0b16aa1bd43928c29098a48a41f64b55878e0f0c1e08191038606fc15082bd18522e045fd84c516aa0fb25bcd3ed05ee30543d98c05185e10745af86d318112dce346811f09b647b25afc3c706220c3c1858c371762302c39083c3078206440df82a1057a2e045fd803107d62d5698f93c085ef0f1c01b8b5f05ee0c4c18687b516aa2de45b983c105420af416090ff0f7e1e3c1e383c105420f0c0c886d318ba4f045c84c1b810a029a5e9c3c907961ac42d78257172f002c00a814496f31c845b9c6d319792d9613993a096ab1ed49f68d131a7e332c2ee841d274a09cc6318b788f6b09649d0825907921ed41b58cc68f6b09ac5a942f78f664fb465c82f719661ed412c826b27422d523dacb65006e1ed487f4b65878e0a845fb8c5b05464e9c64e4b5f8f662d3e18d8c66955f303c18d8ca08f6b1ee43bb93b4808b011463387b3878e0f241e5861986060c042d7801504ad0bde1e383c9194e4f0c6894045808a322a17ac093053d0bc60e282c484530214055404585ea2ffc0228b5b274209cc1868cc0808b01145b993a104e60c346644045845231ec01b93ed05e209649d0804516be1dcc20e87fd07d50bc6683803727da0bc45af8b4f083a0a9c179d0ff0f7e20141f542f1806e4fb41e483cb00a2095c2d682f721fe1efc4028c75083a0faa022d3ed07920f2c12782512742011400985ad16be2d94223841d089a217a114c03707ae186411484310c020bcc17887b30f6a168440287c110f245041f54619a7da0f241e585db0bba095c0288b5e85e71d2c1e3875507920f2c15082f70b5a186412b8013052d0bc61e383c905e60bc455742f7878e0f2c15082a70532315a17ad3ed078e0f241e58b9704b209ac1278251181e30546188045002616b42ed802b0856) (ReplayFast.packedGroup 6 0x2601e8043001204446ac4009968e32d42d085b30bfe19fc25b803d0086008c007800b07ba20e46a98d650446173c04384050f6e1f341968327060e0c146af8d5d06da0de419f8d571aaa0a9414490ff16aa1f3c11c8008880b16b42ff83dd1062218c3b8849709e610146144839968e32d4198803d0b4217fc33f8d81197220d440c883918bf021c62f4cb9896e00f424c851b10711686005800f0046010c01e84b70b4120e626e8d868b4316843e6c7cd06360c746a947cd9ab60cc46bb45a18c2e182c2d985ad0cfe0f74183830506da16846a98d8b1ae604441948227010a33c46bc87cf067e20e40048d71092e012c27984171afd168630b860b0bfe088c19885cf064e35b46ab8d5d19e20cfc3e68d550b42177c6b54cb5807a36c2602c60d180930be0888d831b02361c04381970a36126441d88350f22206442780a9086e11d42a74c29882e358a604c379067e0c02602c37905392d1e03083f28f0f1b9429647818a362c6a2f7c60d057a18fa24dc60d0c75125636185ba8877182c2234439853616b412944018c2e1122035c5bf180a4b5c87f4061808200f40218023001e003400585bd0b4e175c2ea83f1080210e4261903700c237b48cf8c5b1aa10186005800d001e008c21c84c3206e01840358e6080e30ef4166406b898616f470e826b0b4a01ac87f87b90eee168c038859b17923962038c26b00d643fc3db87730f7e1e1c3dc877700e2394c20b84f30f7621e44188111093614642248e550bde3962038cc2f1cb101ae15082a7056238a4726829d06f232d2030c00b001a003c0118439098640dc0308f77085a03cc083895c80c3002c006800f004610e426190370b4a16f4135806b087643fc3df87870f1e437421680f300e201b400180608877003415082af054a42947e2829d06f20c64830406182660184053406b8016003400780230872130c81b826b0b7a0acc87f87bf0f0e1e3c261843b026e04e40358003014d10ee07990248873169c2de8c2907ba12542d385a50b7a168c3c0843908762d1c73c8ed304d60acc22390ff089a1efc41791551db92d1e2d285bd0b46399413582b321fe1efc3c3878f168e30247674c9d830614d25a3c26b056643fc3df878f0f6e20c43b9867f0892111c28c844d19f22d1c0018005229e126c27984171d912d1e13582b321fe1edc3b9844d19f214643df8787106219fc5a3849b09e6105c764842d27b12d1e0038b4698171aec28b4b4784d60acc87f87bf0f1e453c74a443b9dd639dc768867f04d62d1c22484470f6e1efc28c844d0ee620c43c38cf91d96105c2798edb093610b4079800500d910e621d8eeb1cee10e42cc8eeb1cee2d1c3dc877704d632742fc4439968e1edc40482230cfe021c1ee88630bba3b2c20a844d08712d1e1358c0b06363aaa21dce650c02021c13582b321fe1edc3df87bb10121e3c43c843b229e02bc31285190a7e064437a856f1dad1e062de8e051bde381c65c87b90eee09ac6ff842d0cca17f22f7c6010cca1882200c5a50b7a168c011800f001a002c1ee8b4708021e042f78e051bde381c111867f19721edc3b988091062341c6fe860110c617746fd8415082e11342798497000e10e2683c449088e1464226849319f213cc20b8dfa997309ac2d385bd065a0c6c87f8df71bea0a9c4878df08bdf17bc5728c9d885a3b6a605d0ff055e0a9475d8e85121f0de418345ef8b4a16f42d18c9d1cde327476e826b056643fc3dd88790f6e088c1ee867f121e3a4c30088630c4217bc572490f8cfe09ac15990ff0f6e20c43b98c9d0892111c28c844d0932124c00284f3082e302c76447c58df215323c0c3dd092b35b46a98d6f1a8a19fc11185a70b7a0c6c19683271ab6357c6ae8305060e0cfc1b683791aaa355c2ef8603243e33c2200c5a70b4a16f42d18023001e00340058111092a19fc3c083311b16351c1978d7b080220ec3e8831d1aee0c1c1b6837919e235ca200c3dd092e12642798519082e11246bf8d810bba021c3008ae5121e10048d647818b4e16f43e2878106620c7465c4cf98bba10940248408997332747974bd38bba10945e9478186621e0433f81110b4e16942de85a3065e4a4c183826504da32e41ee8cf90f9e20e424b849909e6146420b84491a0d33e667c833f26f11e062d185bd066219fc08885a70b4a0f741978329060a0c1c3c0883b092e12642798519082e112465c8d0786da3cec7a38f6b1ec60cfc1bc8ef51e0a243c2ef82ad16a91e061b683350fa21e0465e8cf9067e3d0479c8cf106f23c0267cc36d1df233c477983791dd933c630182ad051132e62128ae48f8b19fc1ee8cb90f8933a619f8254997b177c9a54cb986620cbc1948305060e386c7098e11066a0cfc1bc8e091c1608942ef8265008e180c8f147c5863a0cc470744958b4e16f4011800f092a38746a887c5196b0c647224cb18bba10942fc47c59c3a0c9472387c51cc12f2621686650bed1f16135832b060a0c1c7268335067e0de47118e290bbe011c153823d179243fa24ac1110b4e008c00783dd092a3e1c6f6822304d60c94842831920c20cac1828307214a0cd419f83791f4e3f142ef8047010a08f43bac7c50ee912562d385bd0046003c24a8d8d18b70acc18c832b1b6a371465883071b260db41bc825f18b63662658c325060a0cfc6dc44958b4e)))) (q (q (ReplayFast.packedGroup 6 0x2142df83d70062123c61c8d3f184e12e48e391bf0ffa201c400836d10621e4443c8e29015e18946038543022d205698c91d689231be4350448f87ae13146319145238d100e03b8c34832713946c040a78032051a03bc005191e205442f840317e2029c03b8d991a61029e2c085830bbe17740c9407780ee112c41285c5044615fc2c1848f0bfe110a03bc0850896209401785c50afe160c3c587b721fe10cc12c825f16ee314401d807701da029c0c88445003204fa247c3dd106e218c14486870cfe0db465b8e291a85100e42f8603010a00142258815104a00bc64785c50446028c163857f0b0636642228443190e004c2d691a518f217741ee85810afe160c5418a7d15021244201848f23592d4640387910451217e002844b18b1209615982a518c1205668780048def047409f4005800a2efc324c4e11c15167e227840889174c7c05744558856223a219c5c522a508f62e290fe8327344490e8c5082a7183414e41158bbe1774089cbf9243a3062087c3dd097e2262077c2190ec648fc1ea404ba63e0faa002cc8f1ca600145f38bdd00962fd45f38bd1014607bc0fb81c901de043c5fa8be717a213142bf848b09e22c6a087c5810afe2f841f2919901e32f0c18d8bb481df13142e0803107de200c43f88070f22021c2c0857f0a362f841f2919917861a0435086f50dfa150c5e580af05420f12025c5810afe160c6fb8be10a36012c5eb8b2316220ffc574404b8b02160c6a84005800a001e2728e0a800b313c7298c8f1a7e31cc1eb85c3006200140038d1b1a4212e433f83ef0ffa012c4318223183d012e2c085830bbe1774625921d19f9001e64785c3000e00c425c8c5f102a0fba003cd3f190d00166278e5318e600c464785c307ae34fc2cc80051a6a13141f787fd100e200c3c8887f10a2001c5b68df51a0a1074077804b0dee3132077cd3f1bea34143b98d1b010e34d42cf859d0ee2217c08784331a89001e69f84c50062170c1f787ff0eee396461340058b3a313c7298c730062323c2e1857309720fbc3fe880710621e440a98d21047a2da42158b510932001c0028113022a386c3248b5701e2064c077878504d6307a0c9c82508a903c6018819301e202a25abc0a3040207bc079810512b92d462158b510062170c25c83ef100621fc2ce8b56847b394c0a98d21189e31cc0188c8f0b8612e41f7880310fe167411e8df519fa10745a88b578a761a825a8c57d15d51bde3a0874f1a761b5a11ec0310b8612e41f7880310a221fc40387910ffa20c42bf85830932001c08786f71621054e6278e5318e600c464785c309720fbc3fe88310f8616742cc80a30e8207bc0fb874f0c0a146c7228499000a043c0a98c65197630e45a88b7b00761b5c69d813f18aa073412f823d06f20cd41804b518ffe153e3bb8e5882a716746278c73097200c464785c307de1ff4418851b0932043c4048087086e391430286010ffe1ddc401885110fe201c3c885ff0b32054c6a286a10dfa39645ab8b5916a22ddc2a78379057a003414e4e598b8610ac13585f89a8b021c37bc05f0076153e35086f7027e0644054854f19c711d406a92ae82a716746278c73097200c464785c307de1ff4418851b093204542498153021e202404384371006214443f88070f2215cc671803b0d421bdc09f81910152153c23a80d5042e16343be885499c7313c6398c8f0a3615fc5a5842b15d1311e2c085830bbe1774623921d19c534ee01d82731a4b014403e4d158b02160c62a921d1a2933be2c0857f1a89313e7298e0b191e34ec72c84e519de170425b83ef0ffe1ddc6778c4f1a4a15f42c184270be62b8c2398aea9cb300c42728cee9a17010c1fd4c4f8b02160c2ef85dd189e48746854e539ca6382a72ac57d0afe15042a38b2a9ca7139c5df4e458a36045a714c68f1c4704741834e1b8afe160c5884409809617842044e0b8afa160428b4e05966615944fe4d3f89a634fa6fec053234937de267857f0b0212bc8fc87db8b4e1f6a6fac5810b0633e2557c5a3155d37c62ea923c9b27137c6c94ded8baa13aa6e2c5d51b7313741f94c63855a318a6ccc5810afe160c2228443003216cc25a4d938afa15fc2b3444b8afe160c04f86170895362e34783069b0315fc2c18445088600342d291269aff11cc4de4d79a5721c026b9c379078135c62c0857f173535b61bc83be9acb00dc95883ee9ac7010c27281449abb14ec4df4d5b81ae4b626abc5810afe2c8c29d8b288f1b354c1ea47798f1a1de26aac761079d354e92887f48e074ae43814d518826104400585a32249351608f84b49a830cfc1b54d3f8b0215fc6894d2d8d1a47e2689c11f095d2e6e1f29198970f2e6c90e8b869a1f15fc2c18d078c16110a67cc05308251c1e3ad870699731bc40c6838e996b0b040634c2f8eba1b6c95e4c29845609da503c05d24dd27ae503937513d520e63b3915c8f9f4c642fb423983ce49b2004c041007a010c007800d09162d1c25b8cb50cfe002411c8d5302221f341978d7b09ba361c0cb87cf060e1a5c41c8d81088e112428c85310932079c8828835109e360c8ce893913d211ec2a74839807a010c6a984dd0cfe12dc0118431185d1f3e6c3848b06f24e1c6b984491b02146c30284992256317a2d0c33f1e860c1211cccb5066208e2202c661278d08e6021803d1ab1) (ReplayFast.packedGroup 6 0x45bc50d51c7882a039417151bfa282017432e8dc8a35b475c98c83e8a353061488751a5838a0f124a1c9491286467e2398946a33308449544f6d89ba0fd2796c31d1cc539b67b68e6d063a3cb2060c091018145de4c181311395457601c9050a2af2c7c30e8b20a2ab18745775153831a0e428a3c04120a1450602e8252822b045452050ef80b243ba89cc61d149d430607090c0a26f1f346c6437f83e60dfc171511f80b6141420b5117842211b4842510580a2013c1aa40c1835a0302877c34504a9439e36985d8a19b12dc04050c789ba4ad2828c091035a032250cc00d20a1285650a8a1914210dfe1bf809b256543161bf829c94330ffc50c50c181260b8a856c3ff09f542a60b681db0339429e10c9084a14707e40815097a42e45d476550858ec6497c76549d7a3d201b20d2c131040e0692058c13713ad02b605880010159420e0159082951b11d454650838fb201b283cc0dd05c519a642d88830cd141de16e865ea0c3037410d810aa0a7024c0625051802601e27e2ca89073e29a27e1c12106093f061c7935d031203227d3c03901893e9610d81c69f47014c20a4fa1884e46aa7b5c7cf07d53d963008cd29ec703747abc21b02053d1e04d829a9e870b7414c473184561cc2630c47d18c12d561ed8b549e834e6c9934f3fa3a64e3279dc22f25e93c2e2db914699a7172489b4c6b842a334a5c6c88d17192fe625c8c6a8b8f00bc5fc44918b8e12425e4c5bf1791136e32384da9e0b01649744f01a6e640d23d8c4770f61068e10681a29df31d8494648a78796229a653c02f194d30ee2e18c3a90730f1c41c4ef780620fba77ac5c922713bb610a92cc981f11bc926458b842e162a5b4c5d116d1135626a8c0e9a7f056c69f4eeb8752498a219c029086532f61328cbc9da70e849c14ed189a64eca767c21d26bd3b3610e930287af0f5c8e3489987ae2262442c22711093b2e3b190e69d730afc9a94eb381be47d2755c57f222d3aa60f381f30211240e754890307322322754c39b075a2312752c421084e3d5a742c3c11d070f140c0839088ab170c22a4e7d8082493a73bca4508ea292a730d2b3052d051e89981469cb300ec0a24e5380a6479a70dc557262d37f6049808f05cd37de0c185309bbb00f403c4dd58e9a1d1c34d92069ba7375421684211ba5375686384231bc5374602d84129b9b07c40f481c8895300540ac84a89b93178c20a4dc780ae080a6a2cd4512da11c45894d4588f611b44b24d439a8611ec23c896e9a8725b423e8b309a7f09141a94d2d84da4dea669c3cd231a4792661c21b01b6080a20fcd2d1986107c2128cd2998734b46618dc908423732696cd3f083e34b46694d3f9986371a696c41f085a429a669ccd32159107e214841e9a3710742138f649a2b345420e841b21b534568668427218908ee2ef823a9a233cbc7bb831d1cdd343e68783190662415a687cedd06363a9a682cd0506360c647664d059d4a0cc48284cfd99fa417c1988ea899fb0c6c18c8ee8883f10ac20f90c099a710b421190a89987330c6ee841d1ba1330e213841b1ba932de34983069953160c06f8202993708440b64c7984560f842f5918698e7082c10a8211124931ae28d8e450aa23196427883498c7185c04f855d0891318632280d50fee1fd43cc882311064a5407d4c5f9dae3dcc19890d698b319542dd4c558e8e1f1a628c76322ed149e04e85270891313e049829c989b1cfc3a38726989315fc9964c47843e0422621c565039130fe198831d180d30ee20e922e985b06fc04982bb2651300e3478ca097f30acc0354bf186f238a2324c6d30c922efc601832518d5203e40787be97871c941e241138b02160c0894b8786622efa5a6c5810b0631e490e8c3a8e9f104c0059126822b29642368a52800f177c2ee8115000e1d3c5c3831b18aa2fc2003c5db0bbe17740038b4d1bfa2fe45df8c2d17e231645e184e71a2930b66fe8c4e97f3177c2ee8007169a176c624811506320c943a78c4d17e12e1e186811483fb13bc0a240078bba177c2ca85db000e311c015842b03fa345461f8005177e2e1c08a803f04d60c6c1968c2d0e9e201c08e87c1027e43fc0df82a117f2334a61fc5dd0bbe07f46288d148e9f16042c18c4283fb1b4c2ee85df03fa16043a7858317e2316468a8c5f177e0454273830d178648741a99109187d317e2ee85df18be2fc2003c5dd0bbe176c5b1800717e2316468a84e31786317e1928114978717742ef8005177e2e1c08a830d063e32a45e18cd298b30c9c08a4007800e17742ef8c5118ab1b4c68a4c5186620452003c007177d313e6248c4d84e601446744c4b8d560f12622c1c10ad1310e654921d187d2d8e2c0858308212d362c0858316c648745a64c2d8b2a0faa5fcc03f0b02160c90e91a5188a004c5af4bf18b02160c661921d18852e1e2c08583170d2f9e2d985a70c7d04562c0858302292f5e049829a978704745bdc1bf21dd2dde5bb830d063e327a5bbccbf0626326a408c78910211e0625c878096db0cfc1814b69806e0faa5acc1c116af15f42bf8b4389c215a2540c1c30101217e10b911e904b089c2df8b428c93139c7054625860a0e42247c363080705b40c9c7a307a101de2688d2c800b0014687819300ee2ed20c9c40300ee0014647844b17fa1924616848f0326304a247c603055a)) (q (ReplayFast.packedGroup 6 0x299a4efc9d3072e277a836d06f084e10848364fbf963e151c4ff4e4b9c963efc1528f52a9271d543a99491824612baa47c0110036032276fc219042226b245ec219042222f2761cedf097e3b0aa46c76107a90bce2e882f2957711cc571466d8ec219b2559cabb08e62aca8d0d1a11d2d522e21084271ff92b36566835f1391497e92f9172910f1d7c4435489843249863b192608cd71d843354c3d854a30f29f4d20927d247baa43cadd05062a8aa42c28d016a0b1a4bec2190422082c4be54838e8e0614a228390a9030aec8da547f877a45faa1cc7550ea6184414f9439012e080a2acc5590e4d51f629a8566a8f708b41615479a32a2fcaa3bc33f04fd24d61d28395126951d617a82c4a8e704c40b754718c6619d2a37c27f068a09e2a36c32b1db951ae3038636a8d318d42dd542fa88a0082916c7550ea650bc9168256a63f09fc13b8039263d519e08e93c4a8cb33449e2546385ea0f0c1625461825212caa2fc5550e4d51766a2895ca8b700e403c54598ac24c5aa2bc1e70b2551562b78592a153081c09890a8a2c3458403754538022006c06153e380164f8aa28ccd1060d513e0e684e1038d4d7e3a3874d26bd4cb699689baa89b10745db544b8c6219d24e1c41d1a09269e4e189a71359270e23c846f1385512629b9096a88f174c31b54458eaa1d4c090928ca887037c8ed51a9831246a2a20c21f287f037c084543d8ec20f42a1dc35104e60d52a1cc09b285550de1178125221d415e82b83131eed410e7a5904306364272a1ac39b13bd50ce3478304a863037c232516580524592a17c059281d50b659a854913fd50ae308829ea853086c05e8102a83f178c20850a383d2428a81dc5a3283d3c2ea0782789d5f41ac757831d20751f7e3ef87f0956f05440a78ab69a7f34fc7855427845e16ec17e929a93cf0e541d283a713cd4f660f493d8a84b0e5457083b313c5508e16382cd076e0a7aa10c22d058d507608e941ca83f169432f541da83a4e122dbc5c92105067610583a527764bf40ce44a38e8e1d342db869b09460082a0ec5b7060927961d2839513c9503e3aa87470ea61cfca07541b8c1e111aa0cc091011e080a73bce7712810dfe3aa875305ba0b7c1bf51498eaa1d4ca01937522910dee092837b0601505e02b8414a74302449d054158c220a6aa09c2ef2661504604d8202a81f47dc12b530d83ce4c3200fc01f003a4a3c903540d84363aa40e4540b89be13346ea540983e60e42a03c56127254f1e0f493c6a80b10ac8414d1182960d520d1c5491a22068aa01c6110531269e23989a6a80311b458a5347845a08ac1179346a7ff0e948ff53fd82a24a4a9fdc7210d614fe600b8414a777082c9dd4f598e3e18fa68acd151eb14fce252869aa7e3085c23a858ca7df08742c947eb8b5e16cc32f4133826608441d6854b235e1fcc3fb87a10f561faa8b3c559093d203e3aa87470ea61d349039167045a08bc40749d1874a0e544e853ed86a20d3c0ad82529e8f0e2c7a3838ca7d3062414d45898eb604c42c453d983f2042a9e3c1f90211203e9e38354881710cc407840a82d3017c0b453cb82ee0e748dc53c783e20e422c4c5490b114f1601f813ea3af181c31c4ed3845608bc1a748578c222f5a2c4c2070b12216442b87a10f4e1fae8eb816c87433b4c1d081770fd5458e014916308654f06303863a98b3196462c440386c6084420153bb874a0f429dcc23f06d248fa201c131074a100a9d9c23f06d209f29d3c22f07ca1a642dd53a1835e03229c6c03900f925d6116822b20f102c60588993027225d29c1c18309654df60758202a6f70eec3945375812e0a6a9b7caef08da2c5a9afc53503e214329a9c137139d208606b8155104121a643487a8a65b269423689b2a653002c009821b01914c9e11a827690430ffc35a8820a46b133429a50ab829e1d6c91a507394e24c9c542506fa0fa41cc20e906e9a2b345485d842121554c9e2368a7ca46f49ec91b531f80a201e2966c36325991de63bc80aea63b0de414c53198032005407552438dba490a987c15f06a94ace29a84cd0ae139de2c28e768e0f4c3c383518999fa341421281d489f3055427c5137a1824aca736c131026e282a058c1310161254623f847312a134468c4858899fb33f473693191f09343e6878d1090230124205881100d907560ea9136a6330c741988f34a607106c7ae526f829e49ba410c82108ad3b2e7658b309eeb346c7ba52ff843632a297ac549075a425a974c73f0b253d6668a90ae9a37346c7ac52d983e20d52966c3a3214d4af63d18c9aa5731d7c2c64e75829e05b2736ccfd1ce934166828e6ca55f15542994d839b063d642158f74a553057412b437f86fe080a4ebc04913ae2eda94ad13302c119a63af86690b194a4e3b192348327084409883a5032605ba946c125040549b606f926ca4df1d7c23c9234a4db024404a8ca9223e1192928c7632331493e0c68185096549360148433084a01248b1523f82be0d4a917c4e11501436600a8078a18706441e24ddf9bbe436421290c2a43f1d1c39f921787761cb2179c03705e5365e01480371b2d47e610583ad235d479642387f0987b00bc61e8228a3c700bc0568c3d987a43fa3d6c1790f5a1ea23e6c13102d107563e68d6f063236d20b9c03321fd05be0b981d502dd475e0ed81a09437) (q (ReplayFast.packedGroup 6 0x840809132aacf023c04a87c6886b15ec2bb86010869101e2bd8579080d55960438436a3e72bac2898ae6909f15ec2ba87bd105a43fc243825901da01ea41acaed15c62bac419c76f23e510162bd85770aea20cc41a8829109e1204202854c9a17139468544838af615d45b488010905552e2bd85752a95558e00a824506015176a2e8aeb08ea2b8aab0c6a30d523162aafc3c90d7a1d5a94ec62b2539557632995008f371d843cd4401813e10029a1c05d2685556e35d86d69773003c5dc50f58022006c0624ea3a1ea095a735ce6b06620c6c75153438bd61052795c381268539ae735831d1e555536aa682e4aab31a4c18155578576031aaaac6950d221d5aaa9c6bf0eae1a542864f79898a12fc7bc55518baa4492aa7c0e105cd5536070829caa972da44008480aa932b9458683ff1631551e4d2895d00c628da400c82b1001551634586890ead550e3738390a36308548d855418ed6457a923c0d7248d497e3b0821908f2497aa9fc6b90d6e16eaa34c62d28d154f63b592230d6e1a8c36b525b842a496c07d553b8ca254e63b78678a68b083c9a247a38f465232a9ac75f2a6954de3b28726aa6b085c23f858c9e5b37bc18e8e0e9dff3cb477f553384363e9439281c8a98707240518b7c8a17142c02d8416895712ac29a4551a9861542a98c363032553de06e8c468f37191c069879aa9cb5394131d4f704d2098c777552f8822507ca96c5e70ead54961d39524aa57281c174865d283d54a69cd80212432014417442eb84560baaa93c011002e01ea1e9c21507a554961ca8ad69d933b2476c405780ae118aa91c68d095954861d1839514d53ba677490baa7f316c49fc551f87460e9c53d551d8b5e505aa8dd0cf200640cc2658e98aa33131c80055178b4616b431c54e59fce53947884057882e015c3e35515a00610ac6d54c5d98de31746455513a05240142608e9aaa23400c81384c11d31543e02183f4aa1b184c221550b8c8a11bc33755098d56541e2b2872eaa0b43f47f955038432497a33bc7470e7619daa80c76b0cf153fe0cb819b1d19495692a8e3aa9fb175431b4ec99d7e107476450759e423c6c2108f16a0e338ec1528fb6a0df41bc8369071083641d2782c1211e09495e10c9256a0ef184483b4f838ba23e0a920c1c1248152a63b494a8a55f1b9495753b98d7a4ee2951c64b25453d0e3088f4289531afc2544ca78b96329a91fc6c7247d45062f59140a69b0eec9a64c5b805e316a3cdc47d0f354a9e01c92a6a9ef3e5412d8f20a37f17948df54e584be3e32953d273019144360a792a696a300c45a883ea9c97003c00a807c856b0ad4725510ba216539488682a51c79500601e8f6c84df09bc3e487f2a1d727341cc8a32856b43ac15a4e278c1e110a15ac2b51c260a9c71342b585660ad287cd4f721f25002a7dc011002e01f2a7cc0531b9119a62f88668a9ef43e459853cf807a4f3aa7ac41b084e4252a79c5d5275153c68178421201953be0b894ed8f460f32a6fc5e308b63e8aa65c0512381530e4278800a93352644f44e4f8986393a870c3a913ed3ba687084c11dd148068da91c09ce339c4a658e789ce312fc2658e708eff0dbc3bf51a1a98646849004dd99bb23fda08ad4df0229433e8678e9f098a3a3a867c4c9098e402285ecf1b2042097c7c94dd99e26097c7c74dd39ba6433c85e84251bb153ae10f919ca9d3179412848899112523283bc5e520ed539e6ce8fe704ca3e32513c98506be289aa72d10b054e443215ac2ad056a3c0aa71cdaf04d63c8aa70cc511495537e52584731489537627e812aa9b728e451f84731481536606e8104a9af28441d489caa9ab222492e54d39fce3f6c2158d9ca9a301a40b84e21898a0fba4d3c9a7135d2aee55d8aec911322243364bd9811a2f6270cd2210875353e70c825d1c4135266a4825f1a9d382670c82651c11533e11682c4a99b099c6c750e58b8a43927c1c5c90b863e0a85cc5c50b96174485c51c18bca094a6f2d03909963a726e5d1c10b9e17448044d6f9b9635846b484bf1add372e6e584cb098237926e5cdcf0986372aa65c4c11ef953263328daea48300fc26b92309f3f49046d68f9f1ae94906a6492411ddd5326135825d1f29531e6d682691ae9530ea619200a98b3a4c74c8e8f0f023a5aa61c4c3099640025c8c00f17213e7e135825f1b1d36467cf8dc31af6097c6c84f9f9f3e3d441328ef29f3f09741358f9e9eb73d6c73584c31ec153066d78d75054e3652a5fcaf915e211cc57b54bda0460a9c7d95017a01e113c80b54bb9f6e3fdc1518f20a97352e46d3902108563ffaa5cd4b9084e10b46d054b99b5a10a480254b78a1a145aa5ad3d9261a042c6549416a9672414a58c91708f22462a57c367134952b632a917b286152ae2378a44a953157c2c954a79d8a10a46b54dbba94e370c6dd84271b7d529ea53842d08564222a53d08d0852426aa52c2dd282950be117942e8eeb04443ba54618d32518243ec603055a021443e80aaa9373c6c1598e36a1d343a4a4d54a39e423edc1539034a9433ebc1538f14a93f3c5c1538fb0a917527ca4590050836403aa4fcfff2016107481050e9a1d23ee41518f22a93b0aa48758fb8a9373eb47fc82a71e25354e3b08d5324c552664ff846f13e9525e42a9495a316356a533c53d1635277e4ef83a90732) (ReplayFast.packedGroup 6 0x13142888b1c80c3078c00087c50902078c69c8001192e15d40308d2f099e2c7489384c900862faa030c57b0aea12040f18d39162615dc595843d122e2cfc2d483e30002325c2b9854d097634f458e8493092a139441d8405054226ec0308beb0f22019445245a98aea15e42d48b248f8b48f45d345a98b521e562bc8515163116a624081e30002325c25b85a88ef7343420d8cf28e0b037c23445a99a7213142648cf317d6010c8934481890215dc2bc86210b522c8a310c5790aea2c922d4c481192e154c2aa857916321a7c59444818902101a2cbc09d089113ae3a6845b0a191206289848089af10a45b844818a22325c0f184810a4210d425f8d2e890f350c5754141802200740a040a7801a029a240c00103c636e46794437a962242a21ac5751639101e2bb85750a262caa1f8cd4528b9078e310884f03c60fc464b8407086a133c6958819185510d60f1840707e2325c2e0800107f22dbc2168436880f0fc43328c970b8200042bd8575080e10b43ca8481105a21443e284b70992449c0218bb2880f000464b8407096e13241fc912700862d12203cc970b820fc433286f9086a153420383fd000215ec2ba87c5109a2144414887b090e165c07683e917162d9c5a4923b06620acc41a43e9807a4b520f1c407192e0fc41f486650c3617042bc857519da153437c8ceb086a13f467281e3085a2d74a6f8b29164a2c9c3b4867083c7325c1f883e90a9a33ac0f1869919460c6c6084407992e0fc41f486650af615d426b84eb080e3382275c3f10cca135c64b85c1000215ec2ba84eb07f21204413877315fe2d843ca8c1689d7135c1f88665192e15ec2ba84b7099e2dfc38244d789ae325c1f883e9000210842168ce11a122d842a6887707f1135e64b83f107d2000426b8421085a33845b084dd07f1135e64b83f107d2170400084eb19c2137426b85a9182d13ae1f886650af615d4203c407101a20ac24044d789d643c45a044838082025406144378f2a30aa1f4c6650c36170421384830ef6209c41487730ffe2bfc89e83e92356223c26284bf006220d440b83e9097e13144478575160e10dc69584d716d510de27e84370aee15e42908b22960f12fc5ea8d0295ff108420343f187e218845838afe96ff1dcc41884070926340a5bac60b0b752c1e58384b724ed2d065bf833117052c1e2ba8ae501ea143c5754aff8c42000464b83f717de0cc4619484f800236e2310c3f118e2213c64b85c1248a0fac3fe8773080e15e463b86211909213e01b8c00906b2e8c5e28b99168216bc9eb4817973a347468c924117b5125631d863f0ca21d9c37287570d7e1252310c4fd15cd16f62d6863a87e3109c000842d18e20186892923d27520fcc5a080091715000664b80010baa18840308d3d186610b45ba930b09ca55a2030c3f10b4e16f469780610a9a3db469c45bd899e0fd4985800f16e247b421184fd1a1910d630084352252187a1f8c665085a10842de85a3106a205c57f8b0707e22e2c4278877899e340a427c4b700a64f542678ba3056600bc7b6884f10ee21443e24b8b899e2daa583c3f52616002c5b093df16d52bfe5a48c1727ae309243bc4fd1a55205e03083f510ee205a41ac041256a205c41a88779eda206241ad2b5099e321240cc54d066213945f248179eda133c615854d18491e5613586650af615d4240882f10e217f23bdc57b0aea10d424087339052205a310c001192e32342ea86210ef619d433287328ef7175464947338af215d457f8b070a1e4ad2310c5d50c4230cc332857b0aea20d2310c6210e660fd4021833116fd1cce2ea8ba90aee15e425b87331062124c5d18ae7093a2ba2399c6650af615d4382c827090118862ea85bd192616a62bd85750cca0acc2408829105e21dc43886210b3217ca26bcaeb15da537c2c786708003000463844cd837e519a0f1c57b0aea19942a6848119d6209c416877310a2101c3e28ce109923b445e74001992e323400081e2890715ec2ba86650901078e2d485bd086e1ff43b9840703c510de5b483e9098a30aa0f1cc770b7a16a421b84831ef2078c6124483806e4914642443789fa03d62bc8ae68003323464b85a90b4e16f407a8001006249141f587fd0ee620242039565184a305c60e852109fa13342564001992e16a42de8001097e078e249877b10060fa2000cc970b52323407a8b830b4e16942de857b0aee30949ed8c1d099a078c60b8407101a1dcc40c87fd086e00041f541e38af23b4427e8bb309962c6207acc8d192e16a42ec84d70a6e120caa580ed0cc22e2c2de803707d6201c3e0861b0e6a07640f18733054218d421980f5065a1e54445870515dd2e2e31e8bbd018e2e2a5dec5770aea15749398b2a89af16f42d48037248a169c1f587fd1012559463e8331190a135c5de55658af615dcab24bc597462dfc7688b9889af135c5e247c58aee15d43e2556986622fba922c4bf07da4914249c5770af219fc24945a98b5616a42de85a30aee15cc2bc8c710852109c20d8b71167e34347d1911f00a64f5427e8d2f097e19fc249877b100655c406f83ef227a008c0188beb174e55acab4557180f2008c1f74c65820232a22a6c5770af219fc25d854d18ca124aab7c1c1244d15362bb85750df212ec2a6556d812a0082ab5d4190202516a5eac4c5099634249208bd4aad3))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9436b86ab0a2d340e5d1836a99ef179c35d93d499e718541c0829e99db014c9b64ceb8ca253e2056ce6b0159339630386090ead33862a28a4e994750649be47b38b461eca638c5d118e132763298be48b531a7c2d44c978ba61a343584b3985b64bb40a94b37a3a616ec30682e68b5315142d4497f9cda04e44bf4a0b94162cdc97a8b3899274bbc10d8203021202cc88c4a8d8c0e183492c495992b22a3454c42e5a666506c1724c8d94a611d452c42e58c460b924d0c3591341321634684b28883038c2204c7da1723e0c7af85bf1eb931de35186a90b7531c601b92b107d93156999862298670f2c070809d040526861b189a098570a6c14b8c258c2a0e3260ec03107d5305e35e8354982b1dac0304bb38c1a2eca608c2bd0fad1fa62d987e8980300d41f54bef81be03642234beb80622fa62e185df1ed52f963b3867897b737f40644bd58d1a12525e7c0b7014d2f1639e874d0cf12ef631982c49767054c14c809705d1110622087c6975303741744b47968e0fd25d3c0df03c5204e30682bf189d10be23c92b910b2204c23c842e93031d9c8af493d872652748ec4895912a3c8c1578e3c924f2e9c4c0893d00d2249a4c0c06700ca26025d3ca11129a018c4c74ba38d8e4c3a5cecfd706323a7a40ac42b102a1152056c0ad1ec12de65bc8cf097330a4c5c6c6ef07211fa61479114873f0e7c17793390fd24cc2292c6130a4a11225c5c401249211125c1c31b065a0cc47504b8197020c64195904697033af41898eac91130d7c44447ad8a861eb25bfd47922852dd62d285b30d612dc61af92ea96df09ac9264b6b898a3bda5b3c6f507852d862c092de96bf1a4c1844b5d896e0204a8d4b498b4e18da5a2c47729a92d060c384a10a5d03f625c80fc88cf087c04a84670eaa196493641d78436072a07ec5d11ded03de07b81d701f92cfe4dd8d7f13652cf63ae81790a862fa2591c31d1e492c3e2e1842b0f092c1ea74867895ff0a5c04b941084b7096c12e8d9c924753347c6490b8a4612b2452d46117e521ee0b7887784224c22428c74d29960d4a427c60b0891213684690890842421a423cb8d1701211694a8202907f16d42d5863e90773f141d5839715bd20d6116910b11c102b6735904b06323b1a025c427009602b2416c5b50b5618da415c5a3082d0bae11682ea90530f240ab928d104f1af41a84821a5de071a40cd2070ce520362e58c15194d1e9600c800d027d1e562ef85f68ef744cc72c47358422085449847078c962082356d4ff1be60664717468b93ee2c842a48b1c8ce3089c04287708c4300fc5af45a98eb61c1a2bcc5c504d610cc96b8cb08aef450407493428a9b54d48ba948c8a13060c10e8557039505ae032816a89af15048ff8845113d124e423883e88c31ab435285ba88bf0f2c32d875687c7086c05e81cc80c3481c33c400180c200042bd85790a262c3a0c5c18b092503d601c956c80c315ec2ba8b1300030184367800080c315d426b80f50002018426f8b1c80c315d41f184d700c10f8e28483e3103213f441343e38a12135c1f181f308be11843a284ff0a610f8e21e850909ae03d400085750dd21534345891707c600042ba85bb0d5a2c722a6c4d701ea15d458e85090ae6127429881f103ea13ac3ab850308d1142631084d78a2603d43ca44878d161a346fb445d878615c49c34407831a0f96378838c81eb15e407a857507ca2c9207ac3e5080e03d41f28001096e4f442b986c90b5211749ea85a30b5e196435886e50aaa1d5c0f68592880f15dc2a683e587ca101a22ec80d09ae33ca1f2c51307ca1dec230845d08c610f41f186c303fe15cc0009545096e00042ba873488bb1d14284845c88c3037c0ff81f90ae61d5c23083e1081a00042ba8917080a174c338848688c31434295846287cb1dec0fc84b7000215d43a686590caa118428683e50d1a144c39ac7350b522baa3bdc513080e1ba425b80010ae615d43bd84fd0a061e943e38aeb122e4f444148b3d19e6551424a867119ee199459848298ae6109c6978b3f09721d5c2928d388f4b101c3a384b70a261dec27e845b103232741f080010aea1e92406c427085a2d723d2c9172ac215c23bdc0010aea2bac9e885a88e6b175c89380110b751ba632c840d08d116a63bd84270842338224ac3e30ba62dd2249c187004112060f881f918aa14d222ec1f308ba14d221bc21b233910d695d83d083bf4bf41e841d9a752041a000c57500021254030c577165500062d48061092a07640ef865107ca00042ba8621086e20320efc5790aea118c27e8b2483b31ba42d4849500c200042ba862109020f840ec87c7092607cc49186e50a6907660308747193a16a424a86210902140c1f08819102e19443a38537086a1254000873503be07642ba843713fa2b7462c869b05da4f2c1ce91970f491ba63748434904f118c232874726492066296852f0e8e4caa40bc18d254116a62bd8575092a2c4a21ac5a90a22125421a480d894a31623e2c1f308c916a62bc8575164a125603085790a2614542d484950dd22c6224ac4950af22ca2374c69f192d16a628985a8892b1da424a45a98aee15362bc8b22892b1554a2b92ae8927118c3e384fd081a07cc202853489034d7c23144058dd21bb42dd41e38ca21f1a030c5a90a2616a424081e3192e15d469c806119e6) (ReplayFast.packedGroup 6 0xe6c10c801b045e2464323836f06e63f222bdd4cf09ed15d641e807a89ef0e6c117822d00f6482400d822b079e237c46088e502ee083427b82371f1e0dcc16982d105de0dbc46e44f7845e08b403d920910950dbe2ba822f04561d8c9a787f70fde07941b78864879f08bc116807b2412212ca4792fc87370d6c1cd8399118d0e6e1168fac86b708bc116807b241223ea03dc07b054208b441f90e885d70d6c47641698fea220c3fb8799003608b433682eb1dd901ee03d839b11d205a41e7445988b23fea0b4c35704560da446e88b9029e0e9c9b18211046e3c4c3f983190f4205a413c43cf985201ea1cdc07b1852246c1d3947b073606443ae8357045a0b1430d845909ee1b74380889d0ff20f3c8d744f7a52a23ea22cc22f207d0e6e1ab83a708b208b4162822f207e47e43f8888b0eba186c1cd870088b30e9c11b836911860bbc4629295118d0f3e10a8211115202f445b439b845e08b436c86dd071623ea1adc22f04560da48524237845e3f2203dc2370456234403d839b28f602f44818dd880f7234411b835b002e08ac0088f8f1e26097403d8d9e873708dc47488df073608ac6ec88ca86df1acc688435b92360e6c47d43398af6207c9ce877d09ee116211bc35b11b60ce447c822f045a0e240c088c9003608dc11583a51f1d0d6e1d3801b06de0d6c11b87ad11950dbe117822d071206041c586d906721cdc46e88f31186082c2a183ce86b708ac779822f1f3608b41c4818107161b6419c873706de1eb41ad836b1f391eb6117822d0712060439b88d5117e1d7410587ac879f2cf417592be86df232c47188c106ba150c18d83ce867308bc115822d07160e243a292d885d7186c05182ca85570d841ca88cc803723ac00d82ab12ea22c417584751a8e22d2155c8eb055625d445742ab8036085c93082ab045e08b4178cfcd06de3eca155c8eb00360aac117822b045a4e6c8cd82e30e8e502448042eb85e208ac116919b123d0aae10b926105e208b41c982eb11fa0aac46f947b058a028c30d87b0855708b419c87b105560ac47834339845a033615482af1e0d006e00d88eb05e224746a389210c8a15ec117822b045a25d49cd82e3116622c43a68747019a07cc9a3839111ea23fc117822b045a1d8410a8fcd1f663e4c1b8833786e60cdc19c920a9a8f08ac116919a98c3550c1df49158d660d52458c01b11d60bc448a88b11165245600d88eb05e211fc23b891c92273cbc79e830f1cdd22c623988b0921b08441b3878c913f08543b08c609097212c460839911bd212e1cb83a9118920d6033806911510bae117822d07120e2c0f9874705d51ebe6a78d491a8d0bc6074865d05d5006e475822b045a25d49cd919b05c6006c3d78563105a0bc4a1088348f5f07ac974401b91d608ac00d82e511d64e6c115822d05c607ac39f87af0b25124e249889e8f5f23ac4ba939b04564ccc11682e3019a1d349a3851503e61d1c29b822f045a0e4448688c711f622bc477857b02ee08243d7851312251ebe117822d072223ec48885b9003a13cc0aa91ed0f5e14d4425889f12290bc611682f121e94c2630d910aa5fb08b49ab47ad845a0b14161861b01461eb23d3c7a70fe20f32822d0a11e9e0c6c8225295845e08b41db908ca15b02f4a3d483d845a2ef239bc18d2529115e1ef80df0792057c363943b195250dc048810887ff0ffc40f883d08ae1cdc85652ed8022005c03c47fb8ff64dfa975c65d28354b7e27e8a06a5a30e341c492bb8c2a2f5a367c6c90d9e1d5a581cb0913de150c58152b18bbe171412f85f8a55f17442e18f2095a711fc4a747038d7217b21cfcaf515a62bec579839f15690f3e3ae8703079d4a8e1d38a009feb40fc7fd46ad8d5a3fd2950c6512a0139267249099032e3ad294ac22f045a1bc41c84a57a8a651ea4e7ca55139e4bd452b478d8ec21e32630cc61291932ce10887a319350fb62e683ec921311fc96843e1896e32ca1efc90907be0f84a4549c3815a270c67e528d8436513a926c7632a05491615d8f2a89f31ad427c52418ed61b5a491d55b0a2d096e12d8922a23b1d1c39547fba23a1fea91dc6bd06a501be015806ea4571d1439544f9891a13e2743c1311cc913ee21284fa9d0315942784e639cc63a0418d8e86a3b33eac78882a71fd146c67d58f11054a38b28bac75b236245d49f851b985e63c428cbcf1105e63f6a89ec75d24b544a61ff92a2a1e7205c2b650b9a7c20f4a1d0c20707412f3601b85d1179a3912852c6bd069d42360c083889acb17446b241a38eb6068a3ecc5d121fd01be3ec806ea113146c9e950878dae1d1439450858ca654e25c1c3af23712e065c18b809c130d1c12a4d4f9c1209ac6a750819fa240cc18d8f1e910f19144434fc58ca2118a7c1c0e921e51f9e3f3916e9ef3362c8ca812502853d862d185af10313d7e95a950f039134e669c8a4a9ea7444c9994f37a1023ddc18f909c9def1f9c8fc4ed1940e4ccc67c4ebb9a8628da756cebb1ea60cc48524e799cf20cb45c04e799d5a39e418b8e669d5b0c541978f369cd7292c4c2821906c642126dcd3331b920ba26bfc7190e1e1d5a294c529031d200640084849a8b0edc9154d3d9a7a071a695cd2b06a534f60c08b5a9a73273497a8a4e9a5f1d9c5574d2b8bce1b1c9ea4d1d8e222aba68cc473147134362898cf89a13)) (q (ReplayFast.packedGroup 6 0x2e844ff8645174a1c9c395861b072625e410994d4974b30fc3558e10974314dc0fb81ef00ee07245cf857f1caa3a945df819717412e7e29b81f703de01dc0e48c3f177e15f42bf8583165627f40cc81971726347c6838721173e2ebc28d8ba51ae20c745c74d1f8a6e07dc0f78077039230fc7838e10987f15f42bf8bdd97a22ccc595854313f92f465ee8a010a7627ea03bcbbf17a201dc6b88c3e97bb14f42a48b2e97a32f442bf8583232614dc3a4874117ba34a468f8f2d0afe160c8c9857d021a472c776861d162e11cc68b4d2997a22f74698857d0afe160c28d8b2d16562c4454184731e762cbc30e8d289e7714dc783c7490e823cb2698c5370e921d046988f071e5b1aac3934f078afa15fc2c1810d23963bb430e8b1708e6348a776ca830a762a225eeceed0afe2f746434eed8afe160c8c98c7e97a315fc2c191930b0219240788b9b1dda4c545e88ef317ba34841988c1e9de734d41988c2697bb146c25e8b1a97a315fc5ee8be10f022f42078cc3f01e22fd261fcc3f19760c6461c4eed8a6e19246f884f09d4b11cc4ff853d165938462bf8e1114cf3a942a38a669d4b27ec29c89f69cf316cc2d3863a9a6f066469b4e558afa15fc2c18b11162614f44fa4e478baa18ea5a6c04700922d32673c00b19cd39062e085c5187138462be89fd0afa395458e4dd58d721adc3a688ed2731371e1e3857d0ed21b9c27c4d4f87ea0fcc005914a9a93512c030479f8ece1e7a62cc5552721234691b932904a520f613b807e906b04442608496802f3164a938017107a31644688835120931661158c589a8f3844723831b1c8134fe0a8848e9a3708bc688cfcd204a0c6c78d4c939c1a38ac18d8e3e9243053c3d6483d845e31da00bc017107a234213dc5431241005e00b822b00221b4c13d4c838a26105a63bcd752682366a636c5150289316e74f8e890636399262cd2ed04f1305e0fa81ed298530562e993fa80b7016c6e34bcd917e07225dec8f903912dae04f861705352d569f384490c261cb259ecf55063a3ca259bc0e700412c8e0f0817094af02fc05b8640924305e428e91e523f1247e8a091312685247623b919e8933044424c491b8dca1ca248cd183102d245e3a6873f0dad17f609b836302a24af41e645fb877a073a26cc043023e13640a245958bfa16542fd44f98bc654b2249c49309f10f7e1ef8c14922b0f7c59b490b87be324a484c3df18ed240e1ef946892030f7c7b048ff87be4cd23f4c3df0fd111861ef846081eb0f7c07a440587be101240cc3df1031062e1ef818a90430f7c410406187be018247ec3df2a5123ee1ef92f091f30f7c97748f787be54f247ac3df2a7d23ce1ef92a491df0f7cab048ed87be4a72475c3df285d23a61ef91a891cf0f7c97948e387be509a46fc3df18b1203e1ef880e91bb0f7ca0548db87be375246ac3df271d23361ef8f4091970f7c9c248c987be3cfa462c3df22e1230e1ef91d291830f7c79d48bf87be4c4245bc3df253522d61ef922291670f7c90348b187be4452398c3df0e6122be1ef91a6915b0f7c89f48ab87be4642454c3df230d22761ef91188c830f7c320486587be443a010c3df004116ee1ef85ba8d2b188c5c58e272a9d148e7968e1c896b1a5429184b490972c8c787483d84563e7c12c94fa9023191c63547d9884e30723d8c14307851eb610894ee8f371d1c33c477d845e08ac60b41a3841a068a39ac4b917991c061dc92ce8d670e4c73c466d875a2cf22acc6e50ab1153610c854c86ff08543cd436f86fe0dba1adc5b906b519a601b87d88b131a54485457b8b9a2daa2bac4e327a112ae10c8734830f061c25544f781264912220c655088100060008c8289470f7c167801b243111662e28c5a879f11e4334439b8b72128a1b9d0f915d50dc6a56870486df18448a4435b8d8234fa19bc22f28390bae1d9858885a709ac8b142d1884a2042130cea51a35089e1138b5484b71794916423784164ffa0b4c25b1dde3c441308d7481a752f478d407b803608b40b4835b25c2034c03d822d177a2382069c237045a034c1cd90ad0b5616d431d90e8846f0e6c06990ad11c1034e11680d3058a186c16188af042a08ac0b48f8f045a3eb411b8c6d01460b443b0891885a3006c168835b06e60b4c1b88169073601ec19b82eb11ee0dbc939892085d70e6c03d801b121249cc48b40d382d208dc175835b003608bc115822d1156239c0698647042a1d8492e8fad1f1e31b43f7837106e61df419b88650296245446e42eb86b605a400d822d25c105a60b4822f045a01ec904839711f505a64708169215a0e6a155c0df0f8d05a61ca822f045a01ec90481690aea0e8c46f42a39c4a0a8c7064169873601ec9398395055608bc116807b2412006c456890111fe085432383a308fe237c0b4948d06b20baa155c22f045a01ec904801b072a22b448088ff042a191c1d182ab08fe237c0b4948c84f701e413d439b873611641e7823688b30e6c22c8e8c879f0e6c18c8f12873708bc116807b24120e6c1ca88c487370f3c1cd8a5688b30074008813e87370f3c11682c5074a0e6c03d876927221c7c22c43cf879e23821cdc8c7045e08b403d920907360e6447d439b873623bc1ad82ef046d0e6e48b84f707360d6c1b8823689ef0e6c00d822b09ee0b447c744f786b613dc03d857b0c66) (q (ReplayFast.packedGroup 6 0x1052002c00500b513e600284f8915f00145e646cf800a1b3a44bc0052ab121a60028c3290b3001459c4845800a328a41cc00519c920a60028d7e904b001448547c3800a21123d3c00526251e060028afe8ef700145af445f800a117a3b8c0052ad51d5e002877a8ea70014414474f800a52423a4c0052aa51d060028cb68e630014a0c46df800a5552349c0052a891a46002952e8cff0014751467b800a557a0a3c005028d198e0028cc28c97001441c4649800a1a4a300c00526a917ce00293608b0700144624123800a048a2c0c005117d15fe00292da8afb00149064573800a45422a8c005112d13d600291f689db00143984499800a22ba24bc00522d90f46002867a873300148994377800a1d5a101c00504050a1669694c683bf082c1cc81df241d08ee10583a50f4e08da0fbc005034e19ea0f7c5af0d220d54a1d927a83bb113c57141138d1e243a041c47f14a101de3dc8777176d001e33f8824800b001403b8c89245e1924002839303ee020c0898c39176a323c7208c21000e044426181dd084208ec6098c3b0ffa200c3ff883110fe1ddc24c84970d4217cc27a81ee847701dc644858309ba3604578844f183d07be3ac86db00ee15cc331866510d1044e5c386491931020e3248083177e0cc464c40838c9207dc1ee800500ee32242c085831872077460c8113176a37d42618111191e2d2c7208265169a009c04187fd1132304c5b184dd0b461d3a041c2250ee2020c00382250f86218c3b8823b03de0a141678c3518222ff2078c2b305e5001632483771872337419580f119762fd408e8077191213849de8005175d0dde1bb8c0d06622f2c03b8c89000a55bc5c9437780ee3224196832f176a00145ac8b848403006414e40f181e20c541898317187201dc644857d0afe2efc00284ed188a2e12078c37704020c740788cbf0da63372078c20101e20ddc18e8ccd00ee32243918d9281e3080409682ed01e10806176837704020f445e380f18da603c228dc00b256d080628d82011819146e1bb86d3197d13461ac89288897138472c437780ee32242be857f0c920ddc2258c39064630340e18b42889719241bb8327063e33741e8c0771912070c5ab437786ee30e41948bb486ef0c941938bf486730a9c6114213a95e0d8c4c1420d807604fa100c20119ba0c4c65d420186360cb464f41f78afe16040788b9b1de62f820eec67f0d02077461341ef8c02180c60f844b17f907766b88c0682f750d44f9416d842234fa03bc07702da1d240ee87410a6e1cb4319857f0b06341c395817b03ee07bc72a8ea509ce13445ef8cd71a2e34dc69141f79c2207be29b81ef03ee07740e587490e8205b439580770e5a073415f93811c52206c2c08b730afe160c68386d309ce2ddc2a8416d83ba05ec03b853703de07dc2bf858317a2355c1f181cb025a2e841098151041a05b43d087f310b24d8c9608b1708ea25c20eec17b00ee08040f7857f0b060e4c0ee83bd1aae08643b1833916220ddc1e887f710ba2e840a8919927e2017c3c0437780ee07741de820d8afe08340bd433980ee07741de817b0afe08340bd853b00ee07741de83930afe160c58b8ba1222e2bba0eec39302f601dc29b87530e9208043a0857f1caa384461f86ab0e4e086430d8633057a3a9417381dd0a7a27fc32294d483bb2cb44fd8ef9154105ee0ee817b0afa2a0a0eecb1b0afa2e7c56e839503ba15fc595853703de07dc2c181cd19b2464c5d2417b963615f42bf8b2b173e2b740bd81dd0b062c4c2c08b2500ee1d4c10083bd16661d741bb82e71546035c3258c870a360ce45d543778afa0ef459983950afe2cac0bd86df05020ddc3f28bab93761fbc9b14b1b8afa07742bf8b2b0a6e1d243a085831c2230fc35587271a0e2c6a5cfc57d03ba15fc595807703ee2e7c61f89fd07724e041d2844b19b22e9628d8cd4973f15f40ee857f165601dc29b81ef03ee160c1db81cd23262c6e58d8c86950708444dd41dd9ae215f45cf8add0a6e1d243a085810afe07745998a830e562124a914a838afa01dc6b88b9f15ba07745998d990afe2cac1de8e110d562a0a0eec3950afa15fc595817b0dbe160c5898581164a1d4c2b989bb02a208449b187f70fde07949fb87e503ba2a8a5cfc0770e9207dc1c683b9076e30fa5c7c35915812c6e28d8c7e95072a0c07884d31636146c690831b19592c6e69a831b195d2a0e60f851b184e35c426980f08f03042c4b5420d86c62e8203bc20d00ed0ec64b8853b12d508363a987410cf103f6527853b149101de03b812d0afa2c6c07e81911caa15fc752853d041a2cb454192b910c21fe477540fd80ee04b42be857f173e03f48e587811dda1d8c5d08d5702a2160c1d88b1708e64b321d8c2130762123a3c0c63d025a15f4542810d16660eac66d81bf000a2eaa2a8c57f184e304c3c08c1e81fb01dc70584e70a6e01dc5cf8e0b09ca04ec25b86f50e921d042bf85830e4e1cac6838e79037e0eec677830701fa309c6038c1317f2307a07ec0fd063634d467d87351a4103f65c78caf195a329407e851b0aa12c6e5428b310afa26ec1088581164a05443b083a3091d14e658d85450a722cba58dcb210a762c6a5d0cd5d13712e7e2be857f1caa27f44ea8ea50afa27f41d1948880ef14dc3a4874103de07dc2bf80770392395461f8b9f1d4a) (ReplayFast.packedGroup 6 0x22547898e2f05663fe21b7c76b05420dbc753827f04f20da411a8045261a4f6491c879b16c63062753c2a106de19d43b5805f00e601d408080ff1be248e4950879b2a022d7c75c87551d4e0d5c1c982a120a2080c0a587ad13490dbe083836f18ae19d4150805f00e64a843cd950117563cb4753835706d21d343cd93c707260a845ac948b207a0f044a481d10a1a269455b87aca07b0e4c3929393265a1eb40a78ab09d4f181c3279253185209dc48b88f7281e11847538c3686df19d43b582a117ee183408393c7254248e4a80805f00e63cb41b7931d0e9a193c10d821f2876095c13b835716b2522c4d289e915d61d8c0c94b138d760582383cac1164a2a8c3838b129f3b2ba454d8aeb24ae2b42581cbd116052f0e0e28bc29f371d9c317806098af315c9ac8b889f23176c2ef85dd082a3e427bac0351cc93dae5e283509e9b314458e4edda49a2baa651c1011e991bfe65186ff064e3b727b4c09b218937d63498df49ec3026c14e4f5d8b764a3c4654a35946a1b7452d4f59837e39527aad15d26193d3607f839910c91bbe1c886eb0ddd11ae04a846a9e9320e431d4be3837e2f8a5ebcbd701a509d616e827496c3313424c4497878e0ddc24b8b609e8300e450c80c49e7f146c99e48b58ece22d41bb4f3b956e4662796c76b00e63472794d2250dae1af412b48fb816623ea1c0c6150701331e378915284c309847ba93031ed133168378d7f198a331c2138c6e9e0f1d9c3394d5d83723572781c73101913bce28880809a5b004c69648b589f2105c35f88b487030e0414c4eed86d219fa68ecd7f1a3a10523cdc73b0f353b96736897f138d3b8e2d1923c9d8f01641274ec384360722760c4f50cfd36063898d8083f707ec0f593750b5a19fa75ac653059e006c1e586290ece18bc3888eb19afa0dda753c3c105f62522752c05504a93a8e2be807c9d071d9433d4e5597224f12723c2db06a9391632982cf00360f2c3b588f506ed28be1af8a2e9c830d1c1bb44c7898e2bfa708caff099642da705c60916c31bac2dd46c396c21b0c2dd4e0999fa02b42138d0e9c0f16cc14e4df987020f026fac6df09e136f648489168ddf1bbc2dd4d99880a4fca6c9c4c1099639726c4c12323d9360e6fc8e07097e38026c0c71d06ed35fe27c84149afb1b1436085ba9ae31d94167801b0d96117c4844d5d977203140b087309aaf184c1bb4d538eda164a69fc075019134de4848c4d09ba43c269ac6cb0da20dda698c60d0b751f3e2ee87ce9a5b00640b04c898c0206d40d48c889a53026c0a94d238e221c6c1bb4d218d9a1b541bb4d1f829e100a0f6c1ed03fe042a050c8651196028268cc7430eaa19ca426c84d29ea426c20e909091d301ec474838e9a2f18fc37085ba99df33bc6e18d171b7d33be67790950846426a677ccef1a2f10842168dbc99f723d436b4cef884a4242672c7c72686107a66ec5ed1151336e04992d1052d336604e843a99af245c9cc4cd58d7a1b5a666c5e91c11330e2b68571080a48d265fc7650e5132ee2888a06996f07cc0f581ca995f1d1439d86d6995b360c6568d7d085a3d72656c42708523622652c3ab075227ca564c1bb035e080a325c64b22d2159a546cc35151a391a460c0dd079602e40c0934d0be6230402c8641159121663298dfd007223f41e5881310b20614090838d0e7619e2651c6ff1cdd327e21289d69933014c9a18db8991f1d1c03d8039020201cc47488eb071932260b08202990f174c7ac4c7f8bba3082622c2ff0b752e965d2909c987f0394a2d4c3b91ea126261cce79060930d602080c498673c0c7a78f491e523d347aa84c5211244ac7224c2784f22932611c505082530862e18f6a8f9f170c3e78c1c8bef17142fb8871100a2da260fc33f27d52fee02385df17f524ee01c805117ae024c2d6893b052d306627a825698271cc40624c0d8ed61b9c31788f506ee193c47b4b9d8ba618fa49dc07b0042095c0c282f925a124be08e802090972e744254925925e04dc09c8924925f24bc098893a980f19146a94bfd864a0ca47924bf9864a3c6a537cf2514de40e25fad49b20452f86320850c97bf062c2984bcd9e3638dc1578ff2979707b40ff810888db11e42364bc7880a14b2564c12102c11bfe19283291eed11b62368ac88dfb1bfc37e90dc973b0cc45ce4bbfa93e40425dad3711fd11e2e11486710f152ebe1988e94975738dc78d82a51f652e961988eb4974319241824a0588de28125cfc32d062641625c9c4050a65063e372818e970f0cac1968e9e970b2e14192830d1d4d2e16758831920792e0618f830d1f912dde0848ea90256232a5b9c189030a00825b1c66326c92d7ea4594f929712d6633a81d99be217540ec4b57a96a107a59ec1570255296623c92c094a311ec92649499d060e2a4a3cb81167a39a244dc89b128e24fc51f87051a31251e23c846f128e1c14528489b948229644a4846d0e0a294a28ec7a9113614725a6c29503124b2c1734b4b8baa24525a1c3792329016602c805504052ce6094869919412c6e2e09122962300ec1e84aff95fe2c4477184c51d812c4625c84bb1d8d2bfe7618ee495bb45049f5836922852a8604d82028f9b082c1b187cc93f729c4494d15515d9243e792903704d636c2485c447088a184c29848c585ba50aa45fc10101fe07dc101405b8556)))) (q (q (ReplayFast.packedGroup 6 0x370c31880a100f616141ab92a12a02041c5e58ea9278e4aac1ef879b0c9e01cc16186230b52330c2998bd1117a23c64f39096917b01ec148838d05fe21922d4c07b04360734a2788a10acd02860508dc3058219d2050c10706d60d5c02f8393254219d430d80a1214e161445e936f265a1d6c2d491991222053c0a8851111e102866e1944b0cea17bca808ea90f364a8403a876b0726352485b83c3251e0e4405081d11c4e51249c350b78b0a370c10d91db119612a428b944926752d0629b8bd116823462858c09b053d384685b8e1121622bfa68cc5851a3147961c382c2a3a74a7c6e14c9f93ce327a8d5d2b30ad9427e6e190a328720b1a849d09f1e9e15e48494d198d1615142a38a00914322840c34cd7a47219e48d3940e8aa330a43b38d190aa123de3b3867911ee19d22a8d3891202335c2a8890891ef193c48b88f70e4201ea8d4d40f00a209fa27ac235008a08ac3b58b070cea1e6c5e28d1d09ea1b5c34793ec8d871b0c1bb51a7846a0114028930d00b1467e096884aa32709e41b55191a88a0c0260dc0311835463696b86689ebb3d741178390a30f194ca74517186fa0c0a52fca632646297a8b6c05904a5458e12f8e7aa15702cc05c8020974b2e947a5506986fa1d027a8d1011fb22ff47464dc38ed60abc33c8b590ca22d7c5384a61950a264454490ab14c136de0ae88fa93a70e944e94d7b8c96477a4ecc7470e5909b61d383a513b1099e6db826d1ea2099c6e1426d84d209b46bd4db7a0d23ce41358db6809700c40254a7b80824e8253bd4891509216653c8a7b14ee14ec42c515da31a491a8aac75d2a61318663083c4a2a308d41288ff1808a13d27e0cba322822fca697c5ad22f522d626788da90b303bc53c45fd88c24f421b7c2110bf90abe1d191510cea37c442c82af06de19840768ff7116a34ba42cc3a310b13eb67d68ff31f1e3fbc2cf8ff0916b48448a882af0cea19840768f13116a327a697cdbb1e26367c64f85c5005245044eb8f8e90b3454433a88591be20abca5d92530f3600e41b78ff31fda109c7e080511a5d3f067d682a11bb2287c1418fc1146121668a88101055e19d41508eb910b248428a8c107074645428a9c2fb06d5454615791510ece0a8c33a836f054248e49b387d6889f113c7f85151855e19d4151860d06de0a8431f85d51fda2f347fb8f13084e08c451b4105843e04128a5c18b0a5d45267a78dc104d6427a1cbc3970752278289fc3c9113a0084101812506a9061e010843b030d3d560c5859696ef15244f648d1a78e2dda41fc9a912422ad2407cf9f146d0abe1508675101e2f9c41f82af0baa0f7a157c675055e1dac91c8f550542203c557836f03da4c349ec867911a23e7c5b186511b9244fa7aacf55055d34763b58bc507be174c36b4a2d93160d7c51642af855e041a515c35f14550abe3b58bc50cea0a844078be7107e0f7c2e986d706ae19e43288ea918ae0dbc02f839326ce392c15783c5043622bc4d285370f5a054407791f2901f452440786750c5e1c443148e450ed60dbc15081ed261a4f6433c8b630ca2470468e8f9f03b244fa8a4cf55101f041c33a862f0e2218a4722876b06de203c10d914907921af433d94cb1d524f1c08483552a661df406c811d0b01203e33a862f0e2218a4722876b06de0a848a486bd0cf6532c1df93c706aa0bec40751498cea1c841b7876b178a4e8a533ca6716562c742a089fca27f0dbc20f8a36850b0a149bc4d2f8cea0dbc15091c111a234bc33c43839afe0e0c611513382a21eb27f2c65329951cd67ed8fdf1fca3f1c7f187351e2144ae47580210246236a891ce3f1e4a0a947dd5119953628dc9918ab09eab040433a8df106de0a847aa803901464d9c9c680c90afa06fc5be51159e2a402418d8fcaa21f0f1c10150f59c623c541528faea19701ec4848728a18b00fc0a34de9a4f23bba5fdc0370bbe2fea6efc34102c1375e9d686d697f7097c610480b8b8a00a440549d784ca2fea405c26b13ad20066ef8801219610b46eb48018842108c6f44733900246aa242c44f090a1ccc5ec459f8c0a0234227880b0b3d42b61e28ff8a13b522451f5095a49a28fa844c5d722494166a4b92c0984700146118202a07f2e2464882b317fd3e4648d8570927b10ac6d742b5927a0ad2702d4a1200d327e7898ff71b3e09ac64f4ca59e263fdc1358d9e8bef0eac1cb8ad686df0a841b785f704fe09e41b48235008a4c349ec95012aba2d8ca074ba7aaba4faa45ac05d046a011403d82a1268619445d392812ace1e6c305821b116a18fc06485d3007e40fa64fcf131fee367c7f785c50052327a2dbc4290b6d17de083836f86de01ec3308259054201cc3b58ca50cea48e49508df11d7252ec70282731f220e8c2fb4e058cea5404303864f122e23dc5ce4ca580ea0dbc1508ea70546183482c835706d209cc908937516d61f5c9628c47174e006404d95010f364f1c084874d19d60e3410d86f703a20c14286868f0a2e41445ac8b5f09e2329429b86f5075203bc702505986de3a9c039807b04ee5404aae93c7122e503c41385d312771a3c1ef45f79fe63c4c7f684270bed216642c893a855f0a845ac8aaf1f46522a151d35705460abc1548efca0a33c4c81fcffb06623a3262bc2a117ee315a81ecfd91c5a0abc7884f2d8c5218bc4548eb09d4f) (ReplayFast.packedGroup 6 0x370ca38801e86770cb418b8f32803f2b046e186750c56007c35e833b0ed60d6c07686610f3619e48e98107261a4f64328838d017a460c1aa891f193d2b0600f86bd06760d6c882938d003e1af43b5833b06b619e49e38fe506a9262e1b183611315113e7f7844f1fe52af61a88ed31139296e16383df053d0cee19d867489eb1bfc9cb44c7897a131c85a44358026094a1efc2c706f20b3219dd2a10676007c6e1862b086a0afc92980b5045e02ec44e86311afa0d6c27a83528677370c21a80bd003e0cfc1ab82f705820afc1ad8631045e18ac31983df0b5e0bec471833b1f3e34e219dc053247a279c19d493b93ce213221ad2a11b86007c21a862b045e18c46be893b248128d61268148886b10d400f833f2422370c31881070ed608bc1ad801f1b864d9c1618b5b070e0bec459867a886b041c6e1835b26ce10ec72594f30726007c3b5833f06820d5c31886330c3608bc1e48ea907be1e6c33c869905f61a3ca7c85350786086c33188af23ce14dc51a90bd265a26341088b3316561b6c21a4a35946e098468a83311d924cb484b821114b628d421a435b803e0da41ad4a338d32493c8ca48f3a78e2f14a1d435b803e370c33a862b0c6228cc05d80b505820d6c03d88ed1afa091c4794a33803e19d46148dc304ee091c47686310c5635f49e38f6b0d1e4902352ced311e5007e00f80a11b861544aae86a48aa318cc2a846a5803e0284352827f0ed60284080890199ae09da352c0a1003e1a949cc8901235209f2480c01f014230a4352876b120201cc12b8276945f0d641b1899a8d4b007c05086a504fd23a61af8aca8d4b007c6e180a1185237549208dc31baa4a843b593c71a921a944744a2b87720a7a00fcdc328e2007a299c07b0a660e3a513c1250405278e515898890970d84513435d86ce0d744cf44d590963a2a00fc4d5003e18966e180a10cea0b0415f807b178a1dac36b91c51a39062600c81890c490e0e1e380530705007e0508dc309aa1dac00f807b059a18ac3188cfb00f61e6c75480610d1e0e3200fc67509aa370c31885ef1b8618c43b580a1178a1e6c75486790dae0e448e4801f0609263684b8537281915262a48aee8d1b3f9c2138fda89ab370c3b584d50ce6457c326868d017a518a346c76b0ce6457c6e182cd058e0f0ca15821b26ce427a26ac76b0142370c315863109aa02f405a82c1057e01ec9298cfb0d3a01ec3b58b070cf20184a72864f0ca2506c34686a513ce15c45e38a4b149e28cc5338219248523a661b8c970a2e16bc7d1850c917b28bc4c644d58ed602846e19239178a1e6c08386d709aa0f0c9b38b5a89ab3aa45e593c7020e370c315866323b6479c5f78ec309be1354a3e42af874a0e544f140a1814251c46e140a181420abc1b587e18ede087c9c98dc3017602d405e95390cea1e6c66b8651058201ec13c807301fe23ac1cf417b96be272c0bd8dd88143028433a4493830a22da050c4931b860abc15f82c10f360284474930d071d02861578dc30582028405e942516b22bac4268dbb19d6540234fc75d04164a12249c79b1b860abc15f9253058201ec31880b5017a02841ab876b07be2c1c33c86512836124ca1284970a222d64a0f833a892f31144dd4493a2a60e2a19dc84d1f590abe6e1833b210a311c0838ea901b254e433a879b0c9e0abc03d88ed06d60b0c45e8b5a855f0cec6238ea91b8618ac31885ef06d64aaca9c879b0c9e3d7415783c2873f18c46a488dd030e15ba157cdc30c620cec623862b020e0dac3cd92ab0bde3aa4a9c864f1eba33ac12c9393279e1b4c1c9805f0a6e51043b78357055e03b40c88ecf280e070c289839f1a2a098424b8b2916422b1456f8493165d125e19885cf0d3e55248f18dfa873f0e7c24b875d1e76269224bcad7157a2c142498b008677028419d8b33158226ec4fe875d1a3d0cee19d8dc3059a0cec1b586cd0ed6125c083479d84220e9c21a44979b8618c410d943f00f609cc039807511ce0b0c9088821289e2f0472c8517095222ca19dc1070cea0cec6e186310bde0dac139839307861b3495084972a021d1c67593c71d524a2224bc0a100be1c1c36686d31b8653cc318851719f21e7424b820d1386074427844978ed6007400f84968f3b028438386d312fa0d5c91389c305da098468a83311d924cb40b7879d0f421f843f991af159e4cc459d4707961226b48aa89ee86770dac6e194f304e6484402f839301420d5c10d83b7287e1b4c5d3851119f20cec1308d1506621c1c996821102de1e743d087e10fe646bc5678b3b28262b8219dcad51dbe2c2455c833b15f92e9e6e186cd0da6086ca1f83b729e6186c1c980a106ae145c5d38d792a0233ac9e38ea90a1a35ec9df8ec29af7070c7044d79860212a41814ba796122bdc56a8edf0dba1a7c5d344978e06125a5e8c57117a2311659989fd02662c7221ac75d08692f46a8d89c48b532c244f78ef70b512e9e3ae8d79235d16a64f792c915a902866e19471014114ce1498c450719028633a8dc30b520afc31880bd014201ec1b586d31af609e45d38eb305ee09e45d392530b0a0abca80930d0f36503c1c791ab0a36558c2998bd10d66330a6bdcdc3017602d4039810101fe54043aa912a8b5302846e185a90599330e8498dc09783370c315807b11ce3e940e6944f1af62f0422545a986d6)) (q (ReplayFast.packedGroup 6 0x1b4c25a9441188e144c28a8cf901ba522c0f78ac4896b12d4a459431131b2bac5718aed08e63b7225ace93096a14445728b1d24be2c7a48ed1a10962316a043d4f3010d2146a788a051012108471981971d210f3e1939024810f01fc5e593c7010e0f3c1ab8851122e32bc741884a90a30d5c2e986a30e421c2403d86cf1096230c42843cf80fe4f1c7548bcb079e392c3f0d1e70cc608321e7c0870fc20f3c440c17b1012109c6bd48099a3e3c823f0c6d30e421f821e7ce4b00fe3aa404395330eca2f2c5708d7b02de0f3c2898ac1095e2b121e7cae52a3612d43929431134e281409b835d874a3a320b7c05f0a2a14444be8e932862269c5028131074a53b40b74087810e0d74729948b04250d76043835700fe4f1c57082132916247c74994e52476144c27e851106ba26845168b4b08f20c9474a408780fe4f1c7548bcb01da021c366836b0efa0f3c9b38e4b0b0334ec2c08354879f01fc076808706d61b4c36a86cd278e3aa45e5861b15c22024a458e4b00a6247c74984b506aa144c2888881055632a432182050436282c4e783cf17a12206a458b5f1afe10543a0906923ca545a404c07f01da021c1b586d3278e017c4048c470a26145472580dd110246840f7c1ef23d9220657d8af313520e9c899480980fe03b404386d31af61b545e58ae110122204a1889a702f62cc44c690cf026e03bc732891d046228fa4c6cafb15ee0bac1d3898d13d5220672584b515f62bdc4d482eb074e26344f6480980fe0dac3698ae10a223a4c6bd94311b963aa407689a702f62cc41f587fd101218f41508c5b123a0cfc0988881140a0af49464e9399f24f5432c82aa96eb2dd4a2340ab8fd63482054c45f21de15ca043cfdb1fc23f9c7888e2d1fbe2cc4213808716d2201c3c880ab01520a84861903c9cef3a0c1b54e5785160f0a713c4991a4601ea2c0c03b0b021bda4c3c9a1130e11cc516491d9d1e37cc74992af123937ee232846326b607ac0fc94389bb30f7c18347fb84be1fec7cc436594260d944c84dc38cca3c8a6e0c3df1b1535ee78d8d499d2a0cc4812488191020cc41ad4a7994f2254a68fce9b066240da56ac3c90d7a20e2368c6d115a9316e8cf8c5a93e727cc5b54ceb8c6a33ea66bc76519f533163b2872a993f0f247584c97a132395c0ca8ed6991b3d4c9ad4c598a4a0dda622c4271e012cc601b8b30978f29341b389bc97833fa47ed8fe11fce109c69945c79fd238b47f08fe71fba171c7884ba7967e0d9c08a49f3a6b6188a2a2c5470a8a27ca5bcc18121612d265a4825f206e0c6c7e944b5aa3612d48d04ad3950e2b4c5424a79952611fc54a4a758802101c680498f931e29e49fe8a7496b33fec74684cb1fd92aee8f691a0881345342044a2996d6442a4f1cabb15d5261e4c3835f14510d761ae89e287f3175427283f8941b144c2b845818436160225ad3d709f213f425a4a0593d627bc5028a0c969b3f6c74584c11fc52d2e78a8f1d098239925a4cf9906363e2a4a1ca9f163e2afc40589b4923b021c9904083928632344a1891d01052d1646182e8967738c40168e8e966300c47064b2f8dce2d6a594c9ff16624bd459a4b078ba61c547a445bd8b4616f220dcfe11fb63e347ee8fab08363f7a582c5b31691089e340822695c3007c03f4ad79d363c8418c8fd295ab1b2c41c8460922b07a40e3488992ea2d2a410c9751229202e10888888b3f01ec410426d874609b220dc41b0b3d1a66212880a83f70b6c0fd41ef8d3207ba19cc5cb067123fe9cd88fe8fd316943f4493b8ec224ea464c975119122c64ba88b0959f1a5c8b84acb81c22d32560c76918b125d64ba801694fb08d47f8445986621162104c2092171222632388888ee3004c3b8448f8422123a4bfc4b712fd0ab61568b78901b08545a2404b8b86012a26bc2b310190e761ce84d6927717c4a8549019d163c441988fea854b0a947324881a03622045ec8fba854b39fc1528df291e739dc52548e3950a253c53e88dd88ea4932450c631003e005c47688b30bd91fee19891631d351f867ec8f1106563a2a34fc2ff0719189607582028a673c5480382b31c610e867328e9d056637ca1cfc021030b0614299435b9e2e3c647778f1b0b3e3bf217ece8f1e2a0c647e5417ba0123c541988e8e814311ec3fd401f9b8651c400f93930a6e087c3b78dc32a7219d43cd87550ca2193c326863103b205ec083810b261a4f648e994b5017a02ec15f80db1eba01ec20f8061114215bc46e82ed11c602843f08285074105ee6e1801f0cea18c4a9c864d0c9e19443cd93930ede0bf405e80bb016a0b0403d817b0fc201cc471839e82f7007c6e1867505fa0b0405e80a32a721944a7c81d90c36193c9c98537210a087c91b835b01421894a72817b13ce2134521869f14610d6e00f9085043e54e432792371b8619d4318876f05fa0b0403d80610c9a194407f80b5017602f4a7c81d9178a4e4c1ad82fb244e4e9c347851512762b1217ec01f043e1dbc56082fd0142240217ec01f188e03646e186750c621dbc479822f00c20bf44324ac19b86007c33a95390c9a311c026865129f20764318864f0f362f14842821f0ede48048f3851529f6018456580a110962b02565d3c706aa4e9c347948b158b46845724ac1998a44621d0ca431462272c4c1917707410d6e882913e803f) (q (ReplayFast.packedGroup 6 0x292429e8c509e5f1cc40614f0da14a212a36fc6df09590a4e14985ba9dff331c2b64ef78016105a76fd06305e63ce2769cd4b001236a2759c9f7014a259a6f4c93f014a272a6e8ca7d22d9355e10f94d886a74d0c1a945e7a202355c6f48ffa86a748fc2088dd10bce0d4a758c7210c7d3a8e00f80c69ce303cc49f4e6da5a616ea1a7cd7d069d398e6d78d750566352a725ce4b1379395e108948c9ca70cb483248158bbe2052725c61d137d384606e93749bd30c9c7894dd7944e0c1a6abd1011fb134ae89c8a4c9a4b237c2314adf872a0e9c56f4af39cc62bcc18c83311f7933e635e8cf89a3f4134824841d20a933e6461898c875b2bbc1d689e899db13849c84c9f81de2baa3fdc7fb082d31d623c849697fb0e945024b6995f60eb44f64b49865a51b259dce711eb529eea9b8a33989a3372443cb19226626d2239c473110d26365168498922b0e9c59048bd827204dc4bc489b865a0c4c82546b38d66251a42cc3a525451fee8de84f88bef1c543848c9e837b07c448a4175837a06c4101407d82ea0f2403e938d00a6320463a818d18d247ac2108c8a831b0f640bac07d271a013c03f8039117e01f403f810102ea064c9c680531be2013c00f80ed007234940c6923b29ca4eb448b8caf11363f848639023204a54dc80f86f91179067e5b48fe6831b01f403f810102ea06340c9c76d218e164a0c6c07d271a014c0ba807f020215f40c99075275a1b340cf80bd247a169c6a4807d00fe4e340299075003e00e46928e4b0ebe2d240c68304833f01f403f8101271a15f40ba93ad00a6013c07f80391a4a4d948638df1003e06b42f98183247a1cbc89b8371237640ec690419380fa4e340ba807f020215f49d686cd032602f491e85a7146e01f403f80391a4a4e34725836b031b42f4029801f220a1fec183818d06e1064e1ab8175275a01f49c6805300fe04042be804f01fe007c01c8d25032639f4232819f147e290451c84732129067e3fd90bc832729ec6f881ad0be6060c9ca90510e5e17dc42c417580fa01fc080938d0afa064c3b68593035e14dc28a8175009e014c01c8d250146017c519923b29ca26348f589831396067c51d4a3380fe01f40c986cd0da604049c6857d0eda164c0d7851500a6522c03f801f00fa4e3402f836b220a28cc8d08af913da2cec4d4498d909641ba0c9c98d00fe01f49c680530072349402f948b0326539451b4193a91602f41ab801f0325263603f807d271a04042be805329164d9400f818306e228dca57898c97f3062c29a414180f606fc0a04bd19bd23e5a5e3c6651d392f060dc81ad04052ebe48b92588dff1bfc7324a278242289a5d3cb070c792da63328fe895ff193c2f644c79c222bfc26484c696971c2453e88ac96771d84a984ae183062b82579ceff1e192b862ad8ec28c73174c41c87090c7128b6126870294530b1c72b82cc938f3a3c25c8e968fc33a443f0901293170494090910f0605261e92a902e8c1f183c22445c78656171a480d10b06f23a9a2e3c3191f9110be7898c711fd9098e73689c6810f1d9436b407d80fa021c03f93c71d523204131816e810f01f403f93c71fc23aa403e8f1b19021b4c8128263175d01f6043803d19da01f403f8bcb1d52171c21787050e9a1cfc6eb45c7843e3a8a217c42f010e00f4676807d29e6171c69294e4885f2b845d34229934e2402109c68f0d61021e03f8bcb278e3aa40438ca9040a5104570805f0452084ca4583fd085d1e46192830f1e1d10be109875f178e10bc4c5422980fe2f2c9e38ea9010e32a410d807d1fb63f9c78892af1662109c1f587ff0eee08a47298e8b25623e3450392df0a222d34204c9a9026227b2114c44d26b61c14a658408810f01fc9e3807d15c2021c109948b19f24d0c2898986810f01fc076807d010e3f6c7f392af1662109c1f588070f22188c1148e2c8ad71184484856a930f539491d898684533eac8d8822888133f6c7888fdd1f1a10245b44a159e223a2c18c8fc68c1f183c6ab46138c063bf203ec08715c20dac1e4807d00fe184c3afca37149a11e45254663942a546a32ac47915c916061508a2880fb0dac35e83c9010e01fca7d93671c963aa49e385810c261d7c369807f278e3aa401e807d0cc634946769367010e2b843fd87050e8e19541fa8f6d0892133c29847fb967e281440481310ff639923afc08706d60f2403f86130da61d7a309cc470c262fba3afc36b0d7a01fca7d93671c963aa49e385810792021c570861306ae017c42884491952086c0c9948b29be348489d8e0883272bac4d28aed13d21d7c0c9458187921602309c60f0c26348250ac521234127ae7489013065e3fba4f1cb3b006a00c46f949cfa95629324d3cbfd131f399448fc3271d3d214687c89e28fc30cc478b46ff865e3c9225ac21b1a89098e72587e100fd07be18b832d1e5d021e570808706ae01fca7d8e4b01da07bc676803d275a3494465891704c6311c44d8d630dfd07be03f93c7010e084c1ab948b1096247c695416f97f23a52043c07f1c962f2c75493c70fc2021c03f93c71d522f2c72594fb15c207bc676803d224a4eb4a18807d1a4a232c2d38663188e24041b586cd220a0c1c1ef816f26161374288885120162fd485e8a1482df4c2c02f851102de2fd44c741ef810e01fc9e38bcb1c962b845e0836b0daa) (ReplayFast.packedGroup 6 0x1f1413c8235008a0afc03d82590c5a18d40d182a12492090c45485150a261b4c61d8cc505c2158c2aa8591244e1d3c6bd91a129320e942174edd897a54624a1d2731f091f164a181a304f21b4c3e24c7992ba2bb48db8a9a8f8b0b0c3b4862d24e61f14123833f1dc2489c62d47c5a4e64fac28a86cd15ca2d7411a80450ed215542c8870f08023b043e2865e92870f2c316863504f2290416144db898e250a0d1c1a3057e041c26d4a41845a090c16e8c3a89b7068c140835718f23b7449f84db1f3d28967fa8a251e1e0c5c792493f948224fc8db8a1e9dbb31e413c84db846a186c4ae8aeb15da411c54d876309b531e60d182bd051631e4306904a98f341540d183cb06ae203c16e8c790bd64d6c87b8edca0ab068c14583cb0c1a0af413c824305ba31e4825d447209531e6306822d0c6a30ea5fec27906d24faa3a4c235008a16bc954874889db14d48be4315816e02fc01041a3a0be0b0403d81a3017a413411a8315008a0abc27689e5a08e35ea276c2c100f608d40228315055e02f427681a7023a0e248254315a5ce02f416083150da60cec92483738496316a19dd0f7065d0c5611a80450c6a0b0427681c1023e046409d8c0b0a2e1b4c6628c790a19092e19f861883df0c542e38f0e834741340f78b050f66417c160807b046a011415781a304961acc19f8ca116da00540928257071e1d1c92c41a3875a028c096803f244e2bac37b876306764dac2478aef13d2076c0d142af8f661b445ba424b875a1ecc9f1906520a907be826837320be092c0f7833f13ca1864986938083df0b04369835724120abc3598635058201ec9e28081244e134c273811b1e8a050c66e85eb06e221440f7424b85824924125833f0da61b541b582431dc2489c5fe832e8497492431682c100f60d5c90482af016a02ec92c8bfd0bca092c3578ee893cb0d5c9f18cd10b420aba320c32d18e240221b9d05f058201ec4f280b501760dcc826908f2122302c04085170da60da432093eb0a1a3af435950918542417c160904d211e096425b842ea11f0dac369833f1fe90dce82f89e5017602d43168635058201ec1508357249241e492c85e504961abc81e88b10a6e36fc84b8372849718d403d88c3049609043698186849718d403d88c306d61b4c125818693cb417c16089e4a1173c4c7fb8d9f1fde10cc02493f4a0cb492487b8ff2a0bf041c65e4b93a3e2344c2d78b92a0bb13f42585057a08e3442822cf2505e64022312c059068a18920c3c6e1207a061c2b448b1a4924d0c458951d05c520567ff90211b4e20547c94cdd920622a434d4b6996d21c3c34d890311be1c0a5f6cbed19b932f61ab9044926b15942fd42af855e24d24f2d0471fe50abe157854d13c92ec65d88cbca0ab095c1b48252a09b3e7c13c8a369e6b07cc0f581c69ddb3bb413c4ef19e3640841358da69b1b3c7c1799002949f3c7c817826b1b550ece4e683b3149d35de6c68a25062e35dc77882651e69373e6e7842d2175412e5829047208536fe84d8dbf1e9615e4848504983a244442784e139c2613c2433c64710cd197e32f8376966f038c59b405580aa11a2823cd4321f62bb26f0d0db215e10ac6f0504595da43ec76e5043865e388c774504188d2038c427489b98e2226c6da503d8e7e44727c2c3a513d1226e638889a9eef49341574ef995da27a477c8a9a9e8b1cf49154e199c32341a77dca7d120536366c88a251b190fb61f685cd24513ba60f790428a6b06dc0d5820289d71c3c414856909d614d2620c00d1881197e53e865e9dc301ec31a88a90e5536d67a290410636423a34bd33722221a5c9ae4b6980f618d45b44cdd913a0d5236fc4fd0dbd2da6395874719b92bd65b48af4944b0c4c1968db504d6417a405ca25130629044058a1e95eb3b8457d89ed0a862bd2770d1491e9e31c48454ec78dce225a75ecebd28c13b160e791df1c453af665c919486770cec8224e6f99724cfa6c6cd8d1f0a099477d4d779b1a0c5c6bb4e69895a1fac36f4e5186061fac44b4e4f960a15bc65c83029c27074435941ef83de415a19dc33b1f020c4c82e4de98e8a1d343a886c28b2f182c2cb498b93160c126c9c4f90b752d267a78e69032e384a197cba516923ddc1978e6e982706cc609424f837606bc422418f84a229f43738235008a09441278ec714fa004c00a818e981b3ba48598ee1097e3b123bdc62918190e1e30a838704021dea670ca4b19c2291a6c1cd831b26393c7284c519bd231445424de998a237a2750c94108f6292a6f4c96d014a27f251fcde9142128e65218a3f127e28448ba8a389cdb39b419483111d4139b675e830f208d15fe2bf82931cd9357e01a802b1abd40ee4548728a037277c7174aa1812e2a82736c57f1cd9404e08e87409f93144c2094bcf979e3f2404081b30b253e3628b8d7f0a193d4e3b5801f002e3d4c85286bd0dae1a3c68ecd1d0ce93d4e13e866110963f9c7ed8d9d1f1a539ca698f529fe31c34367440d881a145a6aec0c7018a004c6ae4407880e159a7f2c4fd283d3f8e71d842b1a9511ae047846a9fbf007c4ae4fc983824a4204cc09904053f1ea4494869f7b1b9c1df4f5d8e8a17b27adc13b034e00140104f5380562fa2250c4a11bed3d26a448a1c9e774f8c12946af8d4e1abc2dd46a5817e02dc3524f39a70e0f0a524ca4b139a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136a0c7c1870176063c18485132916137e2f193d48613063c05d818d030e350c1b486d30612098468a8331065a0c6c764884d1a3e00ec1de86f686131d3400b863500a6178c03c93d7001e00ec66e830107720cba0c7c0bb031a09cc0c380170c5a18d40c788f506d21b4c289830918ba373a184c05327aa01e42d78dc7001e00ec1848c5a831f02ec0c68273030e005c31686351a8623d41b486d3031e373c6378d27083a33fa0c7c7651a862864029945b00f2003c01d818f09be1c041dc83011c111c06597872a89bf18b431a8b64831f014c31a862d002e23d41e58ed11b721c043618d230a223cd44a3418792861d9405d818d00ea01cc0c3821f09be1d1c3698703058202f405a818e8e07061c4a184df0a261b4c28a887b288253dc3f5927319f22b049138725095a4684aa489ea89bf02ec0c6827304b221ec31a82a10d9a1b4c58d8dce830f250c05d818d00e601d4139876510f61c0c3a386d3030e0b0405e80b50202063e07f872b244e23ac3594187830e02ec43d8943031a186c1b482730e061b4c26f87eb10a231e41c9818e98f33ba4888832e89bf250c05d818d0c6a18b448288f510f609cc38186d3030e01cc03a82590dea0a84a21865911be027c641867d0e4a05ec5988b5d07da41120c3c0bb10f6250c0c6890504e61c0c36987470c6a01cc03a876520f2037499988c3057a0a348ed872b030e214426f47038c6a18b448288f50e0630ec4848bcb017a31e24a1ccbd0a2614545728943134a0dbc5734dcf8e06389a3abc757038d027e3a386590586027c2328dfb030a2cda641c63522421bdc66e4abb802e334407a487b8176014c43d8abb0bc6320a55dc87b0176014c55d8fc91b6b51041558ac127cd2aee43d80bb00a61b4c289851500f24f54007803b0b5e2aec572487b817632f443d94f929be178ca218e930da64f5c2888081158913ae39284eb0ad201ec0c5487b817601f405d8cf70eca017c150835704b20da43698b1b06ee1b9c57589a5112e1d8c8cf887a963701146378c8b17fe32548c68b1a9afb07fc3a58bcb23b6028c1608b7d244e33125b2c72516ca1b0e392807b0e1e1c6436184f927a9359e7f18e3099f31da49c84c7981462df444693c5023e3372458c8b127d52e7e6f08dcf084e10a46f540bba97202ea458d24911610396a9580e501d2104a18bcb9f1e620c5c7be4c599d7e3b642158d6698ab545481748b191624d0c2d191c6986706cc7ad44df89be489c1974bed85f62fb21adc35b179f0bcc0bd439f8332066c6ff409f80f6340404f839e94cf3fcc512d025065a3c6a4f8cc551a01251e6878c5f267e299a293c5271f3d0b8630c889705c2464249fc67f04f1226e44d847f161626bc17589f0913724dc4b182eb1255128e25182e290d33e4c81082651b4d197e458914083470064427418f877a3be205dc1a3031e02ec157c51516e902ee82680bb03460abc1b5876d0a2a0cfc62d922f010206d42c942af846a01140c787b30176068c157865f076e08741258c5b03523bb232fc51515ca02042948b3923410abe0c78b0501760af40d1823f0eda0abc1db821d16da164c0e18c5a855f144c28a92490786197c2c8856f055e331c59c88168a53020462d42af887634b443440bb855e02ec40742af84f202ee05d818f105a08d402282ae817714a40c781a30176226c10f87b3246d226e05d8529031e0d5c1b5833f11360afc63c894691370b0c1408a25127d17ce2f9829e817714a40c781a3054209645e7821f020e0afc05d80bd0f660eb408591a701be095c17b833f0d6636d49138081224230cc25b889a979f14a411a8045031e068c5e7821d18b20afc3d98c7904960cfc0c0867e98f34234a928ff498b314a41ab82c3050231e25e7c259031e2bd615083ad1e263fec2178331096e2bc60408e8c928f1ecc79d4811843a1bce0e691df216114a636986f3034614a43b6851506d60cfc9f7898c8a531bcc0c781a30b1e16448d185150d9a0dac1a2833f0a520b0c5e786b28a530a2c2949525128d14a611a804505160a3416e82db06ee14d410183990a511bce11a8045031e20b415781a3047e1db40c782a11022145437993ef0102263475e8e6f098e2bd2379c1a3047e1db411a8045031e1b3441c8515057e0a2c16e88971a4226347668b050de5263604086b29023068c11f876d048209640c782a10a2a144c2c891a310220b0c5e78b05131a142425691a115f60e9c217498d9c9e1aca408c235008a0a2c16e82db112e1acc04081ab0f85203680090090976400a2b1c58f18b1063e0d18563031e1c9439083bd0a2a02044068f9f16ba28ea406c36b0a4f0cfc62d418f8ac6068c3168635101e49cc36686d30a2a144c1b5807b067e149c0c7865f96ba2b92293ca070792145403d898d19f21d1c170903d0d3615542c8874e831f450411a804524e61da42c8870f031e37446be81f30a4e119432f47c5a49210047c1456383461da431686350c360d5c2b1839305820af439287210e220ef413c8a7d046a1f14083895d15da204454d47c584f208d4022822b0726492428a8c3b0c86041c5ae895f15e2203457c456383461f142b186d31dc13b7676e95109dc349cc13c876920964e44770872b19a251941239055a4361aca825d27304f208d402287690b221c3c53e83691dda306498693e28ac7) (ReplayFast.packedGroup 6 0x1b6c56d469b8d3622821d8c3b112d9125e68c84968bdb0ddc2f684049907409c25f90328917122c60e4c798c5a30ea133c2671dbd31b635387090e2a3bea2bcd0bf1bb63dcc2bc90d4983718b438c8cea96c70f2463641f796c6339a0fac1f503ed2aee9f18aba945b196c5164b4592ea2d122adc73b183512862ad84a0896b02f425a4c5798ae40fa0fdc1f303f51fa64ba87e88b2f18442cb492f845e24ba63ac22d1a61235e00b801f11ad2d5e2d78d3683db07b45ab4c3f81fe30fa460c0b3118120961e4882498db1d9c7964c5181fe323a45fc03f117d07de0f381f696ab02545aa479d86c61e7260dc74720d12f2e3b290ca974b3e6c33a492186be24823bdc3c70ef5113e22785a723e12a2e7a886f71e4d2566705935c819b03347f9495192b225444ab847715152e4e269905c819b033471b4b8d91f207325b4cc4102fe513a5b2c13d027600821cfc39f192d274610e859e872f0e5c4e84b598c1a4fa49624b2fa49a26521c3c38706ed026604c8d2d109d2c6e6288e3695eb148c7cc4125860a0c0c09291e08b2f0b7c9ba40998b2e02644274af3847e48fa505c5af0d824fb2178c2f11fe527c69018d3c93cf1cf46f4448b8062122a191c9e71e6e0c8c1938f4a93d720a40a149e79e6e394c79e49c3a1ee13d24a3ce6d1d5d06161828185060524d60a8840291e3289c180489b9aee36421fbc5d507ee24d241fc425217d20b675b8f4f066242821a1c30307920d0c41c47078f8e119432c84168cc717543314701866235d204fc01d0baa0fcc28a809f13c91b0e87983c28cc714541f9464186d209e416e940e83ab33f4687842d03a916a6823832e8a4739ec1988eee89d7365471280f31f650e7e1cf8e48898749dc00e44a3a04e3a642619032862f0c5c817444f9a26060c5c9442f9b6236ac25d8da8831b1bdc0c6440b8482233218bcdab1e3e15e4806418d827e0f0c08d8b8c8177369c78d900b08164082055c44f2115027e685801c80b732842d78ce8803b02ec03e86d3013e128c02d82a1062e0b0415e842f003a0edca218191179603b412c83690a462b3c0558302803b016ca45801d062e0f0c21782bd05820e4c05d809f04e6016c02f835706d213ac0e885a90a2a063427845a9a34220fa275cea904b20a8466383910e8e1c14a868700885f027c18b82c1278e02ec03a805b003a10bc8ed81c301b216a436a86cd272213aa2d4c13b105a2192275d3af296d10be04f831705823aa415e80bb00ea096402d801d0786020437b8391096e1cec3a38ced0e0a2144275431780b610bc03d80bb013e01d412c82a10b5202f48ed88cb1e6a047409d811f1fea445418b8ae5097e41122d4c259003a2bd20c6c537212e1c1a04fc3690176016c150809f031a0edca4585a904b22c6c4a3418d80b60634217c8f11099063605d805b003a0a840c68703160a0d6e18286b2831b096401d8703028a12dc21786c3031a19042ee81a31e29027e05d825900b600741508f3f013e0af4a4582591e7e027c139835b1e7e35ec1c9805f06ae226c3838515107e546c331856e813f522c1d6809e8a472bcc67e8d05015a4ed443888730f1e1f043348c1b0a45251e99e8943836a06a42be409f96b2027a2d4c7030602316a251c0bb04e6128c15e82e320f2013499e80e104b2016c15082e50e01128e05d82730b5200e415f84a320f21c0a2d4c0bb04e64ccc02d801d05860a2c2d4927d06d21c0c1808ee90d6643dc01d8c6c91e309841968d148b530a04139933306ae250c06e8c4713ce21342d4836911e2251c3598e131af2145a4a3d33710a23ba2478c3570a6e23c24a1cf3f06d21c0c43dc3010d651c0e00790d88e03522c1ad46c39e2e31c47fe41a38b8646b20c6d00518e23c8202dc01d00b6181ca23805b031a007405d94f92886178c9eb84df06ae144c28886c280b7007402d81a30175016e0c680bb00a60074380851327aa168c02d44eb854213aa380c0bb031a014c00e83570f664f5c20a84170a22510c361c0810ae2131c5058ae518ea1a2c2b88c5e89d73ffc6b28f1a831b02ec02980790076003c0c6801d0f662c1420b86d306d2144c182818689b70f1c1804309851a128a02dc7b32792016a0d1c0530f662dd40c7c511082d061e8238d0e814f47348e1409f875a10ba00ec187031e0c2436982611a2a007467c8725013d007605d818d030e0c240c780a704c21b4c68a831b06d201cc3aa87470e7e1d3400e90f90346347c16087250772074499b93c709e23e320d1cd15013f0cb4426401d831a0da4369807300ea09cc31a873f0e9a510c06f865908ca007404f82c1016a04041b8807b207a23ac2908b68813f18d404f87250772270c180933f0345027e32e807b013d0c260c780bb031a01cc03a80a70eaa1d340c3805f06ae178ca7c84df27ae447ca2186d306d2144c288801d09d6131c4da8abf163e49bc58e40a7831e18d405d86cd0da60634139807500e6029c6da8fc90bda373c93983091795029e05d818d031e01d413986d30d9a18d405385ed1b9e07fc5e591db0613028c5be801d9906007410640a78da6063c0c38d7d017606341398ba906d201d436986cd0eca18b431a83571a421b0c6918e270dce1b9405385111d2627c49f382c2814f186c28b840d0dbe141487c80a7017a22fc7bb8ba4814f3aa45ad83e3014e)) (q (ReplayFast.packedGroup 6 0xffc3c94be180e601f25ebc07d020d2e6603e810a96df007431e467f891e19fa100d10b120208041804b5786020c0c00c8e06959b51046864ac786c20d8c4c24ab98fe645ca559c3630f592a0e10c8a8287370e6c28b446d803e2cfc1af8ab908da2aca55cc01f167e0d7c5668ac715712d0635d8be0960b2f5c5fa4ab78e4a33e251ecd3f00f9276610f8d52927f33b4040493d8e7e276240bc3c30ade205c3118cc6923300bc87f48898052458202ad3eb00aa095a23bcaed12ba11dc571482b875624823f5c63300391ec6029933c868f3f4c6cd826b1e1d09461a382508eeb38346a5826b1c7514fe5218a3b0a7e28f233fd0a7153115a602c8ccc866f428c08180dd0f01089e6958a12831b37948034155a6661974720411b820e055408d8369003e063410d80bd034e46142de893e831b00fc3d28dc70191046e08381550236069c05e803f04364614113818d06d24f640858ca9066e336c2b44227823605540df8106831b041c08d821b06d241847718d86823705543ba8107031a19fc913818d0f4a00fc0648081278a144408d811f0a2a146c15082c504f21904503870519ba2e620c6c7a5007e032437b80810a2a0da400f82bb04f222c40c687650ab20dc44288d10831b107c3d2803f0192372c15d82a1278a047c37b80ed0786063464b8aeb06da4e1c8bd8b41044d1dd60aa873389ca0202378c06d23d232c21cdc0dd17520e6c5a246eb927a401a361c21f2951185630a829a8cff489c39746198abe1cba2b4c27921d24d0c20f8a7088bb36cc53843738eca1ca47638cbe865f27fc23c89fc82ab055408341a587ba1dd20aac155065e02f410d8279261a41841b983690eca069412d92e7112e316a1b9c3bb06e50d6e4159124865f007c0aa80bd0c7a086c13c906102160cbc1ad8d8727d607ec2d185ad21d22fbc91e841f2a3e02aa1adc32f04f20cfc359432f82aa086c8308279003e02f431e81c506d22ff433f923d083e316c59c84c709e22b920d2d2bb1d7232fa0aac15506d20cbc0d293651722117413c876506b6415460c435b84f2007c1218a451cf20d6a22ecb91261a0104064809323c221ea197c369065e09e40aa81a5077e1b9c3b28a7d1b9e007c1df86e71a421b3413c876514fa08ac1b4835717222dbc65086570b4e39e45b08b570a6e52e464f432f82aa06941df86e7261a550c0498279294a3482170c093260d06960d2827902aa007c3b282e1065e00741628cbf148a1b8c12186e705e90cbe6e3872f09ba15a2170c76506d24c3413c821f2346373c76085ad1b8e1b9ca3a41a584f2055400f82bb0772316c12591a324b219744288d7a82ab06940aa8ab726ca2e441b486d5060a0c0426d86eb261a19041c741a584f22adc59c833f2556055400f80ed0daa06941708619183e0cbc22e801d083e21441d6844d1d5a43f47f68d5f0e65117600f88511eda4e1c1b842e184f2007c06e824305c20b1400e8b0511110b8613c8241067e19041458896834b4c3410f85152346164c170856f0de23b020aac3c5156e09e419f8acf16724f64986839301460d5c00f86d50d9a348453e8dcf0d86307ca07850d002a32843f583710f62117429b84dd083e05544f49097034a26b2361c3c3016a0aec00f92490cae4bac48c86c317ba214462f4ab7803e2adc6e3863c956f2adc3594b999986107c1d64ab781da36241e283c305424c3415d836d173209e4663839122f608ac12282470e7622dc3778b3d0bb24b7c267856f27222ada6c4c3c505424c3415d80b504f20f0c36a86cd06da331c1c8860f1b124fac6f0821f0a2a51526f0c0ed192e2ade5ee8ab69b9f087c8d18d869b8f007c0ec801c9b6b175400e4db3950a11e45434d5180165542247c761091d353e6a7850f1aa1026e1a0809a97472e8c0af809b8136080a6d4c50f28c1364e00f8e4a8cff168c2ec91470cfd36263a384f724b12dbe1df9365078a1b9c60c4ab799fa2dbc1134a33803e21424d5c5011b11266e39392051465055655b89ab02aa266a2b4cf910ad1361e986893e880f4d3420347298e7e1d1c3944c25a6ea30943c04a5f94be285a6bec9fb1ff134a67538d29054535de27c8416948b01ec2ec903a9443288452290591495306e38f8c1a914b22948a14d3da0ce41ac25f90629a6f31841c4409d813a111a698c7271f7a1cba1c2d4891525026e04d83851c0e375a4f3c9e70a191f1607287c49a4f3e745384b0f9b3e3e3c0238fed1b3e2c3c7fb49d38746274a07ad3d51d2616c407a4b85a9120432489cb851225323e00f919d10a118e63a2873b0c711ec69c387b096df17142e085bf1f0d089e1138d308ddb4e1c8ee829d0dda14b2113cc8f1a4e17745b78f331e123e041138f6e9a633dfc871831b20b5349e8278f6706364322563c46f158d33061ef8cc114b51f7e3ef83cc94cb03bc5324d1f8e523d7481d4d19a55e3c542e290049a2b41c47904d1396b20a8a189c3131d1133fe11f93328e0335643808db099d70eac95f4ba1977222822e3ce8d0b8e3c4a26dc4db174133a67e8831d2065304e063803f182533765ee8cbd921614ba362c8391b2512e626284b92059117e362845e992f3bfc1e14c8f9b0e379c18d8db284d3408478d82691fc12b6e3198721013d25b648488f508bd228601f8144815f29f412b40a7810a029c05746dd8dba) (q (ReplayFast.packedGroup 6 0x177c014823d0a9e1ee2352c30d1fad1a5e0638e2e8397072c31793a904f209fc892800b0ece007c00b867900c23274353940f067e22d20e5c6290c5e1a5c1ab86a50aca157c29b81cb0c66007c5f2865107e22c6a352c1cb0ece0964352888d0cf1226e50c8278911b007c330865116be223428a83f0911b3ffc71b902117d63e4a352c88d06ae18bc31487670c66007c11a827317ca190c327865329721a941c9895d18d62a6a446c6290c5e1a5a422c6790ca22d7a34bc01f002e23d435592408ce70d8c4d241cb8c66072c339801f018e15946f88c168397007c31980c70aca18bc3148767002e1a5c32786510d5e1a940df81ad037249cc6f883f10396343a34bc01f0c66031c00b87670aca1a5c5d2444b8e06112a35fc6bf1b311a9600f80170d5e1a9234bcdf103c637d21a8c1cf13a90c8e0fc83511d49078e06384e10646078c93993170c79078e191803f018a138434d9053037e139c0f192e7207a559c1f886971cf2410a34bc4e109ce40f4973876720263ba20f1c323007e031404a869b182607e482981bf09ce2f9c31e81e307e21a5c61f90428d2f1a6c60981f9007e031404a83230c7a078c1f881b3037e139c35e9241108a3ba2191c03f018a286404a84e10d36304c0fc9053036606fc27384e506464c5c0f183f11dd21a5c42283491ea50c8e27381bf007e414c34d8c130646143c0af90470d2e3ba2191c51509ce06fc8238323037e339c0d9869b034e304c0fc87c3007e031404a87070826139ca838a1909ca21141a28369083e226c51c48698ed63ca240ac1c10e5d1d5643488148e871d143a686ce8d37028c896888d1c962ffc5a78c948ce7007c7258045046a1d2c3aa87430ea200fc3398e53199209e499e805319ce4b8c34d4e539c964e92727cd871ea5392e72583c91096392c1ec8c689c971b4c993804499eb33d414f4e499e3e38e415990309a7f13949854d17a8b601446c34c4f81ba2e620e3cc4f1ec2071a16fc2df058d321e04b8cec81fb03f45254c81874e2bba61fc1810d2e0e225c5c4630b2e11925a5c11b04fd27865b991e0912704c49a9485f885a39c239ecd2d154109463a2873d14fa0942422c73101260d0434b479fa5ee224a137c06904221d842f8826f0f25181e1d2839513c117d638f8c87155e181c2e985f50d9d093e673824f018d1e3e503935b00a91bfe8208d068d4b17d4395863e8beb182468b44eb850613aa219c5f50f7101de2e2826b0866109403b45fb8d7a021a2a8c78f229d1036503914311610b2e139807c83eb146c026800b03ea06cc2be427d994e135c3dc85990be9093602985111d2601e20c2d051170e1bfa070c185049a09f405e80e1017649cc575895d0a9a1e7c576427d817e02f407083f729a64b54836424d830a02f407080bb24e61e7c823907c830b02ec038417f803e2c7a070c0bb077a1d9484383bd049a1a8c35480e10b5a1b8c0c2934d0176212c2a889a12a0a0d8c1ca89a281c302ec126884b01c21a8c1de95090eca51fc2a889a124e62e3c0bf87470dce1c2c18182cb017a45ec17a827d196e1f1c8c7836305e2268a13ec24d109602ec07083bd2a1205fc373870b059602f4939876528fe45ec351874b0d5201ec2dd8b97114206cc0d38119108a1034692417f849a1d9405d83bd0e5a14dc03d86a90d4616ec53e884b0aa226849398b8f04fa017c0bf80a3017a217c1b1892c82ff09343b283bd00f61aa435185bb14fa212c13e80bb2a1217ec0bf8c411f4a28622fdc24d0eca02ec1de82c900f61aa435185bb14fa212c13e80e1053e4d340c0910928663e9438140e18d461aa43b283bd00f62324070910305921c2c147896c81c31a8c35488c901c20ef403d88c30eca51fc5c585fb0b76090c61f827c8bf71b8c956424d81760ef4a8480bb077a01ec3b286bd0dae1aa43518b4b0dce1b8c38588a90d4a09342fd8c411c462af405f82ca8d4b1af43529107247517ee1de94750bf52d2e3b286bd0dae1a8c35480bb28fe0f241de807b24e60ddc46f8d09114a3f9469f462d80fa0f8e66e94d3232d02ee1f1863301760fdc00e862d0c6a0ef403d8b4b10790f8e3198c8101760fdc00e83bd00f6239c60d83e29c832144a219046990301f405d4b4b8eca2d2c66b40bba4e618cc703904707ee00743168635077a01ec150876511ea335c6848709115a13cc64084f90175381e05e810687ef0fdc72080710bae138c7034e41877a0b341de95072569389e3948f06895712ac1ea43f787ee49da709c31f1e3500d67ff90231d2a405401a8f6487ef37c41fb4e07817e449a6ffc96708f62c726fdc72f03820b323cfc79f077a01ec394864d0c9e24226f5c07f1ea50b2e0e782cb18820a7a6f4c9271b39379e03289409bcb1b9c90b4de187e60fd42d18ef69b6f313c6db496992ce25a41b7892c95b30e5456c4dcf850a09fc51b4db79ed20722641c9ab0405203640684b9190536263818e589b0f09dc03e4d5f80f636dc8834d3f86a62fca017c02f27ba2462695c02f0052352a676cf2b0b2e0dda66ec25900fa0a1266dc7430e961caa666c8e700f9330e0e89387267d001e1ee800699631974898840105cd072e2b28e8103960eec8ca4c978ca6475a589c67b1625306611a8ba897df0d9c926479386ce0f520c9c21f29d6064ca6943ff82a2534206ac0d523aa) (ReplayFast.packedGroup 6 0x31bc64580450a9e2d4a1e3c3c706ae011464585df18de170c1e483d917fe00dc12f8b7d1712315c11e83cb0f7e1ee433088050eee1f6421985f918ba1b4c64a8acd0af629945978331065a053c33f443399160f645be8c57008a2ffc12f8c6f05e631743d88bff17760cc43698c94878f0a845be83c7003a19841e5c0451916177c63785c317fe097c2198668878f32446378b890542322c2e18045078e0f2c5ff82c7059a097c3348d010f7631ec43c802f27563bd21ecc045046a09e41ec4b7d81462fb2423cbbb108e333c64a833117fd211e633831917fd1a6e5be869b108e2ffc1938bac97ef170c9a847d98b861f62423c84717db1a6c5be4bc3803e37aa5d1c22b1166194c50591869737174c45986ce971b1d849dd4b3781b201f461488648e5709645c645f386d21d942f9872b244e0612395c72b19b640f43738b368be71d941b485f30aca336c81e8b37912e3fd2232cb3708c919c60238670971b551c033806912592c6e94180c2961f10a45724265885609945f44ac99b222c3a378c42500921bc2495cc59294e3164216892a951b011c132940486f7214493994988243007c180837b1ca204846544a419fb2179c7898b81064a38a474642d98c8e0b620f8c1f103d207e4513834123c20c020fac1f5267928f634d8ca28e93086c3a449eb989e48da4f0c07b13c107fe0ff8c8683fb010c0fe41f58d3607d23c9c5c328991d4610887928ad31d442b4497d8d36304a35fc22b18d916e62dc86be8ee31a6c3b845838d36160a25ac76909691d2e1b4807c8ab71d2c2ad490985822f0a47dc6311b6905f600f817c91f3302c7c640ab99de02aa460ceed04fd1906320827e8c4b0f24312484980f62fb2410c03f1865204e5fe827e8aff01ec2bf480f843623ea3a4c22b11811cd603d8b8c868716cc1a146f3a7d61d220f7c39303dd1afe2d786be8d3f01ec81d45f78ba617da2f9c6e70aca0eec424459f921254da2b3c6ab2a6d12d6372945e895302f41de84a5803e0b340be82c288e7129428b429b95420a6a1cdc651066f007c1f842ff9b522e6a0dec11b06d505f60de817d043e0bfc31e817d043e06f462781bd02fa0cdc06e83cb1b322d2c623839781264a9a19bc17d043e06f417fc2bf2369095628180e482fb06f46cc817d066e12d417f881301262a3451e86e7072e0e6c2d194b926ca203c16e8e8304a90e6e19b8d99096a126a1cbc3cb1b322d2a17fcd99037a0cdc25a817d05fe0a549978a33072e0efc7f942ff820e05f40de897d17ae3aa419b80dd0796366430d82ff0b4617541cd865d26b633fc999878f19624f5c28189ea87373264a458ae315da11cc57542ff97ae08b40838865096a054c03980751d5203741e5860d11ea159c5208df505fe12a41cd45678dce0f2c32e8b1b1a461a7c41044b58c1a08b431a88f51b8e021a19bcd990c1a18f415e94fd003a179a0dec1bd066e18f21f2d2271ea10cde75c8bd71d720cdc9558ea9057a05f46cc860d07ca1e9437b829f195e0e321f2cd99066e0af47a84337837a1834106cdb50c6d06f675c8107041a0af40de8d9929e60074146cf45010d0836146860d053606f46cc92c50dce00640be8cc5263a083462d41bd82fa06f491387251b320a3403e833704e63d4219bc07d06d2361a146ceb9020d06f60de822d051a137400e8c1a851b06f493b801d045a306a0dec60d053600643928c3916b105f6306821b02fa02ec0de8eb916f20a6c96295330776477c2708c40837b05f405d8bf7037a0a3438785651d060374939821b05ba2e8c28b428d837a05f405d8bf7043636641f287110776204c741833700fa0da448b41bd82fa037405d8bf70436366430681bd051a0f941dd88f106d6212c8ee81531b6e003462084e525c61cd21f2c0dd02fa02ec10d8d990c1a08b49b4903d10262304174428d851a086c116881311820eec81e8ba8851b037405d8bf70436183411694d926d2333403a80731d86322428887a6837b03740be80bb17ee49cc10d8d99045a1c942b2828d169601d403988e70a2e080c47d88ab16d206f2146c17d017639e439280dd17ee0a3440980b915924e847e191ee851b01f47b1417da6920f9431e80dd0796086c11682bf28520a3403e8865073205f21f2ceb9096a0f9408344b58c1a2de475c934925190f9625a8eb90436366430683fb07ca4d24379858f0c6e18f46da8d6b00a23ca21f2ceb90436183428b85f30ace0f9406c810887cb08b425a88f900fa3ae410d860d1822219414f859f023a0f9225ac60d001a00ec3eb84b5053d17ce10d801301b605742f94567a6923ae410d860d0ace1bca6ccc60d0ba618dc306822d12121c543848e4b14fa3664a798d6a9c97174c24d82bf020d37d606e8b449b33174c24d4d6b803a361a66bc76512da335a6b0c575003914ee577853b15d1332646f82aa987f381421394a2986303744644c178f4a24ba5f5c211074a53b43e64ba59be200724d7cdad01e640824d6c5d5186124ae6b584271ac119664d6892b08fe26ba231c659055601fc32c8463174a17ac13b4be58ec21d7459a4ba58cb2118c15585af0f621b4c03e870306d229761828c5a814329c452e80a1150928ae1668a2b058d2d3e7cf827914212c6e99985eb26b528e621684d6916b03cc4ae44d78b8a199489a84d6911b096403e454f84ca)))) (q (q (ReplayFast.packedGroup 6 0x343a546d27d153d16de06e8ba90b6e0b8a474c07300ea44fa25ec8e913890bbe1778e8882071e9c01d803f020512ee2e5926921fd128e25184bd1d2e12ec74f469b84861a6a4cdc01704f20fa44cd437586323f5a0bbc17706e910966ce8fe7084a3f72513ca271e55132619f8ace897b128c25e84c9205929e668284211a1d10be2178daa837b2eac6028bf4808b01140de41f1808a07c2532c0451735048602281208e8701143a14a53808a4bfa0a3c045028d1cf6022873c947301145a54943808a250a127c045049d289e0228aa09447011467645f5808a17d24ebc0451abd046e022811a86e701141b949cf808a35da04dc045013505560228154935701146124965808a26aa47fc045218923e60228e6891e301145b048d9808a23c2362c0450d89235e0228d5c8bdb01142f648c1808a31e204cc04501310e1e0228386917f01147974757808a1d5a410c045104113b602284ec8ac701142b146df808a1b7a29ac0450a6922f60229012915f01147f848ab808a23e2452c0451ba11fee02287fa912f01146eb460f808a183a442c045144d05d60228174901f01144074639808a18e243bc045178121ce0228ba690e3011469146d1808a1b42437c045184521ae0228d8090a301147814847808a322241cc0451afd20be0228ec09053011469a4801808a30ea02cc04500b107de02281f68fbb011445f47d9808a2c42002c045000913e602284f88fa7011445746cf808a1b3a3e5c045112d1f0e02288388f6b011441447b1808a1f0a3d3c0450f4d1e0602287808f470114632474f808a1d3a3a0c0450e811cc602287308d2701143494691808a1a423cfc04524d91e560228ca88f1301146244649808a1922300c0450c01048e02281228afb01142be4499808a12623c1c04511550f4602283d0873301141cc4377808a0dda101c04504051dce23f94888eb701146414739809201ba1d7c3af02723a32378c20f24c91ab609292088d3755345a24699808a2c1a342ca7907091a0e1088b708cff45048e08704878f1d741e34669946e25045288a4a85633c841589034866f0cdc4284621947a01f2103c2071ce9187e3d2829c8613003418445e1a87a3b2a2e2c1db15e116de00f865d20ee09da2bdc0452a8218c44ba8dd50ca61dac1bb828b1c16090c8cd454f808a3482277c6a90d4630c20f6c0dd12ea07b226cc35913390c2600c8308892711f423789648817102c47f44038a2222920edc191026222f44da419d8262100ca9881db00be45ac0ce44898c3619d2242c1510ec6100a228c00f05f22af21a8cea70d5a0d42217c5371b6210bc26484c51ab213646d044478cea43da21cc25900fa3e7a219d35b16d62e2a20cca3925ae329a1edc5c90f96221212fc25f0bc200dc5fb43218cca2fea153c2a70f690a6e022829a86170c7c18583211ccd07b614582e705c609043a381ed09260e3a1ecc6331c4d0f2e03f94b8856f083c3d19344852f3acc53f422b85160e240f9879e83db0a2c1614027939e28da011c2a1004638442d680dd01b603fc06c81eb03e6028c1e580271e363c8c790866503da30ac11589eb28ee07ea115c0ff003e309a0f6c0d901ba036c15083cb0502037c00f839308320adc13c87d31446525452940278542008c70885a50b5a037406c8297045a03fc06f81f903d607cc01381ed21e2505c02088011196139426782b102560de4677402780da088c06c80dd01fe036c1508023079638442ff8b6b052e0a0400080df003e03b40138daf1b5a369c6d282b10cca0f6c6cf83790832366c13c8d8f1446294c2ef87951ab61144435887110de1f74431882f10f21a1434184890c3e1d6c39c406d8b96171481a4027808a0a840118e110b5a03fc06e81eb03e608ac2198027008e0f647cb4027804608ac21990230052036406e80ff01b60a841e580ed00da009c3c1443381ba0a8406c829701fe03b415884331fe60de420c8fcd1f262a3418c8d111ffe3a540df84ef010110ce33280d901ba036c15083cb003e309c20cc0451c2216b406e81eb03e60f6646089ea8457036406e80ff01b60a8401183cb1c2216b414b80df206a40841588ff706f208ac0248047201e3e5456e84188797096421c8f9e84573f4c07685b715ae0c6c80281bf010213bc81b40278ee600a415080231c2216b406e8b6b01be03b4135806d0f1221cc013901917a6505c808402784d619942ca402381fe037c06e81eb01da034ca608023294610b401389eb228216b45df8049045600a4135869900da19943c1877317a6460c80c422b81fe530401180dd004e45045df81eb13d616b406994a3085a037c06c80ed1e463bf43328485088e3c62013c0ff2982034ca51842d004643a400f80ed1f3e2f4411285df008e08ac7918efd0b6e19942df8bc90c06381446c88d713ae21ac02088631196009c73284cd023e3c3c3438f1c8457011c2ef80ed00521714036878910e617e2011c04521d20364150862104b2036c07f80df01ba07e40f980ed04f209fc5a5822b004642ac1e5921d183e53721e5d4c101a62efc0249395294610b468c90831c09008e02290e901fe5304a518259054203740fc81eb03e603b478183cb004601045df8d190de10f2e13f8279183e31821e4c13912e50f1e43b8c9a808b211c89683c718d21a6c0518045078e08d45ff8c571b0e) (ReplayFast.packedGroup 6 0x28f4473878303ae1c1c2ae8529a2f60dc42d693d48a4349cc51944eb8212037c51944438e420ef41dd8e79058249cc82342c19a223c6c7118d4880ef13ac03b409d9bfe2b9203bc60b0ca2110c04e85212836004c8c18623003e0b044d68a190ca2007c03b8bab07e2386c1e242c18ca2506c009860b08860274290800d054218c48928077003e286203bc65116be37243278653003e198403b83f11c36154c160827904fe095c19f88168583094c16040779e36408480580771b4d127e3298a0b29d23d4a04ec6510c16027400f80170c9e1d1c221853117aa16dc31888ed274e16e424f8517262e14a22dbc60b0ca2460c311801f135a2d7c5388bab078a4c5c1f844eb8c16007c00b86330c5e1c942db86510ca6193c45984432836188c04e91831c324e9c3779167001a449c5af8a7112ba2a6c5688a1909d516de317860b003e005c2b8c8f510e115be2e98eb08a972bac2a4c54913d115162a28b0913de152c57b45458a8a2ddc57d438b9b2228da141c38b0506174c3b5801f002e37c4a8080610d1e4c7c5d18bc287171b4c141cdf105050afe0f18ba085070afc3b5801f0f36540448b865305060da41c58f4104f10e2e67380ae85071daca8088450ca6245c3cd828305820bde19f9150858310e451b4283803e540403f876b057e211432988570f364a841608439169e287c17b828314620e2c1c8890903ce4b1c479875485ef19847db8faf1f12365477e8d9704c90b0615f95010ca6007c67391c0857f1dac00f80170c5618c447a86d7003e18c41608633057e37c4150876b06ae54043cd92a12472193c42282f708223e8c9a188130a2610e41cd909485ef0bdc00b856f015654944ac83ac8adf0b2c66f8fad26ba54920aec80d15c9050608f803f246205040d381b32156232c0ae820289df155c0c1821d039112f60e7910723f6279a257c8271095098e03e821b04c5129e18087db060511b633b915a871b107c5a38dd2870b524c98c84ae86b31cec74242e383c21bc214ac64308d1071e00e82cc82ff2c8c92d4069803e0a540348999155a08441b38e570fe61fdc3d0885d153a29641ff8aab0a262aa2034c2e3038e01a432e92492262323420086e51d0501a60e3806900fa0a540bf91a3066d05fe06e8107014650a40bf8359135225ec4e085f1074a301a1acc76106ce1d443f987f70fea1e843d5888306b20e9485442e3838e01f414a801f05c64a0c58f89b50ec21d443fa8883161a24ec572435993da24ec50142e380d203740e3807d285202042b8868b05c63a644e2813114110b8e34589b5052a0d9c0774295838e291a034c1c700d2291a138c64508de4a1a118c2311d0d098e083801f0c7a0866011810a83db00842538bde80d3007c58f826303da0d8403441ed843208444e24069936a2b94a4687f30f9207b403485f1046209c2131c01f038e098c4cc8aad153a08441b3807d291a4a0c3fa8aa7110624ea131c21f189d07b60e38a17003e2a543b089930ea21fdc42e87f30f4208441b38a7307fe296454785131525071e54f81ed04c6071a13ac56b2989098e2b793b704c633fc11f8ba916be2b92131c6d300be098c00f8295074609d455a8921135109d69db8274852b2a544c98a630422443472b42758d1a3f82131c35706b208fc2db41c783da2a7c00d8263071a071c13a8357052a0d6213ac0dd04ea4ccc1718a3302fa2fd41c24275820e007c1658fe11fce28cc924817d176a3fa43328a94838f006c54f81ed097a098c0e3838d09de08fc08d8749003e4d0c13a8fe11b3a3f7421194be84eb11b413a474986b244c473e8fe11b3a2c3c7ed44ef823616da25ec01b153e07b41c681c701ba01cc03a8101028e12f49998ba9218228cc4758d0e897b040425e80dd038e01d40a382cb09de2194442835909a913be48b8dfc871b071c06e8c4723460e3427782cb0e92119c64c92b520de2b923a4c21f11fe219444284d489df468c06e8c47175244dc8608c51254e0f1225ec0dd047e2ea4860874d11d10e360e38357234601d406e8c47122e2f6a1acc36306b2267a14acaf30a2d09d6a4484bc838f09d410d80dd038e44dc8da41c7838e09d410d80dd048246d440783c124e6145a0e3c27504360374081829517520b8c32b81c6852b09d4131821b01ba08fc46c810320c20b2c4a342759472086c06e810304ea0b2c114427584360374171827506f2040c62d427581ba0b8c14a8ba90e8e060410d838d110a219408d827484c70e4c13184ef0fd1098ea90826307262b2c3a487e987460e9c54b4749843603743a4934d1eae22144324263874a0e8c4ea41ed953e07b413144ef81ba2ea4171817d0e510c266de880083db0e4c0f68ad884c72a7c06e91db153e0c24120824301ba007c00d87e900ea0b2c277826302fa0b9c5ba891684c7037400f94850042098c1e1928b051622b4080948284c7020400f8e8d2a0a098a277c0dd09de021c35b88c912064c2c2ec48ada5160a2c32b8917115a0b1a3f4ca390adf1b4c13f4309953e006c546827901020374171828b02fa2ea432d87470fd20c242cf83c31d1a15ae0ed89f686130c24432807500e60374171817d1752196c3a387e9266615ac10f862302462fe42b79481179515ae9998a33061221945d4865b1f4601d404080dd05c60a2c3f48517277235e45a084a70ad6)) (q (ReplayFast.packedGroup 6 0xa648858ad314ed02161dd8393004649cc99790f717ea29da023c035004649cc0238085077606d40d4871b0e22080c0718369266e09e4417955d20ad021601a808504f200d40119273267a2e5c0e585f3208e2892071c04f2679021601a8d0b00461fac023927306d2038c04285a70c5e44448238ee881c73d1435d8565036e06ac5cb87b0810b1d9490a801724e61f0c31d82bf039655745cb851727d6095ca0785af0f6a12f2023cd0b008d00be5d590251e3638dc80a85cf005d011e01187eb03f249cc4be80470c521d9c0fc81eb193a19e414d865116be0fc45d58a70808f49cc011904703f21fac4be80470386299a023c0230886440a01ac023006a011c0c081f912fa04ec0238d0b006a04ec0c0807d02a60d9401192730322372c47180e301d21f5c4938d4b1b2a02146d083cb091506060c081530276011c01a802306d61af411281a510e207fa112c36b00fa14d41a0833a83ff01f466286e10dce388c19d41a5844a40f20c0c153006a0d94011803502a601f46f44153827600d402381a503fe06041dd81bf036a06a438d871110e222f414682030a0e0a940a98bb306961cf2152d1b105ce2294786428d83020eec0ff804702761c6c45e81bf034a00d40fc8097095e46c204bc09702a506060ff81a5027600d4023802303020a340fc897d03f20a8c881860d012e4dd438c815305b64d3408e923b09b506060d381811a510a36023803500460a3401f81b303c61e9a146c1a5008e07fc09d82a5036e0a32152c1cd0732080ca27870f0e321ed45cb8b1283ff1d3404381a5806a011c0d2874d0e7e1d1c0ff83bb037e06d40e181a9044a07e4152859703f21d3403e836b06aa047471191950cfa448c37a8d6321ea203459894b907d90a962b988a4844b011c0d481b504060dac1a28357004649cc21c866883ff06941ab813b008e008c939903d0a6e37b41e58c9e834b04ec01a80470046005c1b586bd0eca3a0c43887b50dce22f40d28b630506440c51a8d12834b011c1b5813b0d7a21c40119273034a06cc8238bcc834b04ec1b586bd0f6a1d943e18871006a011c01182bf26d20a8a09dc035008e02e40d28225036a070c626813b22160dac7418765144e0d140ff413b808e08940e18c4d034a01f401a8023054a04ec1b58e830ab60cee4938c76854b08941c9807d006a008c93982a5142e2a4c4a9934f0fde1f941ec8c7700c6264a152c04700fa08940e18035085e008c4934225806a011c05c8ea7004649cc65f867715a6299a0d2c765034a00d41b28047034a49cc31684e51245069602380b9158e2ed2023c765070206141dd8035004649cc1e68047034a4b1475a82250cba020c6bd42258e223a0a0d2c1a5008e0e040c28035189a1c9c1fb81fe834b011c1e683e107020cec0c283bb006a008c93987250e260694a018e82834b260475d8bf4808f0f341f083810676345403e818506760a948918335077643b462d83f70662148c8ca8e0d1dfa35d411285df1e3a021402381a526950f861c0803524e6008c0c283bb037207141f083f798b60cfc11443e18872316c11489a7232a0d042518731186a13c451d894514a229521c0c36b04510d8674c8f1f066240ca0ffc745070207fc174433b98b649cc0118035030a0e4c1dd82ed232a3aac1f0821506c21fbc3f2833b079b08a41b5888d0a4d0d861e6934f06c228721f0c957129625543f3934e87b30eec535839305da46548b78eab15210cee50d8a0e859312cc8d041bb95a6050a01ac02324e61bd415083bd07ee0f6403e80bb0e5e1ca465f86e70dc60f840dd94751e6a0b2463187c7297200d20ddc0e106d602ec1de83e10e5e1ca403e83d90046005c9398415016e02fc0d781bb113a080c074833a882b0fdc1de82a1004649cc37a8f3505920ba463187c719ca00d687b803487c30ef405d8dfa85e33b744e3951085a308bc62d41d78c02358a0a1c991150a03361b1924c8047086c93980231d52041c084857d01be03740a180cd03923e942ae83bd07761c7438988392916349a066c21b0046042406c80dd17ae041c03a8ea90afa4f1c290892f269a075c0e184a90f0203341788a6883af086c011810901b22f5c08380751d5215f4497934d01ba4f1c290927322060e4c1de87811f663f1c53b41438436008c08480d917ae041c03a8ea90afa14840a181d71d86543c68d8b6483af15941fa41439036310c9db40b9837e2052011c1d701b6050c05e801f017210542f585bd0872008c50980ff04f102e60eb80ff0172007c29080bd0a52232c10d927305a24e5495a923d1be204ec2d18023147227ac5a78d4920e90b4620f902120163ffc6d382d104d63c6a168c02b0b860124076878507c20b420ebc1d70166086c5cc810b003e148405e852910ca22149a68a3d1cc209cc48941d784362e640858073016602e400f8521017a14a43c188e7147a49cc2db81d70aca145a2dbc21b1732042c059801f0a4202f42948865110a28f493983930b6e1c8468745b781a629da294c5b50b5625d431d8b0511c1050e05e85210436007c93980df1732042c02f8553028621dc2da85ab12ea30a40a5863b06ae2c1445c929311c9148610d801f24e613ac29080df1732042ca5981438aa606b40e2807301be02cc05c821b10ca1e0c0918707028614a22a9c07301be02cc05c821b00f6) (q (ReplayFast.packedGroup 6 0xd043f9878d0fc6190c323833d1832276a19cc76d0d7a1b5c3138ad6832725e41b189ff067627a44bc82111cae1fcc3fb87a110460ce44ee851313f205440b8805f06824ecc0c989db225227d21a0c97913fe084472b87f30f4205444f4817100be064ca4c433992f20ce472b433b92f20d5c1b48e5713ba0ce63f987e326620c52199c9fd13fe24e44f489790a2627e40a88363056d0c5628989f886271874675401b8cae196c167801b122e36f42e98c9685eb05f492c42a5823a302214ec04d009e13b2081c0810436040a14dc7030c810a3614195411e164e620f2d3e3009e07920b0c017062a058411088be8513224c4b98139131109d60e58be6849f0f0c1ef83c484930ddc202860e844b3a2c1868e8884033a7481c83311e4507fe3248dd883fb11ec29d41f180764cf40f7c943027d0796026887680df0c9448f4049809201bc299888883a33c546ba87391e2d060625f8d64818300e450c80c110a606020ddc54b193d06ae2e68e208197451419c40af8e1a1c5c057867b0e2e1c8c0d59391003e02bc390870d0d1e08bc35488df1186159c369851706a62dfc91f840314fa032c93341b793c63a7473f8df31d1e172443e41af85e209d20d5c721036e0ee43918f79232a38a40d781ab00461c34163840105e2159c13a41b78e4206ac01183930d3a0efc6398901036e0d8c4c841b785da24044ea899102621f7c19940af8e4202bc38b872327221a3c182801503a23f0c390870d045e159c35486cf11be22aa057c70d0d9e1aac34781ab0e4606bc9e183b90e2e1c3411780af0d52230a057c68f060a00540e893c3221202bc369890105e207bc52f41af8d1e06bc183800f211106be0d7800f0772008c62592c2835f0ee41bc836d0356008c37a910b189607f40588e9d1be6399473f8603051221d419c41ab804606ac1dc80c683571a3c011945081c729f4129408385e63c8a01ac01f002e22ca017c2cf0036230a011c1ab006a038c017802324e606bc1dd86d30cea01f41428393002e1aa435188af11de230c041940301a63d220d7c02f006a1b4c03e81ab0046005c93987650d521a8c40c8285035e1b9c97386cf050223bc4618ebb144106be01a807d005e1b4c14286a303561d9401180170d5220648bf86ab01c649cc5208a6d1d76384ca7041ab805e1c240718023002e1d0c3518a650d3100d601781b7037600d40d9803f09ce1e9a01ac1af036e00bc01a80e303561c2438a828303de1af434c41ab836e06ac973802f006a038c14185d30e421c5409583430c7506ee0db802f006a1c8438f80e3004606ea0d7c1b7005e00d4390871f01c6008c0d781bb83f225f465b41af836e06ac01780350e421c7c0718023002e492c17381af11aa06cc01f87a6836f00bc01a87210e3e440c0db81bb0e9a0b9c01780350e3e1c840e781e5037507be13b827f00a202ba0f2c74d0e121c5436584e7172e09dc33d80ae837700bc351802f006a1c2438a83770f86174c01180170b7617943698276836f00bc01a87210e3e073c2e987090e2a038c01180170c1a06dc347910918ea17dc2f2845f113650520dbc0350c1a00bc39087090e2a038c0118017269a2d6414e81b706ee235462041b78c1a174c3a686890d3631d20d7c5d3196e4f0417341ab805e00d42e987090e2a008c00b8eb90c1a25b20d2cfd51e460c6474e40018002219a07cc00101f1054e00081e482871c5c3868376806b00bc355803502a6050c01780230eca37940d2870d039e06ac1b487cb025506ae00b86a9115209dc13f824928b5069601781430d9d00d601a8023172e4cf413f4153a4e6008c0718143005e3c1c0a987231d4e06ea0a9c143005e1c2c071802319ce516c414827e8287050c011801711de00ba0a1c0230286054c98f414382a6038c011927304ee069490f8f43221623dc4a8814282a7054c071802324e6111c5fa8142834b49cc0118447005e1c8c0718ea70285054e1ab80e3005e008c93981530a6e15742b2872318a64f345dc8c85034a215c12781f10255069632990f71ffe407474a84c11e99054e3a3802f02a6195c6b84153927a06e40d68023034a09e40a9825a834b008c49e81ad037206062be945a82a709e4a3787310c4904ee09d8f751e2904ee01b80331d1d04ae2e381ef06263992074c8ef1051038e07080358da600be01a802f045102fe4978abc806b00bc01a8023010b09dc5ca827e80e33a541948fe0808f177c98d402f808e008c93989e5010a1d9403886cd0f8600d405d804704b2008c93981910c5e0a0c0e783bb0e2221c403b8e450ca24b141f8802e810b01c40238725030901c605f876500e200d41b480230d9a038c074812b0aca129c042412b8eca005c09d899a81d300d41b4876500e2169c1818084817f00d41b48765008e03a41de85d9197e0dcc37086e3077a1a7c39495070e5e45e403880350046005c16682c5017e06bc17a88c90816090c0fc812b0dbe347a074c03506d2011c071898101d2316a09dc24311e103a63b28071004649cc3e58373232a313432b8393038a3a048d082010d09038e3b28071006a0da401180850602092c3818278810b011c62d40718dce4dea023c047017201c402380b9004649cc0429507197e389c62086e70dc60a7415a81ba810b008c02380b924e60e4c1dd81c3189a54dc9cc86e3010a) (ReplayFast.packedGroup 6 0x2922047c00900b20dc402090890236007c0628115011e02f41139022811f002402c83710082422408d801f247a168c04780c5022a15b43998c5e818b0cdc778408f81fa2f7421c821b13d5016695a84e5099e010404780c51be2030c12a82790582005c844923d0b4e08040d681b9076e01645b68021167a0a340c3408f8686095416080412112004c00c833d03d2023c0b088d712fa06120b0c04102c1023e12a8343011e0cf40f4801904f20b040209089067e08846b188770d650d0e28892b4867b1cc4a378d2c8583145495a4255a56a145491e85a7256a133c6f890c7225a005c02090890012095416095570906334406180c727c602448a58675208e3bc419e9381146e0c1c8c4433d81fa28dc6ed883f21a90b0691e85a71be2008c33a90471de20b0407e8c5e85834e1c16042559be244b40209089040319d42d44127824e4e0a0cdced720f60ca486b419986ee0df43a04197a6ca377c428418fa6023ba2079cae913d2150c577400980124ad40798511069d03ce0048df101e6063c0cad4e32069063e2ba80f3001237c40c78f230cea0cf48238a390ebd063e6a78009247a168c95a850f082e039c009834f223e16948638041225a2c6c43b821d0a12164c8bd8342801303cc1a5800909ba2d1c93b902a801308042ea9125001600440ca94f324ee44b42ba80090e361c444e788390a06143c43886c50ca2041c73c904715b613d2004c2010baa4494005800929e649dc1a58575032e1ecc0c741978baa449400f8f1b1e4238341a08ed2801315d489681971d3e06541aa82010baa4494006800b29e643b493b8199001230442f782bd04aa36e438d8a228013243c08883dd224638fc0049037047a1edc7dd86711f31066650393430a06066413f819b2492307c1ba419b8c1a17bc15e81cb0c75065e1988196833346fc32f88710bdd065e8968df304020d540cb85750baa4494004912d29e6041c1a08e94832f44b474d4195a25a15d40ca8199170e15d489681950332073c7468331032e39320ccc1cf03322d240334199833237bc0cd8066832b073c1b08e171e9e39cc0ca806686c32e1c41641998332019a1aac34b0aea40b41aa912d06960cc474b435586963c72100d12d01e615d41004197832e019a1a5c4fd099e3782079c57501e60d545a383f30b460fd4005841709fa543c1a5435589ca03cc2ba8d7a86973b547b8833121a503ce1a580f30912411a1a0c42d116903ce079851106810d4e10d8bbc86830d04083834fa752168c9ea434b8a2a03ca1a0c0f309ba13942ba834106c10d0e39f87c6868303cc2728575101248f42d585a50b46010407984dd09ca186c2ba866506960d045768b35085a3134380911f06850d2e332923d0b46447c2d5804101e6186c2ba86f50df219d4576842d1b62014c9ea8fa30a1e411c8e5818b0f450d0e02993d51f46143c82387a31eaa0aaa1a0c01f08da25c4577847108f62c5c4198b3281e715d495a83f307ea2d1ca87930b0b46002c20b84fd068203cc1a1834a81e738546c28f7b01e619947ef8aec86970d2c1a78d4d194e4b5c26b434f883239741988e008697396c6f182178566085a1a1d02904d63b4a1a0cb4726160fd400583f30b46105c27e8341001e169ca8792b50aea40a42168d4d08b235a21a0cd85085a3dea19ec57521ba0cf427283311db50cf61f983f5168e168c00593df21a10cee19386a48673008c31e4321884e0c82199c71506ed0c5647a837685530a5400f91d10d2d0a5631e8d7c827304dc09c8976842f03cc2e5891922ca1efc00185508327132c8024171804619d40c985b30b4e18fc0c9801f002e0d5c3b585a70b6633ec34786750b5e11840b882830046085c29b8dcd090e4c5c7b58539171d085e00f8017032616cc2d783570ed6169c67d85fd25421a3c3498217069e2d7c5174217803e005c33a81930b6616bc1ab876b0b4e33ec2fe92a12aba1a3c349846102e20a0c30d80232686085c413914303d2145c6a28ecf16be2bbc4d286dd0f39085ea078a2f00a2107a0c9c01f002e0d5c68e417186ae05c400f808482e319d41ab81930c6218ac0b8884a83270d5c3b5802310961af456a8b9d248105c635e9241003e005c3cd8d1d1c8a1a3c505413d84364b9403d90ab039e04f439a40d58dea198431e89910c3a019c1da90ac814f0544107806501a9019e4bc8171019a019c0b88585065e27a2033c171003e24e4033835714a227a2033c0a700ce27d43289398814f05c400f893913d211eca448607118e1dec42c406783260d5c033801f127205c423a8763042e1634a448ce310aa216c43086072316207c3cb87f906da4bec01280a713b623dc2bd8a0123662752053cd5b25ba0aa40534193803e24e446e817080cf007c49c8171139a27a43b1806719c505c64fe8171003e24e44bc820f13d2019428989f902a20354a9d89f481ab11c406a417193fa27fc0b8876112f21d443f987a106ce08444f483ff062905c64fe897913fe08443b089cd066627a40c9835706d2395c4ee87f30fea053c3d088411106144c4fc833b252e4a640b883fd084627d433780df0529064e18a819305da27a44ff89790eda13cc19c833b13ba1af485286d7140e15d41b1906c86770544108835f0d6a395c3f987a1108213ec0b8433983260bb44bc89ff04220ce44ee835f1cae))))) (q (q (q (ReplayFast.packedGroup 6 0x8c09492f9170a408a094c05f003e11e44de8ac310562cd208cc07d00ea007c0698479137a0cbc3b1819c81a72fd49bb80d281eb1d2c1ab809101ea008c4ea801f08ba0e9453b40f5803e117402f8a60818b3c8c058c31b1fa9024603e8075018a02443a5811901ea4c2c00d80b1188d046610f8513019234b442840f5818a1b0c1e2826d0036143c07a8ea7035d03d603e80731722010407a884d0551031628a80c50122087c081c6d50b2503160118091018a1b4c07f81030166087c03e91a500f6079435940c5988e008c10f807d00e601d40f980d902321584a2780c50fa608b409441198122006c98580b18162442ca20807d00e63f24a458a708163037406c85970c2a153a048c21f00fa01cc03a8c29012204644738189016207344e881b70ac24c040fc8200816302440c480b100fa30a41e08379048e03646c381bb03f5091e62381898162087c0c491a51aa5062608c804100fa03fc6148073043e024404981e5101e160c47380b10036142461587c519320624a45951e8313007ca82884d15d9046605883c504da01f403a821f01220464746818900cd046637b83d1027e04640f9820181ba26aa0c4c0b1003e04c44df80d513790246048801b016206241e282b504da06be00f81ae836f1d5c2b081cc831301f461488e7012202c400d807300ea007c62380d90312274415a892f07122b7c0d7d505150d062610f8091188e2cdc062930b01b201f48da8c2911ce5104058807300ea0f040948a810b1e155c222818906fa0be441c882f291628bc20d4189a882087c03e91b5185201d400f88d10a2623e2094c21f0b263b0c39d892f1d0903162b0933a812302c403e8c29043e01cc07f80c5012215848558593027a22141ac409181fe02c410f807d00ea09b41e280c90122119c154804110de2132062c76d261603fc08180b100fa30a410f801b00e601d400f9391234a4e8406285572156203c442838910761fec4268294818b007c1368e8d2a0a3b92058c07d1852087c00d807300ea008c3b480b1077e2dcc0948c61015e12d4698855f261651840c492a701fe214423383830bb21b9c011807d185201d46c380c51e0a16cc66b418980361da401180b100fa01d46148073077e2dcc0948c61015e34c42af893f0dea4c2c076806703b606da094c0b100461da449f8d6d18b602c43918cf88163008c3b4893f003604a41cb80b10abe0d42058c02303122754058835c8313006c753412980fa01d400d820100461da449f8d8721d20624094868f0d4e02c40d7420187ea44942eb86188313006c874807d00e601d44f080230ed224fc0c481af0d8602c20d7ce8d06163a2a0c4c0230ed224fc37a821f003603b444b80ff0d8602c40db412980e601d44f08769127e291439486b3048e1f2a00dc07d00ea007c31e802300361da40948ab727221c7c54541298036007c31e80231cf21d2c28a8128803706bc75481890036007c31e802329e605f473c874b0d560804392904918c1080635581250546117477441af8312006c00f863d004601f403a80c9020221443a585111a59062600d807d04ee007c2de863d02fa01f403981af0d562ebc12b401b803e16f40be807d00e6062413b81af04ae006c92c41af8c7a1af443985fa8313007c73c863d00461d2c094c12906060624365887283130efc4c64129803e18f4011808129e605f473c807d00e601d435686e703121c8439282d116e6219469b81291986213c0d741e590ca03fc44241bb904e1af42288865214506b6aa3872b1bce26120cdc7650ab1065e166835083171124292852b0dda229a0c3c33100de3faa0b0c11d1ac5045602c930b00120fd41c683f324ee003c2d391ed0cea144c6a14059807a145419b403d807a1374267800900b200f40048fc50ca21bfc33a403d807a1454823403d8a2a010426784dd00120cdca1887050e7e1d1c21884e509c6144448b8357020e53cc01e93a900fa1c9c2d5807306a62f940338a83165206ec1ea84790fe61fdc59989bb164a1e843f6927524d6017c59580c3847214c2047c47d129d016633a879b0a5a14c40f991f519b1010602c923d0b564c2c26780410012023c08a85a7018a0164a00923d0b564c2c26780410012169404780c3022a50c469f90891a1e0b0419b4115811e016402093e4818b01f408080ff00e6262c4428bf310ca22dc39881970692361a061cabb22f601f408a80730315023e0048059011e500498584cf247a16ac03e88e7022a0dc408080ff0166219444280411a7e42241608a331a1d023e02c923d0b4a5004a798d3f0082422450c8f411bba1c0c0f282c5040208742be8b7925d223f202cc2c1218e023c02c8041211244b46f892b5099e030c062867701fb411c27a40c58a5a37dc24140c3801201048448059011e44b46f8827f050a030c07e8675208e066a061c041004631340618f0708d6270a047c00900b20b0413f8285011e007c3af84252129023e160805904fe007c142875f008242241e78f1a80b30b04863808f0082422402c86e51be254da02cc0c5011e0104844805902360d5c004930d022a133c69c8497149d0456298852f0e8e0254382890a818b023c020908900b2046c05e80b303064f641318a5320e632f4778901f099e3382047c2c11be2010484480590236007c1ab808f00461ccc02285270ebe) (ReplayFast.packedGroup 6 0x13f442882a11aca12dc0a39512815b026ca1880ad2042405c57140ad8082522a04dc0410136522c03e8cdf0082026c080814b1d2600e405682ab029e1414428414fa7f2040405a8a3d03ca1b4c70440ad80fa337c020809b020200e4a7c85e3029e02b40aec42700e102b6080814b0072040403980ff016a23ac74985050da61f74056414b80e641bc13b8e9326860aac8988457281d026e66f804100fa09640a5809b1fb60734179409b803e01f412c801b200e026c179401b974a006a0a5c01f1a6601c2096c60d1e8e0a62075c01f0671010e1b184d8801f3c9481c90091c7e243c078400d83a2010c007801d001a0204072c5152542012619b8070801b074400782b10086007431588fb007600fc006800b0092144ca9d843b0826107c072922f058654041348641146d0396008800d00162d94021844f02b90126008800d00162d9401d803f0086074400782b1003a007c28b804901ca06a40da812d06d6057c10192a101d504b613c836904b65402072c01d0092145c31588fb11ea1dac3f582c316b6039413c83690c82204c37991690c9612f2072c01f01ca101c3259153116503960d68da11b62367c6d584c512290126aae801c801f090c0e8803f059a0b1c158803b0086003c006922f0daa1b340248cf304fa0ddc30894b92846020413185150401012601f82c70516074412182cd06ae00ec021800d001604b451481a9036a012432094b9118a0b7c21c82031486260c0a583c6809300fc16681d1048628a40da81a90daa457c366804321ce0b1c15882a10076003c0ff804901ca141410182db051a464a024c011001a002c5b2922f0076010c20f8317009209e421c85ed0a7d01260da81a9002200340058b65008600fc91783931b9600ec09682db052a080c423836b0296140412c880d0092123c57c424383a200fc16382b1008600440068023056a0a3c91390e71de61b34626880101ca28b453d824306d50ad616683b9058e33cca15854e85631b4c0e842a9833a01c20e8c1d1008600eca5c41d18076373a024c04905e60742024cf151b42401c7fe85cb00910a763b68cd4852b0d1416d8202851b07e4723427d9bb216cc52d426984b200ec0058f9f0f36540472291c084c70204917862709a6066c79c42558622383a126c7650e1a1aa44b642478ca2372211ec6b915fd08b6042807c84032c0c84041fb8ca6193c3288435283507be1cf8066837b546c2c491a082a3054465941bb95d20e7457341b788ee124c58a847112dd06768238fc507e105be3298651263104860118066823f2a1c00f894e823b048406e88d8821f0c646ac40f587ee2bd204dc2a101e9025e1588ff680f3172c13e407180e2025c74a40719e3601c47f0819d1ffe010c193809a80e301c4369902500f2010c7ff84c5203e48bc533409ba1124092038c09b1d2a01c40218079a5c601e2038c07909a6047c0388fff297206dc78d8ef10da631c462088a11a22299c15081bc813704b404bcf1b02de352203cc10f012e40942738078812f3c6c08e869d1a9201c46d38f1b064e3f84014869d20423bc411e8d1114ce0a842668bf5175618341bc861f012e4cdc0da809a823b1efc402810f096e01c46d38f1b0052173c08e83ef1ffd047634e810f09ca3522087c1bb1e3635240388da71e3600a40dd902520423bc4087831b047a3f3453382a1023a310445081bc821f40840dd9025203a01c46d387bf100a44b40878ffe837705bc74a881b0da606da0b7c12d00f305bc3698fe080e301e403886d31af501c60db93ad204a01c403cc1bb09ca3ffc25b807d00f2096478d8d65039b0a8403a41bb807606ec9808d1083771b4c84481b7833a3ffa03cc03b00f22e5c2738015007607bc53341af89c20a720cecf1b0ba20f9c7f08269025206bc03e8d87185201440ce948b267a17ac9a1911f01da06dc71b8ea9187a294c7d9817d17ea43346b241b78ee228f20d7c3e7025209a47f094b9033b3c6c179830d064e0c7c7e690251fe60474273868f16f630545fa418997622262094c16f1fc104663848332821b15144af8af70b162be2069c0230e4a1c7c1f240cd81023a2c048c139081101d606680f50122006c03e805f003e04640698023043601d47f48929021a364c88b90a7025211e49288b1508ae0544593407581a6006c07a80cd00fa30a404883630046364c03e807300ea408c19b89a501be20940948b8e81a7046406680f50036034c1e28fd91ff20d8c6c940d38232033407a8091003601f403a801f01a63f64a828ff313420cdc35e80df1d4e34243748101029f1e7c06440d3819a03d4048801b077e1b9c3b2807d185201d46c380d314fa0cdc0a780df061216cc2208cc90192160421e8cb0829f169435485d91eda167a08cc3a3019b024408c801f08ba03344c8411981ea024400d899506c6007c54c876108ba017ca9889d50046043483f40f5803601f403a801f01ea04640a7902301a6008c494414f823203d43a583570122017c19b89a51562053c3d6801b00fa0e4ca8f89d30aa6225208cc0f50596024400d801f02320624011821b021a40d4811842709d60104803418980fa01d400f80d3066e52c406f93330312109c0ce910b0b0214cc219824d07e906760648b9105c2025423280091c090626a5182e11e01046607a874b06ae024400d8119003e)) (q (ReplayFast.packedGroup 6 0x3fd2050c7d70546017c050410b838e0b0c315814910220a7c9c3884f0551030e18883291ccd00f674f8fd7061e1352002cea1146d000600289a506c6048c29b811d0296042c002800113d226943728587003e2bb45c687f70f561fcc3d08f852a6204c40b690a900be2b9c051849d0185001600080670246007c23c89bd0216052c08e8537000a2b0c1af8ab90246007c23c8537023a052c085800100ce001456189bd0f422104341801f08464a5c2888b26800b11e4372801f000a161419b80df029e2c9c24e86c70dd2057c29887870a1a488401e81e7087a103c0f686af09e200ec01f8c8e829f007c23c84851379042e0008123003e042c23c942c82171524000c123003e00140a58585066e037c08e85370306086c0a7843f00021c143a384a102e62f8408540058b0a52ca000c11d0b0a0cdc29b812301be053c21f818314a6086c0a5800500021b9475584a10a1616c40b940018b0a0cdc29b811d0246037c0a7814b0436060c002813d087e007c00094b116ca05640b98ae12236105c1ad84a1017a13dc3d98c3f08b9000629b8585066e047409180df029e052c2c389050001053e3e3874724e1000600f8aed0436060c00283fd066e294c21f843d08b62d940ac817315c2281c57384a102ae02f436c8ab103164a5c35a8a9b108600020a5c123003e04742c283370296060c0a78705055610fca59821b000a14dc0ac851682e742ac0b9415994a6037c0ac880f02e5053e2c28537023a048c0a581830e8e37dc239814e82e7086c3e98436829f086c19b80df12ca294a0a5c123003e019c7df85470ca9051e9ea8a071ea5048e2c28337023f4a84823411d8b0a047c08e81fd003e0ec208fc147003e048c23c811f1659051e091847b023e25aa091cae9023f14f4090411d8b0a14ec23c91ca822f351c19d82551c390296052896f0c3a25c2074c76321be21843fc85850955038623e8065227a078415b40d58a36003460b40bb81aa02344dd80bb2911035604689bb022e052c4de40c98432041a046c9a5022e02344de8147125902360648515136a02344df88bb043e035406f94412506510c5cc80a3016a23fc95a80670cda2194a4589b902461e24282930509020bc426f856281ab045c4de89b308de01c2064c08d137e045c4de80d5043a02344df89910756045c4de861d0a2a26d43ac876d0b263b3c29b8513137226dc2468c2f03a6147205dc08d074e26fa046c0bb0a2a02344c889b501d226d4070927300ce047429b8541137212d430d8cf9022e26f44d2808d1322019c1d4827113663bac3fa88830fe21f543b0892d08fa03249cf82812492265a08ec08d1322045c4de927300ce3bac3fb83a9134a0474496847d014a460208ed27300ce04740bc8ac1137104760468991022e26f493980671dd61fdc3d5820b170626d2074c9bb24260482070c6ab022e26f40468991074602ec939806724c61fdc3d5820b117626d404081db23fe3a344dc8723015e0efc9338cc716d6185c12640bb811a26441d18117137a26ec9a787f710ba29644d2408d81d2045c4de89a5158e023405d811d023d02360748ac7134a045c4de808d01c2047e04d8515023d026e03380810135023636980e9158e261408b89bd134a17c43b0808d07260ef41dc8d5500ce268c3fa8883029e190c626866f0a6e11e40ef89bb0abe076a0a7c117137a2b1c1c98d550fde1f941b586bd0eca1d8433d886b0db21b940bb89b905da08ec4da814f0a7a14544dd414f99d2077a046c0e9158e261408b89bd134a1d941508cbf0e5e1ca448d86e70a6e26e44d183951aaa1fdc3f787f50fda1f94441851f24fe24ec218808d17b218144d9881d0fa20a1c1bf82ab1259051e23e8070823f497c4dd40e9822e26f407480e100ce0e9493187f710ba269404a8a591376145428989b5023e02040ed891d1cca02bc112411d80d61faa074c14706d2047428a89a506ae045c4de892d113e26cc9398067171a1fdc3d588bb136a130c11b89b90dca03a425a411da4e6019c1d2899d0ed2145410f811f0102076c1dc89a3023a0bba0a3c117137a26ec0a3814b88f226920a3c9bb06ae493208fc5c500cd045e33a89a500d61dac42240c98752029415c40a18142047a056c07100b24c2a04dc1db1d1500f601e8336812b15d4896822880e738d46a58e3b1c6638fc3ba85c1176e44bc5e9406d839e07ba035c0710baa01641f940398782008c1df4021804202d403a4021800e010c03e800706ae30a401c80730042040407f8752800f01f401c809b012a2aec06480ff00e6040405682731b8e0b94019814b058a01ac3ec800680d702540648dc7024622dc2da844927b61cdc29586d32a6e0f0a019c101045e0792003c09b1576025403e803901920a84056827305ca371c00f8259029601c40368ad7000e39fc7dc8fa91f6a00cc0b9866500d61edc4bf81471f61001e0038e7b06323e2a003c06d0bbe053c0b981170f6e3f3c7ea800706423f5c9ca8fca829f3a7419080411d1d045e2ef8095044605cc3db8831029e40ac1ee868710c617fc2248519022e12dc260930b200d053e0b987b70bbe088c3018321008240041ee8caa828f20c40a3414b857629d20a3d3b1022e13cc28c8d2f27a902b608080951852079451e8a148137337c02080ad1d26040403e80ff0136096401c90050a0a) (q (ReplayFast.packedGroup 6 0x36e05380d7015649cc063807f035a352a055c0ab01ae145401584c2815700ac31e40a99cca09ac74d402b81ae1dbc053802b087201c40718a368057035ca9d934300c200ac3b780a7002e01fc05480ab01b60f12055c6610c9a01c40fd856f0156038e08a88448157031c8e880728153035c015876f043a02ac3a380a903624c5a055d53901ad00ae030807d0056035c3b780a700e248e43cd867922820bdc071812d03f6339c15180ab124e36546cd8da30efe3692015c02b00c2035c93993171b8a1dbc557807d0a26473c208948b2a3e0e2a015c0eb0c6601f406b84390766198c01540eb80fa035c33180d7014e1dbc42280c723a21ebca6b814681af035c03840df80a6273a06bc337023e029e00f80a700d6007205cc6391051029e053807d02fa007c30d8bd7261a01c40518df101d652e405c8747071e277c6528a4d142228c416b8a1f23464924a6d40b980fa2f5c6f894b901d6029c07680b91f3e2d3ca6b89cb159212dc04083ae81730bd403e801f17ae4f6498685bd03ee094a053c01f0c7a2f5c4848df1014e01f467c871b0e2221c405c930d00fa007c05494b927b201c47cf879529b502e603e817d03d60b9c03882511f3e0012053cbd701d601f498689090e7e4e441df874702fa0e441b5833f087202760388005800a007c3af409b8102249474540698da6046a021cae5014e2c7c021896708fa1d8405d806500d2019c04d835724b607840ac409b817601a41b1809a80d303bc9398b210086259c0538b1f06c60382021c0a7163e1d84077806901760844021835707aa1fdc411809d24e602e405e9441161a035c607814e813b02ec10880a7163e1d84021835707aa1fcc3d0809d00ce15ac1b48207157d02e653f80df017608440538b1f0ec2010c1ab83d50fea220c034864701de02e408e866b085a144c44340df821203ba021c0ef0086037c53f8109a1c20eac9398b2081bf010c0538b1f00e211bc58694430295010e0538b1f00e211bc58680df01760844034864701de087c04e891124ba1fbc8c5815b2556010c084928307ea08d405a948b05aa00cc140840c82b7056c0f080bb0422029c58f925d0fea220c03880690c8e03bc1b1809b24e602e4335842d1565056e488809d01de01c40538b1f08de2c3403480bb042249743f7918b05b208d402180752505010e06f821f2556042494183f5016a00cc432868d069a010a0a5c3a500cd047653f80bb0422029c58f80690c8e2c8405c83ab29a903be05d836301dd029e05d8363003e259c05d80a701df2c74926814b01dd0276523811d02b6027458e8bef0175056e58e8ae5163e11e4038411d95ca291c03e80bb023a259c00f928300d22c7c58686470be211bc486411d823a2c7c053d2a1161a029c0a7c513163104761b3837f02e6227c54f823526662c3204ec01f013900aea9d801f0cc2367c7fb8fed005611547c787ff26861ddc7f7872b0f2501865e2801f002e01f40308d1d2a0249043478575093d018603086750c6218cca808653029e056a030c6750c620184892800b048e5402030c6750c6218ac3cd80611c8a4502030c07d08723d4c0c78675057a18c4315879b003e005c3b592a11c8a018441c800b00260a7c08e836a831f063c3cd876b25421a4416183930a260cdc735415b8cea18c4315879b032639140ad419380d619d20adc07d1ea6056c33a806b291628da0adc6750c6218cc21c814fa28208d43cd8357003e1daca8080e30c86002c892948b153625746408c6a828f38bc6528a3e81b718bc314857081b3086c0f980d901b62d940e44141a99236b209ec5a50b66182c6924123817a001a08bc5b305f60a7a081c10308f611f44e44103926611e449840fd8e0607c206ec5cb21c9030e44983c8810f008c06187650e2213e4043841700160fec06e40878a26021a06ec0170eca1c4427c8725122e556c36b85fb024632d420b86b7002a45f418291ed098e0a5c08b40c38eca1c4427c85110186105c0a3851b0a2a03f2061c7650a221c4427c8d51082d021e6058086807b135401e8327018502e68ab8a7e816f37cc71f84cb1c6102ce81b81931d35011602281b30382040a022c045016e145a022c18f008a02e203dc1b700e1011627381bf00f607040d380bd027a02cc31081f702b6011205bc5110da606fc03d81c1034e06cc01f9301016e053c0a080b30c42080c08d80dd1f82011205bc0b71741063e1418674816f00fc9718511017a07d40d981a7037e01ec52b8203016e00fc9808b41031e15dc681418f86d209e440982db116102e615f81b303821b542c99047008207d436981bf002e00fc1ab82a1016e2e9405c81c71042063a0e3c579083e36fc37e8b0912c6153458541b5a00a40dc2e6801f1c763edc0da807f1a2a26bc4a641b5983a201c3e0825904663c820d7c96316121dcc58541a9a08e01c20cdc42717d1062e4a1917c815315a40544183841a18f20bbc5cb054d00ae015826482e70d9c137414f83d2053a075c0bd01d500ce019807c82df1aac0cd416d803e05ba0afcb690f4902a605488a482b30d8c5f5415786ae3c320a7c1f913ad048e31a88c0823b1b04424410b80fa028499e805104ed028603e83f905964cf40098053009a06bc0fa803b25c6146c4a1810b0046005472c86d316de09d43308149014208748ef8ec51076) (ReplayFast.packedGroup 6 0x4e009800b00ea02b401084a50726027a009c01300fa01c402c80a68027361c03a802100fa09640098071054200cca45934325be510c025817d00f2109c7909029030240da03cd0051e2a38c4803866500f1012e11a840d1162035407a403380ea0a84038807d04b200cc0098dcb00fa096403a82a1208a012c1938f14809701f412c802100ea01c415080ed16620bcc1f58f211c1a1ffc5a887771dfa16540be8dc280673f6c34691b8804301d403e80b5002600cc0108c291e223c9431083291cc900ce020807506ae048c790800b00fa09cc12c80b500e2036c78a813b084e2414310401380ea01c402580bd00fa040407f939504b200cc1ab800b04e6048c06d8013027500ce025807500fa02d4019802118523c447878621061e3992025c6d3275a02ec1b180bb00ea01c4150805f003e03b47ed8fe71c5a1a340258aed0cce54c206ec7bb10f21efc40286651f4205dc7d740db9e423bbc7918f150cca066a065c0cb1121035e70182b31dcd01de19a818880c3002431e40318cea0026038800925420cda004c07700c2035c005800900ee01aca4586330cc2096406d83ad02e200c206dc00b003e4c7a06bc0770016035ca9d9085001201aca458633003e09dc11a8aef12ba2a6c571875d22ba0f4a06bc06100ed00c67168fdb0062035a03bc06b0012522c06d876f003e037406391d101c619e400f91d1018e01c400486511c6603944f980771972406a071c0710012038c6838e3301cb077471a40e38012194437f8fc481bb007c00b80db262e17d49398be728b21dbc767806b0012522c0058ae501ba47ec0e181712a3e34f206ec0db28b2007c939806b0012522c57280dd002e4c5c2fa8be70ede3b3c07182830016036c0389459003e49cc035800929162b9400b93170bea2abc5f3876f1d9e08740728127095a0bfc3ad84ff04fe0c8a072cd6f1b060d0460640e38e060b2206ec01f002e036c98b85f524e62f9ca2c876f1d9e01ac004948b00163d4c381844b09662b1206dc0db17ce007c0388009033a005c5578495066e194423480e726b601ac00588691c9d036e0388009066e194400f819d0dfe005c09e862f0ece1b9418a4009803e002c9509343001220f47a940d79fba3f9c63f8fda8173040c32c40b7830e3a2a059c5cf01b902ae66082c70522332a024d2490091029e985827e813f027c03880ab014e2baa055c09f0176144c573851506de010a053c00123f902862268d5b066e355c54d409f8176027c03883630d19027ea45809f28823434083409f80e2027c0388107003e0d5c54185e10fe61e8405d805f1c8251cc033409f803e36cc6228532811f212c3a693ed0bca055a03fc6ab008501ee09b80ba80e702ec098806680ab008c040404f90fe1242015c11705260c1a010c0bd0041006e2e9863728d61824367401591de1262009c00d07a100460408ee51d15002e01580110036008c0098be7155e005400f828306d201ec005825704f24cf43818a5c802b55740084013805600443cd8013003623ec00f801705060da4aae854f0da6002ca078dc900fe522c038839b043a386c98b94590a262b941c291a111b600340e1815f125d004e95080108017013c00a80130016006c011802b011e2f9c13c8ca100ba09043eb80550876554400d8023155e2f9c03d8011003e1984a458071036a01cc1a08c7680ab023c0158011009e09e412082450036008c557865100a9023e005801111f644943699501002a002c00d8011003e194432980710736087428985151c36010c1c281452341013e0158369009d01ee008801f002e1b4461b404f9aa20134008802b04e60524029804f0026007c00d80a100f623ec31586d30ed608f4047809f05862d6c5bc857f073601c204fc02b04e6014c0088013003e005c00a823d1baa1dac47d83b70602027c03b8248813f014c008801f033a343a047c0110292006c277821d0a2a144c4f8874f02ea131c021407b802a006c0118be7060a004c0268011005609cc0a487d7003e0284369807b0f36252203dc03910f5006e008801b003e01ec006808f044204fc1e8816d2a01023e03d8515010101ee03d80e5002101fe01594f304f101ee03d8011005649dcaae950125422b94a4594f9102501ee008802b003649dc31982592a020a0c95086d300f63f94a0f8a0d098d01ee330948b027202cc05b8e910f9e3a3a00dc011003600ac0e592770ece020400f80c70cf219445af91d115ca04e46f9401b8056004400d807b078a09b41b4876b0cc2096433c92390ca22d7c7f68ff71c5e00c46108be90bba3e3c9f58fee80f73a8c008401b8baa004431f864d2a01004600881a9005601a400d81071b8e01d200ec5df17ed004628a80110ba616940c1807b11f600742d3802b24e6020435987690d9a0da40928305070e005414d407b802217542d2818324e61c942e98b5d0a2a010a00ec0110ba623ec03d4011802200749e080b880230074008807b80fe00aa008c01d0c7a004493980c7093601c41518a87011e29c200ec02b00222e9400e84a524ee53cc1618279013e1afc9c5401180f600748928011003a49dc0ec809f15b61ecc368407b8c7a18ec9e087690e4a182c67c859303d61f1c03d407f80ea046a015c0a7005601fc04f807f0056358203fc0a700fe035c05592730a2a49dc06d94b923a1)))) (q (q (ReplayFast.packedGroup 6 0x10a403840919d3a3fa41928f22804b177c012805f200e1bac5fb408b81a203ea03fcf231e261bec792406da94601b406b8e5f17e2390a036c1031d35009e0338aed004e3e143b08208802f2a1c538847d002d018e05d8065042200bc1c9812106c653b4a394055820e52e201ac16f008500be00a8023005e14540408184805f00540348cbf0f36000200ac6c9002a02240648118802b0054369827f050a00d403186a30d521aac011876500aa1cb436780af005e0a240478e8a80ab0054369827f050a00d403f86ab00461c3437390eb01863a3201ac6ab00a900560188015115e018c01180d5006a03d402c806c806b005436786e50d521b2404f876508c602d4307401580461aac04086a90d4602f404480350e8e4eb400a948b15da024400c40158eca13e47d18cf70029018e35186a900c600d405e80f500e1018e38586ce80af175c27186b08057107412f40158d520052010c00b01a5007e02280d88037002c48b400f973e003a008c4b703790026034801f00360044005829d00d6022499980090c36361c13c81691096534c405401f8a261db400d80890016489448b829d0f1d006e004801a802301a40088009055d004602b8069003e01ac00585150a26004423e809b053a018a008c0810012002c02180111dca01bc74f83111e1e12c459d401f8116015c00f800b004214544d4402186c61454066401f875a0024576810502161d84288802b06c6007c23f89ef126a2bf200fc01f05d60082045c4b70016015c04880cd0102263a02bc06901120024005876d0a2608743d98ecf122e0a7404c8056811301c400480f480a7014c050408383160282034c0090001018e1b18114803301a474d400d801a233400c80be805b26c45218063005901a65e38070808f008c03440038062000a003c0771f2d000e0018001038a06e46a94003808203640058007034a011c1b48059008e020c0038089000609e412c80d9018e095ca0785a30b5e176c2f481430d6212dc17e81a315ad001e023808300b209e406c80a7018e001c00180b88113036462d408380b252e2001c2cf01964924034804704f203fc06c813b04b20a84051800b0006022477e83db1e321a546638b670105022605180cb00d20a8406c804704b20bcc001cd1902763c547d78da11d1e401487f86030f6e20dc143800301160224169888902ca058c06e80f881ff0364034813b008e096415080cb014e001c6508b39180616cc8d0918302f631c477e83db1e3102e62d0824a800f096403482a1014e002c1ab90071e4631c4003818d180609e2041c13b00b60bf4179861319a5016e0419006808f02e4034804701b2010407f82a10da62f3a023c07d01b2399405c80a7018e01046ba8f15195a011c265811a808f3c540058f231e4216fc44c86d31e4a0c74787805b008e3bba05cc0b9022e046e3698f24822f036405c8e65014e031c21c831d00b63c3a05cc0d90da601f4380826b1011000600081a88057000405c4013802600aa08ac00109a10056009801482230004225410d80023e9a04dc001013503f600080fc821700040d740878002021a084c001021503a600080e8814b0004052410780020452082c0010219040e0008c2c81830004060408580020212080c0011b1103fe00083ca81eb00040db40f38002078a077c0011bb903b6000885e81d700041f440e7800225a2072c0010e05038e000904681b30004a3240d580023cfa065c0012aad032600988ee818f00049f140bd8026237a05ac0011431029e0008cd08143000499e409f80261262034c001018d01260008940806700044ad402d8002258a013c00112b900860008960803f000449b40178002253a009c0170003027c00981070002086c05e8026800300840098069003e0124010836b014e10e419f80330456181c016800080930124019c033014e10e48a080410141012600f80330576027c024401f816a004c9ec802106d61df401980a7003e03241368ca4819300840058765019239dc15595670dca14945aa40c991de1ca205ac02106d600cc05383bf078a1b9c3b29365003e055433f8438803f00cc72a809f00e2007c5028b3f046241ca013c021001601c40098026814f027c04e40a1a916000600f8000813f027c4ec400180022bb204fc013020e028404f80008143007c5768033013f004c86394b8805b01c40098d9f085a3fda000c001016a2bba000c001005a02ec01083570eda145476780430266019a016c761016a000410f802106ae029c57780a101762ba457182111cae1b6c3fb87ef0fe2462c44580c914e200b405e809e81930c4c29b8d52813f2ba4482821f0042002c0098105047232043d4809f0a6e03647af40a1816a007c49489fb014e00841ab801301762b8c72b87f70fde462c703802d8fda1eac57486db01760844483802106ae01c400980ed01e6019c1d6886d0cda05e413d81a108a6028c016811102a602840a6878a814f029c00040b58002004c94180010d862b04010835700e2007c1bd804304762ba2013d3d9261a03243ca90728043009c04a8020804f009c000c0710ce62bac0008c9e804f009c009827e80f701ec021402799ba004c01340a780264a0a013d283003e009c0384079802608b203ac0131a2d01660098cde8097281c13b4037806e1be426280ca8067004c0834021a972) (ReplayFast.packedGroup 6 0x94440817b004303c46f9401b80ba244a00bc31f0035004621c8005817601fc0148211013a012400281910a2a004400b925d00fe28dc02188cf11a611f40104017874e004604e8011000b01fc024800508fa28da002c0670092001403f80bb042249743fb87990fe61e840238a36800b0ecc05d801700d20014011836300ce292c52480e900690006000803f006600c454d804b154500863fb87990fe61e8410a8021004e0382025c08d007e00cc3b0806506c6012a023c0650de207843e6403188fa2a6a013c167025e04d407d80f70116009a007c0b321fd003600780790019003e02a86d30016001c018800f2466014c07e8d3f0e5e0984577403182220036027803100aa011c142800c809f01c4023803701210036790800d008201b2004c069002e0022016c06f016d009e06787788043083c171816a803f33f40eb873280370c9474640178a2a005c2c8820524e6019c00d8043002a144ca9b814b096a039c373806303762b4200bd4a924e602043b4859300e6155429b8017003e24ac0838070803f019c5748179004d005e93980d500b2006c010940113c6005c00a8228802f01f412c80b500b21bd4165802900e2007c999800701b6005c25d85ff1455008603e8259016a49cc06a805900361da437a859303d600841658029009e15d44f1806700e2001c4c3802d0cca4562027cd310e5e1c9c62682c705d233ca010c76901ca49cc06a801b002a1cbc9028c4d033200f200dc769001600842c981eb011200540178087003611a2016cc7d005243fc06d4029854200a4030802d009e43a404982a1021a016a016c04f0006017c0278041000e00a466e806b00fa01fc6ce94d30c3a00b2035c04f23b2024c150806a80bf0d5c02f804f0542030413f405f86ae337400380290542017a035c10d04fd016e003802900b5013e02780150da60a84753910b176a37e46b986cf00d609fc13b80b5294901ae0ab82dd011d013e0148a6f22163a9c00382a11ae6025c03d806b0d0214cc62d8c93245e0f5c724804f100501ae04d861b013e026c25b861b00523a9c041861b1d4e14cc00684c51c1a392403581c300cd027e1d084cb0a65026e30d8a6e812f3c3c1598e2a80f7001c01480ad00b700c402d40738abe01ea023c109013500a6014802300e500a601480471d16025c732830d063e3a240578e8c812f08a4023c00b00520e8415080468053008c01440018b0a0002025c21107aa1fcc3d0817e8023008c00889b10a2a2bec042804b0a262c02025c13706c60542008c0310a2a012c98580e51cb21db4021948b0a261b4c00880de8097025c05685130096522a04bc07d0062008c577406d813e026c003805500e2028c03f819f0cca3c84802832705e60c94186806d012d027e02a827e8137002c04cc27f050a00c451b40918062021202ac00b000e00c4038805501223c8202ac00b000e00c40388055012319940424055801e1b4c404403180aa01c2013c031004d005e0188016810b00c4576407f8062293203bc031150d01ae01880a480bf00c4113405d8062038a02dc0311251011601889a0807f00c455240258662009201dc06b006f1994003402b80560614014c029010100ae01582cd1d4e008c544402b830a179c007807e800300c40004029806214540004025804a0614114802b006e00a4446890e8053002c0038f250052402201bc07d173d00ae1148f25030a40dc012900902ba09640058007005303c40018e3e804b01c401882290016001c81b866515da10b42108db101d61f8200fc03101e9003e0078d3f003e34ec029800b000e0094159853326e638cc0158e1e804b1b4c007888d1a7e0094804832d01fa3fb2012cd65096e0402007c00b003e0036003800d001e1a74193832d004a352c6498e2d1c5e05849178e311c72131401b8d651c4a09741528e1e804b44b4007800d06360c9c1f1802504b210e46a08346804b00340078d2b000e329c3dd88790f7a21fc3df8805065a1a742e58025083e36ec9178c550df206ac45191150b3a2e4c40686a0804b329c3dc87770f7621e419685cb01e240147f6922f1b1a228c2cc85f8801f0094014912d001d00a6369881b00620a1413f8a4d000e01c4a5c8217028100960068d2b000e172c6a58e3f0eea43fc3df8805103638c46b3888e801b001c159800d14de1b4c0228e2d061a38aa006c007056600341938e2c801b1a7400393731cc60acc6498ea7245e39240039309054205844808b43054a38c45ab84b900ee387a003cf23012200342739039000e36bc19680fd1ff100360069039000e36bc048807d0da60212006c0071b5e024401d93010189001e0488f23000e3fa40068f97004a0c340b08fd4801b017c0038fe91e4600a40ca90350132024400690110bba0c9c5fb90391036401a006c05f000e09fc01f8e3d032a40d404c809100ba444c8a093430d7a492416e800d142222540768a070a264272012c03f1c7a017c0ca8025206901164808e28800f00fc81a80910da640e402282a11d4e442c917903100b6401c26280c512020a940038b5680b7024436990391e46058405840458122017c0ca8099225a016a01fc05f032a02640208091007e3c8c02d82a1008a03cc5f18fe926022e02022c045007e0a847ac937721d1026604c9007225a024679180911d3a0cc436990388133)) (q (ReplayFast.packedGroup 4 0x4e167801280630b3c13e402f859e33d2016c2cf284500ae1678cf28007000c790402780063c52012c0031cc9008e0018eee8043000c78b40018516000200bc23f0001001e78e800380060034003400380060012003c007004e005c1a3826b021d000e013800304fd005e0038ad68007000c00680070255000e12c8017001a1b4c00580030045005e006857518b6001e00b8095000e003e016836a800f001c0208016800f001c00b802704fe002c00785d7103600bc2748196801f009c13f800b0056001e00b802704fe003401880030052009c13f800b04b243b400787b7106e09e419f8033007200841b68007004a39fc6788df280670cfc264800b01560b1c16e854e80631a3c00a805680430de45ab4017802e1b4c0068021030900be0178212802f0084014800d004e005c6ce8e8b0656418c7fb842b04cd00860068020805b0cfc008402180421b4c0138098804300840018228804305ec114800b1102009c00380250e0202a40104027801a00b43698027002e3a2c1958fd8805b00340c28027815a00b43698026805b03f40168a15061a0c94744402d81ca2234002802728660da403a80e5004e044c6c5836d015e03f400489e31b820f140038191005a3eac1568e2c805b0c9473f82ad1be5009e00480fd005a000c4468023800e) (q (ReplayFast.packedGroup 3 0x1b4c00980410002003400582cd04f200cc0ea400180260104008800d06d21b4c00580e5016a03ac07782cd058e013400b80010602005200bc04100160b340068031002b29e400f4013801a004436988808023004c004801104fe005405680fd20de281c27e8cbb169a010a009c0130012005613f80750599004e004801104fe039407e8075058e004c00b8001008a0c043c880188027002413f8075058e03f40088051016a02b4072802b002a004c00d876d0a26273ca45401380120b1c015827f00a20edc01688c5005e16b42d280130d9e00f200ac3b9002a17ec017401b8012093c00d400599ba0012008c2770021) (ReplayFast.packedGroup 2 0x3000200a403b800700160012003c001001200340148077000600dc0944005806e01c2000c001000e1b4c0024007801a000462d800f0451000600080850006001c01d8070800f0004001800d004a09640138d1902762fdc600801d0b3617743fe8023004220c450392df09e620d400340018022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33648 : (runProg 6 (evenMask 217) (s33648,get4 s33648 0) p33648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h76 h82 h88 h90 h96 h100 h102 h104 h108 h116 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33648 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R Z7525 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R (R Z5164 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1774,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1774,Z1774⟩,⟨(R u49 Z2706 49),Z6895,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3826,(R Z7672 u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨Z1023,(R (R Z5384 u38 38) u102 102),Z1023,Z1023⟩,⟨(R Z2051 u38 38),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2921 49),Z7069,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,Z4502,Z390,Z390⟩,⟨(R Z1282 u90 90),(R Z5778 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2219 108),Z6578,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3199,(R Z7190 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R Z4921 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R Z6034 u82 82),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6756 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3328,(R Z7289 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),(R u65 Z34 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5213 u38 38) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1824,(R (R Z6208 u82 82) u104 104),Z1824,Z1824⟩,⟨(R Z2776 u38 38),(R Z6929 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z244,Z3881,Z7729,Z244⟩,⟨Z1076,(R (R Z5476 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2116,Z6410,Z2116,Z2116⟩,⟨(R Z2986 u60 60),Z7096,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4710,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1300 26),(R (R Z5801 u38 38) u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2326,Z6628,Z2326,Z2326⟩,⟨Z3221,(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),Z3221,Z3221⟩⟩,⟨⟨Z694,(R Z4988 u76 76),Z694,Z694⟩,⟨Z1510,(R Z6076 u104 104),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7369,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,Z7578,(R u65 Z68 65)⟩,⟨Z949,(R Z5274 u100 100),Z949,Z949⟩,⟨Z1913,Z6246,Z1913,Z1913⟩,⟨(R Z2805 u102 102),Z6959,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z294,Z4126,(R (R Z7779 u104 104) u116 116),Z294⟩,⟨Z1122,(R (R Z5621 u38 38) u102 102),Z1122,Z1122⟩,⟨Z2145,Z6454,Z2145,Z2145⟩,⟨(R u127 Z3057 127),Z7131,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4775 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1370,Z5955,Z1370,Z1370⟩,⟨Z2355,Z6710,Z2355,Z2355⟩,⟨(R u127 Z3251 127),(R Z7236 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,(R Z5029 u76 76),Z715,Z715⟩,⟨(R (R Z1548 u90 90) u96 96),Z6118,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),Z6835,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,Z7460,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3764,Z7632,Z146⟩,⟨Z978,(R (R Z5343 u38 38) u102 102),Z978,Z978⟩,⟨Z2022,Z6344,Z2022,Z2022⟩,⟨Z2859,Z7036,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4278 u38 38) u102 102),(R Z7841 u116 116),(R u79 Z340 79)⟩,⟨Z1174,Z5704,Z1174,Z1174⟩,⟨(R u108 Z2175 108),Z6535,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3151 127),(R Z7160 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4864 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5995,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2387,Z6738,Z2387,Z2387⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7256 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5129 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6868 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7530 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z5174,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,(R Z6186 u82 82),Z1788,Z1788⟩,⟨(R u113 Z2731 113),(R Z6901 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3832,(R Z7690 u104 104),(R u1 Z206 1)⟩,⟨Z1048,(R (R Z5389 u38 38) u102 102),Z1048,Z1048⟩,⟨(R Z2056 u38 38),(R (R Z6388 u24 24) u88 88),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u113 Z2940 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z4556 u38 38) u100 100) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1287,(R Z5785 u100 100),Z1287,Z1287⟩,⟨Z2229,Z6587,Z2229,Z2229⟩,⟨Z3208,(R Z7198 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R Z4930 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,(R (R Z6046 u24 24) u88 88),Z1494,Z1494⟩,⟨(R Z2477 u44 44),(R (R Z6761 u82 82) u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3359,(R (R Z7293 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R (R (R Z7554 u24 24) u88 88) u116 116),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5239,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1831,(R Z6218 u82 82),Z1831,Z1831⟩,⟨Z2781,Z6945,Z2781,Z2781⟩⟩,⟨⟨(R Z269 u38 38),(R Z3974 u76 76),(R Z7738 u116 116),(R Z269 u38 38)⟩,⟨Z1084,Z5488,Z1084,Z1084⟩,⟨Z2125,Z6416,Z2125,Z2125⟩,⟨(R u124 Z3002 124),(R Z7104 u116 116),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4738 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1304 26),(R (R Z5806 u38 38) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2331,(R Z6648 u104 104),Z2331,Z2331⟩,⟨Z3225,(R Z7216 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z703,(R (R Z5014 u76 76) u100 100),Z703,Z703⟩,⟨(R u32 Z1514 32),Z6095,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2528 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,(R (R Z7398 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z7590 u104 104),(R u1 Z92 1)⟩,⟨Z953,(R (R Z5280 u38 38) u102 102),Z953,Z953⟩,⟨(R Z1922 u102 102),Z6260,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2820 63),(R Z6985 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4186,Z7793,(R Z298 u102 102)⟩,⟨(R Z1126 u88 88),Z5629,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2155,Z6486,Z2155,Z2155⟩,⟨(R u124 (R u108 Z3100 108) 124),(R Z7138 u104 104),(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4781,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1381,(R Z5963 u82 82),Z1381,Z1381⟩,⟨Z2364,Z6715,Z2364,Z2364⟩,⟨(R u127 Z3255 127),(R Z7240 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,(R Z5051 u76 76),Z719,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6126,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6841 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3510,(R (R Z7490 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z161,Z3774,(R Z7640 u116 116),Z161⟩,⟨Z985,(R (R Z5354 u38 38) u102 102),Z985,Z985⟩,⟨(R Z2028 u104 104),(R (R Z6354 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2880,(R Z7042 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z346 79),Z4310,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2179,Z6546,Z2179,Z2179⟩,⟨(R u127 Z3162 127),(R Z7171 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,(R (R Z4870 u38 38) u102 102),Z586,Z586⟩,⟨(R u124 Z1429 124),Z6000,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2396 u102 102),Z6742,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3293 127),(R (R Z7262 u82 82) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1733 u38 38),(R Z6158 u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6881 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3593,(R (R Z7510 u24 24) u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R (R Z7537 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z5198 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1812 u100 100),(R Z6195 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6905 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R Z7698 u104 104),(R u65 Z225 65)⟩,⟨Z1057,Z5398,Z1057,Z1057⟩,⟨Z2096,(R (R Z6394 u24 24) u88 88),Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4594 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1292 26),(R (R Z5791 u38 38) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6596,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3212,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z671,(R (R (R Z4943 u38 38) u76 76) u102 102),Z671,Z671⟩,⟨Z1499,Z6054,Z1499,Z1499⟩,⟨(R u108 Z2493 108),Z6768,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3380,(R (R Z7311 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R (R Z7562 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u26 Z875 26),(R Z5248 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1871,(R Z6226 u82 82),Z1871,Z1871⟩,⟨Z2792,(R (R Z6949 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R Z273 u38 38),Z4018,Z7755,(R Z273 u38 38)⟩,⟨Z1094,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1094,Z1094⟩,⟨Z2133,Z6434,Z2133,Z2133⟩,⟨(R Z3016 u90 90),(R Z7111 u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4747 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1308 26),(R (R Z5811 u38 38) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2344,Z6668,Z2344,Z2344⟩,⟨Z3229,(R Z7221 u82 82),Z3229,Z3229⟩⟩,⟨⟨Z707,(R (R Z5020 u76 76) u100 100),Z707,Z707⟩,⟨(R u26 Z1518 26),(R Z6102 u82 82),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2533 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,(R (R Z7402 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,Z7604,(R u65 Z117 65)⟩,⟨Z965,Z5288,Z965,Z965⟩,⟨Z1980,Z6288,Z1980,Z1980⟩,⟨(R u127 Z2840 127),Z7000,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4218 u38 38) u102 102),(R Z7821 u104 104),(R u15 Z305 15)⟩,⟨Z1141,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1141,Z1141⟩,⟨(R u108 Z2165 108),Z6498,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3110 124),Z7150,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4791,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1390,Z5972,Z1390,Z1390⟩,⟨(R Z2373 u38 38),Z6730,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3259 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z723,Z5076,Z723,Z723⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6132,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2551 49),(R Z6849 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,(R (R Z7497 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z167,Z3799,(R Z7649 u116 116),Z167⟩,⟨(R Z996 u24 24),(R (R (R Z5373 u38 38) u100 100) u102 102),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2037,(R (R Z6363 u24 24) u88 88),Z2037,Z2037⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7047 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z364,Z4446,Z364,Z364⟩,⟨(R u26 Z1239 26),(R Z5761 u100 100),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2187,(R Z6558 u116 116),Z2187,Z2187⟩,⟨(R u127 Z3166 127),(R Z7175 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4875 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1464,(R Z6019 u116 116),Z1464,Z1464⟩,⟨(R Z2400 u102 102),(R Z6748 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3317,(R (R Z7272 u82 82) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R Z5154 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1758,Z6164,Z1758,Z1758⟩,⟨Z2666,Z6886,Z2666,Z2666⟩,⟨Z3615,(R (R Z7514 u24 24) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,(R (R Z7544 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z5202,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1817,(R Z6200 u82 82),Z1817,Z1817⟩,⟨Z2750,(R (R Z6914 u82 82) u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R Z7714 u104 104),(R u65 Z233 65)⟩,⟨Z1071,Z5412,Z1071,Z1071⟩,⟨Z2108,(R (R Z6400 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4610 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1296 26),(R (R Z5796 u38 38) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2295,Z6607,Z2295,Z2295⟩,⟨Z3217,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z690,(R Z4959 u76 76),Z690,Z690⟩,⟨(R u32 Z1503 32),Z6067,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2514 49),Z6792,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,(R (R Z7319 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R (R Z7566 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z927,(R Z5269 u100 100),Z927,Z927⟩,⟨(R Z1894 u38 38),(R Z6232 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2801,(R (R Z6955 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z284,(R Z4058 u76 76),(R Z7766 u116 116),Z284⟩,⟨(R Z1100 u24 24),(R Z5613 u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2141,Z6446,Z2141,Z2141⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7125 u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4759 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1356,Z5851,Z1356,Z1356⟩,⟨Z2349,(R Z6691 u116 116),Z2349,Z2349⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7227 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z711,(R (R (R Z5024 u38 38) u76 76) u102 102),Z711,Z711⟩,⟨Z1535,Z6110,Z1535,Z1535⟩,⟨(R u113 Z2538 113),Z6828,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R (R Z7409 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7622,(R u65 Z128 65)⟩,⟨Z970,Z5307,Z970,Z970⟩,⟨Z2003,(R (R Z6296 u24 24) u88 88),Z2003,Z2003⟩,⟨(R u127 Z2849 127),(R Z7021 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4243,(R (R Z7830 u104 104) u116 116),(R u79 Z328 79)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5673 u38 38) u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2171,Z6512,Z2171,Z2171⟩,⟨Z3124,(R (R Z7155 u104 104) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),Z4796,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5988,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2380,(R (R Z6734 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u63 Z3266 63),(R (R Z7250 u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z5087,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6138,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6863 u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3536,(R (R Z7501 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3813,Z7666,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5378 u100 100),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2047,(R (R Z6368 u24 24) u88 88),Z2047,Z2047⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7052 u82 82),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z377 u24 24),Z4466,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1273,(R Z5771 u100 100),Z1273,Z1273⟩,⟨(R Z2212 u44 44),Z6566,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3194,(R Z7186 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,Z6026,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z7279 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5159 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1762 u100 100),(R Z6172 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2671 u60 60),Z6891,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3619,(R (R Z7520 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R (R Z7527 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z5165,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1783,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R Z6898 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3829,(R Z7686 u116 116),Z194⟩,⟨Z1025,(R (R Z5385 u38 38) u102 102),Z1025,Z1025⟩,⟨(R Z2052 u38 38),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u49 Z2927 49),(R Z7079 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4510,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1283 u90 90),(R Z5779 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2223 108),Z6579,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3200,(R Z7191 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4927 u76 76) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1483,(R Z6035 u82 82),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6757 u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,(R (R Z7290 u82 82) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R (R (R Z7550 u24 24) u88 88) u104 104),Z35⟩,⟨(R u49 (R u1 Z821 1) 49),Z5219,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1825,(R Z6210 u82 82),Z1825,Z1825⟩,⟨(R Z2777 u38 38),Z6931,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z247,Z3882,(R Z7731 u116 116),Z247⟩,⟨Z1081,(R (R Z5477 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2119,Z6411,Z2119,Z2119⟩,⟨(R u124 Z2992 124),Z7097,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4718,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1301 26),(R (R Z5802 u38 38) u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2327,(R Z6632 u104 104),Z2327,Z2327⟩,⟨Z3222,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z695,(R (R (R Z4993 u38 38) u76 76) u102 102),Z695,Z695⟩,⟨(R u32 (R u26 Z1511 26) 32),Z6079,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2525 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z7376,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R Z7581 u104 104),(R u65 Z70 65)⟩,⟨Z950,(R Z5276 u100 100),Z950,Z950⟩,⟨(R Z1918 u102 102),Z6248,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R Z6968 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),Z4138,(R Z7780 u104 104),(R Z295 u102 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5622 u38 38) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2146,Z6460,Z2146,Z2146⟩,⟨(R u127 Z3061 127),Z7133,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4776,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1371,Z5958,Z1371,Z1371⟩,⟨Z2358,Z6712,Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z7237 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z716,(R Z5032 u76 76),Z716,Z716⟩,⟨(R (R Z1549 u90 90) u96 96),Z6120,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),(R Z6836 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,(R Z7487 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3765,Z7633,Z158⟩,⟨Z979,Z5345,Z979,Z979⟩,⟨(R Z2024 u104 104),Z6346,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2865,(R Z7038 u82 82),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z341 79),Z4294,(R Z7850 u116 116),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R (R (R Z5753 u38 38) u100 100) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2176 108),Z6536,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3152 127),Z7162,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,(R Z4867 u100 100),Z567,Z567⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5996,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2390,Z6739,Z2390,Z2390⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7257 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z739 15),Z5134,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6154,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6871 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R (R Z7506 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z5175,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1789,(R Z6190 u82 82),Z1789,Z1789⟩,⟨(R u113 Z2732 113),(R Z6902 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3847,Z7693,(R u1 Z211 1)⟩,⟨Z1051,Z5393,Z1051,Z1051⟩,⟨Z2083,(R (R (R Z6390 u24 24) u88 88) u116 116),Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4574 u100 100),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1289 26),(R Z5787 u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2230,Z6588,Z2230,Z2230⟩,⟨Z3209,(R (R Z7199 u82 82) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R Z4933 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,(R (R Z6047 u24 24) u88 88),Z1495,Z1495⟩,⟨Z2478,(R Z6762 u82 82),Z2478,Z2478⟩,⟨Z3372,(R (R Z7307 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R (R Z7555 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5240,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1834,(R Z6219 u82 82),Z1834,Z1834⟩,⟨Z2783,(R (R Z6946 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z270 u38 38),Z3986,Z7740,(R Z270 u38 38)⟩,⟨Z1085,Z5490,Z1085,Z1085⟩,⟨Z2128,Z6418,Z2128,Z2128⟩,⟨(R u124 Z3003 124),Z7105,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z455,(R (R Z4741 u76 76) u100 100),Z455,Z455⟩,⟨(R u26 Z1305 26),(R (R Z5807 u38 38) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2338,Z6659,Z2338,Z2338⟩,⟨Z3226,(R Z7217 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z704,(R (R Z5015 u76 76) u100 100),Z704,Z704⟩,⟨(R u32 Z1515 32),Z6096,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2529 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R (R Z7399 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,Z7596,(R u1 Z104 1)⟩,⟨Z960,(R (R Z5281 u38 38) u102 102),Z960,Z960⟩,⟨Z1923,Z6264,Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6990,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z299 u102 102),Z4190,(R Z7794 u116 116),(R Z299 u102 102)⟩,⟨(R Z1127 u82 82),Z5634,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2156,Z6490,Z2156,Z2156⟩,⟨(R u124 Z3101 124),Z7143,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z512,Z4787,Z512,Z512⟩,⟨Z1387,(R Z5964 u82 82),Z1387,Z1387⟩,⟨Z2367,(R (R Z6717 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3256 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,(R Z5063 u100 100),Z720,Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6128,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6842,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R (R Z7491 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z162,Z3793,Z7642,Z162⟩,⟨Z986,Z5356,Z986,Z986⟩,⟨Z2029,(R (R Z6356 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z2881 u24 24),(R Z7043 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,(R (R Z4334 u38 38) u102 102),Z349,Z349⟩,⟨Z1181,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1181,Z1181⟩,⟨Z2180,Z6547,Z2180,Z2180⟩,⟨(R u127 Z3163 127),Z7172,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4871 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6007,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2397,(R Z6745 u116 116),Z2397,Z2397⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7263 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5149 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1735 u38 38),(R Z6159 u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6882 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,(R (R Z7511 u24 24) u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R (R Z7538 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R (R Z5199 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1813 u100 100),(R Z6196 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6906 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,Z7701,(R u65 Z226 65)⟩,⟨Z1058,Z5399,Z1058,Z1058⟩,⟨Z2104,(R (R Z6395 u24 24) u88 88),Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4598 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1293 26),(R (R Z5792 u38 38) u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6598,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3213,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z686,(R Z4945 u76 76),Z686,Z686⟩,⟨Z1500,Z6060,Z1500,Z1500⟩,⟨(R Z2504 u104 104),Z6778,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3392,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R (R Z7563 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z887,(R (R Z5249 u38 38) u102 102),Z887,Z887⟩,⟨Z1885,(R Z6227 u82 82),Z1885,Z1885⟩,⟨Z2794,(R (R Z6950 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z275,Z4034,(R Z7756 u116 116),Z275⟩,⟨Z1095,(R Z5609 u100 100),Z1095,Z1095⟩,⟨Z2134,(R Z6438 u116 116),Z2134,Z2134⟩,⟨Z3018,(R Z7115 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z472,(R Z4748 u76 76),Z472,Z472⟩,⟨(R u26 Z1311 26),(R (R Z5813 u38 38) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2345,Z6670,Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z7223 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z708,(R (R (R Z5021 u38 38) u76 76) u102 102),Z708,Z708⟩,⟨(R u26 Z1519 26),(R Z6103 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2534 113),Z6814,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7611,(R u65 Z118 65)⟩,⟨Z966,Z5289,Z966,Z966⟩,⟨Z1981,Z6290,Z1981,Z1981⟩,⟨(R u127 Z2841 127),Z7008,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4219 u38 38) u102 102),(R Z7822 u104 104),(R u15 Z308 15)⟩,⟨Z1142,(R Z5665 u100 100),Z1142,Z1142⟩,⟨(R u108 Z2166 108),Z6500,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3113 108) 124),Z7151,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4792,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1392,(R (R Z5974 u24 24) u88 88),Z1392,Z1392⟩,⟨Z2375,(R Z6731 u82 82),Z2375,Z2375⟩,⟨(R u127 Z3260 127),(R Z7246 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5078 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z6134,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u113 Z2572 113),Z6850,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3527,(R (R (R Z7498 u24 24) u88 88) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z173,Z3800,(R Z7653 u104 104),Z173⟩,⟨Z1004,(R Z5375 u100 100),Z1004,Z1004⟩,⟨Z2038,(R (R Z6364 u24 24) u88 88),Z2038,Z2038⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7049 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z366,Z4450,Z366,Z366⟩,⟨(R u26 Z1242 26),(R Z5768 u100 100),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2189,(R Z6559 u116 116),Z2189,Z2189⟩,⟨Z3175,(R Z7177 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z591 u44 44),(R Z4904 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1465,Z6022,Z1465,Z1465⟩,⟨Z2401,(R Z6749 u82 82),Z2401,Z2401⟩,⟨Z3318,(R (R Z7274 u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),(R Z5156 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6166,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2668 u60 60),(R (R Z6887 u24 24) u88 88),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3616,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3668,(R (R Z7545 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),Z5203,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1819,(R Z6202 u82 82),Z1819,Z1819⟩,⟨Z2753,(R Z6915 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R (R Z7715 u104 104) u116 116),(R u65 Z237 65)⟩,⟨Z1072,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1072,Z1072⟩,⟨Z2109,Z6404,Z2109,Z2109⟩,⟨Z2961,(R (R (R Z7092 u24 24) u88 88) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4618 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1297 26),(R (R Z5797 u38 38) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2300,Z6608,Z2300,Z2300⟩,⟨Z3218,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z3218,Z3218⟩⟩,⟨⟨Z691,(R (R Z4981 u76 76) u100 100),Z691,Z691⟩,⟨(R u32 Z1504 32),Z6068,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2515 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,Z7321,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,Z7567,(R u65 Z63 65)⟩,⟨Z940,(R Z5270 u100 100),Z940,Z940⟩,⟨(R Z1896 u38 38),(R (R Z6240 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2802 u102 102),(R (R (R Z6956 u24 24) u88 88) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z285,(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7767 u116 116),Z285⟩,⟨Z1110,(R Z5614 u100 100),Z1110,Z1110⟩,⟨Z2142,Z6448,Z2142,Z2142⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7126,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z492,Z4761,Z492,Z492⟩,⟨(R Z1364 u31 31),Z5859,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2351,Z6700,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R Z7229 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z712,(R (R (R Z5025 u38 38) u76 76) u102 102),Z712,Z712⟩,⟨Z1536,(R (R Z6114 u24 24) u88 88),Z1536,Z1536⟩,⟨(R u113 Z2540 113),Z6829,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R (R Z7410 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z7627 u116 116),(R u65 Z129 65)⟩,⟨Z972,Z5309,Z972,Z972⟩,⟨Z2015,Z6298,Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z7024 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4250,(R (R Z7831 u104 104) u116 116),(R u79 Z331 79)⟩,⟨Z1167,(R (R Z5675 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2172,Z6528,Z2172,Z2172⟩,⟨(R u63 Z3127 63),(R Z7156 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4804 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1396 26),Z5990,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2381,Z6735,Z2381,Z2381⟩,⟨(R u63 Z3267 63),(R Z7251 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5093 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6139,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6865 u104 104),Z2594,Z2594⟩,⟨Z3542,(R (R Z7502 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3814,(R Z7669 u104 104),(R Z190 u100 100)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5381 u100 100),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2048,(R (R Z6370 u24 24) u88 88),Z2048,Z2048⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z7054 u24 24) u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4478 u38 38) u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1274,(R Z5773 u100 100),Z1274,Z1274⟩,⟨(R Z2214 u44 44),Z6568,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3195,(R Z7187 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R Z4914 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,Z6028,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6753 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R (R Z7280 u82 82) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5160 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u102 102),(R Z6174 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2672 u60 60),Z6892,(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3620,(R (R Z7521 u24 24) u88 88),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R (R (R Z7528 u24 24) u88 88) u116 116),(R u1 Z9 1)⟩,⟨Z758,Z5168,Z758,Z758⟩,⟨Z1785,(R Z6182 u82 82),Z1785,Z1785⟩,⟨(R u49 Z2719 49),Z6899,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,Z7687,(R u1 Z200 1)⟩,⟨Z1039,(R (R Z5386 u38 38) u102 102),Z1039,Z1039⟩,⟨(R Z2053 u38 38),(R (R Z6379 u24 24) u88 88),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u49 Z2930 49),Z7080,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4554 u38 38) u100 100) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1285 u90 90),(R Z5782 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2224 108),Z6580,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3201,(R Z7193 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R Z6036 u82 82),Z1490,Z1490⟩,⟨Z2454,(R Z6758 u82 82),Z2454,Z2454⟩,⟨Z3352,(R (R Z7291 u82 82) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5237 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1828,(R Z6211 u82 82),Z1828,Z1828⟩,⟨(R Z2778 u38 38),(R (R Z6932 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z261,Z3885,Z7732,Z261⟩,⟨Z1082,(R (R Z5478 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2121,Z6412,Z2121,Z2121⟩,⟨(R u124 Z2994 124),Z7098,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4733 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1302 26),(R (R Z5803 u38 38) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2329,(R Z6640 u104 104),Z2329,Z2329⟩,⟨Z3223,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3223,Z3223⟩⟩,⟨⟨Z697,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z697,Z697⟩,⟨(R u32 (R u26 Z1512 26) 32),Z6080,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2526 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z7396 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7584,Z88⟩,⟨Z951,(R (R Z5277 u38 38) u102 102),Z951,Z951⟩,⟨(R Z1919 u102 102),Z6252,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),Z6970,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4142,(R Z7781 u104 104),(R Z296 u102 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5624 u38 38) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2153,(R Z6466 u104 104),Z2153,Z2153⟩,⟨(R u127 Z3062 127),(R Z7134 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4777,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1375,Z5959,Z1375,Z1375⟩,⟨Z2360,Z6713,Z2360,Z2360⟩,⟨(R u127 Z3253 127),(R Z7238 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z717,(R Z5038 u76 76),Z717,Z717⟩,⟨(R (R Z1552 u90 90) u96 96),Z6122,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6838,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3500,Z7488,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3769,(R Z7636 u104 104),Z159⟩,⟨Z980,Z5348,Z980,Z980⟩,⟨(R Z2025 u104 104),Z6348,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2871,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z343 79),Z4298,(R Z7852 u116 116),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z5754 u38 38) u100 100) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2177 108),Z6539,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3153 127),Z7169,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z576,(R (R Z4868 u38 38) u102 102),Z576,Z576⟩,⟨(R u26 Z1408 26),Z5998,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2393,Z6740,Z2393,Z2393⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7258 u82 82) u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5135,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6155,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6873,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R (R Z7508 u24 24) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R Z7535 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z5187,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,(R Z6192 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2733 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3848,(R Z7694 u116 116),(R u1 Z213 1)⟩,⟨Z1052,Z5394,Z1052,Z1052⟩,⟨Z2084,(R (R (R Z6391 u24 24) u88 88) u116 116),Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4590 u38 38) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1290 26),(R (R Z5789 u38 38) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2241,(R Z6591 u116 116),Z2241,Z2241⟩,⟨Z3210,(R Z7201 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z660 79),(R Z4936 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,Z6050,Z1496,Z1496⟩,⟨(R Z2479 u44 44),(R Z6763 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3375,(R (R Z7308 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R (R Z7556 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5243,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1837,(R Z6220 u82 82),Z1837,Z1837⟩,⟨Z2788,(R (R Z6947 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R Z271 u38 38),Z4002,(R (R Z7751 u104 104) u116 116),(R Z271 u38 38)⟩,⟨Z1086,Z5491,Z1086,Z1086⟩,⟨Z2130,Z6420,Z2130,Z2130⟩,⟨(R u124 Z3005 124),Z7106,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z459,(R (R (R Z4742 u38 38) u76 76) u102 102),Z459,Z459⟩,⟨(R u26 Z1306 26),(R (R Z5808 u38 38) u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2342,(R Z6662 u116 116),Z2342,Z2342⟩,⟨Z3227,(R Z7218 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z705,(R (R Z5017 u76 76) u100 100),Z705,Z705⟩,⟨(R u32 Z1516 32),Z6098,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2530 113),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R (R Z7400 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3743,(R Z7598 u104 104),(R u65 Z115 65)⟩,⟨Z961,(R (R Z5282 u38 38) u102 102),Z961,Z961⟩,⟨Z1977,Z6272,Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6991,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z4206,(R Z7795 u116 116),Z300⟩,⟨(R (R Z1128 u82 82) u88 88),Z5647,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u108 Z2163 108),Z6492,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u124 (R u108 Z3107 108) 124),Z7144,(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4789 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1388,Z5968,Z1388,Z1388⟩,⟨(R Z2369 u38 38),Z6725,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3257 127),(R Z7242 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,(R (R Z5064 u38 38) u102 102),Z721,Z721⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z6130,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u49 Z2549 49),(R Z6845 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,Z3794,Z7643,Z164⟩,⟨Z990,Z5358,Z990,Z990⟩,⟨Z2035,(R (R Z6359 u24 24) u88 88),Z2035,Z2035⟩,⟨(R Z2883 u24 24),(R Z7044 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z353,Z4422,Z353,Z353⟩,⟨Z1235,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1235,Z1235⟩,⟨Z2181,Z6555,Z2181,Z2181⟩,⟨(R u127 Z3164 127),(R Z7173 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4872 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,Z6008,Z1447,Z1447⟩,⟨(R Z2398 u102 102),Z6746,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7264 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5150 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1736,Z6162,Z1736,Z1736⟩,⟨(R Z2645 u116 116),Z6883,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3613,(R (R Z7512 u24 24) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z25 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z5200,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1814 u100 100),(R Z6198 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6911 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7702 u116 116),(R u65 Z227 65)⟩,⟨Z1063,Z5400,Z1063,Z1063⟩,⟨Z2105,(R (R Z6398 u24 24) u88 88),Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4602 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1294 26),(R (R Z5793 u38 38) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6600,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3214,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z688,(R Z4948 u76 76),Z688,Z688⟩,⟨(R u32 (R u26 Z1501 26) 32),Z6062,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2509 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3393,(R (R (R Z7317 u24 24) u88 88) u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R (R (R Z7564 u24 24) u88 88) u116 116),(R u1 Z44 1)⟩,⟨Z917,Z5254,Z917,Z917⟩,⟨(R Z1892 u38 38),(R Z6228 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2797,(R (R Z6951 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z276,Z4038,Z7758,Z276⟩,⟨Z1096,(R Z5610 u100 100),Z1096,Z1096⟩,⟨Z2135,Z6442,Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z7121 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z474,Z4756,Z474,Z474⟩,⟨Z1341,(R (R Z5815 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2347,Z6672,Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R (R Z7224 u82 82) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z709,(R (R (R Z5022 u38 38) u76 76) u102 102),Z709,Z709⟩,⟨Z1520,(R Z6104 u82 82),Z1520,Z1520⟩,⟨(R u113 Z2536 113),Z6817,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R (R Z7405 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R (R Z7615 u104 104) u116 116),(R u65 Z126 65)⟩,⟨Z967,Z5294,Z967,Z967⟩,⟨Z2001,Z6292,Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z7015,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4234,(R (R Z7827 u104 104) u116 116),(R u15 Z309 15)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z5668 u100 100),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2168,Z6504,Z2168,Z2168⟩,⟨(R u124 (R u108 Z3116 108) 124),(R Z7152 u104 104),(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4794,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,Z5978,Z1393,Z1393⟩,⟨Z2377,Z6732,Z2377,Z2377⟩,⟨(R u127 Z3261 127),(R Z7247 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5079 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z6135,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2573 113),(R Z6853 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3528,(R (R Z7499 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z179,Z3810,(R Z7657 u116 116),Z179⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5376 u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2039,(R (R Z6366 u24 24) u88 88),Z2039,Z2039⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z7050 u82 82) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z374 u24 24),Z4454,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1251,(R Z5769 u100 100),Z1251,Z1251⟩,⟨Z2203,Z6562,Z2203,Z2203⟩,⟨Z3177,(R Z7179 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z618,(R Z4905 u76 76),Z618,Z618⟩,⟨(R Z1470 u31 31),Z6023,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5157 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6168,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2669 u60 60),Z6888,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3617,(R (R Z7518 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),Z5204,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1821,(R Z6203 u82 82),Z1821,Z1821⟩,⟨Z2768,(R Z6916 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R Z7717 u104 104),(R u65 Z238 65)⟩,⟨Z1074,(R Z5466 u100 100),Z1074,Z1074⟩,⟨Z2110,Z6406,Z2110,Z2110⟩,⟨Z2965,(R (R Z7093 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4634,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1298 26),(R (R Z5798 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2318,Z6615,Z2318,Z2318⟩,⟨Z3219,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3219,Z3219⟩⟩,⟨⟨Z692,(R (R (R Z4982 u38 38) u76 76) u102 102),Z692,Z692⟩,⟨(R u26 Z1506 26),Z6071,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2518 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,Z7332,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R Z7571 u104 104),(R u65 Z65 65)⟩,⟨Z941,(R Z5272 u100 100),Z941,Z941⟩,⟨Z1911,Z6242,Z1911,Z1911⟩,⟨(R Z2803 u102 102),(R (R Z6957 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z287,(R Z4106 u76 76),(R Z7776 u104 104),Z287⟩,⟨Z1111,(R Z5616 u100 100),Z1111,Z1111⟩,⟨Z2143,Z6450,Z2143,Z2143⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7127,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z503,Z4768,Z503,Z503⟩,⟨(R Z1366 u31 31),Z5915,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2352,(R Z6703 u116 116),Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z713,(R (R (R Z5026 u38 38) u76 76) u102 102),Z713,Z713⟩,⟨Z1546,(R (R Z6115 u24 24) u88 88),Z1546,Z1546⟩,⟨Z2541,Z6830,Z2541,Z2541⟩,⟨Z3493,Z7422,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,Z7629,(R u65 Z130 65)⟩,⟨Z973,(R (R Z5318 u38 38) u102 102),Z973,Z973⟩,⟨Z2016,Z6302,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z7026,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4262,(R Z7832 u104 104),(R u79 Z334 79)⟩,⟨Z1168,(R (R Z5676 u38 38) u102 102),Z1168,Z1168⟩,⟨(R u108 Z2173 108),Z6532,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3128 63),(R Z7157 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1399 32),Z5991,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2384,Z6736,Z2384,Z2384⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7254 u82 82) u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5118 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z6866 u104 104) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,(R (R Z7503 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3817,(R (R Z7670 u104 104) u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5382 u38 38) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2049,(R (R Z6371 u24 24) u88 88),Z2049,Z2049⟩,⟨Z2912,(R Z7065 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z379 u24 24),Z4482,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1277,(R Z5775 u100 100),Z1277,Z1277⟩,⟨(R u108 Z2217 108),Z6572,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3196,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R Z4917 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,Z6030,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6754 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,(R Z7282 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5161 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z6176 u82 82),Z1765,Z1765⟩,⟨(R Z2673 u60 60),Z6893,(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3632,(R (R Z7522 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R (R Z7529 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z5169,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1786,(R Z6184 u82 82),Z1786,Z1786⟩,⟨(R u113 Z2727 113),Z6900,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,Z7688,(R u1 Z201 1)⟩,⟨Z1046,(R (R Z5387 u38 38) u102 102),Z1046,Z1046⟩,⟨(R Z2054 u38 38),(R (R Z6380 u24 24) u88 88),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2932 49),Z7081,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4555 u38 38) u100 100) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),(R Z5783 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2225 108),Z6586,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3203,(R (R Z7195 u82 82) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R Z4929 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,Z6040,Z1491,Z1491⟩,⟨Z2468,(R Z6760 u82 82),Z2468,Z2468⟩,⟨Z3357,(R Z7292 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R (R Z7553 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5238 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1830,(R Z6212 u82 82),Z1830,Z1830⟩,⟨(R Z2779 u38 38),Z6935,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z268,Z3886,(R Z7734 u104 104),Z268⟩,⟨Z1083,Z5481,Z1083,Z1083⟩,⟨Z2122,Z6414,Z2122,Z2122⟩,⟨Z2997,(R Z7100 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z450 65),(R Z4735 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1303 26),(R (R Z5804 u38 38) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2330,(R (R Z6642 u104 104) u116 116),Z2330,Z2330⟩,⟨Z3224,(R Z7215 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z702,(R (R Z5013 u76 76) u100 100),Z702,Z702⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z6091 u116 116),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2527 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,Z7397,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,Z7587,(R u1 Z91 1)⟩,⟨Z952,(R (R Z5278 u38 38) u102 102),Z952,Z952⟩,⟨(R Z1920 u102 102),Z6256,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z6981,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4154 u38 38) u102 102),(R Z7784 u116 116),(R Z297 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5628,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2154,(R Z6482 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z7136,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4780,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1376,(R Z5962 u82 82),Z1376,Z1376⟩,⟨Z2361,(R Z6714 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3254 127),(R Z7239 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,(R Z5039 u76 76),Z718,Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6124,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6839,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3506,(R (R Z7489 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3773,Z7637,Z160⟩,⟨Z984,(R Z5353 u100 100),Z984,Z984⟩,⟨(R Z2027 u104 104),(R (R Z6350 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2876,(R Z7040 u82 82),Z2876,Z2876⟩⟩,⟨⟨(R u79 Z344 79),Z4302,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2178 108),(R Z6542 u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3154 127),(R Z7170 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z579,(R (R Z4869 u38 38) u102 102),Z579,Z579⟩,⟨(R u32 Z1411 32),Z5999,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2395 u102 102),(R Z6741 u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3292 127),(R Z7261 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5137,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z6156,Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z6880,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,(R (R (R Z7509 u24 24) u88 88) u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R (R (R Z7536 u24 24) u88 88) u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z5196,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,(R Z6194 u82 82),Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R Z6904 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,Z7696,(R u65 Z221 65)⟩,⟨Z1053,Z5397,Z1053,Z1053⟩,⟨Z2095,(R (R (R Z6392 u24 24) u88 88) u116 116),Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,(R (R Z4593 u38 38) u102 102),Z406,Z406⟩,⟨(R u26 Z1291 26),(R (R Z5790 u38 38) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2269 108),Z6594,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3211,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z669,(R (R Z4942 u76 76) u100 100),Z669,Z669⟩,⟨Z1497,Z6052,Z1497,Z1497⟩,⟨(R u108 Z2492 108),(R (R Z6765 u24 24) u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3378,(R (R Z7309 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R (R (R Z7561 u24 24) u88 88) u116 116),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5246,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1843 u44 44),(R (R Z6222 u82 82) u116 116),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2790,(R (R Z6948 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4014 u38 38) u102 102),(R Z7753 u104 104),(R Z272 u38 38)⟩,⟨Z1093,(R (R Z5589 u38 38) u102 102),Z1093,Z1093⟩,⟨Z2131,Z6428,Z2131,Z2131⟩,⟨Z3008,Z7107,Z3008,Z3008⟩⟩,⟨⟨Z463,(R Z4744 u76 76),Z463,Z463⟩,⟨(R u26 Z1307 26),(R (R Z5810 u38 38) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2343,(R Z6663 u116 116),Z2343,Z2343⟩,⟨Z3228,(R (R Z7220 u82 82) u104 104),Z3228,Z3228⟩⟩,⟨⟨Z706,(R (R Z5018 u76 76) u100 100),Z706,Z706⟩,⟨(R u26 Z1517 26),Z6100,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2531 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R (R Z7401 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,Z7601,(R u65 Z116 65)⟩,⟨Z964,(R (R Z5284 u38 38) u102 102),Z964,Z964⟩,⟨Z1978,Z6280,Z1978,Z1978⟩,⟨(R u127 Z2837 127),Z6995,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4217 u38 38) u102 102),(R (R Z7820 u104 104) u116 116),(R u15 Z302 15)⟩,⟨Z1129,Z5649,Z1129,Z1129⟩,⟨(R u108 Z2164 108),Z6494,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3109 108) 124),(R Z7145 u104 104),(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4790 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1389,Z5970,Z1389,Z1389⟩,⟨(R Z2370 u38 38),(R Z6728 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3258 127),(R Z7244 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z722,Z5066,Z722,Z722⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z6131,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u49 Z2550 49),Z6847,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3524,(R (R Z7495 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z165,Z3795,(R Z7645 u104 104),Z165⟩,⟨(R Z995 u24 24),Z5359,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2036,(R (R Z6362 u24 24) u88 88),Z2036,Z2036⟩,⟨(R Z2884 u24 24),(R (R Z7046 u82 82) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z354,(R (R Z4434 u38 38) u102 102),Z354,Z354⟩,⟨(R u26 Z1236 26),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2182,Z6556,Z2182,Z2182⟩,⟨(R u127 Z3165 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4873 u38 38) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1452,Z6015,Z1452,Z1452⟩,⟨(R Z2399 u102 102),Z6747,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3298 127),(R Z7268 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5153 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1737 u38 38),Z6163,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2653,(R Z6884 u82 82),Z2653,Z2653⟩,⟨Z3614,(R (R Z7513 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R (R (R Z7543 u24 24) u88 88) u116 116),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),Z5201,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),(R Z6199 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6913 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,Z7704,(R u65 Z232 65)⟩,⟨Z1070,Z5402,Z1070,Z1070⟩,⟨Z2107,(R (R Z6399 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4606 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1295 26),(R (R Z5795 u38 38) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6604 u104 104),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3216,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z689,(R (R (R Z4957 u38 38) u76 76) u102 102),Z689,Z689⟩,⟨(R u32 Z1502 32),Z6066,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2510 49),Z6783,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,(R (R Z7318 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R (R (R Z7565 u24 24) u88 88) u116 116),(R u1 Z45 1)⟩,⟨Z922,(R (R (R Z5268 u38 38) u100 100) u102 102),Z922,Z922⟩,⟨(R Z1893 u38 38),(R Z6230 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2800 u102 102),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z281,(R Z4050 u76 76),Z7765,Z281⟩,⟨(R Z1097 u24 24),(R Z5611 u100 100),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2136,Z6444,Z2136,Z2136⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7124,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4758 u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1355,Z5847,Z1355,Z1355⟩,⟨Z2348,(R Z6690 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R Z7226 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,(R (R (R Z5023 u38 38) u76 76) u102 102),Z710,Z710⟩,⟨Z1534,Z6106,Z1534,Z1534⟩,⟨(R u113 Z2537 113),Z6818,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R (R (R Z7408 u24 24) u88 88) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z7617 u104 104),(R u65 Z127 65)⟩,⟨Z969,Z5297,Z969,Z969⟩,⟨Z2002,(R (R Z6294 u24 24) u88 88),Z2002,Z2002⟩,⟨(R u127 Z2847 127),(R Z7018 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4242,(R Z7829 u104 104),(R u15 Z320 15)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5671 u100 100),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2169,(R Z6508 u104 104),Z2169,Z2169⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z7154 u104 104),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4795,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1394,Z5980,Z1394,Z1394⟩,⟨Z2378,Z6733,Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R Z7248 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5081,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6854,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3531,(R (R Z7500 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3811,Z7659,(R Z188 u76 76)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5377 u100 100),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2040,(R (R Z6367 u24 24) u88 88),Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7051 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z376 u24 24),Z4458,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1254,(R Z5770 u100 100),Z1254,Z1254⟩,⟨Z2209,Z6563,Z2209,Z2209⟩,⟨Z3189,(R (R Z7185 u82 82) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4911 u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1471 u31 31),Z6024,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6751 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R (R Z7277 u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5158 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6170 u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2670,Z6890,Z2670,Z2670⟩,⟨Z3618,(R (R (R Z7519 u24 24) u88 88) u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),(R Z5212 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1822,(R Z6204 u82 82),Z1822,Z1822⟩,⟨(R Z2774 u38 38),(R (R Z6918 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R Z7727 u116 116),(R u65 Z239 65)⟩,⟨Z1075,(R (R Z5474 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2115,Z6408,Z2115,Z2115⟩,⟨(R u26 Z2984 26),(R (R Z7094 u24 24) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4638,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1299 26),(R (R Z5799 u38 38) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2319,Z6624,Z2319,Z2319⟩,⟨Z3220,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z693,(R Z4984 u76 76),Z693,Z693⟩,⟨(R u26 Z1507 26),Z6072,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2520 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3433,(R Z7350 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,Z7577,(R u65 Z66 65)⟩,⟨Z948,(R Z5273 u100 100),Z948,Z948⟩,⟨Z1912,Z6244,Z1912,Z1912⟩,⟨(R Z2804 u102 102),(R (R Z6958 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z290,Z4122,(R Z7778 u104 104),Z290⟩,⟨Z1112,(R (R Z5618 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2144,Z6452,Z2144,Z2144⟩,⟨(R u127 Z3056 127),(R Z7130 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4774 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1369,(R Z5943 u116 116),Z1369,Z1369⟩,⟨Z2354,(R Z6706 u116 116),Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R (R Z7235 u82 82) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z714,(R (R (R Z5028 u38 38) u76 76) u102 102),Z714,Z714⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6116 u24 24) u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R Z6832 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,Z7442,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7631 u116 116),Z141⟩,⟨Z974,Z5320,Z974,Z974⟩,⟨Z2019,Z6310,Z2019,Z2019⟩,⟨Z2855,(R Z7035 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z4266,Z7839,(R u79 Z335 79)⟩,⟨Z1171,(R (R Z5679 u38 38) u102 102),Z1171,Z1171⟩,⟨(R u108 Z2174 108),Z6534,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3140 63),Z7159,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4861 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1400 32),Z5994,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2386,Z6737,Z2386,Z2386⟩,⟨(R u63 Z3272 63),(R Z7255 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5128 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6144 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6867 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3564,(R (R Z7504 u24 24) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3823,(R Z7671 u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5383 u38 38) u102 102),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2050,(R (R Z6372 u24 24) u88 88),Z2050,Z2050⟩,⟨(R u49 Z2920 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,Z4498,Z380,Z380⟩,⟨Z1280,(R Z5776 u100 100),Z1280,Z1280⟩,⟨(R u108 Z2218 108),(R Z6574 u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3197,(R Z7189 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),(R Z4918 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,Z6031,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6755 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,(R (R Z7287 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5162 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1770,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1770,Z1770⟩,⟨Z2700,(R Z6894 u104 104),Z2700,Z2700⟩,⟨Z3633,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33648 ok33648)
