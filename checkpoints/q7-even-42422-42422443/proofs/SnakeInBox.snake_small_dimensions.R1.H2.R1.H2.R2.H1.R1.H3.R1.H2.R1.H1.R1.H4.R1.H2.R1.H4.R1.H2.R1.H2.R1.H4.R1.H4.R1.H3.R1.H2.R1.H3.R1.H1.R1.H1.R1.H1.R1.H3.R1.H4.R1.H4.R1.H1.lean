import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s28682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 990883184466690086) (lf 57349)) (node (lf 127005875364007) (lf 7527172381168909221904) (lf 127005875364007) (lf 127005875364007)) (node (lf 972888033719779464) (lf 819750793988456494) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930637) (lf 105014501376038) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110510650499205) (lf 117658683621400) (lf 990893080071340088) (lf 110510650499205)) (node (lf 102816619602099) (lf 963870381587218456) (lf 102816619602099) (lf 102816619602099)) (node (lf 925773) (lf 8855355989767643299894) (lf 925773) (lf 925773)) (node (lf 138555110080692) (lf 122610042863704) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 12013707411) (lf 900827140072210486) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 810733699129049116) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 1080973869248577608) (lf 5973286937) (lf 5973286937)) (node (lf 1007735) (lf 8707773004689676255240) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 963883583041880142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 98961684070444) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 1004418174752014344) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 7305676355290286866468) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3506553) (lf 7453367404769078444074) (lf 1335431)) (node (lf 7046733833) (lf 981863889644453904) (lf 7046733833) (lf 7046733833)) (node (lf 129207314800843) (lf 819754093865517108) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298240007368016167116) (lf 1004423675128807474) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1663115) (lf 918823944650850332) (lf 115455700910140) (lf 1663115)) (node (lf 29140480991253) (lf 138546787123224) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771729391762) (lf 8855337977568157040698) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 6789140484234552836104) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 107214866645050) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191374922) (lf 1117004865827668044) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445859000902036996286) (lf 6789149498030877360148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 1026932878448541828) (lf 900822184887795756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 1004411578487455764) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 8117396144929766834212) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 107212047908880) (lf 1062947375842558002) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 98959536521240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315497029) (lf 9298059832039456702516) (lf 7315497029) (lf 7315497029)) (node (lf 16040911055) (lf 122609103093820) (lf 16040911055) (lf 16040911055))) (node (node (lf 112160656195722) (lf 4496818220) (lf 8707836088069808390212) (lf 112160656195722)) (node (lf 1499191) (lf 113255335444504) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 112155823800384) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956054201) (lf 765686707470549000) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14429905047) (lf 119859854393408) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 918820091528314908) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605909) (lf 9298239990318203011150) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195139) (lf 891794094777925652) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627507527822) (lf 702640709660016656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 138546787123244) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 909832139095752740) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 8707745998485074772004) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 89620666875928) (lf 8117450199120411656248) (lf 11208302727)) (node (lf 16040452263) (lf 819754091852234776) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 837769590544482358) (lf 7449731143) (lf 7449731143)) (node (lf 1990867) (lf 1004421477447696454) (lf 1990867) (lf 1990867))) (node (node (lf 13892706439) (lf 918829992434565166) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 783712100156801052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1135043453861691456) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 8707691939896383438856) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 1080973874818842696) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 9298140883638609985564) (lf 516151) (lf 516151)) (node (lf 138553297944780) (lf 1004393985495842824) (lf 138553297944780) (lf 138553297944780)) (node (lf 3490073) (lf 8707809040083765051412) (lf 3490073) (lf 3490073))) (node (node (lf 417827) (lf 1116971880478507024) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 1117005965339246636) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 860288695038050342) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408215) (lf 828753594928267302) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548869) (lf 3178857) (lf 7231952432688632627242) (lf 548869)) (node (lf 1035927981531652258) (lf 8855337954478412857360) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118760746287240) (lf 7527172397661583638574) (lf 118760746287240) (lf 118760746287240)) (node (lf 110016824881924623630630988) (lf 882810541734133802) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 109960357789828) (lf 136352529055768) (lf 945863679390810172) (lf 109960357789828)) (node (lf 133603213615283) (lf 900822184887795736) (lf 133603213615283) (lf 133603213615283)) (node (lf 925713) (lf 1135007169977679926) (lf 925713) (lf 925713)) (node (lf 2023543) (lf 122610311299164) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 107214598209590) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 8855247889082935050268) (lf 66524816023577) (lf 66524816023577)) (node (lf 136354006221000) (lf 9150548940839411433544) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105583) (lf 972852293282758664) (lf 2105583) (lf 2105583))) (node (node (lf 10537361557) (lf 1117005968225271886) (lf 10537361557) (lf 10537361557)) (node (lf 1613893) (lf 1135006070465789996) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1004423672310235144) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 765702103586127908) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3375485) (lf 891806191687614506) (lf 1597579)) (node (lf 25841543503883) (lf 9298140877041540218896) (lf 25841543503883) (lf 25841543503883)) (node (lf 8043708269824413548682) (lf 837768492375031860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135037413930598604) (lf 1004410481391730744) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624369291) (lf 107212853379100) (lf 120953259130940) (lf 13624369291)) (node (lf 33538661720085) (lf 963880277192015896) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 9298086856935755857978) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 7969732104954111623176) (lf 2039929) (lf 2039929))) (node (node (lf 98966516703378) (lf 1080966176089964602) (lf 98966516703378) (lf 98966516703378)) (node (lf 138001260044443) (lf 927827290380304412) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439131) (lf 8855419052257054507084) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067521) (lf 8707628896098669903892) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 1117024662070427760) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 981886979388424236) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 1004393987374891044) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 891802890870947876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 927831143100301328) (lf 882806686598266936) (lf 1613957)) (node (lf 59927477723173) (lf 109955994976280) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980293) (lf 927840484922605620) (lf 13758980293) (lf 13758980293)) (node (lf 1974385) (lf 6979838012) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 113260637044780) (lf 990902975675990090) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 1135020364117164056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713690646) (lf 1135019264605519936) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389615675) (lf 8707628889501600137224) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945329673) (lf 138549404860480) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738221977629) (lf 9150503880653881835548) (lf 35738221977629) (lf 35738221977629)) (node (lf 8389369941) (lf 1135024762163740756) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 990873288056471572) (lf 3318163) (lf 3318163))) (node (node (lf 270365) (lf 7600761199080276983824) (lf 270365) (lf 270365)) (node (lf 8486430125394151096454) (lf 963880277192015916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 972882533879054372) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 8707773020082839044132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 95668450738200) (lf 891813888269008952) (lf 11208417415)) (node (lf 1966254) (lf 918833285130780696) (lf 1966254) (lf 1966254)) (node (lf 999912930287337614) (lf 9150422830154240180278) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 1062972120894373958) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 107214061338670) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772813337) (lf 85766202294300) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401673) (lf 8043699260418551283784) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227422780) (lf 972852292208787464) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627475) (lf 927853684363739212) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 95661806960684) (lf 1564847) (lf 1564847)) (node (lf 138553297830044) (lf 1004400582565707784) (lf 138553297830044) (lf 138553297830044)) (node (lf 3359007) (lf 6272640672762163413028) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 7600869285471334072336) (lf 1466531) (lf 1466531)) (node (lf 57730333745221) (lf 136347495596076) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960491) (lf 882810541465698342) (lf 7449960491) (lf 7449960491)) (node (lf 3391835) (lf 828753597881057318) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 828755796904312874) (lf 77978150488493595035746308)) (node (lf 3825524773) (lf 7896125277042280857616) (lf 3825524773) (lf 3825524773)) (node (lf 99740291233317385855918146) (lf 927837186387722286) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623227781164) (lf 1004403883919212594) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 2885804043) (lf 819744752848519196) (lf 1062957271447273532) (lf 2885804043)) (node (lf 8929061900174174208146) (lf 109955995140120) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 63227757764691) (lf 102260219052090) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986798679) (lf 6051198663690790535176) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 1080971125167358006) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 7527091322972686172188) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221000) (lf 927853679062138956) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056431) (lf 6789140490831622602772) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 119852807913507) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 918834384642424876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1062972116733624328) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 801730900605157412) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 8707836073776157229098) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 900805692213133336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 98961684168756) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 972882535221231672) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758603403) (lf 1080953531236483100) (lf 891820485338775620) (lf 13758603403)) (node (lf 12416622771) (lf 1135017065582231576) (lf 12416622771) (lf 12416622771)) (node (lf 46734814781461) (lf 927851479636181056) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 6272640657369000624136) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 109964249595968) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 1134992876326354972) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675162) (lf 981897974504915022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 7305739396888977145876) (lf 1056881) (lf 1056881))) (node (node (lf 1269903) (lf 810727101253746704) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 109955995140140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 860288694903832612) (lf 7315693605) (lf 7315693605)) (node (lf 3473729) (lf 990882084149493796) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 963877532305375248) (lf 972878680487854136) (lf 1105927)) (node (lf 25841409253391) (lf 117653515894808) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 981883680853753908) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248952557) (lf 1004413780731969604) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 119859854393388) (lf 1062964968028962898) (lf 5301985295)) (node (lf 135802102669479) (lf 136347495596056) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1135020364117164096) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 828737102253850632) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252196339615170568) (lf 927851485340483656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 8855364982673246896156) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369885) (lf 1117024657037197396) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 7969876226739257507860) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 810727101253910544) (lf 4362346513) (lf 4362346513)) (node (lf 4899528773) (lf 1135017065582231596) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 105014367158308) (lf 16577781927) (lf 16577781927)) (node (lf 3293515) (lf 972867686445547556) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 107214866432024) (lf 8707773031077955321912) (lf 1122313)) (node (lf 32439284441139) (lf 981883680853491736) (lf 32439284441139) (lf 32439284441139)) (node (lf 647245) (lf 927841584031465526) (lf 647245) (lf 647245)) (node (lf 16712097973) (lf 122609103339594) (lf 16712097973) (lf 16712097973))) (node (node (lf 1319057) (lf 900827139937992756) (lf 1319057) (lf 1319057)) (node (lf 66524816023607) (lf 85767544471580) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882073) (lf 927851480038883400) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599005) (lf 7305793433487435923464) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698373275) (lf 963882483530252364) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 1116988373152940076) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 761945) (lf 122604673794056) (lf 761945) (lf 761945)) (node (lf 3522847) (lf 7305658340891777351716) (lf 3522847) (lf 3522847))) (node (node (lf 98967120789636) (lf 7379517363785671557136) (lf 98967120789636) (lf 98967120789636)) (node (lf 5973286921) (lf 1135024762163740716) (lf 5973286921) (lf 5973286921)) (node (lf 15906726091) (lf 909832139229970470) (lf 15906726091) (lf 15906726091)) (node (lf 3318163) (lf 990883183661121574) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 972870983906459690) (lf 1335429)) (node (lf 7046897703) (lf 927820693713305616) (lf 7046897703) (lf 7046897703)) (node (lf 120410416455883) (lf 1135002771931168814) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091621) (lf 1004413779524010034) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033517067) (lf 89620667170844) (lf 990902974870536252) (lf 5033517067)) (node (lf 31339638579237) (lf 117653516058648) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361377491) (lf 1135009369000771642) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 7969660047360073564168) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 918836589504331834) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 7527109337371195686940) (lf 1531963) (lf 1531963)) (node (lf 67626206978131) (lf 9298086866831360507980) (lf 67626206978131) (lf 67626206978131)) (node (lf 2023647) (lf 7969732111551181389844) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 131948912214083) (lf 270363) (lf 270363)) (node (lf 1026932878649893058) (lf 1080963973643681836) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990891) (lf 1004393986301149204) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 7305739405685070168100) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 107212047581200) (lf 7969822200036403380274) (lf 4630683653)) (node (lf 837765199679471754) (lf 1080949679992307736) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688581) (lf 900818887158333492) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 122607895380024) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758603397) (lf 95668450738220) (lf 8117513256112264724548) (lf 13758603397)) (node (lf 12416622757) (lf 981896874993221656) (lf 12416622757) (lf 12416622757)) (node (lf 51132995510293) (lf 1080973869248479296) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775325369) (lf 8117315064743311228936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159251) (lf 113262784528448) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 8043681221830785957916) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869909) (lf 8855401038958056620110) (lf 6241869909) (lf 6241869909)) (node (lf 17249050865) (lf 8117396136133673811988) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 79170474541072) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 117653516058668) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906676901) (lf 882810541331480612) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 7748515306650433257508) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 1080971122617221136) (lf 7305793459875714990136) (lf 4764917767)) (node (lf 11745452199) (lf 138546786959384) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097464516) (lf 9150548929844295155764) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8255332435) (lf 122608700686404) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892722831) (lf 837765199141748782) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 1117010363385823256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 136347495596096) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 7748461248061741924360) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 963880282359513160) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 1080949679992766492) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766861) (lf 1004384089891045384) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326229) (lf 8117459186528457113620) (lf 3326229) (lf 3326229))) (node (node (lf 10805805200) (lf 918813493921415184) (lf 10805805200) (lf 10805805200)) (node (lf 5973286983) (lf 1080976068271767596) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642313) (lf 860280998456541222) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162451) (lf 1062939679261524004) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4899086345) (lf 112163272884248) (lf 8707809059874974351416) (lf 4899086345)) (node (lf 63225878437907) (lf 100059853537304) (lf 63225878437907) (lf 63225878437907)) (node (lf 647185) (lf 1135007169977516086) (lf 647185) (lf 647185)) (node (lf 16711983285) (lf 115461539561554) (lf 16711983285) (lf 16711983285))) (node (node (lf 5570207763) (lf 1116999922052169780) (lf 5570207763) (lf 5570207763)) (node (lf 4362543157) (lf 1116978477548273692) (lf 4362543157) (lf 4362543157)) (node (lf 66526426865737) (lf 9150512912042392404040) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980484317) (lf 8707745983091911983112) (lf 16980484317) (lf 16980484317))) (node (node (lf 51129237069845) (lf 1117004870861127756) (lf 51129237069845) (lf 51129237069845)) (node (lf 565315) (lf 98960341893164) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1004411577682149384) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 8707610890496253411364) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 918813493921579024) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1135043453861691436) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 972882534013272102) (lf 16846250155) (lf 16846250155)) (node (lf 3490145) (lf 882796793409601574) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 1062940778773151782) (lf 90117)) (node (lf 127005338427527) (lf 7600959357463881646096) (lf 127005338427527) (lf 127005338427527)) (node (lf 110514207752328) (lf 819750795330633774) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727060930605) (lf 122606687420454) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79174032212100) (lf 117660831105048) (lf 8707854095871248138296) (lf 79174032212100)) (node (lf 100617462112403) (lf 1080963973643681816) (lf 100617462112403) (lf 100617462112403)) (node (lf 630801) (lf 981884780365381686) (lf 630801) (lf 630801)) (node (lf 136355684057268) (lf 1062968272133914712) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 14161191059) (lf 918841538581725238) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 7379508363183486566428) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901657) (lf 1117002666804412488) (lf 8120901657) (lf 8120901657)) (node (lf 14093889000144529899582) (lf 7969939270536971042824) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10478164998020239958042) (lf 981897981551394894) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630403) (lf 963869282075574316) (lf 1630403) (lf 1630403)) (node (lf 876579) (lf 972882532000006152) (lf 876579) (lf 876579)) (node (lf 3375405) (lf 7453250307880231714852) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3539321) (lf 8117450191423830261802) (lf 1597575)) (node (lf 7046897673) (lf 1080943082922999824) (lf 7046897673) (lf 7046897673)) (node (lf 120410416439435) (lf 9150404814656219037748) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416036) (lf 105015306682418) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 927831143905607708) (lf 990910671452045372) (lf 11476787339)) (node (lf 33538930286629) (lf 918844280247222296) (lf 33538930286629) (lf 33538930286629)) (node (lf 1089990970752647314) (lf 9150485882748046737466) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 738665109706276872) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 963877535123947578) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550600218) (lf 9297996768450533867548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388745191374874) (lf 1135019264605585484) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8658067577) (lf 747678906030800916) (lf 8658067577) (lf 8658067577))) (node (node (lf 10551816850932691550222) (lf 1117010368419266646) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1630279) (lf 918836583665713196) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 105013293416468) (lf 1597603) (lf 1597603)) (node (lf 3473723) (lf 828752498369429540) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 900827137522073616) (lf 8117450195821876772914) (lf 13221568645)) (node (lf 33538124898341) (lf 100059182366744) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315628109) (lf 918833285667848244) (lf 7315628109) (lf 7315628109)) (node (lf 16040911023) (lf 122609640030268) (lf 16040911023) (lf 16040911023))) (node (node (lf 112160656146564) (lf 109962102112300) (lf 1062957271447568452) (lf 112160656146564)) (node (lf 31339772796967) (lf 963883575726948376) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419557713788998) (lf 981896874993221696) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153058410315055288) (lf 7231889363602151653384) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 48929945346069) (lf 131952334995520) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723570860077) (lf 7896125283639350624284) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294557) (lf 981902372551442516) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 909808493555843092) (lf 3219847) (lf 3219847))) (node (node (lf 2214830105) (lf 6862891436130552741904) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 918844280247222316) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 1004413778584485924) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 891802893152731172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 107212852920344) (lf 882806689014251576) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 837768490630152216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302181903) (lf 7527109351664846848054) (lf 5302181903) (lf 5302181903)) (node (lf 1990835) (lf 1004423676470984774) (lf 1990835) (lf 1990835))) (node (node (lf 13892968591) (lf 927837191689322542) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 810733698323677212) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 7600977402648716738632) (lf 5973401685) (lf 5973401685)) (node (lf 68726792364093) (lf 882780298319200264) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 1117002669690388552) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 9298239962830412316700) (lf 516143) (lf 516143)) (node (lf 121510666272924) (lf 860280996443275272) (lf 121510666272924) (lf 121510666272924)) (node (lf 3391773) (lf 8117540251321749930004) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 1134986279256424464) (lf 1351843) (lf 1351843)) (node (lf 5973286981) (lf 1135020364117164076) (lf 5973286981) (lf 5973286981)) (node (lf 1925227) (lf 1004403883113906214) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 7231952430489609371686) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 90119) (lf 3211625) (lf 7305739408983605051434) (lf 90119)) (node (lf 1035923583015338118) (lf 9298059812248247402512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 7600959373956556062766) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 972882534281707562) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 109960827576454) (lf 138551552344088) (lf 972885277557686332) (lf 109960827576454)) (node (lf 6863008549520194945170) (lf 918836583665713176) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396716463577138528272) (lf 900822184887844922) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8121147479) (lf 1062972122370768988) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 963877534855512118) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 9150395794262824747036) (lf 8120639513) (lf 8120639513)) (node (lf 14564376776) (lf 8855419050058031251528) (lf 14564376776) (lf 14564376776)) (node (lf 2105567) (lf 990866691792273416) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 1117005970372755534) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943860034904130) (lf 837769590141796396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 105012488110088) (lf 1990885) (lf 1990885)) (node (lf 3440943) (lf 8707628904894762926116) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335443) (lf 3391869) (lf 8707755008982864412714) (lf 1335443)) (node (lf 58827026571307) (lf 9298239956233342550032) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634004080183119200394) (lf 9150422829054728552500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399366860) (lf 1004411580903374904) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13624500363) (lf 963877533110681628) (lf 1062970465587003452) (lf 13624500363)) (node (lf 93089501971846011145191444) (lf 981894675969933336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972369429) (lf 1080966172667183162) (lf 48933972369429) (lf 48933972369429)) (node (lf 66527500640313) (lf 8117306057544056471560) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 98966046916740) (lf 1116999922454822970) (lf 98966046916740) (lf 98966046916740)) (node (lf 855786745484361882) (lf 85767544635420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 138003407855819) (lf 9298140910026889052236) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 801722104512135188) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 1135039058432458864) (lf 1564833) (lf 1564833)) (node (lf 56630687883271) (lf 1080966172666970156) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047258181) (lf 860280998322323492) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 909817289648865316) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 927848735286345744) (lf 891813885987225656) (lf 11074183301)) (node (lf 1351112876580225060) (lf 112155286667288) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 130306960629963) (lf 8855364995867386429492) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584194665) (lf 12818645052) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301739535) (lf 13086916652) (lf 1062960569982451786) (lf 5301739535)) (node (lf 101717107957927) (lf 117653516222488) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 113255335444544) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255266907) (lf 6789203534629336137736) (lf 8255266907) (lf 8255266907))) (node (node (lf 48932092846101) (lf 138551552344128) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311925) (lf 9298077833243826683932) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241820701) (lf 1080983764853276756) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 81370840268820) (lf 3326211) (lf 3326211))) (node (node (lf 2214797329) (lf 8043483056850111528976) (lf 2214797329) (lf 2214797329)) (node (lf 8486466154191170060422) (lf 981894675969933356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1004421475165995044) (lf 16040911047) (lf 16040911047)) (node (lf 3162443) (lf 7969939285930133831716) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 107214061027352) (lf 8707755016679445807160) (lf 13355901063)) (node (lf 16107552912) (lf 927840484519739416) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998050958) (lf 9297996782744185028662) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 1004421477716131914) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187983) (lf 1080959579020197934) (lf 1187983) (lf 1187983)) (node (lf 66524279136309) (lf 900805692213264412) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901719) (lf 8855355999663247949896) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 990866690986704904) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 927853686511222860) (lf 14698111123) (lf 14698111123)) (node (lf 35738222010401) (lf 900815587817930796) (lf 35738222010401) (lf 35738222010401)) (node (lf 1827035) (lf 860288693024784392) (lf 1827035) (lf 1827035)) (node (lf 3408159) (lf 6789149506826970382372) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 8855247882485865283600) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 138546787287084) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181262891) (lf 1004410480183771174) (lf 7181262891) (lf 7181262891)) (node (lf 3490139) (lf 8707691956389057855526) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 8707691958588081111082) (lf 1106053)) (node (lf 2617548809) (lf 8043699229632225706000) (lf 2617548809) (lf 2617548809)) (node (lf 99740291179273090748661770) (lf 963865983540953134) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091627) (lf 122607492366386) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033287691) (lf 878301993364799516) (lf 108858631045180) (lf 5033287691)) (node (lf 8929061901273685835922) (lf 112155286831128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 63228026216531) (lf 981886979388473402) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 6789068426640514777096) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 102265520652346) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475188) (lf 9150404801462079504412) (lf 136351858475188) (lf 136351858475188)) (node (lf 16644776136) (lf 7896134317226884448332) (lf 16644776136) (lf 16644776136)) (node (lf 2056415) (lf 738671706776043540) (lf 2056415) (lf 2056415))) (node (node (lf 14832378013) (lf 119857706909780) (lf 14832378013) (lf 14832378013)) (node (lf 97926681115943859833552900) (lf 927841584031383596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 860277698713649172) (lf 1990887) (lf 1990887)) (node (lf 3227955) (lf 8707664933691781955620) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 8707854088174666743850) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 918820090991050776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5167996997) (lf 1116991671687970868) (lf 5167996997) (lf 5167996997)) (node (lf 7449731119) (lf 1004421476508172344) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279621) (lf 1080971123422527516) (lf 8117477227315245695044) (lf 10537279621)) (node (lf 12148170917) (lf 927853678659469336) (lf 12148170917) (lf 12148170917)) (node (lf 51133264076869) (lf 109956800512064) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872528070709319761976) (lf 6789149491433807593480) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 3691192343) (lf 112161125400640) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 7527172387765978988572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 1080977167783460942) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 7453313349478921994260) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 79169132363792) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 112155286831148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1004403882979688484) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 90166933291044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 981874338628845584) (lf 990893079265771576) (lf 2617319431)) (node (lf 61026049810471) (lf 119852807585816) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738501) (lf 1080962874132299828) (lf 14832738501) (lf 14832738501)) (node (lf 140753663541484) (lf 1004418178778546244) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956875) (lf 131952334995500) (lf 990910672257384536) (lf 9731956875)) (node (lf 100617327796375) (lf 138546787287064) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 117653516222528) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 7231952413996934955016) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210760) (lf 927851487487967304) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538661785629) (lf 9298086840443081441308) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718556749) (lf 1135039055815114836) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178773) (lf 8117450179329202356244) (lf 3178773) (lf 3178773))) (node (node (lf 270353) (lf 837748699420786704) (lf 270353) (lf 270353)) (node (lf 48933166964805) (lf 927853678659469356) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 122606553202724) (lf 15503777959) (lf 15503777959)) (node (lf 3178833) (lf 8707836070477622345764) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1677795335) (lf 13086752792) (lf 7969939296925250109496) (lf 1677795335)) (node (lf 63225610018867) (lf 1080962874132037656) (lf 63225610018867) (lf 63225610018867)) (node (lf 5302231057) (lf 100061195796534) (lf 5302231057) (lf 5302231057)) (node (lf 16980533429) (lf 1062972121162809418) (lf 16980533429) (lf 16980533429))) (node (node (lf 10805715081) (lf 107214463991860) (lf 10805715081) (lf 10805715081)) (node (lf 3825655833) (lf 963856087935975452) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 7896134315027861192776) (lf 5973385289) (lf 5973385289)) (node (lf 139105067180253) (lf 7453367386077380771848) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 981896882039767116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 1135002771930857516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1056861) (lf 882810539452432392) (lf 1056861) (lf 1056861)) (node (lf 3178789) (lf 7969741127546529169444) (lf 3178789) (lf 3178789))) (node (node (lf 125355399856260) (lf 837748699823554576) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047028745) (lf 1135026961187029036) (lf 7047028745) (lf 7047028745)) (node (lf 15906726059) (lf 1004413778718703654) (lf 15906726059) (lf 15906726059)) (node (lf 3375457) (lf 91266444918822) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 990885382684377130) (lf 1597573)) (node (lf 7046750217) (lf 7896134284241535614992) (lf 7046750217) (lf 7046750217)) (node (lf 129206509478091) (lf 6863008549512073887796) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057823949) (lf 1004418177570586674) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171595) (lf 107212853215260) (lf 111057654333500) (lf 1171595)) (node (lf 31339638579221) (lf 119852807749656) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410953375891) (lf 7527172404258653405242) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 666607518621007880) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 918841538850160698) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064487979) (lf 7600896313666168111132) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278171) (lf 963882476215369804) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023615) (lf 8117306064141126238228) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 131954482479188) (lf 270359) (lf 270359)) (node (lf 918844288368394372) (lf 1116992771199516716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925315) (lf 860288693830090772) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 7453313358275015016484) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 89619861700624) (lf 972875381952970802) (lf 4630814725)) (node (lf 1053944579064422562) (lf 1116978477548142616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551710789) (lf 7896107282434980642868) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194287) (lf 1062972119954849848) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771571773572) (lf 100066497314860) (lf 8707809066472044118084) (lf 85771571773572)) (node (lf 12416622741) (lf 1080976068271767576) (lf 12416622741) (lf 12416622741)) (node (lf 1761367) (lf 1117002666804314176) (lf 1761367) (lf 1761367)) (node (lf 17249018073) (lf 747672311913824264) (lf 17249018073) (lf 17249018073))) (node (node (lf 14429642899) (lf 13086916672) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 8855337961075482624028) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869901) (lf 8855419053356566134862) (lf 6241869901) (lf 6241869901)) (node (lf 17249018097) (lf 828743702276407316) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 963849490866044944) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 119852807749676) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876165) (lf 1004410480049553444) (lf 1876165) (lf 1876165)) (node (lf 3195205) (lf 7969876235535350530084) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 1116982327450206224) (lf 7453367412465659838520) (lf 4765048839)) (node (lf 11745452175) (lf 95661806960664) (lf 11745452175) (lf 11745452175)) (node (lf 1695823) (lf 9150566944242804670516) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 1062957277017636932) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 95668450885678) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 1135024762163740696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 138546787287104) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 7969822176946659196936) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 963880284506996808) (lf 6107144219) (lf 6107144219)) (node (lf 95509714816837451367415836) (lf 1116978477548601372) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 121510733389981) (lf 860277697908342792) (lf 121510733389981) (lf 121510733389981)) (node (lf 3375385) (lf 7969903248337021779988) (lf 3375385) (lf 3375385))) (node (node (lf 303139) (lf 927820693310373904) (lf 303139) (lf 303139)) (node (lf 7047028807) (lf 1135019264605519916) (lf 7047028807) (lf 7047028807)) (node (lf 8121098345) (lf 1004396186532397094) (lf 8121098345) (lf 8121098345)) (node (lf 3227987) (lf 6789167522324991524902) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4899151881) (lf 113260637044760) (lf 8117540271112959230008) (lf 4899151881)) (node (lf 92487031301390908245950482) (lf 900819985864507416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583948817) (lf 8855337975369133785142) (lf 7583948817) (lf 7583948817)) (node (lf 16980418741) (lf 122609640210514) (lf 16980418741) (lf 16980418741))) (node (node (lf 5570453523) (lf 878304194132918326) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542169) (lf 1134992876326191132) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 9298086864632337252424) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153060609606910172) (lf 7969885227341442498568) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569883) (lf 113255335444515) (lf 51131384569883) (lf 51131384569883)) (node (lf 581699) (lf 900818886352863276) (lf 581699) (lf 581699)) (node (lf 942181) (lf 909832137216704520) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 6789167521225479897124) (lf 3162407) (lf 3162407))) (node (node (lf 3691372583) (lf 927820693310537744) (lf 3691372583) (lf 3691372583)) (node (lf 119310502125705) (lf 6715425586424339398702) (lf 119310502125705) (lf 119310502125705)) (node (lf 15772246187) (lf 1004421475300212774) (lf 15772246187) (lf 15772246187)) (node (lf 3514795) (lf 891803992664358950) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 801734196187250730) (lf 155653)) (node (lf 127005875298439) (lf 900799095949033488) (lf 127005875298439) (lf 127005875298439)) (node (lf 972888033719779464) (lf 837765193840148526) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722466349) (lf 1062954526560845862) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 900799099506311300) (lf 119859854393368) (lf 1062950674377801784) (lf 900799099506311300)) (node (lf 133602945179827) (lf 1116992771199516696) (lf 133602945179827) (lf 133602945179827)) (node (lf 925769) (lf 1080963973643927606) (lf 925769) (lf 925769)) (node (lf 138554707312820) (lf 1062972122102333528) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 12013723795) (lf 927841589735833654) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 7527082315773431414812) (lf 4362543129) (lf 4362543129)) (node (lf 66526426767385) (lf 1135017065582329928) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105595) (lf 8707809033486695284744) (lf 2105595) (lf 2105595))) (node (node (lf 10478164998020038606868) (lf 1080977171206242382) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663171) (lf 1080962874132037676) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1004421473286946824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 7969759141945038684196) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3187075) (lf 882798992432857130) (lf 1204363)) (node (lf 1400875) (lf 1134986279256752144) (lf 1400875) (lf 1400875)) (node (lf 129206509461643) (lf 837768491032854580) (lf 129206509461643) (lf 129206509461643)) (node (lf 1080994218402152652) (lf 122607492726834) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624270987) (lf 927848736091652124) (lf 118754235842620) (lf 13624270987)) (node (lf 33538930286613) (lf 927851479636181016) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929206034056095482002) (lf 9298059835337991585850) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 7231862342004387381256) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 981886984287633466) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 900805692213428252) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388745191309338) (lf 8855401037858544992332) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658067569) (lf 6789167512429386874900) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 1080983770423492698) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 927843783054671916) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 122605479460884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 8707691955289546227748) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 918823943845543952) (lf 8117513246216660074546) (lf 1220741)) (node (lf 59926403964965) (lf 102258474057752) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625468997) (lf 8043699249423435006004) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040714415) (lf 118760074313788) (lf 16040714415) (lf 16040714415))) (node (node (lf 112160656195716) (lf 109964249595948) (lf 972886378143219782) (lf 112160656195716)) (node (lf 65424633258023) (lf 1080977167783411736) (lf 65424633258023) (lf 65424633258023)) (node (lf 12617969311018801217558) (lf 1080976068271767616) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056315) (lf 7305676339897124077576) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346057) (lf 131954482479168) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723570860061) (lf 8043699236229295472668) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 1080981565829988436) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 945837291111677972) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 702640711002193936) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 927851479636181036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 945860936114782244) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 8707755005684329529380) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 10939105304) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 16174669969) (lf 98960341893144) (lf 16174669969) (lf 16174669969)) (node (lf 131405532717255) (lf 837769591886659638) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 108864469794886) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 927848737299611694) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558581) (lf 819740897712635932) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 918844280784126024) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020102025499227553884) (lf 891787497708158984) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550643867) (lf 1117002671837872200) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 9298275991627431346204) (lf 1564859) (lf 1564859)) (node (lf 138553297944732) (lf 1004396184519131144) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490077) (lf 972858890352525332) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 810727102059282448) (lf 1368227) (lf 1368227)) (node (lf 7047028805) (lf 117653516222508) (lf 7047028805) (lf 7047028805)) (node (lf 7315742795) (lf 105014501015590) (lf 7315742795) (lf 7315742795)) (node (lf 3490135) (lf 7969822193439333613606) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3178861) (lf 7453313361573549899818) (lf 155655)) (node (lf 1035927981061849222) (lf 7600977371862391160848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033081294923) (lf 900815588623450158) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630434348) (lf 105014769811498) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 109960827576452) (lf 89620667007004) (lf 990899676335603772) (lf 109960827576452)) (node (lf 8929061901273753084066) (lf 981886979388424216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728595) (lf 918836583665762362) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 129755190755432) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 981884785264377910) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 9297969746852769595420) (lf 136901614297269) (lf 136901614297269)) (node (lf 16644776150) (lf 9150666034429723279432) (lf 16644776150) (lf 16644776150)) (node (lf 2105535) (lf 1062924286098735112) (lf 2105535) (lf 2105535))) (node (node (lf 14832345243) (lf 117653516222499) (lf 14832345243) (lf 14832345243)) (node (lf 97926090784102505085681668) (lf 100059853537324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 122604674154504) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 6789203550022498926628) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3416479) (lf 8117513241818613563434) (lf 1597587)) (node (lf 32438613270539) (lf 85764859985944) (lf 32438613270539) (lf 32438613270539)) (node (lf 8634058123378647646346) (lf 900818886352961588) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 1004413779926663224) (lf 1957999) (lf 1957999))) (node (node (lf 10537279627) (lf 981874339434151964) (lf 129749620686908) (lf 10537279627)) (node (lf 11363464596172608667668) (lf 1080973869248479256) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 51132995625029) (lf 1135009369000935482) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259286072) (lf 738665112659066888) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 810733704834072708) (lf 1135009371618508858) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078634) (lf 1080949679992602652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029675210) (lf 9150666036628746534988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 828743699323617300) (lf 1056889) (lf 1056889))) (node (node (lf 1826977) (lf 1135043458626453624) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 1116994970222805036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258149) (lf 860285396368900132) (lf 7047258149) (lf 7047258149)) (node (lf 3408193) (lf 945846087204700196) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 89619862028304) (lf 909828284765143096) (lf 13221666949)) (node (lf 1351139265865949226) (lf 113254932512792) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14832738507) (lf 9150512901047276126260) (lf 14832738507) (lf 14832738507)) (node (lf 8657969261) (lf 14966128700) (lf 8657969261) (lf 8657969261))) (node (node (lf 5301723147) (lf 117658683621420) (lf 8117540285406610391122) (lf 5301723147)) (node (lf 101717107957911) (lf 119852807913496) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1080977167783411776) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 801715504489578504) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846089) (lf 918844286085726280) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738221912093) (lf 927827290783072284) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389369933) (lf 1117012562409111636) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1062930883168141332) (lf 3211529) (lf 3211529))) (node (node (lf 4362346521) (lf 8855139796094808195088) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 1080973869248479276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 990896932388569124) (lf 16040911015) (lf 16040911015)) (node (lf 3195211) (lf 8117513238520078680100) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 107214463729688) (lf 7969903268128231079992) (lf 13356032135)) (node (lf 1966224) (lf 98961684070424) (lf 1966224) (lf 1966224)) (node (lf 1071978770998018190) (lf 900819985864589366) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 1004423676739420234) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 1080971124630487086) (lf 9731956873) (lf 9731956873)) (node (lf 4362543159) (lf 918820090991181852) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 9150503904843137646664) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025498287898684) (lf 74773770502152) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12550627467) (lf 112161125466188) (lf 12550627467) (lf 12550627467)) (node (lf 70922862567481) (lf 918829986595848236) (lf 70922862567481) (lf 70922862567481)) (node (lf 1827031) (lf 1004403881100640264) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 747687702123823140) (lf 3440927) (lf 3440927))) (node (node (lf 3557138469) (lf 9150395787665754980368) (lf 3557138469) (lf 3557138469)) (node (lf 57729259970569) (lf 1080981565829988396) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 891817740720455718) (lf 16040960235) (lf 16040960235)) (node (lf 3539291) (lf 882796790993616934) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 882798990016872490) (lf 1138821)) (node (lf 7046750245) (lf 8855355968876922372112) (lf 7046750245) (lf 7046750245)) (node (lf 99740291233316286277107722) (lf 1080959575597416494) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507057873101) (lf 882810542271004722) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2885902347) (lf 837759151358033948) (lf 1062958370958917692) (lf 2885902347)) (node (lf 1482805) (lf 113254932676632) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 1080966172667019322) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 666607515668217864) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 107214866481210) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513974) (lf 837755296893321244) (lf 16644513974) (lf 16644513974)) (node (lf 1794139) (lf 8855365009061525962828) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 7231862348601457147924) (lf 2056383) (lf 2056383))) (node (node (lf 14832345237) (lf 119859854393428) (lf 14832345237) (lf 14832345237)) (node (lf 125907840344261) (lf 100061195714604) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 1004392886789505044) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 828752495416639524) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 1062942977796407338) (lf 4630585349)) (node (lf 102816082649227) (lf 85767544340504) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241755211) (lf 1135006070465888308) (lf 6241755211) (lf 6241755211)) (node (lf 16175194347) (lf 1004423675531460664) (lf 16175194347) (lf 16175194347))) (node (node (lf 13758505093) (lf 1116999920441557020) (lf 909834883848290372) (lf 13758505093)) (node (lf 12148170901) (lf 112155823800344) (lf 12148170901) (lf 12148170901)) (node (lf 51133264076821) (lf 963880277192015936) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130777) (lf 747672308961034248) (lf 16712130777) (lf 16712130777))) (node (node (lf 5838675991) (lf 112163272884288) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026805) (lf 7600959364060951412764) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 1117005965339295822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056833) (lf 7748461254658811691028) (lf 1056833) (lf 1056833))) (node (node (lf 1826971) (lf 918813493921251344) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 113254932676652) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 105014366797860) (lf 1941733) (lf 1941733)) (node (lf 3522881) (lf 1062939679261163556) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 981891930814890000) (lf 101162049568824) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 131948911886360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15906480325) (lf 1116991671688134708) (lf 15906480325) (lf 15906480325)) (node (lf 1990771) (lf 1004421477313478724) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 131954482479148) (lf 8707854113463434182744) (lf 9731956871)) (node (lf 135801968418983) (lf 981902372551442456) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 119852807913536) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 7305739390291907379208) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107194376) (lf 109962102210632) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570810925) (lf 963856087936303132) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718556701) (lf 14966128703) (lf 68725718556701) (lf 68725718556701)) (node (lf 3277077) (lf 882786897804951572) (lf 3277077) (lf 3277077))) (node (node (lf 532513) (lf 79169132527632) (lf 532513) (lf 532513)) (node (lf 57729259987013) (lf 112155823800364) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 1062954526426628132) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211601) (lf 990882084955062308) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1677795333) (lf 109964249595928) (lf 8117513249515194957880) (lf 1677795333)) (node (lf 63225878454323) (lf 1116991671687872536) (lf 63225878454323) (lf 63225878454323)) (node (lf 647241) (lf 1080963973643763766) (lf 647241) (lf 647241)) (node (lf 16980582629) (lf 1004421478253002834) (lf 16980582629) (lf 16980582629))) (node (node (lf 1204243) (lf 963877534721294388) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 981870486713892892) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 8043708267617806041160) (lf 8120901717) (lf 8120901717)) (node (lf 17249050861) (lf 7969876220142187741192) (lf 17249050861) (lf 17249050861))) (node (node (lf 1286173) (lf 1080976071694614604) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 819754091852234796) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1585337443753328672) (lf 1004410478170505224) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3227941) (lf 8117315080136474017828) (lf 3227941) (lf 3227941))) (node (node (lf 1026919682161262724) (lf 9297996761853464100880) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745161) (lf 1117024657037197356) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 945860936248999974) (lf 16040943819) (lf 16040943819)) (node (lf 3408225) (lf 1062940778772791334) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 93465468174378) (lf 1138823)) (node (lf 3825508361) (lf 8855364976076177129488) (lf 3825508361) (lf 3825508361)) (node (lf 113813212455051) (lf 819754092523339828) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091597) (lf 972882534818578482) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1269899) (lf 900809546141335580) (lf 972892974139195452) (lf 1269899)) (node (lf 33538661834789) (lf 131948912050200) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089990970954113218) (lf 7600959380553625829434) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 6125057697579801018376) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840614172431630340) (lf 927843788759089210) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064422427) (lf 837755298235498524) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626072694859) (lf 981896874993287244) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958111) (lf 738671709728833556) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 136352529055828) (lf 270351) (lf 270351)) (node (lf 8412634141899923931268) (lf 1135007169977434156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1004403881905946644) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 7748461263454904713252) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122437) (lf 837759150552727568) (lf 990889780730888242) (lf 1122437)) (node (lf 1053937981793255562) (lf 1134992876326060056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625469003) (lf 8855337974269622157364) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 107764957872188) (lf 16040943823) (lf 16040943823))) (node (node (lf 918820095555354756) (lf 102265520603180) (lf 8117540277710028996676) (lf 918820095555354756)) (node (lf 12148056213) (lf 1117004865827602456) (lf 12148056213) (lf 12148056213)) (node (lf 48934106587207) (lf 1135017065582231616) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018041) (lf 8707610875103090622472) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159239) (lf 117660831105088) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504365) (lf 9298059818845317169180) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389369947) (lf 9298140911126400680014) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 8707691946493453205524) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 1080943082922508304) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 131948912050220) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876133) (lf 891817740586237988) (lf 1876133) (lf 1876133)) (node (lf 3227973) (lf 8117450188125295378468) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 1116999919636250640) (lf 7748515317645549535288) (lf 9597689991)) (node (lf 16040452267) (lf 918829986595848216) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 9150666023434607001652) (lf 5302214727) (lf 5302214727)) (node (lf 2023667) (lf 1004413780866187334) (lf 2023667) (lf 2023667))) (node (node (lf 13892706443) (lf 107214061174830) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 1135026961187029016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1117024657037197376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 8117396129536604045320) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107127819) (lf 981894683016511560) (lf 6107127819) (lf 6107127819)) (node (lf 532543) (lf 1134992876326518812) (lf 532543) (lf 532543)) (node (lf 139103053766813) (lf 1004392885984198664) (lf 139103053766813) (lf 139103053766813)) (node (lf 3424537) (lf 7969939277134040809492) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 79170474704912) (lf 319523) (lf 319523)) (node (lf 4899528713) (lf 113255335444524) (lf 4899528713) (lf 4899528713)) (node (lf 7584161865) (lf 860285396503117862) (lf 7584161865) (lf 7584161865)) (node (lf 3277139) (lf 765703200144965670) (lf 3277139) (lf 3277139)))) (node (node (node (lf 79791760533807327459983364) (lf 113262784528408) (lf 972878681561825336) (lf 79791760533807327459983364)) (node (lf 92487031319405306755432466) (lf 927841584031383576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 630857) (lf 9150485880549023481910) (lf 630857) (lf 630857)) (node (lf 138555110080740) (lf 1004423677678944344) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10134659219) (lf 100066497396790) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 783712102706954268) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426865689) (lf 963880277192114248) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056891) (lf 891787499989942280) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 113262784577614) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 918833285130780716) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1004413776705437704) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 765702100633337892) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120685952352403462) (lf 1116971880478670864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 6862999539014284247086) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 990896932522786854) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539297) (lf 909818391173873702) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 828755793951522858) (lf 286725)) (node (lf 819750800901554310) (lf 8043681215233716191248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118760746303624) (lf 95663149285422) (lf 118760746303624) (lf 118760746303624)) (node (lf 68726792233005) (lf 1062972118746890278) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900799099506311300) (lf 131954482479128) (lf 909834881834975292) (lf 900799099506311300)) (node (lf 102816485367955) (lf 102258876825624) (lf 102816485367955) (lf 102816485367955)) (node (lf 598033) (lf 1116992771199762486) (lf 598033) (lf 598033)) (node (lf 138555109966004) (lf 120959097700444) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 14161207443) (lf 927848737836482614) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 810733700471226396) (lf 8120705081) (lf 8120705081)) (node (lf 136903762043081) (lf 8855401035659521736776) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105591) (lf 8117540244724680163336) (lf 2105591) (lf 2105591))) (node (node (lf 10478164998020239958036) (lf 1080977173353726030) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1728707) (lf 1116991671687872556) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 990896930509520904) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 8117333094534983532580) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3219847) (lf 8707746001783609655338) (lf 1335435)) (node (lf 32438747504683) (lf 9150548910053085855760) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226456770) (lf 7379535397975390371892) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135039063399416012) (lf 122607895019576) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 11476885643) (lf 89620667334684) (lf 1062968266563715132) (lf 11476885643)) (node (lf 31339638464533) (lf 109956800512024) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076883) (lf 9298077849736501100602) (lf 51133264076883) (lf 51133264076883)) (node (lf 9150697582724241866934) (lf 7305649318299359805448) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771907383428) (lf 981891933633462330) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 918820090991345692) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 9150548943038434689100) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 765693304540315668) (lf 1056893) (lf 1056893))) (node (node (lf 1319063) (lf 1117012567442522202) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 102260219002924) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 860278799299035172) (lf 1876069) (lf 1876069)) (node (lf 3178813) (lf 882795691481989156) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1351813) (lf 918841536031588368) (lf 8117540267814424346674) (lf 1351813)) (node (lf 59927477723179) (lf 4295327768) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871749) (lf 9150503893848021368884) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855513644349823500462) (lf 122610311200828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 112161125400620) (lf 1062958370959196230) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1117005965339246616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788950) (lf 1117004865827602496) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389615707) (lf 765686710423339016) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 136352529055808) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221977645) (lf 8855355975473992138780) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241820749) (lf 1117010363385823316) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 972858889278554132) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 7526974222785304559632) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 109956800512044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927751) (lf 1004418176631062564) (lf 7449927751) (lf 7449927751)) (node (lf 3211591) (lf 7969903257133114802212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 13086588952) (lf 7969885253729721565240) (lf 13355835527)) (node (lf 1425552) (lf 900818886352863256) (lf 1425552) (lf 1425552)) (node (lf 1071978770998051014) (lf 8855274924974350483510) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 122608834904134) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 95668451049518) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 837755296490553372) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 7896125307828606435400) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020102025499227553852) (lf 909801896486076424) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14698127515) (lf 1135017068199903304) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 837765192095219756) (lf 1564855) (lf 1564855)) (node (lf 1135028616763637916) (lf 860285394489851912) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522845) (lf 8707836061681529323540) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 7379508356586416799760) (lf 1400995) (lf 1400995)) (node (lf 4899512329) (lf 131948912214060) (lf 4899512329) (lf 4899512329)) (node (lf 7315742763) (lf 122606687060006) (lf 7315742763) (lf 7315742763)) (node (lf 3359067) (lf 8117396146029278461990) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3195245) (lf 7969822195638356869162) (lf 155659)) (node (lf 8486322024707295297670) (lf 918813494458548240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081278475) (lf 918829987132964910) (lf 50033081278475) (lf 50033081278475)) (node (lf 110016824868412175078228012) (lf 122606955855914) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1138699) (lf 878297595318222876) (lf 107759119401020) (lf 1138699)) (node (lf 8929043885775664726162) (lf 1116994970222805016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 50033618231379) (lf 927843783054721082) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896983) (lf 129757338239080) (lf 7986896983) (lf 7986896983))) (node (node (lf 7748434236364146507923) (lf 981891933365026870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630964) (lf 819740898383806492) (lf 12416630964) (lf 12416630964)) (node (lf 136354006221000) (lf 9298239987019668127816) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056439) (lf 6272631656766815633428) (lf 2056439) (lf 2056439))) (node (node (lf 10805813397) (lf 117660831105108) (lf 10805813397) (lf 10805813397)) (node (lf 97926681079912863791333380) (lf 900819985864507436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1062954524547579912) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 801730897652367396) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 8117540263416377835562) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 85766202163224) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 918833285130879028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 1004418177973239864) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758505099) (lf 981891931620196380) (lf 7969885260326791331908) (lf 13758505099)) (node (lf 101716973740197) (lf 1117002666804314136) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995624981) (lf 918844280247222336) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872496543862660726840) (lf 8707601867903835865096) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 98966516703364) (lf 109962102112320) (lf 98966516703364) (lf 98966516703364)) (node (lf 1126004372998078618) (lf 1116978477548437532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8191345281055680184474) (lf 963883575726997582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 7231952420594004721684) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 79167790186512) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 1135009369000722476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 1004400584444756004) (lf 7315693637) (lf 7315693637)) (node (lf 3440961) (lf 972867685371576356) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 107212048072720) (lf 945857082320977976) (lf 13221798021)) (node (lf 1433647) (lf 5637505048) (lf 1433647) (lf 1433647)) (node (lf 15906480331) (lf 963869282075836468) (lf 15906480331) (lf 15906480331)) (node (lf 16175194349) (lf 1004411581708681284) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723143) (lf 119857706909740) (lf 8707836095766389784658) (lf 5301723143)) (node (lf 101717107859607) (lf 131948912214040) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1117005965339246656) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 8707664918298619166728) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210772) (lf 918844288233209928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311917) (lf 8043708243428550230044) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241755165) (lf 1135026961187029076) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 7748515297854340235284) (lf 3457297) (lf 3457297))) (node (node (lf 270361) (lf 9297861653864642740240) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 1117002666804314156) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1004423674189283364) (lf 16577781959) (lf 16577781959)) (node (lf 3244363) (lf 8117540260117842952228) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 107214597963800) (lf 909828286778523704) (lf 7305658333200028598407)) (node (lf 1466419) (lf 963869282075574296) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 918834384642506806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582643) (lf 111063493050442) (lf 16980582643) (lf 16980582643))) (node (node (lf 1187977) (lf 1135002774548742190) (lf 1187977) (lf 1187977)) (node (lf 35737953558553) (lf 927827290380140572) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106505241) (lf 9298077857433082495048) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599021) (lf 1062924286098374664) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698111115) (lf 112163272949836) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 95663149137964) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827023) (lf 105012487749640) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 7231871364596804927524) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044026257412) (lf 819734301314039824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047159881) (lf 1117010363385823276) (lf 7047159881) (lf 7047159881)) (node (lf 16846266603) (lf 1004411579695415334) (lf 16846266603) (lf 16846266603)) (node (lf 3244381) (lf 972868784883204134) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 891806189405831210) (lf 1204357)) (node (lf 3825524745) (lf 9298077826646756917264) (lf 3825524745) (lf 3825524745)) (node (lf 99740291233317385788735498) (lf 1116988373153251374) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127639757) (lf 1004411580500721714) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033385995) (lf 878304192388087836) (lf 972888576092618812) (lf 5033385995)) (node (lf 33538930286643) (lf 5637668888) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020455122562727954) (lf 1116994970222854202) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 7231790284410349322248) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 900827140340645946) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644513972) (lf 7379535384781250838556) (lf 16644513972) (lf 16644513972)) (node (lf 51133398278219) (lf 9150512914241415659596) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 7748371182666264117268) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084564) (lf 131948912214051) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112713432342661) (lf 963870381587218476) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 860278798225293332) (lf 1892515) (lf 1892515)) (node (lf 3326259) (lf 7231952429390097743908) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 828760191998033970) (lf 2483200005)) (node (lf 129205167055019) (lf 981870486713761816) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315497035) (lf 7600959377255090946100) (lf 7315497035) (lf 7315497035)) (node (lf 16175194343) (lf 105015709335608) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758603409) (lf 1134996726765027356) (lf 7969939303522319876164) (lf 13758603409)) (node (lf 101716973625493) (lf 963882476215304216) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 981894675969933376) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130745) (lf 7969741112153366380552) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 113260637044800) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026797) (lf 900805693018800156) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 1135020364117213262) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 7969822183543728963604) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 927820693310210064) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 5637668908) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 122606552842276) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 7453367401470543560740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 1080953530431176720) (lf 1062950674377441336) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 136347495268376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906611405) (lf 1135006070466052148) (lf 15906611405) (lf 15906611405)) (node (lf 7986896979) (lf 107764958167108) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745239183) (lf 138549404860460) (lf 1062970465587101788) (lf 11745239183)) (node (lf 135801968418967) (lf 1080981565829988376) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 131948912214080) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 7453313342881852227592) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 109964249694280) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 981870486714220572) (lf 68723570810909) (lf 68723570810909)) (node (lf 105181121517887267174711324) (lf 860268901815189512) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3293461) (lf 8707745989688981749780) (lf 3293461) (lf 3293461))) (node (node (lf 10805813393) (lf 900799095143497744) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 981896874993221676) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161895) (lf 1062972118612672548) (lf 7584161895) (lf 7584161895)) (node (lf 3244369) (lf 8707854084876131860516) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1677860873) (lf 112161125400600) (lf 945857083797553208) (lf 1677860873)) (node (lf 63225610002451) (lf 837769590141796376) (lf 63225610002451) (lf 63225610002451)) (node (lf 925775) (lf 1116992771199598646) (lf 925775) (lf 925775)) (node (lf 16980582581) (lf 1004423677276291154) (lf 16980582581) (lf 16980582581))) (node (node (lf 3422724115) (lf 1116991674574110772) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 1080949679992438812) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385241) (lf 8855365006862502707272) (lf 5973385241) (lf 5973385241)) (node (lf 141304224653533) (lf 882780300735184904) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537051025429) (lf 1080976073842098252) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705568800) (lf 837768490630152236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 843877) (lf 891817738707189768) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 747687705076613156) (lf 3309861) (lf 3309861))) (node (node (lf 1026919682161262724) (lf 900799095143661584) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502125765) (lf 1135039055815114796) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943787) (lf 1004418176765280294) (lf 16040943787) (lf 16040943787)) (node (lf 3440993) (lf 7453367402570055188518) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1062942977796046890) (lf 1204359)) (node (lf 7046897701) (lf 9298086833846011674640) (lf 7046897701) (lf 7046897701)) (node (lf 120410282221707) (lf 7379517383576880857140) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127590605) (lf 1004421476105519154) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1400971) (lf 900827138327379996) (lf 990907372917112892) (lf 1400971)) (node (lf 33538661834773) (lf 136347495432216) (lf 33538661834773) (lf 33538661834773)) (node (lf 981902380672499858) (lf 900822185693216826) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 6272631650169745866760) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371454885892) (lf 102265520816186) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 32439015923739) (lf 8855274910680699322396) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 1080976068271833164) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958079) (lf 8707601874500905631764) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 138551552344148) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 102258876825644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990851) (lf 122605479100436) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 7969822192339821985828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 89619861864464) (lf 97863514685490) (lf 10000343173)) (node (lf 1053944578863022218) (lf 95660598984728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241755205) (lf 9150485879449511854132) (lf 6241755205) (lf 6241755205)) (node (lf 16040943791) (lf 122608834625596) (lf 16040943791) (lf 16040943791))) (node (node (lf 112159850840196) (lf 10939269164) (lf 972885278631592004) (lf 112159850840196)) (node (lf 828761849185206420) (lf 1135019264605519896) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 65426781003847) (lf 927853678659469376) (lf 65426781003847) (lf 65426781003847)) (node (lf 16711884985) (lf 6789167505832317108232) (lf 16711884985) (lf 16711884985))) (node (node (lf 14429642887) (lf 119857706909760) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 7600977378459460927516) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869853) (lf 9150666037728258162766) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 882786895388966932) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 1116971880478343184) (lf 1826959) (lf 1826959)) (node (lf 127007083520135) (lf 136347495432236) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 1004411579561197604) (lf 15369543845) (lf 15369543845)) (node (lf 3260741) (lf 882795693897973796) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 1134996725959720976) (lf 7969876246530466807864) (lf 10134560903)) (node (lf 11745419407) (lf 95663149137944) (lf 11745419407) (lf 11745419407)) (node (lf 7449731147) (lf 9298276004821570879540) (lf 7449731147) (lf 7449731147)) (node (lf 2056435) (lf 1004418178912763974) (lf 2056435) (lf 2056435))) (node (node (lf 11745222791) (lf 900827139535339566) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 1117024657037197336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1135039055815114816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 828737105206640648) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 1080973872671359048) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 8855419025868775440412) (lf 516155) (lf 516155)) (node (lf 139103053652125) (lf 860278797419986952) (lf 139103053652125) (lf 139103053652125)) (node (lf 3473689) (lf 8117513229723985657876) (lf 3473689) (lf 3473689))) (node (node (lf 352291) (lf 1080943082922672144) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 1080977167783411756) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 1004400584578973734) (lf 8121032777) (lf 8121032777)) (node (lf 3359063) (lf 765703203097755686) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110510650499207) (lf 13086916632) (lf 8707836081472738623544) (lf 110510650499207)) (node (lf 92487031319406406267060242) (lf 100061195714584) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 7583932489) (lf 918834385179476022) (lf 7583932489) (lf 7583932489)) (node (lf 1135043461781422260) (lf 118760074444888) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 10403094675) (lf 107214598045750) (lf 10403094675) (lf 10403094675)) (node (lf 3825639449) (lf 6862999529118679597084) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 981894675970031688) (lf 8120901705) (lf 8120901705)) (node (lf 1056887) (lf 8707754990291166740488) (lf 1056887) (lf 1056887))) (node (node (lf 10478164982626875818004) (lf 963883580894396494) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 680003) (lf 927840484519739436) (lf 680003) (lf 680003)) (node (lf 942183) (lf 945860934235734024) (lf 942183) (lf 942183)) (node (lf 3244331) (lf 7231889378995314442276) (lf 3244331) (lf 3244331))) (node (node (lf 100617059360903) (lf 1134986279256588304) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760746303684) (lf 810743596075876398) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941613) (lf 1004423674323501094) (lf 1941613) (lf 1941613)) (node (lf 3162467) (lf 972868785957175334) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p28682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131a8e1c1810ecf1edc3b3519383aa464a8e0c15f0d9a46fe2478522a37b1b541964fb9846e0cb278bcf171f723c542578fbc873f010c1cf4f65a17e3d9425c90d2a37718dc31a85a4a3731fdc40ec81f103946de0e4854b0ae946d618582f5060e29e28d9c30b060e21ca8d3c061007e020a8bac5bf22e92eb61bc8039023a45dc1c844a18cda1282542d1a715092c865d68b2f16420cdc57c44a1821a12828d8ca9f151e0cdc52b51af928e0c1444451938e6a15d48a38686975b464c5df8339175946b6022808ca3571654011820ca2430124890432f86ca0cba8d4c04100c2020a8d3c30505e631da1d0c04f07412a1654282ed153d469608184a2a347006c0118082a343007c041519f8ada14328cec293005e08d40b68330a337018410651998ad615b424e51978ba21734390427b83c209ea8c9c341069a325a84fc3870206128278dcf1b097212c484f4f1b9e36464a8cac6d5065d464e846909f07fa12ac8514f1b896a12bc0be908907fa427278bd1931e2e12b478d5193897212c47e6507f8bce077c123907ea2731ce489c5191870e12828c7ca7b05da2a428c6c5b903e5462e01f808886630d94198518986ca1b5419851878bf602ac11f41f783c616f415981f6a30b077402981fca307190c31f85a4871b0de41c650afa30642fc1f090aea3070fb41eb90c4a01f0fb42d5839098473afc7928149201d0bae1758a6194c2460c60e83091845460e17782f7186529861758a7514c20bc453251818e1e1c1436150f986fa17ac87c917ca2ff0d9432f8663065945f60ef8099046545e60f19178a2f716bc1c947c18fe21f020fac5bf009e07d23abc7f10ead45e602381f6a2ef1f0c3acc7a90eb145d602781f2a1db174c87651738e2a1c441018262a2e313d42ba43758e4e0d740ea834f06e945be3948372a2cb078c15e9164a2db0de422085af071d45ae06287370e4145a61c1856f0ada0f328b3c09904611e464128790a2cb012c0fa474d821a1292163c361058d01f601a838f00fa1d343dd516389c613b455a514186ba45028b0c035071d082e0f2806d04c2082a8afc2cb21d9457627184ed15a5456e0508428a2b315b4315802f02c207028abc48908ee28328aac7ab0f1320cc3c451538fea1d8e4168762818b1b4436785a48183030400a80c4a2a30794105514f814210aa876c1e521d94536369855d0df5452e0ad852488d715bc071846aa293028421651478f661fe63fd87f8a28b011c0f9514386c20bb48a0c1d506ed44fe0229111005d44f6366815f064144ee1b286dd227318d439051378ad60d9436f8720a26b19742d286970d0541fe2c2907f0c1d44ce2e4805b07651d36413874c8e7f1cfc83e513181de020a0f8c04703e144be36a8720a25b1d243ba512b829e44a63ef88330eb5449610d8fe4a2471f143dc507f901a20943ff50518bca182a81cc03d01de02fa408c0bb0312063c0e047dd871e183c3bec7bd0e932064408473f8b6a41fc3a4873f0b7a3e7c2dd905f0076076c2d3858f0b1a161c7188e330efa07bc10a82211fca3b6c030820d0416097c8288f37054240e4169803d005e04243ee81c0a0a3163c2c6803f005e44443eec0f301051df62de8f9f0b6a41fc12490508e7f16f47cf85bb20be00ec1bc85b520fe169c894873f224a0e3a39fc5bd1f3e16d483f9123011e00740ed858f0b0e1ee439f877d042a3f941058259049e1f7480751298876028483647498eee1d243e085bd1f3e16ec82f803b06f2169c8948441071d44a62dd912520bd449e352814105b917762ee860aa24b0f9483e47cb8f9620943dc5123848a027c807512188a60e8288fc6a50282136a40ac1c9034615d43b488330fe51d5640a8754a23b14940d187e9105a1daa88dc1350d16054c35891178ec21fec410461186c204cc34682c90d621e6c419881a825f1b4c2984129825e005c094408d813e02ea045c08d0026022a004c437001118361c291168af318442bc860c824b444409251198bca10f430751178bf602ac21551158dba0cb2889c09f04b208f2888c0ff01fa0702235c64508d5443e2b7864508dd3e1e1238f869f073e0c1238faa87370e041cd510d80d600ba87ec1e9056a439a004c009000643f2885c56f08d5442612c826aa1ef43dc3be5107904a1f2a882c38107411f1639f87c4a1eb0e0487a5103904a1df2880c7c70f99001e00380030fbb179c11847458e8a1f7287fc0090002202e2e183b08e871d0c40547c78e861f1a87ec5e508250ade0f182b703e143ee1c0839ea1f3104c3c9c7930f0143de412880ca1eb16ec1d047d183c607c23c9c7490fa107ce0f181f28ef720943bd477f8f2620643bf50f383c607da3a7c8170e9d18ae09d813f005d189e31585890c4d43c609e8139005d43be36981670a6143b6036820ca1d715ac20c846a8d0f0d741ba46818d0e162c34042eba1d643b418182eb14f143b68758c7705d22a7a875c2fd05ca0bec5424c9389ee13d42718ad89753324c1a38335175214e45d34c93a1d6324c19e85391775324e29c8c92a1d72edc874c33d192141ce83984a709664172839d05f095a41ca873c1010cc60a3a693cabd09da349a872c16302ce10b2871d0550c96415a870c4891401437e2418a08a1b3012486c50dd808a04b27afc4a909663d7a86dc379096e0e3286cc4490741) (ReplayFast.packedGroup 6 0x1ff43da9253228149d62fd910aa4e71ce430e925ea4e3122462e926d8e7249b2937c3b908d147760e484f7022a47748db526d88f2120c6268c4724d718e4934c61d0ca5499e8768406a4cb16242cc8682a44b08f411c85fb2449498e1dc846ca4c30ed41ff525f8df61c44329525d822a05fa92dc7e90fe9496634381830eca1eca926c1650daa07041978197015a02cc92652578166456292ac16102c600ba929c30514e949460998152a13f198484f524f82ca4622926d0f121cd47768ee8154a4971c1c38786faa4931a7439046678cce1c82923c63304a9491602590f2a42b0d4490a524382b21b2419152418be608ea91fc5bb21f548f6394923b8d0e1bac91cc8070f594836369816724190e6e024839aa46f1de43e152358d9a1034292523386e648c63b08152a45f43c416f522d8dbe14d2915c693245304dc26452278ec6060a05ec045017948960b88532a4471d8c3b5522182be1b34191521f82be14928edd1db14e948760309150a43716dc1cc5219a3f21a1a90bc13502a548563948686a42716e48bc521182ce14ca907c5d30795483620c8532a41713dc53a5209883211aa903c419240b05c436f8532a4070ed42345201822a06028ffc1c723fb1ccc34351fb8c76194a8fcc7510f6547de39a8686a3eb11ac13551f3808243ca8f8d153030547be06c91e2a3db05640c151eb8a9631528f4c0a10185476e2388481189a317406c863908da30cc1da91db23254706182836e8ec31d843d951bf82b61b1c8df51b58c66095a3a2c7450f7d46ce3638522a35f15d4375919d900e1fd2542c135150945ee27b8c54a2e3200c3f9516f80ba017c0e051678e8e1dba8b0c63908d9450e01e80bb22730074041511b8c72194a889c3b509b943e602087d0a1b71c9c807c5510ae93ee6086866d05212a163ae8152906f07a48ce4811808a20423eec3790fb920d634591c080fb0de403e483389e2446a418c72d22e1184617b8610905b0da47dc482b806a403a413c6d12271209604c90f8903f46cc8d74819a36a2a1240bc35d22dd202e1bc917a8ff70de48b047f18bd6459a3f5c37b1015105e39a91428767079c889437786ba0dda12ac36304a908ce0ef82328463077c118437d86fa105a1d6c37b07590d861bd83b285930d8416441fd83ba07f212bc36304ad104e1be841283df076c0f7427f83c209fa13ec1e104f90dce1ae837286e30d741b8436f86ba0dba1c7c379071d1ede01c90da87170de41c5439386f20e4a24ac37f09290ebe1bd83ae87630dec1d8476d8f6e1db23dac7b70f69068e3fd81a28ecb1fec3b247a98ff61faa3a8c7fb0ea11d863fd876080231ea400847798f521de23cbc7a90f2d1d1e3f887468f1b205c3c64787902e1e1a3ccc81f0f311f8e40f87e2900f20b441547e9905a1fa23d0c82d0f411e164168784900720cc401474b90661d2a3f3c8330fcd1f7e41987de8f3f20cc3cf479b90661e6a3f7c8190fdd1f5e40c87d68f9f20643e747d5904e1f523ffc8250ffd1cf6412873c8fb320943ec4703906e1c0a402c8350e05200e41887028b0b200c2c24801900216123ffc7ff0b091dc640385848edf20142c241a38ede068a3b6c77103451da63b681a28e971da40d140118e9600423a3c74700211d063a080108e7b1cf400851e7809a4412190c35f06410c8e1af8322882b0df420a441186fa104224bc37f092d3d7e25b8f5e825f15ac09751c983aa47228dec36523790e7e1c0839ea33707948cd5121870244821d0c381074146561b29194a34b0e1c8d2515f8ba6457a0f8c1e303e1479639a9140a2fb17ac8be517381be45ca8adc38522b51d36336874ca2930e148a4513d86be44f28a7c385229d44ce1bd9132a22b0d9488a50ef8aba43ba15bc04b056d098e1b4826288df15bc237423983ce08e211ec1e7047908ee0f3823aa1b30e1486c439d87020e72296c56b0a590e661c08398885f0e142174429870a10a2213c385084d439e0f490e688d315bc23444678ade119a236c56f08d90b6e1b382da85bf0d9c16f42e186ce0b8224ec38709390cce1b28332865b0d94196432b86ca0caa106c1e5041908260f28208841f0794107423f83ce08fa145c1e905150a3e0f4828e894b0e1c252449f870e127a103c1e5040d0f2e1c183ca89bf15b426f44dd8ada137226dc56d09b50b661b382d885bb0d9c16e429383d20a4a146c1e905190a460f482908483079c12043cd87060f321e4c38307910f161c183c4878f0e0c1e3442b870a10aa216c3850859128e1c384a289af15b426b44d98ada13628f1c63921d514d62b585348a6315ac298452f8ad614ba299c56b0a6543961c290e4a3a30e0c8e851ab8b7245128ccc3872331461e0f391868b47168c8d551658b7a45920fac1e303e9447e2b6911ea24f0d9c89351e1809a43d28efc14f23bb1fdc3aec81f0eb9082e2e9820a8ed71dac0d151db89da31628ecc5492325475e03b8ea08fcb1fec3f2479d903e1e728eac34f170d474e30986190b4904be0b7812ea3a301b42e983cca39f07a436a86cf0525036e06f80db005d0e461bc8390a39b006c2c681f2a39716540119150a3931cd42ba51578902455a8e2c3392389463e8e48305231d472654882f318d912861c384a0a38f0d348e2c54b2325470639691c1091e1f9c3f48833105a1fcc3f091710336)) (q (ReplayFast.packedGroup 6 0x3792656c7751bfa10fc65647758236365c95b8da717f60a5495c8de11bd216cc01d81ef0eee1f043ba8de11bd2377408d8d97086637c4022819523d137866ee811b23c2365a6eecddd08a637a26eec431195b4ae408d8d97256e369c5fd82950b6600ec0f787770f821dd61c783cf07a20f9c6f6919d1abd0e76293914882371dd496392b71b4e00dc5fd82951bc20e746fe92d10eee1d5c2a5811a873b378496392b71b4e00dc1ce8bfb052a4ae496887730eee1e443ab811b1bf2380465682b10d7e37946ee833906a209f42bd8655259619f2700cdf90eea161c2dd85b51c0237a470284b11bea4b5c1f692d51abd4b5e96887770f824adc6d3803722d94b561e783d51bda132c03183ca995b1dd408892b717f64b4c65652cd813217ac20a4df98eea37e425b92d49bc31dd46f08df9096a12dc96b4de19bc20d9c35f83149bc31dd408892b717f637840a3814b1abe37e494e8cad9bd212c46fa92c5057d1dd696392cd1bfa4b445fd8295256e369c01b87770eae047c96c8cad1c0a4a843ba874925720e746f283510c1e4b4c2208de8995b4adc6d38037258e2fec14a92cd1bfa4b443bb8757023e0e741b286f91bca0ce41a88caca5b34adc96c8da6a59b4b1c95b8da7006e2fec14a92d1259a1dda968d2b71b4e00dc96892d98b5a3802968d2b71b4e2fec14a92b903dd4b363ab92cc873b0e746f252cda59a047a1ced2d1073a377296bcde925a637f296acde925a716ec89052d1a56e369c7008bfb0562087c6f04c01868a2e7a52dc36706d2300417b8a5aa5734ae46f252cf88aa4412966c17d1bc94b2e95b8da717f60a5401b81ef0eea1d246f2817d1bfa1be48908e051bd24a84220860ea593198433e52c781f203dc6fa8ddd258b0d941b392c3821a19b414952b180924412950c5e7256237621ced2b9254108ce22a839c800b000c00282330efe09f295cd2b71b4e092412192b8a5430d945cf92bf25414b062de81f2a57f0d941b492a2a57b2efc17a8b8ca5772efc1778b9aa57338149598dd8a56f1c7c3868369256b09a48d58652a5670d941b49240a5630d941b485e30bca09040558df0a55f0d9c35f8310a1bb065486e52ad8df21a02955c3e10b8601541b052a98b760e7a953c65b01f61252952c10302554a762dd929b87fa0e7a60fc367183e299c1778c2c97f72fec94c8ddc97f707c46d3836725360d9c1b4929d17f60d9460d8b75044e3764951c09f04714a8618d8dd8a53b0d9c187929d1bc20bb41798a64a53f0d9c187529da53237741b3929d1b4e4a6e14c929aa53b4a646ee836722ca365c14d929b861e378294cc36506ce4a5e331828ca52b0d9c1b4928980c2081a504c4f12511280e1af86c9100519ae335848908ee280a335ca0908f233da333c66b0ccd1bae36486eaa21b0704935910ca52705c436f8530a523034c06a802e864305643648320a51f1a8c170528d8d2604dc164524386b2089c921528b8aa2060a944c1350d16131a943c47714994a16878802f05060b7289fc09f03ce44fa8bdd17b090a11dc67c5283890a11d45a8528188ee2cea8f8d1f10ae9493617b81330d1a0b22684d24d15a213cc5574ad995b234225f9d28117e614fc57d52818a7a154457a4ad98a022b6293ec6030dd949ee0a084dea4f314f451e5275839e054a684d2751a12140c554527589d613b45574ad989fe13a456c52718d161ab25cbc133026a2e5a936c5031a4d49ae08581070381498e931854d0aa228ca931cabf0a9e28f2681c50109ee340a926c4ff09ea2a9a912c54d0a9e151c5ae520d949e152c51651fd8bb63d928fbc36502ca07028f5c0e10c72498a8edc165066147562a484f7232545ee68684751a7d317e39886030d8e14f43754c5b847a18f493a47b18c8a038c23647a183aa0c8e11383370d9a057c8fb83230f0f1e843d64783813e09562f9823c833b18c419b8227049a1e0c3c387890f6209540ce91fc98b307548fb4c558d9a487a626c5592419311e238848308fa280a61fc165232930ce20f8171244a0cc2615c03d01752e1e0db82e091f323e40c04b0b826a068a53ac14109b914be1c383850a5d107e20f816f0a6527b60b581c091f31d943d247698eba1da247bc0450175148647c88f71616148453a8c3f13da075c62c8c33189a15bc06c8b87069e0cdc62f8c2b06ca493261fd27118be475453acb0b0a42316c47c88f718aa075c62c8c4d0ade036431c846d23b6317c8f58c4708fa30fc1dc83b5015a02cc0178161032e444453a850d22f639128f5c73924d5476e62a91eb188e153423e91db187d47ae93c8c5498b32c2c2388c5898ab316c4f68c5524da317a62ac9ed03a630cc8fb87b30ff229d462a854918bb13dc8e44c5b98ba122462d89eca33b018c8c54c5b9616120462cc0b7188d1486585853723d6311c93d89ed24fa30cc8ce91d518be157462d8c5508fa11c40ea8735187e313406c8639221611b420583a3076a316424784e30aea1fdc3f987e30fce130c3808520a4ff036431c83b508d949f68f58c470902317293dd1eb0906311a918d23106ed49e605b8b0aa417444409551eba33a2c2c2af8c5f23ab4754619519d98aa14dc905516fa2de020a8a0d19d0ae92c2e58591eb18661cd48a05277869a4962905cc332416464a929c75d0f5e0dda8a0cc55161630cc0e3920b0aea) (ReplayFast.packedGroup 6 0x4139800317f637446de8d5b1bea0f846dc8c9f07ae36aa120c28b04e6000c5fd836506ce0da41038209252a014400e8591048239e46e88dbd1ab636ac6dc83e1193f10c422484551b8237542f2845d01321fac88084128517000c1458c9f1ba10a2e1458e79993e000a145c36900060d9c10485c10b5609cc2188bfb252a357c1c787bb0e86388c32485e10d520a2a711c36904d1381633091909c0303e408e4df98dc637826fac03b006a356a6f4c6610b49368e1b283670cc60a4a139c003193e09ca6bfc2f706122e3264fc36706d2327a6afc3d507da35da64fcde9193d355e2c88628993f0d9c1b482070eeb004c0f943d786ca0d9c1b4823b0eea08e2139cd5f04e609d613a85ad0b5636e213ace570b663742139cd5f000609cc94a8bfb1cca395c6c583d7037a0d9c1b48207041200742c8826922c210ac2018e6f08ba10cc67142738006357c13a82731afe327c6ab4d838b2218826abc21f04424a546b54c9f8006357c5fd836506ce0da494a8207041209dc00e85910482368c1108d771ace358c35f82bb07aa360c2028d571ade12dc18d8c9e9b47000c94a8d5f044235ca6cbc5c1041135fe0018d5f04ea0d9c10f8221252a0c546b54c27a52a000a60fc5870b22189213ac2731b7209d41454a638be2453a400c5b50df219f2145c36710320c546d8427597f636f46e8836706d209d494a8d5b040e082413b801d003e16442c98dad06ca0da41208dab03c201541ea85c306f20a2c3dc87c507620d8422d84bb085646446e08dc50bd6365a145c37910560aec35f8d93096e372213acdd11b62088c6fa427384e609d41078db905162fec6de8dd107aa200494a8d7f0d7e356c6c98dc9080a0524533480184e609d41078bfb252a36f46dc8dd107aa36c42018c1e85170d9c17583111b6109d66fc880104e6083c5fd828b1cca08845fd827485170a2c1ea83d7184d0a2e1458a63184e087c94a929f1ad5298e07b8221043a38dc5318bad096e12e473f8e870d7e4ab2531c36702920c4435f8e7e900309cc1078bfb1bf20a2c40080711c020f5c1108da31c0a4abc71b8a6325663832702c1b90e3613742028e7f187612f484f8e7894c7298c7254e0197f608847324a6386ca0d9c18d8c2518360bbc531480197f6309c4008274984f4a546c548019bf20a2c5fd836506ce0da41ea821f1002081c10492951ad600742c892af048210146b1831b184d37e672b8df18442161233fc5990cfd083e14a820f1bf236e46f88e149bf337e414a820f1b5a37f46d88d7f1b260a7c6da4d7f8b6a2fec6de92951ab6015401a8dd107aa170c0dc871b255e13746e48d7f0df2373425983910f721f141b084bd213e37126fec2971b6937e614a828b053a20026bfc36706d235fc3424d87a52a35ba400d2951c9608846b7428b841e388c11092951acd09de1b2836706d2361c103427397f60d941b3836904e609dc14588011b0f007c1498d7f8b260822400c36706d2081a145c36706d236b410380610442359a107c36506ce0da4146828b0b26007c107476f86ca0d9c94b8e148bbb0f541f6827484ef0d941b38e571cca37447468e2300764b14331828d056a39e414a8da31c9612c412481ef0eee1f041e8839084e709cc72b8dd11d1a4a546c58bfb1cca0f5c02a803b06ce0da42ee8e6f04120d941b485910b8209dc11d8e0c8bbb2fec38f81bd06ce0da4104859108da453a13cc5910b82453c22d83b084e709e46fc82730b0b4a546b9427384e64a546c7427384e61dbc6f685850bce37f22c2c2730ede177432d85848edf4a546bd458580762fec1b38369040e082494a8585003a16446bb8d7f0f8a10b41ea87b90a4e0e3c2228d868bbb09cc1bc911903c220043e3858597f60d9c1b4820704124a54028801d0b2235dc6bd842b07aa116c3f5427380760de488c81e1081610ec2f28e011c0a09cc3b785850f821d242ee838ea2332fec1b383690b82170c10780611aed380638a83650e3e0d9c1b48e010b2217f4107801d0471381621d803b17f607bc3bb87c1071e0f5413ad2951aed09ce1b2836704ea09cc6314e0186ca0da4122823b1bfb4a546b14df984f237d694a8d5a84f307845fd836506ce0da41108207041236e46de8dd500a200742c885930b820de401a83ed048236ac2f382771b8210ac22d87eb0f8a1f1c3dc88010ff6196c6fa8dc484ef179c1bc81e106ca0d9c21d8099071e1ee43ff873d04f209dc6314df586ce0da42228dcd0a4e0284251842d003e16441074df1853a38f26f6c36506d217ec05582409abf000c1b383691abe37a62c382089bcb10dc3054d279a4e49b455b4ddd8eae047a6ecc5eb0825349e25d84eb1a4d357e6af8002944f289c27689be9b4f03440d147418f8e1d026cbc65b0ffd357e1b38369195b4414009820697f70d9c1b485d300da083a3bac591003a083a1cfc5f12291046e2db91048007046c6cb8cad1bd247846568de9256e369c21884551c0a16c49508ddd0006441c4068dd90c1d000e6568de9256e369c5fd84551c0a4a840d987750e2a11242998df10066357c00184311bfa046c6cb8413082a117428b8ded1bea0fe48d2858b073d2fee6568de917f611547024bfb995a37a43ba8dfd256e369c5fd8295089237c46ee8de11bb34afc1228dd89bc316c40f7912d223137763ba8dfd0dc6))) (q (q (ReplayFast.packedGroup 6 0x127a6c5c6612331127e081849e9b0f0b0413d4d7b808246326bbc5b9248935ce2b5856f1acf17c42134d6380c60f1a376c7270dd9357e5ae8c9f8a7a2d5a648c6df02e20cc2644c7290d8e48ea2eec5e50b5e1772643c06d241d31de2a48c6f906246e43564c6ba5064a0459a4c69a4f228da631c73b0d85318639c912e983b49ac8c84a278a06289a60dc7170ca5003624a800d06c12ff6369852c975f145c68e4a778be6189212ac25904a9296e2f8842a904b140c55a48238b2245423eec5fb08591efe28987bf0e761c823dfc5130d32142a3d3c5e50c9637921f0c5c307c201541d842738b860f841394797859608323c0c75902391dbe352927a8eab0f141e6806308111d1e01d81ee8af703ec14e827d03de1e443b9422f838e4962116c22d045e459a1cec0fb0cb6125a1adcda710090b0e37c82778b6a1a120eec1dd01ed083e2f8862883bb00041b4821504ee099a096c7b5104503de0018dad1b720b0c07b812d1b2636d414f800106ca0d9c1b492bf1b560c6c5fe81fb183504b60018db9058603dc6da8db11b5a0d9c0ee92af1b9204b41078271066a31ca107cdb9255e37240968db506ca32441a38ba6825b011425484b31b8a37340818195025907761b28db5000636b46dc82c301ee4afc6d5831b06ce306c000836903f62ff207bc0f71b260aec6d840f7852a36d46d88dad035606cc088876f02ea065c01c80f703ba372425b811f0ea61d543c887bf257e36ac18d827d0af60f8c1c841dd8d7e077495f8dab048e375437c87dc83bb0d6c370820f0fba37542d7803901ee0de400081dd0636179c3d3867d0b0e16246e885c50ee2196c6e2839d1b8210ec04c917d104a1e0422d87c10e8e0e3c028805b079e0f246de439d889a0e723b8c27d0f2e1dc23d3c03901ee1e9a3eec03901ee4acc2da8dab0cfa0c6c3d3c6550cc209f46e28795096237721adc0f70fba375495985b50df236ac33e831b0caa0d6c13e87910f4d1f7607b84410fba178c2f38a768fbb16bc01c8c9f0fba12c41e78baf1b891dbe6da876f0972296c6e64baf8a1e132c1e88dbc96eb1cbc35688230f6a0dda5b3c72f06ed296e000836506ce0da495f8dab0636296c58ecb8b162707ec5b34a5b848e296c37c8dd48edf36d41b292bf1b560c6c3b78b1d069a324252dc36514b62c8c1a78b1494b70d941a6835919311dbe1b28ba687af0d445d742c387ae1dbc6d6800105860d941b38db5257e36ac18d8c6118d60d3c5c5476f8ede36b400082c305c60d941b38db516ea0afc52d86771b8a31a463b84ad067237340ca8b1296eb0a5c00082c306ca0d9c60d8c1d066e2dd252dcdb51b5a0d941b382bf0cee31a4631831b256636aa3b7cdad00020b0c3b7830914b60d9c1b28c61257e2e341138daa8edf36b400082c30edd083e6d5820f18cf1624632c5990cf91dbe1b283671b6a4afc3b78daa98c7375438a870d0366040c33084a318c637342998ded1b561bec1b283671b6a1b8c18d8c6a98c7198408184a31baa0d9438f870d06ce06542938dc1087636d463185590cfa16241078dd10ca636ac325831b18cd318e1b28367162231bc19c8c6294ef083c6d5476f863629da1ebcdad00020b0c1b283671bfa0f5c6108c7318ca0c2464386771b6a0cec64443d780020b0c1b38a7e80070d941b392c500061dbc64e8db91b8a4a6414a82b50cc60e7c6c982931b620f5c2588017004a357c05d800101de085c6ad4d5f9abe16d46c98039035606cc0ba8197023e1be422b87550f7e0e4c31485f1086637026afcd931b6a4afc6d58dd50bce091c2208c9f80720d941c987c30f7a1d643a4811f0c1e0d441a28c90993b0d941b3866305660a323b7c0030ede16ac1b283670cc60a341598dd08edf09bc6dc82b30edd309e00b8025017d302e2f3860a8e8b007405f45dd87261df430545858e8a1252001c003042200021ebc0f51b45000e0018e37073f0d941b3866305620a3213bc001042603bc6c5423b8b161664314420f86ca0da411d4009889e0e7a001c2150003002410780010006088494a82771acd0c8e1f2838e851744b4305427380aa0902004c2730012115438f870d0ca6388a004c00305160004107822106460024000820f0b5a000c1eb81ef053a361a1ebc001041e16b4139843100062fec3bb87c10bba0e3a191c003252a0024191800307ae000410785ad04e610c45fd8d5f071e1ee488385851aee358c1228d8f089e35ec04c85eb08ba104a2c2c0010442083a191c003051700046f8820e80130004001803b00661614139800308aa4a5400080330076083c139800317f635cc6bb8d8f07b611240048d7a84eb101c87d424188ba0ec2107c003252a000c5fd8e65000207ac139871506ca1c7c0de81b306d2362c019827504823a3422a8457089e083c72b853308de39bc1f38403051611746058cf5196232743e181d50ef20c8c0f742418002000c1208245184d09066c58275193e395c14587bd0e920904139843106d2182c3248268993f09040018bfb1cca362c02a82730862112473783dd08ba327c70680990826000c1b383690f9a1f1c6cb83b084eb00040f5827304ea16c422a8e8c993f0f5c0014c2787ae3832145c001006609cc21883e7071d09062f385e51c1a37b4737400586360012000ce790001002622e8009220243fa000cc270482) (ReplayFast.packedGroup 6 0x4784218856d0a160fdc7338e4d0b76362c73d87130e1614dc74390d91d1e1bec73886e308ba3a32025c0111cb207dc2b6929d0a1a363435f81471c710046726804b1ba616cc01d8d8b1cf600442548e810ada143435f8e39095a3a2456182a301223a3c12481ef0eee1f041c7843115b902466c58e7b002212b46fa8e88809700446c78e228023012c00880390076368c6d2404b8b4e16bc2d98e8f1ba6012c02cc2b922f1012e0fb81bb0e3238e402582dd05e60c14639404b8566484a008cd8b1cf615b4025850d0d7e38e400880f501f203ec6d28e25056a04ac01f8dfd1b1900460258ac307221ee42078e670ada13843ec8d8b1cf60dfc2b5856f002234c44c88d43092e03341d486590e7a01640488095012e117a048cd8b1cf615ac2b68d43097e07dc09a856f1a62073c6aa876d08c215cc381405983ee15ac2b68d43026a073c6aa8e8900b21db43fe91c919a901662b5856f012e39c402bc44d22b500460258ac307221ee42078e671b1639ec00880570a36147c7448e711cfe286a02bc56d0a1a1afc71c845d03ee073c3ec87c51b1639ec1bf8d551ce229c470781df019a015c24a857f0caa196c1b08e250122196402c911c812315b429e853f1a922d5433a8677249e313c14881011b55015e1bf8493074d00460258ac307221ee42078e6703ee073c2b684e10f7a1d2488387c50f86362c73d837f1aaa1c74385856b0ade34bc4bd8135097e015c39e83b1011e05742be85c7002239c4538842f0852383c2f880911d1e194c0d18d33089a19347448519100900460ae81f7039e362c73d837f1aaa10cc28e851700223a243b68df50e063a3c39887270c11015e6c58e7b0ade15b469784bf092607dc09a897b039e0dfc6aa805707561ffc2f185c90eda068c3fe87ed0a4a145c2f28e890aea3a3c39386f91a6d14963658d551ce2149453885731c1e17a440245c98ad615bc28d851f1d1239c473f842688bf39e4738405b80b617241d8440f8ada143435f8e391586427c2b791d107f6380c10b8d8c874f15ac2b783a9074e1cf43ff808f081e178c2178e7080972b0c025839082870284217404b9d021ee43ec8d8b1cf607dc6aa870b0ada1c642b5856f09da140c697898d1a86351c36190e71a9214f474485611cfe113473881431b4a0aec0258d931c4a196c24a41438d8e1c9c27681cf0fb20dfc07c8143092a033432b876d08be1c0a873c1f709da15b42818d470fb2362c73d8677189e364c24a865b1c4a012c6d2811316aa15b40d681b5032e37d42af8add1a35012e87381010095364e6c58e7b01ea03e407d8da51c4a439c025c12b059600fc0258e031b26363284fc1f70ada142c67e84ed1d012b0e2b683cf1586142c7404e8d8ad615bc69e8d190a2e11247384e87809216dc9674e7f8a3e11347384e7994e2383a737c1cf0b071cb42ba91b90d61004604980570826160c0084e65826a073c27687271caf477c2ba4e23a2ca3692706c06322d137f610e8da29bdb15b42b78dec95872b0c1e98e669aaf161c6ab4df58ad61be422b85609be311548f04ded80c60fe41e34de58b6e479a6eec24f01ce099a56ac04f21e50e4e1c992370e8d1e063c087c2951b15ac5ae853f1a9d29c62b5856f015617ec2174a37803a02ea0fbcad51cf615ac0fb8a370dc215945388453032a2a3472c84b11b492b5653881f7093e36942298a8d1b1e3962546ca7103ee1c7438584570ca62a32561c56d0ade0f3c1f583c700c63632538ca370dc207dc2b58560946f29c451b81f7158615ac56e8ab9156a123c56a4add9d1e2b746e2d2d31cb135ce2b5856f0852109c00a858922092b7650d843b1ce12b26238847715752a6e5598481158929c651b81f70e3a1c2c5388da50ca62a346c784531cb12a362b780cf958211dc56740cd819a033c39e4a71958615ac24f8e7b14e22b742478ad294e329c40fb855f0cee04a2538cac30ada14347408c9314e128de2b5856f146e35cc7388a8d15ba2b242068abe951b1be40fb4a7189d62b4251bc45703ef07dc744856b146d1b9e91c86e6946f14f46f641f79d1215ac0fb8ddd15b91d362b58a9a83ef2a34389870b1c9a1bec53881f7008a484c6e9829d1c4a040409541f7951a1c4c3858a710df63934744856d035a06d42b5856f1b4a065c0be82a9053e28dc4318dd31c4a14ec3a68a331cf6185c28b81f71ce200542174a8d951a3a240d681b50576065c6f24a8d9d1215ac6e28a71151a3794634cc690a7e154456e4de58ada15ac33b86732332143473d8e81094e2a6e566853f14692a366e28a711d121c4c385856d035a06d42b58e4d032e0ad424f832f1cf62a3433b86fb0a1a00247408e71094e145c5664a8d8ad6379454d8a8d06762b726f6c5491599379629e8ddd8a722b4a538ce890ad629c429c8a6c9b8b38e46e28dd3054639326e2c2951c7216f46e28daa9b9b198c3424dc5852a37062de92449b7b0a540f84dab9b4a45e46d54dad81a2491a6d5c2a71ba5368e8b28dd29b2f0fec6b14d938426374a50dc56b0ade456a508c56d0ade364c50884711435364e2b6856f08f2120c6894d8f89622b566c58e7a958715b42b78ac314a22b5423b8ad695ab363c2b6856b15aa1c7438586530bfe187456d853d153207541a78c889b1f15bc2b68ac30ad62b548ad8ab7081a39c224fc56d0ad6)) (q (ReplayFast.packedGroup 6 0x8846c441f59b161492027c1fd0746013c87d81f5080d149629284b5095e39d2292ce77095639f20facd8b03d60e24088856d035a06d424a850d03ea19dc96981970a4a38d41118d888a4b15ac2578c690bd2051c717451d94e21c4c38581b50ad615bc37d83310be20a44012842e89274634329446182922a9a0fec1fd0e060de2207c58722890de62b6856f0a4907f628e81fd0ada15bc8e883791b520104207864b231a381a207c56f0ada47441bc8da91bda37ac22f840f0ae6263425b8d3d079e16ac01c83910f761d0c2308587023a1784355877b057247ca1bccd8b01de15cc4c68d8d0ade15b48e88ded1bd6117c20784b71a7a0f3c2d5803907221ef43a487c30eb21ee42308591131a03e40ed9107007216ac1bc811d028637cc21985771bb617ac04c87ff082a124c28b8a111bfe115c70382450f4d15de04f8c2b02ea047c1548de68ae715bc2b691d11a7a0f3c6f68deb08be103c23085910222127c381815d1b1a36a470384a9028600ec220864b1be617741248de683e701040f944619c1a07f21d4c2b921f107f601e8460823b17042e285c3023a15dc6b18e0d0e0607f41d4864d0bad0ea62e085c50b8615dc6b18e0d0ae638341d445778b8a170c3ab8def0aee175c08e870303fa0a746a647578b8a170c2bb85d7023a15b42b791d10e0607f4326c29d1c7d09d62dd82748aef15dc6bc84e10b86171438587190c9a1dec361814d0d562b42326c64d023a0a543318757055207c40fe47578b8a170c08e82950b8215b42b78c371bde1d4e165828f003e1e5a326c98d02020114326811c8baf15b42b78d8e8aef170c2e2840f1322170c2e282230ef515ce3bd811d0b861c0c0fe82a31c7d125615c81f4823b170c2e2811d081e26446aa43a99bde01843cb411d8b86171408e8d8b1b1904766bc856d092a04742768c4e823b12541d485bb1af204742b98ad503f915ce2e285c30a3b08846b1411d9aaa170c2e2857f0b8237b46f7919b00c21e5c16081f51c2e07f407d827b0f2a1d5c08e898d23c2469c05b8128823b00dc08e4495875235e46aa85c30b8a15fc2e082b905760ac40fe851d006e03e424a811d0ea61e441108d631bda37bc70b8d87233512560a48d631bda010c230cdef00c244c2214c71d0e16194a1d4c42907d235e46aa85770afe15f42b58bad07521254381898d02ba07f415d85730076314423084450bae14f43de87490c1112562bb857f09292eb66cb849581f200e45d683910f721f6427684949b2f263415d8d93832a04a26bcc5c30b8a362c6bc8d8d095210a26bcc5c30b8a362c6c684a71af1158e0ca85629b1f385c8e88dde9b1b15b42b78df723a2397a6bcd2d30751358e2b6856f1af247446b04d558b8a170c3bd8703043e07f2230c5770ad615bc1c784310876456c2304d4d8ada15bc61bd1d11bcd1dee2b6856f1c5647446f145c9893e37da2b3c215044235820fec56d0ade159a0aec98d0e0600442b5849f02ba371c0048df11bea370c6dd8dcf0b5610e4256838b0f721dec3ec839d1b5e07dc87e85c9059636a42e281fd0e2606d43c1833095bb027c11e41fda1fa0b2c6d482c103d2093c8c281fd1aba014407791a316b517264c690fd03ee1c4c0dd81b50e320b7c19884bf8be60eca0aec98d002217240ae8df5097e38d41518e46897f37d4723829d1c4243f416582151bfd05762e48011131a15ac0048add097e30dc10a815c986f0a8c7204add893e2b74008849f1c860a7470d90fd059608546fb4add9c5e0a8c72149918d7e467a25fc9910022263456e8c37097e34f42b882211b0912fe28b8571097e398269ec56d0ade358a61bc04507fe10245d7c06322612d6e0228713036a04040fb802f013e0cc256ec5c9131a011414a919f0d7e04ac080829995ba0a641518e1295bb389c14e8e10958734c42a48d3c94df12b421c8bae93cf13ac2818a6e932337c44c645c9931a004410f8215044226446b08de301de0aec2e449919322279c6b649919be215ac00482bb1321279e07791a6932315bc2b691d1132203bc6bc84031afa117461b49918ade15b48e8899113ce11e461b4991a34e100a4c6c7030022365410a82211b3235644bdc0610f8300f489842338b6e012411941438ad615bc0a14777809243ea3b8c56b0ade11248ad47678bfe116204ac71d0e1615b42b78cf30ca602523a3c3df07aa395239ec14f0ec20dca381c04725811b2e07d865b0ee119660128015024d195e23c8be28cab1d9c38145738ada15bc2e285c30ae5193614a812a8bd3371c7298d810b7e4a6a02dc45d00b5172601f91a10255171e1f687fa864716ac19145739cd2474470345678b8a170c292cda923a236fa28fc1d50e6a0ddc8a391c88a3b15b42b785c50b8636648e88da08a37353429f8b5a897f15ac2b783db08ba33d224bc56d0a1511862b6856f0b8a170c6f991d11cb900362c0857d0019117e2b6856f1b2d10a62b6856f0b8a170c6f591d11c9d103e2b6856f1bf6474473043ab807e018404443a98ada15bc2e285c31bfe474473143a78be6188a1cec517073907de3318101056a0a420aece41053a37cc7168e19059643f2066c5b30e8d02562b684771a0d012e2b584570df2159a008c04b1d0200442b88e88802300446e2409189ee34ba025c0111cb2012c9698e888097004472c804b1b4a) (ReplayFast.packedGroup 6 0x2b8a729c113022a2e02727c48908ee276a726d1530ae9391e39385490ae91d5e0eb87569c8744a40a94e418aa20d446cc4e3f8276128a71dc281232938e60d782e09c6b04cc1634d3f83920d048f6452d8a6614b40b591909a5b34fc2388d2c9c5f1a2c2644e2b8f3a0b22712c4ed1a89388e38f871d0e2e0b84710c3250381387e5f5854d17a9386e27b850317d1191e1da86468ed31da40a74e198212070270bc4bb0a21384e0b881690945383e281872d1c0f054c88b86ac9897050416f465587ce3c32308c5050c21071e2818bee8337071c1a8881683331fa43d64187a4d6128a0c2c1850332061a0aac6551a7505460aa819b02a106060cf818093d7312c23c89ea9b5310cc6d44e0386162a726ffc069041937f60e692329bf73ee41704df78c0618146774de79bce2b7c27b8d50999b33142388ccc9beb2a7c27b8cd89be705c41994def80da45426f6c475199937ae35f83169b8b01a46e24a1d943a11c450a4de78a0613d45674d098a02140c6864cf399e634226f1c81d0d59377e030805f05c128de0098a369bb713ac5284bef94ae13b45f74dd38efa202a6e2c2cf041936ae3ce928c9b53453c7e44da785e2290a6d2c0311d49368e08b814e9b4344ac2644d99a392451c6274d978d9a45c26c8c0250175363e08b8af09b1b11e45ef4d898a02291a6c3c44d229d360604f80be9af32f6c5d1833b176535863468d4d8f3635326aac03d017d353640d86ac8d97007411e437f86fe1b2a2bdc65b0af530766c58c1c93db14044f6439d895a0e72508c723142134f6392927c9a7707249454c338dbe30ca41ac4eb106919360e4864c872716cc1c94d3981de30aa630c36518c11e9e2d487a69a070d8c6d34cf38a06340a63bc15f246931a62a191be98bb072c8e04b7f8b662dfa416c34d23fd0c861a283208fe3071c90a46dd8dba20b20efc1df0fe1313e39a8370986f03648b04bad8ad643ba006c00d1c052dfe01d838e8b8f16ac2e34b5b809211248f44ad58a72317253ac06307f6462a538c6a514e9288e33182b10d05284627a8c76858f1a34163466b92b219aa506c1670a6127b603d82f324e927468578efb07a23bd22fac5f5085d2566243848508ea2872441c5cb0791220638f87170ada04fc26e882b80ce07023ffc47d090e11d450647ef890e121423e8a148fbf13cc2808ac08fb71f6c68284f715611f6e279850115a51e560eb80d503811dee3ca87db0ef60f6c77b47db8fb61e561f387948fb71dec77847d993a211e45bf479587e60f74858477b87ca0f4477e4771800208541088e368eaf15bc06c81c08e8f07340a746ab83ca0e0c2e980c48c9b14fc2ba45579102220c2d2414389d6050a1cec4390a2e0e742ab87ef0fb5175e27b854b1ec517262e485d71862044c54b45d78232045453245c9945e2c0408b8b2a8b0b18f42d2457783921cd493b45638cc619f21c9c03b0725118604f823e885315ac4f643ab895612dc2e443a1839206020a1c72d24e102562df83a0809f013c2dd8d8b012a07f496981432561076e2dd92b082871dc438e870b0ada15bc22a86530ae239dc7368e8b0c96117425e8d38812b013c96987711b1611840fe856b0ade39ac73e8e750a2e3a1c2148e850c96117469d404f88c207f41bd811d0ad615bc3a385770b56013c381898d02ba127c32680951b963a1473a8e1f03b600ec32d81430ffe1ee41c784310876456c73541438bc617940a18e6a812b1934027898d093e11840fe874702ba15dc1d183ff0e0626340fe8747001a0dec1d580951b5e371c3ab84bd0cb603ec2548584812b263438185ab0076158c3dc87bb0fb21d0c2eb8095044236046b484bd254d025627280948ac715ac1c783910862158c35547579aba371c254882a8baf16ac08e85e10c96175a355c4a9096639da326c1fd074611843a3804f0e0605744c6800d21fa0b2c24f83ff0e321c2c36187470c9a372c10f8e328c9b1c74385856f0ca61934355917a8c9b1c7438586530ada38bc71d84bd0c96341a2f4c2b1051d177623b8bc4809f013c4bd800c809f013c23081fd0e8e0e8c2b684050bba17a42768cfc8bd311846c281471c66118411080591b95177623081fd074610140278747154d17266c58e528aef1c0c6dd800d12f608846ba44618e0615dc2e484608baf375c1108d9088c3264423045c9843e088c6dd929d1ab917163ef881a8aef07f41c4800d0746125c4bd84028ae7373c0be8db68a4b14946d782a91c251496150829f1b6d118600687031b6608844bd8d6c87bf34cc23c8a22801b00346fd87031b52264410f8de2801b07f41ef8525001a37ac2b9804f255211846b045738ada15bc4c6849f0ee237dc6f984bd08ba33ca006c52503fa0f7c08e85ab0ae615dc381898d1b52076c2e4837b0ada12f4254895912b60e443dc87c50fb200341b087ff00a2196c5ad8dde8aef14940fe83df0ada013c6c58df7097a33f22b9c03b0e0636a2292c52503fa0e8c27083fe8a4b15c49698dfe809f362c292804f096e12c473a8991043e38ba027cd8b0a4a013c72984ab1caa264410f8e288a4b14946c58dc70b7a01640f98e2f0446360202cc5bd00b1149602781fd096212ac6dd8e5503ea0e8c2b684030a1507d62de81f2809f16ec027929b224207d2027c04f2242362c29284af1b8e08846c045259b9e)))) (q (q (q (ReplayFast.packedGroup 6 0x24ba4f2c94f12c61c4438486fb25a61dec1c18883004225469628268929f1914134452993ca14a431c894f1b4e2544238894c9b4f19ec33991ba8a53279431c86370e22258c07887090df619cc1cd92d70a521dea67bc3391b4d257e5e5894d0902257a5e5c47d090a25d24f2c677073609a4322825d25ae258c388870919e633dc8a6924f0df619cc4f2853713a22f2c6f64cf7a1624ab496241818e5e0602676c71714460c543b7814104160b824d1c48108e233da4b1c67719d924be49789a32306258c27a8954925f190c461892f24ee255c8e3889e99db3a1c3278ced0c3e4b6c07880b725ae34b43bd826108ae02d48d580eb215e33cc8fe867323060e1c78b89569a5b19141c18883004234b296dc64f04d14b66680847719e13c5e7b28f170442085475b51fd92c6257c8fe8954a5af19dc289492f8c86230c8c1889d92aa24bc8e3889c99db193c2f6867b0c49220667284f519d914a61e28883194627942948880a04b147c6574f559eaa0f9c74d4fdf9fbe086c1108f689fbf3e241098fde9d87409476183e51d8d40961f99024a5ab4b5477683e51dc54b561f983e7211d424678c81471f3d409e7e0902704864242853c243214d27964418ca3003e128a336c66d13c94b4601b8e969ffb11747fe52cf9eee09147ef52cb9dde42b41108fb4a58f3afc1228ea0a01340241228f96a58b19ec6964b17962e2c945d8834119154aee38887090df533166628481090a32ba95cc53f1a392c5e58b834d06722e8258bcaeb066e2c5a6d3c159045d35fe6bf8da714ad41661f283db20b14a7e68f854b168d37d66fa8503253d4abe5a084f714654a6619c834d174504b6397812d06ed2c7e94c8af7066e2c7a956c019004e030a6f6ccaf090232e2651c7170b963bc48f64bcb83aa464c39a91c90fe61ff43f387b517960ddc19b8a890612328a0c3c71f0e3a061a1d0c15b0a7e0e82658cded196232e26f6c4851bd94a9e3998376a54311dc671502587ce4092658c47719614a7e27a8a968baf04542eb4cc5998a11f465c4d479a8e13b4568529d883211a294cc34d06722eaa94ac4030812191c286528d8a0613d4565528b815e02d4878511da37a44748ca4a45869a0ce45225283949204545e35087a50610fc21a9086a5074264219908ca5030e0c1c08400a4b31c440b49259066534b633991829a2f345c69646478b96191a93ec9c313fd1abe23c8cb0825b04b435752019f721dba807c555240127163918503201d270e4e189c5068a27ca745c3030a063a2a4e1c33b06a2270a93dcf2d206e0a847ca5279900e1b924f2c10d094526c64d889e513fa0c0c4d949e585f60bf44df49b18a42279418489b09403311c3ff8a00a3370a048cd832ea4ef0e044e88930a4db11d450f494f929e254c23e896a9cf31c4438b8e7887ab419c83e83d520bd45c624291709cdb154473652598e3e1c740828e1886e71ccc1b952478a7e330a922c33b162d48ee2e583cca46b198c147523381b211a268bc48108ee345a90ec0d500dd431686283f307b63bea862cf0907ba431290ac1d50392073c517520f8a7e152c67f51ff94e22b628f9c025052147b62e583c4a3cf035409e806ea3bf04645684e819d1e3a024d1c9a309fe13ac4ad49a3934613a44b24ccd999a11dc2408cbe929f11d4238894ea383027404d81c0a37f012405d51b98bee08f28d3c0a7038146960c480c2959713ac565519d850246548cdc1af05b94666009801d018539c67388cbf08ea32ba8c5c47112713a360a08e8d05c1461639185030a9a15d2726c30909fa451a6cbcd970c99205629f815b102934ee2a88e4d1a7506061a681150a8606028b8c477154943be3468de29a9b152c87742c79a9a0b1a3aac75507fd45a627b84f31491230e46288c30b49459e0fd928c9caf1c9c72b5153890e39ea86ec10121b939a62a48e688303070c0c08372a28f04540e683510aaa205c0c0c7af0f661d743b28180a2830bec290512fa25e2b8c19c8b76a25f0d2419a8ae6a25b0b7416d813d22a144ae19d8b8aa23b05b411e4e8b8e4e044c2a890ee9c373a2c70d8a5686ff07841bf4e57839e13dc08b85491cad44662f68622a22f0594140832ea20307940f482daa1ff17dc56e50f9a3721aba877c1c30aea1fdc3fa875d0ec606060c0814e91f30c841a2815911f1439e2f686248b0b19042c24f6195ee0d445fb4f579ec212a47ab50b1803600a406150af8e3e1c7488881268e7b0bec39e44fb86ae2ba227cc4f9179e295c27d8be889f313e428284fd178d13e652484f9149d1cf60e6811306921cf284fc045024d3bc626d84d7027e0f22747c3870706135a6bfcd7f25753a360f483870cda1692745c4f51c36293a433c86510ce1692744c4f7039e04548ef91b69d0b363c5208a4f023228b2740c62b09b91ace33086828d5f1acc37f86ae9cff059c2514e7d8a8e15245ed4e7b93b611d44eb4e3f89ba38fc26b4bcb97862e845e28c77179539e629a81af09bd27b609989ec9cef44a493a4e7188e211f46584e6da2821baa734c34b1b31398e731847d08ea2f4a733ce6706120bf45204e67948e0c0c5bc4e63978a11c45e14e61822a061272fc55d24210396012801f01c9397614091269cb305041704e53a43a37bc2014b099cb2394c5844e59822604546294e53822e2d626c7ce531b1e) (ReplayFast.packedGroup 6 0x1fa43f0464386d2190c390416f839247c20b5c16f02d548b6289850d076a48b423644218dae16942108532a69b05c436f832ea20b44141ff534b8b6a194a9a4c4030a254cee1c285b526754cf60e286610cba06e426d51138e121c1c8895105a67a44120b5c16b005d4d1e23384690e2e48b60db84de8db705c491646d78dae1b6c2d253458c72442a9a1c0d908d94d0602690faa67f09646f7533d8086101a99dc5f10b491f5e3eb87c8a673193c390533781de022a3eac7d50f994cd631c93338e76194a998c0ef07f24bca997c01501054cb60508045017d4cae2279329814202fa993c02509454c960ca88f699c7026c050910a988f040c017427b8cb609ea20ac5e5082928065008c4708f2338a991c3670d361c823eec0ab0fb94c7e036931ea643006401380bea63f174c1e4531d8d421372332c6690cca1c8298dc7d70f79071632f865d0e41060e0e2835903054c661a78686a62f048409180daa36b074419b86869c6703448da4e319c6638c40e0531583aa4c2a894c11509ce053c89484c6a6271a5c34a85a48ec30c143b053118cde474a987c68b09e21ac2986c69922270ed488981b708d91d8603b92750ec24792985c68b16e938be09a84f11c5d4c263b092a6a60f1b4c367870f0a0e19d471f83bb018945261da87b0a1cb0c248f24493a60e036431c910b186e15bc39c81d7016e02cc87284930ade18e498486390e72194c11981dca1cb1c6c2e7930b21ca45240e0930317594c2e39c85f10ca54c1e31c8739260e194a984c739104e1c843699148a60f184c31c861d01b2442c9838bad22914c1e61b8383076e186498480c50c26169439c86390ade19949838720a61318e461b861d01b2442c30983b5004e10b45d685a100564642983d3070c323a1c8a281dca60f18e4982c7390ca54c0e26a806b07954c0634c84dca5ff0f148f692fd8b9e1c8290cc1e504c543a603383c698cb074490c80e8985316d46328622974f198424e4b81a1d230a45c08335174d30a61a38337185143a65db90e91861310697e8c2d069e310297ec34706aa32f297dc5870b22188a97cc08700ba018c23652f79f12091c7d952f5878a0f2c033910aa5e7018c043412d860e04b2308c5df0c214bc62f78622a5df1c4438286529bf70504538911f1bde37ea8e3c317224d013e027801099bf1cc43938cdea21b152c29c8b5e906b14e441a50598b66471a71ac2f71c69397e3698e5e98971a946254def8ba637ba6edc383221931b6322863904d12fbe1828bb285eb2fbc17a830718d931f682c83e320c52fbe63e82ed19752b46182830715a1071e5f781c71bb5324e9778c93198d4bbe183830b1525416e39685749fcf10dc82d4f758432087c7ba4d479fce420410a8fa099270c1455e4acb9926351c2818acaa5db293c2808bc6a5d7293c2768be4972b2e540fd8b6ea5d3138c27b8a50a5cf169443384ed119947a622691e8a5cb2f4c23b8bd89d1b3a3488f52e3890a11f423a8d14a5c3018c44152df88ee34d42818ac0a5bb0ed453852dba14a3fbc10a8faea58b2cac29f8cd4a543054c3b0836e9fdb3fb47d38215211d06060778180a24b0abc1704eb99d723aee75d822104264002712d1251db517362e6820895af389456784e315ad389627b8e2498eb31d41798a9ca52b0a048de500d8bca179c80645dd8bba2f3275ecf091d6e08547544e539ca6400c7ec82131e19394e7298eaf042a3af2729c2211ca549de76d83f320f948de1ed8ec6a2b345c45564fe9a54233aa6ecc0991bb13dde58f8bbc9ed72edc5788339174d04be0978a5a9d733ae475582151e153c5e23b8aee9d773f5410d8f749d3b2f9c23b8bdc99db347c23b8d10929f0e0c1c08402830306044a787110e123a746f68cec9ca73de410d8fd899db18ec31c86370812394c20183830cf619dc6d39145004248ec2658ced1a593a76327894e92a3033491b8b7e929f1c44384894f12a237b696986fa92a32544204818092a3253c388870912a237b422986fa9a5b3c5c6968ead1d3a08647504d2d9a5a087c1088eba9a5b34b476f4f179ed6088c10b821d1eed37b60c08951016a02dc33d91451e2e15641348403070619dc3398645258a008401581e92476049c2518dec9ed73fa47b5821b1f453fa611082131fd1254633d92b11e2e25440c681d70cf619dc33981810e3e100c93b91590b3a4a528acc50d070602b405981d7077a03ac8ac527787061c7c38e864501ae460c0e0802109a248ea4a8d2ad216225428fec43308823c028e3c5af0b563f62857c5ad0b6216cc8614f17929e4aea758c5cd22a1253e33d818121ce1154204867b01e2439c8a2894f08aa060420185cb070603ac05a80b70bda19cc33b85a5004207a491d90af099637b667682be9a5b085475949e589be14324b1cfbf1ede086c752489f9d8e085475845298a523bb475182151d6914a629487cb9f66086c7b64529842608847f941878f96104a096c5db025906064b18529016e06040c3489d9db63e7c1098fe4830318dc31a87110e121bec33d86730cee156422989e50ef6230c28989e50cee33cc44e8da7103e259493b887512ae227c0c0895c93cb18e41c188830042369a497ca9109ee32ca0c3c9e5129e14a405b896301e203ac38887090e2e1bec33d86730cee15640c382690c7e190c2898d2d1de2)) (q (ReplayFast.packedGroup 6 0x245605b889a91ff15645fe484187060e149194805826a21ca391c7231081137e30e84de8e47122423c894526ee24e2093c8050e462514093889b26ee24e423c80b71081201649a8723128a4ddc8c545618a2a1582391c72307060e1423b93748e47122442044df87020e1422c446f87060e1c3b788ff026621ca093c4df024e251c3919195227a23741b18385070e07242a8846f0aea1fcc3fc880514063e1a26fd13d11ba0e0c1c2862d0c66119c49c446f8a0621ca093c55103921c9c1c283871276049c36d891502b20d14237893d09c615d43fa8763201d11be1c3838507061a6473c84df1d1e06dc283846f126211d449c4127927615440ba86e1005a0e0400d838312821594634893d0d323a3c43981270a0e04547ac8f5307a224c2634c55103921c9c2718c6924b615d29bbc383070a0ba29bad233127144f671a8939227a099423b8944a4bb00a405f495d8c06394a48bc385070e245c36d895ca447488c92e46eb8c061baa9b9c72d0e6226a29b8ce531d721b8c294536f91261dbc4554bfd870a0e1c5fe536d8aa21524454500fa01e21ca90fc507236b1a64747519587060e1c346868b11fe1dbc49e513d9c6a24e423c8840a067428485484ad211d38d63228e349f0f245436386db128138d61c1838501c611ba6b0c1af034e065a627c383070a18e423749098a5e42ac80d82451f6114be2978f871fad23ce1c08387219a42f42588f628a5f090c124903282bf059c29740cb9152032c0b3899502ca24840d88381070a24ec479884f016e25bc0af88ca91e7313c1c1838508de191447487a111950ba631c846682bf0cdc84340cb85d223cc43f913d0f0e032c4908e3b232a242449d83050e6a19dc4ce8d611c69032e49d852f132a21fc3c3840d019614ec4b780b70ec2213a065c7350a5e2654366815f06be0ba4479887f0f0e44f40e7840d0aea1fcc3fe87e70e961ed490f80cb0302213c8da88ca8f0f140c276936d133a1a644c7440d87060e1c09981350f0d032e1c18385018e11bc4be80cb081a213c05b896ea6db13842768e8f131d443e071910ea27b44f449d4e3584de0a0471a8908a27b14bc4ca899f0a7a44f429789950a7a1b1c0ea80290702006c1c288cb017e0d3c3b3923ca27b267c2c6859b016e232c4b78629069e181c8554b1385022c4a627c47912f91e1e484876f131d0ba6174899f0f0e0d544654787852a1634174899f0a5e265429e9179119607b47d842e9852a14bc4ca859f005a4db4484828f187e2484138887f05d224ec19a8c4f0f0e44f29b6c29512760e0c1c3876f131e00b400d887f0256065c09a81d7109e13b43b0536b9e863d2428b8f44a6d305840908196a6cf04d43ae87e30e8e12bc2625365861a39729b1c5b50c491bde37b86f30e414d8627f850314cd4c6e98d848aa0ef3cec83184b120ed4d7e140831682df0d040b7535d86761baa217c53b0a9e151c5ab40a9815210ba970c63925c137a61c183bb1bd23e429adc5ed0bde1c82745c3571d153a363528e8c9c43198434242d385a6388251ccb0914720464539535996b2335c7208d52a6af1cdc3614e0988d638226c6cd8d13bd48a69148fc108663f22914c441086e3eda33fc5890cfd390e34981351c8648a2086ce1d021a447a857c7170e121b0a212c0dd0849416685790591f8216a47df52b78cde19d42d25201847a08e42fc832ea16b110421b90b49f231a6426d42bd857a0ae483e84b71e75298e2278a629e3b3c7414f8f908857158c15f40d381b2034c2154425884a442a87bc47915893a0e27881351c8638ba73bc4eb061604d473b8e2e9cb318e491d4e4581b24d124d7ce4500f201ec4d74e4593ae01dc5244e1d8d4a3962705c3b52685382670491d09b931aa42f040ab815617ec11e45278cc2149c251460f848e183c87b917c993b18e41e1846c963b4804893439f8b12166434241bd85de49420d5cb1d1c3a06ac64e8dc883572c7470e8001037206f40d581b3073e08447184b1da56e4d5c7228e0b00020d941b3836906362c72705c24904863a0c9598e0aa56f4adc6e45357a57e382a924c56d24914d5633382928c43162c310535384be4542996c1d7032d311e1da8401089248ca564c03f188d208e12c882307652a6e5648a9aa57b06bc19751a78e52056c2a2822e850b1a7c16f82e1050a0c5a358c21704361ac28a6c5870b261a12365c209040e1644365455d82ce397c2ae914d032e113c99640a38472028c8d352539e7a12c4832461183f6184290cc2ff06161482867c66d0edd21e649a8933005d21de43c8877005d42ee85d9141157942ee17e830914d13d9e2478a089cb7054471ec1cd24a509ee07d827a9c3317c42164ca7839a4c2a5edc59d0b1e18a25d1cca717b60cec5d14ca7869e0cdc6534d7f9afe4af2701c3071c05337656f830519b938560f392189c13447c8764db994e237bc6254b8b86ce04e470c8b138d360b72001cb130006385495f8e09063638f2589cb8b00020d941b48db916252e2e1b38365171636e671e92b71b7209241218e5b256638227abcf571ece430425890ce9eaf3d5c25b84ab2175050e3d7881d0612050a9a8c5e70c1d4d3e5a085511a45373e3f087031b9d4cbe1198652a3e3007499747e987ca00420c3c433030e2dfa3f0c0110dfb085402744c78dfe1bf424784c70a46) (ReplayFast.packedGroup 6 0xb431786cd02de25bc2af80ca82df03243178c3f04de1b541c383850db600a40e784df0b4605bc163911704fa243c3d985390ff220c2163c59f0b1a1a0a13ec02911e6137a0b7c72d0d1a04cc16340c9805a00a40e784df0e5a18bc366816f0b46248448d8897019223fc2af89270a7220c43fb875d103a207c0a78111100a143425d86310d1a1ab2016c4df0e5a00a431786cd02de168c0168921123646dc47f87f7124e1f8c0648e8905ee3d9c31840c9805205bc09981350c6100b61c383850db6137c01480c9061200b426f80290612168c4ca853f0a3d03261c383850db6137c39680290b4644f440f802d04fa265420688e9102a0324068835e805b137c39680290b460e041c191dd00e24d2415e4029805a00a411ec381070602160778402805305bc438862f010a00a42cd924f047a38d441c847910f91c8e29c854b115d0216014801b017500b60168513122900b604280b70d9a00b40118029003621da042c5a30046006c289808484fb0d741b1827c8c5f167c31742f18d1a0bc435646cd8b461c8c07782bd07060e049a4463187060e1c491876f11f518be2c6867c82df167c2c6816f0cf90d7e4be8841109d05be0b788ff070e2eb4858416f89be18bc1af88d10e5a168c1c083850c6225cc30e9377130611e442a80b708b222bc29b815902dd18c6318848310a918c61c18c3708e2260a1afc62f06be049c36685a323921fcc3f3876718ee4ddc31847678d9a137c2d18383070e25bc41a89710ede212c48146cd8a7214ec4b7463189be168c4be883511110d7e31784df0b460d7c31888a9128214fc3fa87631a7e232a318c61d07020e14318435f8c3a0e041c2835f0c63157c22c435f8a72137c41a872d26ee1b341af85a307060e1c3188917114a22ac3b78893109644f4447863310061fcc41881cf10c518c62d1885c8c5f137c1c18385070e4dcc3b3862f1336269441a853913421dbc4888631105e44f44768633268e261a417c5a305e2366419b88d48c630e0c1c3883513421dbc488868d0d9a14e41af85a31b2e200c45987f31062074c05b88588c5f1d9c31784771306210424488548c5f137c2d18489105e2104423862f0c6225f447288350a7244f4444c90710970bc428f4847a6e61224417847710820d7c26f85a312fa20d4483868d1b2e02dc452482f89be0e0c1c28387109e20d44288477268e212a3b3c82f0ece25dc24488468ecf137c1c18385070e11c43b384811336269441a9347134121768e28126905f21043b3847108ee25da3b3c987090225aa26fc82f09be25e41c18767186e11c44c5482f90ba137c241897889bf137c3b3c9a90912217423b88411315137e2d18385070e137c36d88ff125626b439387670ab622d40e4834502b234ea3b3c4df11fe26b43938387070a1b6c49585a30702057c45a81c9068a1d9c73644dfa6ee262c4ce85a307020e144d385391112137c4d687270d8e11642ff895b105e1fe48db8479116a02dc42e495b8e4e1b9226fc4df1113269c4ad855f116a267429c85a311124724093488982b607244ce85390fea1d8c444817e92b74ddc4c58565016e11e442e4889822a22224abc5ff24790e8608983a09297210c4a3c4790912254c9bb8960928b11d4242898692831cb43264085810a0af249ec839108221f249dc3031bc524e6044877a926b04d43a34931839e4612483c383070e241c3b78980922f0e0c1c3868b0d1a4dba1adc63306b524562d182bd005234e2479d0e5024d23c693c87f491bb12ac85c48c5894e3d3a44ec383070a11dc91989528f0f03bc3bd40fb8cb603ea2d1c787113a13848da88c511ba168c281896491bb0e041c183ff10e9231628084e1236a13fc444489d931e167c2c6859b0b2a22723c3c4e30f0e21fa44ec4f70aad20161c08387100a23cc25784b9216d20161c08385070e3d447ad8f5d1ec6145c2568804913703bc136477f8d360b6a13ed13d11d103ee07d831b04fa1dfc8be487382ca0caa402c99517fa057c9b6899e8e47006c218925c8b470e041c183fe857b0e041c189d10579130614082db05b21c3c95e42bd900a1c8c94084c10b4621cc44d8fff042e084c15e8fd091370884111821b1fca0ae47b948739d6e3c2410a82191d520ae476d44c190e61304784821f239a3aa2260c3831df64a041c3876f12b63c0c26087231db60c34093887512ca0734397923090e74a041c183870ede256c39191cd10e6226c186812710ea329c4b2489ba50221cc1c1838520da419c44e91cb1c6a21e622e895290e708741118fd0857b0af44ab480587023bd41c090bf044247347dd4723a5021c8c402887311e221e494082ff10e921e639183871f960e147e388f110f2226c19a851f0a2e245a44dd13d23963dcc10d8fd090f31c8c7d748739d52201694088f103da2312391c58d003643ca263d123072111be28b92cc824f1c8c89e88dd06c600b401180290036210449c918b01a221e44988127016e226c0e484c7127a11bc49d922310e5131e09388050fe6131a093c1271296008c00d802d00521c8c420918b10f223fc4a0853f1229131e43984ed026a008c00d802d00521c8c420918b10f224c4093894b11fe25042ba84c712752016011801b005a00a43918841231621e4498913d11ba24e40688363100a1d2a498c127129623fc4a0872302b6))) (q (q (ReplayFast.packedGroup 6 0xb641b181e508ae40f480d8ff1058a094c393815489bf0f4412881e903ce0d3c1ac84df10e622621e8c25103d2079c4a483d1066e0d344968873116d0f461e8838110bd0f466ee82d8863f0b64127826684a315ec16c824f0b4207a42c7859d03ca165c45f88d7117a1ca419d81d518b21ebc3d987ab0eba1e2432d826704a238cc4648c37063e38741da88bb118627b4433431f83c6079429482db803600842cb83cb0b42078c2c7859d03ca0fec2c6425183c6079c1e8801b03d2079416c81fb117638742d081e30b1e16742cb825314061a2417082db02620b8c128886525ce0c7c0a982131f1d094616c836303d207940fd8251117638744668b0b10c9196e16c824f04d115ee46b81e903ce0cac0b2888d0d260d4445f40058cb600142bd469383d2079c1958165005222fc46791a7111918fe7ee82451ed918ce0f181e503ce3f741e8c3d11ef90e1e0f181e51fea0e1c7da463183d207940f3832d06561c3c71c45c59fba3db41228ff4881b04d4185868b1c1d0e960f181e503ce3f741098f7c87070b640f38343044e3b02190ce1d0a190b66190840d0c7609941c182d9109220fc41d847103aa1cd442285c50e76194c20b85ff10be0d3c1ba87ad100e0e942a4884c8b8b09941c1863b0b8a18c442f43a5a6ba32241d2463184ca20fc0ea885b060e47943d987f9109a18be27a8e468b8b2124238841710890b660f281e70642103431d8263036e031c1c182d88b4747e407442d988f20b6220bc73924d10b6649b81e903ca105c70e82d905c225fc171869b23ca26240a1887a882f24dc482887b082e1ecc3a881d300ee03a2206c40d06420e0c2d1896908ee25d22d1c321070612042388984881b10342e28321070612242d145c5864210341c1885708f226122d1c4771091167e4a18735135624a4458855119ed10361908381016e10322cdcfeb210a08547d245958b2a22b429c88a68b2b14fc2a589928b1b4b9c96d440d881a155c45f88990682244a2abc557111a0ce445e4557866e0d3444a44df917e25241a18912881b07a40f3832b065a06c43888e14874b214c014883c8707038c3228e1486430e941c1832111de236c43491d511cd0e0e133838304d2187424988e108e2238a1e8c21520390e0e13383a50642078c1c18fb51172167405b88e10c0a181c221843711d623bc7d88fab0926361a1d2c32106c3078c00c802706c202ea1c1c26703ca0c8445c8383048a3fd41c3c0ef070b084c777438384ce0c840f381e51fba03bc1098ec0864322e446d8337069e236419088ee8703078c1b0c1e501de14a2199c7250dd500a60b88028864307a40f391bc859318fc13142c78392154482d42bd83860c842a887a511f21fe40a5802c84fb045408b8b0484af006c0599254847b086c1108f7282df4c3c2e28e2e82bf13b449a415184b209a2093c6b50d761c8205ec195014202f2065c4b9096241d2043c6970ba900a60f481e70dbe0cca011c02306960d245ae402398ae0d44583401b80520544093801b039e008c06585a323ca00a424484770f5e05bc5428086826f0734984874681933e6422e8f9a8037008c00d8477127900a631880290045021e4c0884110a100a644e894a804700a40648023010e049c0b784df04ca032c2d181d523ca1ebc3ae879d026e242c90b886e826f032c2cf858d0b36165409b855722ce21aa09bc0cb0b464942043c02300360324093862f070624044218c3704ca254c46f80d10c6607ec12b87890f56105a011c02312c2006c13e88588047032448880290196168c0b789a1110e1a4c09b92750eb61d743cd87af00460b2200dc0e72346006a011c1fb11da105c89e401b929e251c00d802301ce021c163402980e2253c014415180e2253a014c151004603242ca820d0706057c4b088751202099403988df03f600a47fd8221239a3dc2014c0c91202258413288df03f60e0c61b8953070a08f47fe85ab005108f61c0838508ba3fda014c1fb019600a435485c30bc2202471987c50f1636ac1b0415f80e20b1a0a8c6db0e4621d2064c0290192006c2d1802302a2022435f82bc82a300a40648127061a0e0c1c3876f0196168c0a8887f10da39a428f888b0a6e14e45fe888482a30e041c18403039a032c2d1807102be1ebc3ae815102a604d4206811711e9057e06591e481930e0c1c3876f0196168c09380c9110e268409a899b0e6a147c74485370a7222cc0af89a4819308f401483a50192472c71a91a309be0f44366807b0e4701e441c46cd81960e041c186cd1da50f461e88874874b468c1c183870ede032c2cf858d0b3616540db8c4f09be0f442ab883910fa21d403c83a487a30f4436dc07b00ee210a1e8c0cb07020e0c1c28ed31daa3b5c1e88878847b08f400d80230112473413291cb1a5909f61c1838504f90e961d28ed48d9b0f4476a46ada58e3b82065c0cb0c630f3c317c0230702006c1c1893884fb48cc4a240cb84fa032c43a84df87020e0c8d1840286bf1be4314427d819609f443782ed024d09f6093802901960b8c2d1884106be0be4132886d239619dc260887f111609f4438435f819621f423b8886858f0e041c1877a84fb0cec8ec416fa43e00a2065c305024d032634d82de805b1c9c2ba4029903e0e1c1c280c90db600b401481cf09be1cb42d180cb1152245c3918c6e8197) (ReplayFast.packedGroup 6 0x15ac42485950a6e1c4c385801b0c2e1bea42cc71310ae1c2c29b86fb10ae025430e884910b215ac23b910c90af212442e88571519217629c856b10b7152c2a48b6090b321642a1856b0ade152c5a748598ad615bc29c8b4e90af21242b58551193d2156424856b18a214fc583484b802a009409548499092025405b856f109614e429e88539a6e11e4512484b8ad615bc42584791585212e5108549145121260da8537012a02dc0d681970e261c2c37d861d0ade256442c48439b86145c6e34095812a212224fd247164d0c0e85d8cc715260c0c61740958a6e06b40da809510aa127c0cb40958ad6210c42b856f10b602540f88d8b22b6214a04ac8430ad635cc04a8dc31b1647846e3884b1b29216e42d853903da2f5a42dc1ed17a92166088815c90af311429c8c4290ab210c2b5884c90a715ac6e38dbb14de370a428d163156e13dc68d449f908614dc389870b0ada15ac2b786fb093e359c6f286771a4e467c72a8e7514de39aa427cd290a72347a426c84d0a9214e4695484d9a4614f468e484b8a2e12bc68e4849908615ac423c8470a964ae2423cb450a722d02422c5990b161892421ca1b086a210c21f8e5090873a1c421405380a601540fe474580261d12421c443086a39ca420c4f5236d1dc64ab865286c31dc41b0483f8002392c10a8db4907b4914592483b8ca24ce241cc6150c36163241bc6170c3e1bb2048c4ed08ee024241ac03d22dd20c633c86710b1920be746882b9bde29c2414ccf90a062a9240fcc91052520567b18f5f1ea5202661d84e31871201697492ea8fff01ac41547ed82e21b7c94984a1065d1e968028f8f048a41020cdc0e1005d06660ad8351236606643f6814b238506660ad91b30332066a3d1cdef08d64c7a3cdc449229e162486c478d813a46923c5c04d2549172e2e592fc8037006c95b477f80362b22210c01b08411b5e00d86d682d7006c0b547678036495a3a8c01b24a91c9600d93068e47006c98846ed80364c4a375c01b262d1b6e00d922e8d9b006c6d3469380364a2a2c2c01b0b09196e00d92908c7f006c9424633803644fa318c01b230518ae00d91d28b8b006c8dd45a5803620da2cfc01b22d5167600d9134818b006c0624597803643c22c7c01b0c5500be00d802e8b1b006c2d2457b89ee368a2adc1c703da112e4f385208057112c6b34019805600640954557883208aa26fd0af266510960f481e5061a1dfa1e8cf3b042a3c421d2c5af00f90e1e29f8576870b3f7c44f8e9e8707060420b4381839a4a821b0c0011ba208646d843338d32141c631431f8a1a101a16dc56d26790b163ff8a0084a7141c9864251861a2c4a117c0e11939089e39a8cde838718f421240db8036093c16c80da830b0f3c8a941838cc23072014c1c31389009e16c8183004e08bc1138632804f0c7c01380b703d2079c01491bd030a24a448c81830b1e167445e86250c0a0e1a0c2c1e903ce00a48de8251004d060e01381e903ce00a48de831f045e02dc0c18337030a0946249825083070c7c01380b70052060c499849308e224da128c91d08e22462117c31f004e08bc05b88c6845f009c014831f090211c44698493119108ae06c910a830b24a424089188307250c2408932804f009c1b081e903ce00a48de8557117d055629f914a804f0554013801903060e0405d418383d2079c01491bd05b2089c44a834d122505560aa81e903ce00a48de82d9049e079445f826704d2155c7ee8c59074a07ec3d58ec111761e2470e8dad05b630dc464415583d2079c01491bd02aa244c2ab863282ab05541a0863282ab18cc19b889880530b641278267030a055401483d104a20b641158253044e060c11742538aa22252115c5511131060e1e8818502aa094c0c1802909be08ac128422f830a00a426f83d104a2163c2ce81e70c46407c301859e84570b6462c87ab0f121e7c6d691ef123a490c4514185830602dc18f4183830a060c990418580520f440aa8549123d055601483d104a20b641278155030a08ac3038919016e099a115c4df03c6009c0f2822b17b63ed47fa9039070908ae16c8251058a08a41158029030a244c0aa84df07a2078c1178fb1215642a422a844f016e423484c883d07ca11e40c342c580520614489815509be0f440f3901b203e2f6c117c55b124a0754644418585b2093c133818384a2137c16c822703060f420aac02909be0f4412882d9004e00640aa8895044e02ec0c1c0ef074a0e0a0aac02909be0f4412882d903ce0614489822702b2490c80d87a50f461e7c3b2878d1052060c199883f128608bc0aa41858052137c1e8825105b2078c3f887b30f561eb43b287890f3e1e1492182c50af609140c292ad1f62114c48f8fa7096e464a2bdc3d10fe21eb440384df0dd908be00c822e858b00a426f825105b2079c80d8dad123a093401483d104a2009c00c8603125202ec117d1e91c8905566d689368053137c1e881e903ce00a4195863102ca0554117890d234e2242117c1e903ce0cac0b2802907a208bc129c55104a508be0f481e70656059412882d902aa0f443948157065a1b1426f81e303ca08bc16281fb0c7d0b1691e81cd10c1094e29e88ac82ab079c31888fd09be09440f181e502aa17140fd82d882ab07a40f3832b02ca4ab444c83d1005224fc2a2863111fa055c19686c509be)) (q (ReplayFast.packedGroup 6 0x21d61ac8b0e90e718a4367858c90df21cc4378eec90e721bc1ee909290e306ec82b486f87b60fcc772486d93e60d0c4ff486b880613442044869813e4802433c09d017521962c0858c837706ec85648638d4a0504292863e90c308343a8859700a5217e3a8932c90bb16bc220931b0ff5216623a89fa90af06c40d4819690ab215475283f31f7d21561f283e71d591fa642a87e9164921561a7834d167921260c9818d00a5210e421834f069a2d72421ccdb06b22caa41ec45d0faf0f843eb848a86bf16d41af483b8dda047a41ac6f50389209e0248455017d204614283148fff3eac22e8fa88fd30d6465e47e198c616d437647d18ea2014a380c101005d148e07880eb00a5130e3fb87f30fc61f9c26184c50e02067c29147bf8b7638820c2c1851cf51ede9b085208f2b05ac2984781803e12920c2c18508f22f12194c329047d183e2f3860e8d5f1abc4fb4759890e49b23a6c0af005d1c861228f988e3b154429e8b3882db05b438cc169005d0f4e1e991988e2704e4087470b89ee045c17d87350692353237ec3bb07fd1bde06d82628ccf0964055466580d2019402941bb84463bba02fc05f00fe01740dd446f8312014a21cc43908dd181e07191608c03181c5e68bc30c022f42303cdf719d6181c687439f8b6a09dc1cf865d0cbe160c31146438d32141c361410d8d4a05046fd810d005e196c0b680528b97172c319c633029a052478846339d42052c74845cba1223aa2006c00d0ffd167e00688348b2b00342e54583801a20ea093c00d024d1606006935a8aff003437b42d3801a0b4a2b9c00d2415028e00680a28adf00349aa456b801a190a2b3c00d1715149600691c0898f003433241c5801a0712255c00d25fd117e006932287a700343ca43ab801a31821d4c00d0f7d0e36006866686f300346ed4323801a47da0fec00d0c650706006926a8377003440841b5801a209a092c00d232d047e006859e823b003489d4095801a049202dc00d2221015e006872080a700340e0404f89c62a62025c00d03ca1bbc37a8617232e1632015c57d082500360068053007a02546e780ef037644c2006c00d131900462c0857f0826002c1d8400d80ae013c008800d00a6086410a8e2d0752370a006c04b06f200e4008802b06461eec3a187c30eb216ac08e84c702220e2402981b50e06016c2f0800d03fa08546df845f1b960eac2818d8b0719016e008864b0dfa375a006c3790072004401583230f721f14263805300b60032025c05307a635ec3f083790072004401583230f721f14263838900a606d404a8dcf009e016c6df845f1b960eac25580f9023e05d402543d380220f4c37e8dc280570044029802b001b25ec006402b86f210cc22080571ce6014c10a8d7b06f210cc22080951b9e15ac2b78dd70056370a28ec3092629131e3f48378895700446c5804f042a371a1e9cd7b00a50e4601e80ef227202fa1bcc39100a60de41d487e11b750de61c88e2900220864027405380ae1c0c0298d7d1b8608840084057812a373c2b5856f00ad014e04a8dcf25a6004438183791aba014c6dd4379823a1c0c2d6837908660f9401d838f0f7208842ca85670f8a441c6b1845d0762376402888231ac90de63818d75044236ea120c1cf0d16160a029c3e5023a10cc38185c700a61ee43e282210b2a09041bc42c389c613dc55442a5996a13b4548429f99fa13b455341bb803a4c920dac04f002208546de81bb054a26446e5829f1b5e198c14a85251b16013c00880951b9e0b0c1c88dbb07d206d21c8c09525a6373a0dacdd70b52371c4c88dcb095604746dd81b500720e4470687bb0b0e1d0c51186a90c9617820dacdc71b7e375c6dd83d3036a16bc01c84c6854b36f414f8295012a373c2b98d711aba35a415490dd1ab10a66012823e83770a6414f8e1103761c6402781f905be43f41528299053e384433182950e3206ec02781f905be0a3c00b87d0853f0a5428e829f0a4b02546e78d931319147613782990a3a389c29283a91ae215ce008821b009d15b64dd84eb137d147614a8d9f012a364c6e742998e06013c14c82e305490a661718719037607e416f82e321fa0a646d782971b6d125e1229350854b0a9424b8d9d0546367a24bc2a70552389a152cdb31b2a0a946db438d9b8e38046ca438b829600e43c087b6837f0bfc17c8a90800b0c6c002411f8072047c8bb838c836b12f489941ad939e14f44e5415d907a2cf204ac15d1322013c008821902ba004408e849710b2215c4248095086215b42b78e290b5614343a6850b0d5219dc1e7885502520e2c4c687bb02261d0c5a684770bc105762b6815d1596147402781bb002206fc0d681b50e39147628e815d009e00442b6821b1596361228ec15d009e00442b683a9042a2b2c6e5415d8e161c6436187130752216442b867710aa19bc354804f0022047424b8d8b1092025421885370ad608546e58dbb07d216ac1c587bb0e86178442e815d0a4a15cc28e884316ad21763258dd68e271c2c42b8677009e004429b87130b2a484c37d4497892e004402782190436165424a8d6c8e9b2164424874c892f0044027821510ba0ea424b85711b9521760278011092e06fc0dd870b0ada06b40da87190d862b2c38ec2191c6116560fc85670436357224bd19f092e0fdc02781f90e3a1c642ea809510ae) (ReplayFast.packedGroup 6 0x326381800f0ca6099487f857d01de003c329826521fe1f4c61b864901ce0324073864901de003c329826521fe1f4c1698c370c6a06ec758801d0e3e03c433285a90b860acc110840307c2453c2fa8431016e05c458b8fa70b8e088c3dd8f950e86372448e43e1907a08847c142d384ca003c32980ef21fe226446492f6837706ec87f82d306fb086c1be437f9efe091c7d3437d84422402169d0ff056509e6224914e837743fc967889900d301a412292f680d3084c7c4400f986e099432487070e0a1c3439c873b01de01a4245800f04f20b4c7e2917503e2221420182af03764252169ceff0442431a13cc00f1dfe431c111906a802340ac1219094801f122c073800f002209e48ba82d304423e2c3cd8fb51f9217ac22e87d501320f8421884350f9214bc3e7856106f90b4e8ba837e84f3122c073840305a601641bf82211ca6246c29182791f690dfe7ec903505eb090c85642d38806015424582d303e245142c385a70b120dfc17a887111990bd617a820904363faa1bfd0c3210a241c2188433229e432a169c2d31fb2088c7d242d3844208748424011801e3b24008917504ff09fc7574011801e122c201801101863abc0f882af1dde06ee19688e4818709fc76440119e1a3b8417a821f1d5e07c4466828111ca06ea007c48b01e203ac07381e7013e02ac56e92a3110a178c2c8859900220154169837f00922434291832302d2030c017843108a6487410485170442003c7e445178862432c86b845d121e145c70990d086ff2214951848b0806394c48d83230fd24b2a169cadd0b22221495182d31ca50046951831915ba16642c885e3110a02ac04f81e7091603c407580e71d5e004478680490b8616b43e5890d0a460c8c1928eef11c63b3c1bf8e131e091f2e77088ff103101a639d873904ca01a438189190afb15f41228249202d15f67c082471f5101a63248265186e1ce439d80ef123215f4073806922ea03263cd82b3119203247c140698c92099461b87070e0a1c3439c873b01de01a402c87ca8faf10dc3ea47cb8c92099461b87050e721cec07787070e1a15f448c80690fae100c82c88c90f964bdc13c891d9f4e11043fd87b90f8a0c5445992ab1c2e3eba3e5c5230662246c47287ca92370b3c18a48c9848a0924110901c8faf0164159c91b1d3e091c7514069923215f4073891d056601a48ba80c90f363e0a064c4370faa11743eb8f8880d315f448c891d05661c0c2be8403004e015407380f1123a41640348523019209e63f4816511c903267ca8fa70882241a034c0e7080601540d7891f2012110442e87fb019234b43dc8069119245443e2869304f1247e17a8141123e22cc28884411f750ace15982471d3e45d4201891685670acc8ba8ea28567100c7688ea305ea07c415988cc923f1a4c649491d848a246c110821d2021246e12482451d8124666338adc85a70824169912c91ff079c89682d30db515f61e7877b009245d43e9857d15b91f4e3e98919048a23fa48ccec507e640a23e9c919048a1f4a48cc3dd246d20f621b883c922f23948ed87e890e30a0447288709227161c2c9867c91ff3f0c1f98ea68fa70f6c1ee8eac8afb162487d448b8916431c1f98efe89170f6c1ee8f0c84ff090c7774011922623fa007c45d0582375424587d30f8a1e4488383b1002237642be8f8b08264a8c169800f063209fc7c94915a14e40c2489d1fd1df11f5622e848b0faa376247fceff1df223fc780491186160c14597490f89161f54208490d8b2e0c52485c5031cdd241e03e890586160c1465d4903886236a2480cf69048e3db247fc45d26362dfa47ed0130486415a475c0ef1d91239e67384ed154520be47388eb162a0d0c598411d8d4a20bc08e8dfa91f717e402b4775864e1ae21e3c6a502820b7c1578e1c878b0f141e385870ee923e670e931f14e123d656c88b3263e3872479cfd104463aa2477cd2d06c2049410448ed82821a9414082e091d70cdc1a78b2291d32e8c64683431991196e472865b065d239e1a6835906823262472c8e5197a0d0c64548e5869e0cdc652465b98821fa414381d70166196c19148e3868e0d4c1aa8b3091c3184c30c80c5118d1e866748c09195e1e8464d48df913a0b823c6c0450f191b661b28057023a1b6246dcce3018523662c0862291af02b43b346df8dbe37ca33fc5b50cfe188a46ac4cf0a21234e20e910a91a32c2451c8ace919f133c28648cda28a161c89648cb801a0f2a464c665040d231e44e8056918702cc43048bb9176100a45fc593232122f68578831061d22ee2048507247522e639b845e916f154473248b58c76093c16c83690e761bb402b48b389c247fa106c125041922c602b8125113a0832457c2d100ad22b60ec8315059e014a455ccd50a76330236cc6d90b1922a692486a10b19013e0278a9709da334a453c479197d013e27b804e907718ec12782d906d2186441d48a5839e26ca451c4771431131e2638c1c913f16541e4489d8d461a7c2c6456d944e15b244ccec7048a3ab244bc6d7112b05ac2994893899e4742448c23f0b320a4a447d15709062872445c6b70d7a015a444c5f30b19221e7dd8f1909723f3a360cf971f4212e478846b98d721b0402b488595ba16248a2487f88ea2d4a43ec359154121ee2ca862a90f32cb41a08c9490ef000c6b783ed1c95))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221249cc2b90a5115fe204840722ea15fa41fc4e10e76002441f893f06ce1a6c18689390e7624f249fd11b0ca604345388804927b193c30e81c504ed24e639d8009126e446c329810d1cc6020487a83fe926f160c2c085b50dde18a241fc4e10e7600240138265061e4a2445e86530cee35ec41f87d3010e20143e586fd1fda0f8c44248bd8c6a18dc45e492b800224ac10b82111ab524d65d88b6b16f629245e282f912670734719915506dd24b60048804925700046b582131b6124a67cf907d04423b6a493c92309f209fc5e18bd10a9a23ba491c923177e0c1452b4923860e0c2c523491f96e238cc5f0491d8c6a18dc4184919a41e2baa487c1f904120496000812490f71ce461b887b223524165e88a4917622bac8a38bc691ff078c477c51f176122165e88a49176247545e3487780f6291a415c82b1c3921c600481c6841f111c107485b9cfa387a120c1c717722efc1208a46801f11c45da4009801246ac00747d5920a2a441838aae8f433f8c10d8ed2886b1ce447082088013003c32480e704ca0024218861d086a113c22a80b70f0603bc0d987e90a5237bc3d0885b04423df47d487d51f55216e849901d0faa426a3d0cee51dce1f54760465b9fc2085482a4435801e002430e826508aa02dc22b878301de102420184e11bde196c4178d2d1d72324417184348e472274008465b8012003c22a80ef04ca100c2bfcdef0a51127e7d88eeb044242a221ac3bf258a22146af43bf8a72216a12bc8e316020d3c5864009801e3a1c0044197804e095c0cb40f786822c02004c0f706ce03bc00786510c9e0994013865b0c261864470889d0756160c2bf92410da606cc00483bf0f42421c58b80ad0166165c2918257040a10d475c43bf8cb603dc1b3800f0c26009c30c889d0b061b4c00480eb01e2193c2bf82650756490432888e101de100c6f783bf0a521c8c75c8435093e0cdc1a68b188e4702b40598918886b10fc21a8fb70486408238ac2810655196e00780270ca203dc6ab823b12360d9c47f827681ef196c00780f701de194413286ef11dd196e18a80f70cee0c3a07bc00f01de09946ab820901ee34b20d9d2d5121e215207bc72301de003c013887103661c540dc8001256608cc07b88770cb6084c6b7487790ee243e1218ec290e3003c01386511aae0c5418787d38d6e21c2391c72306c203bc00783151d0e2472391c0ef123e1c8c3e98407001e09940138921121e186430986510c9e248c3878cad0ba9249619b834d15fd248e013805711521432490c6190c261bb437785828fa7003c3288921121d1c8e48f80ef001e009c20484030e461f4c48747238ca21c8c490c6ef0b29247e00780ef123e09946ab82091a59247e18a830f0cee0c54007864f123e16dc31485ef1115247e18a80ef123b1afc204491b8b6a19f248cc3670b2e00bc029810905c1245e1fd8086921f1864328864f004e0314315865d00ad241e2da88249207009452d4901862a0a4c15f48ff8d3621c2475c551166d23361798c7891933b7484082211f4122ee1db8c3691331c9c8d748858a7e39046a74883878230da438c5811061211e0fd8e32885f10bc423485d89c2101c459483d803a0f32412c1c50cf91f4e1dd850c8beb48642fa82f906022a7a2fac5f50a411f2e02193308d431a842ea47bb9fc63e5c10a90628e27086410f8f6e8beb0c2c1838a6480d30a0c389400f8e06003c1328def01de01a439d865321fe14ba2dec0b721e914be72985bd0566086c28bd2f704924bdc122901c89571ce432987111bd90df688d84aa83c71c749078b3c81871c3438f865280d30bd4132800f1bde145c18a831700d2078c8a280470ac20f1c2c3806b121a0f3472c8ce280d303bc132800f1bde01a472940a381863aba034c0a304ca003c6f7852f06fa01a22dec901048a09247ee40698a5e028c132800f1bde01a4967452f814603bc1594517814603bc17a8265001e37bc28b81e3228a011c2c385f5103214bc2de45f598960b7c36d806b014239141e645bd9fd6421410d8ee08ac3449418a452f8a5e15842be824704363f6a2bec21b1fc11586808824720a914be75f82471da109fe13f83f307ce418a28bc0ef04ca1584007448ba00e3e541229056814703c407782f504ca003c6f792bf110a122c28b826515ba1644075809f18b64afc0f380f101de0bd40078def079a14bc2be80a3062915f613280ef001e22142b0cdef1a5914be2c7804910d5145e1328add05ea4afc2c880eb013e316c44280f101de003c6f783c9091701ac05183151a5906ee31a81e72372007491d88830a0e06ec45d410d8c6e18d41328def01e6018c970923b01020fec013871f1062043445e43e183c616f4418917885eb1c1c60d42d387ce217213fced307ca3b7a13cc8251a4106ee2dd8de8819316441e640a38146004616f935f05c1003e132800f0ca61c4407790ff0192122c0dd80111f8a45d40f884030302245c84a4011a1fe00420ddc70301de0324245800f0ca6099487f8635186e192407382d304f206ec13f82f504423f243ea843525a63f5a169c0ef0192122c007865304ca18d461b864901ce100c82c82d300aa0f8411085c31f82240c2e3807d0f721eec3e287432556178425d84ed0d5214447e943e1a1fe06ec17ac2f51fb10b4e87f827f03773e2c47582212069) (ReplayFast.packedGroup 6 0x1fcc5cf8789002207e46f78e33050905660e7872d04ca00245b4836306ce009c09a868b02ee2f0439c81810ca6238435188bb0756015c5da8b9f0d8a05641ad4177826a073c132800916d20d8c09e8029116e1fdc3fe81770fc61db471780d107460a1661b8bb4837700240768a4700020c5c1428bb903762f041c18493001f003c5d941bb80122efc34581cf05c604e65088bb681db0004076840f062a04e418b826501de144c538882b1bde0abc0d540ed800204e414283150d4a0d9c18b82e3027a0024076873903020e0c1d58057164206ec3698503085e147a076c00102720a1407682db056d0f167b58b2106fb21043178afa85b7000418a831704ca37bc2be40ed84ca04f418a83170012000c16d814106ce0b8c01380f301da01fc040805302d62fcc28f42db89c220ac140850316410a1618a814106ce009c0eb828501d602b43b383bd056f0f1c203428583ae03b403f80810fa108f6579835117e1048e0908123005d05ee397872917f104e6000887105c604f400480ef23ca147c09c87af0a6e14443ae823d186e4314731817b179202dc0af817d15d508f60008871062a009c1328def03560adc1e28639047a1a4c6b0804711b508f618b82af062a4a3c1424139800203bc18f800110e203bc1328def027214340d541bb948a28b20d5cebd047a3ffc1098fd0818747943d7875d0a3e1cd472d883f24e9021e0308086800729641a88a2c8003000400481bb1762000c61b80888007002400081bb176221dc00182651bde030c35f81aa83bb11f45d941ab9e123adc10a83e51d5245d477a40c3801206ec0008bb10186000c01392e10d7e1cec329869903560b6c49b883908ea0f045da41bb8186000c00082e304ca00248f287ab0f1203bc0ee8c370d7e43140dd41dd8d7e07721b2c0b71cc50776061800303560b8c8f287ab0f12147c29b869900021cec004802704ca0774977911b0ca6165444f8e630c6a22f46518831003e19842518c331bf5077634c873b027a002401382650c9e24dc2da841705b61a1441c830d07821bf405b854b0a9221fc58b9137123105ee0bd8a4883732f441a88aea8187000428580c282f711d452640c380060004171813d04ca002407780c3186e43145e288ef17622dac5248bc90a6e47940ea81350f5e1ecc3ae8d0302be055c0bd8111265a2baa061c2e30002000c07781ab0e76099400483a31bde06e40618bb1148e21dc5dc81cf1c863c2475b8b8d042a0c349098ea881871cec0d580c303734bbc1be40c38d6e0b8c8f287b30ff2147c0ea873503561cec09e8009126e1874061411d86960d2457d40c3816e1fb2044c4751769000e1718009000204348f287ad100e000c270811d0e76009c0dc80c3011229c445e932e818708cc06141b985c60024000810d23ca1eb440387ab0f12000c270811d04ca06e40448c370ef606ee5388bc516d6211c5c741b9818646ac0ee408989c2002408e86990e76009c132808925de446c32985951de2227c31a88bd09aa198400f88311bf6128c0dd8c90811300240868735023a1a642ff86e50b05000e004810d09c20474013826501121f2c001410d9b122ec2044d30114e206e4086400380121cec09e806325c20224329887b06ca000c05983e3162d21ee2ff82e323ca1eb44038735023a1a6439d80570dcb1b1437792ed0fb61524372411d910a13a42808a508003000439d802704ca03bc43d85070356101c08e840890f71afc43d493388e22eca43dc0ef0002009c13281ab080e10246f78e870e764bbc17a911b0ca616541e68635117a16ec2c6806b0cc60b82432c135039e3a2408a86ff1b41043694488bd0d42043241fc13502fa2bca3f6c53717e61fb47b591b71c8e2bea08ec3bb0b760434186811c821b1cec18788bd0fa6194a000c4e104ca000420384091bde45d42b892d31d7100060048001148e13dc5db400189c20b8c132800923ca1eac3c4892d107e13dc000810d0f9630dc53886fd96de2f745ca8e32821b1a6439d80270dfa0ffc1da810d0ca64d2c16d886480030d9c5ca8000907f09940048a3f107e1f2c61b8a7110df29344238a42907f002434c873b027a009c37e83ff076a0434526865326960b6c31586d9107211c45d1457d8562387209ec0ef027a099441f813d0afe45d400492d5176215f4524830510dd20fe2be8def080645d42bfc57f107e3ecc10e8eec907f087c1118ea28aff41547ca82211da115f62be82178afe3bb410b8ff28aff088c10c8eb48afb41542be8ed08ac315847ca8f6d04323eca2b0c65b043e08447f9440f801213e209ec83f062e04f407782e310de24e209ec0ef107e09942bf813d078f100c18a8e87095614343b781db072a4b2209ec26501de20fc6f78529027309946f78315062e0f1c09c8561027a103c1e64561862e0abc1328def062a0f1c2b0928f05ea0f34009918c82730c541328def004e18e41db91eb050a04e40238ce3005d0a16722831506ce0c5c0138561050a1c3c17a887b107217c42dc8628910b29242768bc8907f1afc41f486f84ca00240fc8def186e21bc5e28a49176224cc5b5483f81de20fc00482651dd242942bf888504360c3449a8fee927b14dc477483f80120994270883f0afe2214186893503e214a249ac265001207e46f78c3710de24d2442c57f061e19dc49c8def10de)) (q (ReplayFast.packedGroup 6 0x8e57c835117f1003e19c83d680130d4457140018012003c0118bb1148e0004013810d00522ba40618bc102ee06d4491813902a60222061c1cf04ca002409e90db06ae0d1423a87f716f22e7c5da875d186e27b46f784c1171900a60048023001e2ec40148493011100a60048023148e073c0078bb110ee09945b4800117821c9c23a8bb5186e00a46f78bbf0c2210345c68c4b177100a639d800f0002009c72281590051008e0078001001203b4491840f0046030c068813102a71ce409e80270c72220c88d862b0c321b3c34e86d924922c5c59085df1c6d0346061800f01da103c004892302fa30dc09840c38046485400780ed081e00244918001027a09940bd80ef01860ddc3d787ab103a1e240a980d10a2636e20a9c00f081e0024491800104ca30dc6f78d2d22ea09fc49391ef11fd008e00780ed081e00244918023092604c628f853724e6398a011c1c7001e03b42078009124600040bd8023039a0ddc3d7875d06ca07340eb813d04ca002406c8c37078637bc625813102a61d1c03d8111127a065a098c13102660c8c8958b9c838f003c004817d186e0d920bec001001203b4491800f081e144483e82651bde03bc71240ed801e000409e8009004e1cec0bb80ed242a000c182873501861a640ac86c309c2147c482807b08ea396c0be8aee8187000c18291e50f661fe411e81c7018601ec5e890db15d5071e277888482ef1cec33b866f0cea07c42e283611242194a076c00f00020024076836502b31cec0138e451106446c2f8883107c20d841cf40ed8012003c1b2873b001e00040138e450053446c2f8850b0fc1008e28f80b702b1003e00082650012003c4918023177e291c5b48503039e00a45748177178206d482d81390fe649fc07687891c662ed20dac5370a9e077209cc0091772291c0e78bbf0a0609945b4905b02721fdc5da87e3186e0e8c71741778a0609940048b69027a3a2c163834502ee2de43fb8b9f17721e7472e80ed249a2e32014c0090046291c0e7800f177e1cb4281826516d200040148bc109262ed40e380ed1c661e3c3fc81b50ae907769398bb2838f00240118001001e00a45e08493176a09945b48139036b14dc93989328273291c5dc8135039e2efc281892320b609043fb87f30eba1e240a9821b1c6500a60048a47177e09945b4802924fe2ed40768e330f1e1fe449880b7176503b60fc81fb18962e32014c009148e073c5df892317721a2c09c40238012003c4918001027a03b40ea91e50a3e00a43d785370eba008c0e3927f036a49cc10281dd0692153c1428b7c83bb08140be854f029e04cc5c841c78002003c07680290046002449191e50f5e1e743ae851f0e6a04f413281c703ba06d414282af069205f40af8b82855f2be45798ae30d1624ea142c3670e7204f4004802703020e0c32988e10d464674102854f25310816577847115d906d609e8009145a06d41a483831481077629b81d503ba05f42a7853f040a2e5c0a74205948a292c6198a5283bb2bcc570916715c9071e000800f01da00a40118739004e099461b83b7223637bc07786190c5634b433991788047002449191e50f561e243d987f90f5e20743ae851f0a6e075439a813d04ca000c0ee823d24fe03446258def17e6071c58e8023186639f2068c0d1040a2dcc5f18847173908161a882f115c9077639a815f02fa49c457c41c7827a099400487ed24fe071c72e83c4838f03441be86fc80530024491800104ca147c29b80ef0052071c0f88d2d1bde100c74384aa838f1ce405980b7015a03bc0eb8001004e09940c093690ca64ad4017878306c234b4332924f086a1e342c98205120106d652584711499056652c854d149503b6004892304ca13840e38db924fe47943d5878901a2140c4378a3e81a32dc45cd81fb123d003e000813d0012009c1328333001e291c4608b691772073c276813501da03445748159178219dc5db8b790252172474488650af63cec6cd86ff0746170c3ad8921225230dc3c48f3d09222ed46d684710b5241fa0acc7271d122eda076c333177213b40e7873b05e60bfc5c68b7906ce1a6c48e867700ae194c5db8bc10d8a17fc2a48e470e4e23c2068c33300122ee409a84ed039e09945b48363027a03b42498677176e2ed45bc80d10af6045c3b4875b0f1236b4112831d249e2e7a076c00917820ccc0048bb9026a13b40e7873b004e09945db8e471cae1fdc5bc875d123a054c32980711d0e100c6f791ab1a59003e000813d0012009c007815901da06d433b81290e76147c29b920d1b1e366c490925e836b4854199873523ca147c3d987f90fd9056639d830505f20bb41b5836d1482290c48e86770ca6117c5278a590bfe1b142a488f11c8d03b6007873b0012009c13280ed092605641b3869b124206d432981bb8c6e006a0acd1e50a3e1eac3c486fd016e151c5b68bd3108e2e42076c00f0053002428f80b710b5003e000833312590006000800901da2efc0078bb10bbe291c03d840f062a0d9c18b82e30e5a073c4198bb90d4a05040ac8ae900522f041c181dc82b300245df8bb105c6148c0ac8bc10706124c7384159839e177c0b38bbb0a7a43e4016400f801203b45238001177e0c5418b82e303762ba40ac8bb90d4a05040148bc103020e0c705800e805309940048b69148e2efc09e8029068a) (ReplayFast.packedGroup 6 0x135c09282e702223c4413691df147602dc2408abc822307b40888a9f068e47943d787990559135e39f91791f3d049626b85db024a135c2ed81ed1f45135e0f680db09ae07b41738dc104da04a405b84f709b216d4422868289b33e943028d20824b370409244d78c6612f68ba8408894b124c99943738baa09da1b7c09f063b09748dc42e781b607c4696802724ce4604857869b1172099c63181ff04be09b40788567080e102408687bf16b6216a138cf85048e3eba0fcc699100906fe23b8a7c832347943d68807069e15c469e418b98460526121857e828b43b46ff930081b7036c17383ea81b7036c04441259dbe052479d40db81b617d440a80db837e0fac09283e903da036a092c1f90a6e07c485791811a5a062c13881450b96049455687371522310455881d506e648e469e418b9a5a24ac094857f03160644332881f188107e60fc831d09f205ec1f5431d83f20c7467982e6863b0c740fc92770f6e07b41f4431d83f20c7490c8aaf0602299a18ec1f910290a9688f90ed09ae13642e88dfe83f307c40df831d011224a20a2cc630d321a248c090af0e76117c00088091a5a07b40fc82a51d4204940ea834706de01dc0a287af1c5627c218ec1bf03e224a418e84f304e307b4393412594ce1c348c090af0d86071422f876d024a1a6453d820921da007c55482591f3248d425e8f8d1f3a09c425286df151113ce0f881bf0ae23e821aac69918c50c760df9277037e0fc41f78ede85cf07c417c41bf83e20be417381be85f323cc10e821f1e110b9e35e82e701b713cc06d42e783e20b9c17f82f9215e460453c88b9063a0d542bf481599e60faa1fac3f11d410fae39f917912510fa61f483f507d63e8c8ba906287d33a8476f917507d23b4a393ca6709ee30e2198c10906611c667d090530492420a35ec82b10710cbe2c28466846b0cb419782350e31021e043826986d2099e1348266896b3d7c35e84b511891af67af88dd10291a8e8c3846a810f021c99b462b8d7a2f1a2eac5990c55036e2808a6c810f21dc44d800104ce021c18a83170562036c00082f51bbe209206dc877113600041338087062a18ec2da8651038a1a8c31d80270c2a124c44e82010ba9021e35f86b707fe010c2dd8083010e19c43318726810f020c030857b01b6009c318888b04c617e404346f7807a25ec37b48db890611c44fd4847908e11dc2448a1e918f138c27b8ada8e4b1a640c087370e4a015a460c4771a2522f623b8a6a9177099c8fd826c84d3000413448b790862fac5db835115e122a6027834f114f45746a4489f8a3a3eca442c4ed1a85220e37a86ef0dcd21de43b889a8fbb1f74235487f85024af4008487b88f22ed243cc9b308f22a5243bc0630002209601e80828d4719442da81c5126e2094351849090e311ac8e8486f88ea2f7a397c72f091243da432c6792209216e7048dee908f28ac23c8d40855f11c45ef4105820a0aba420cb1f10f23dda41fc5d70c4d1d2e231874a8e1b1c6c38686c287ab31f41ea483b979e176c5e648338b6a160437786228fbf1f7c419483996f20c14520483394d20c14617482b85fe0be4523481f8e6e1db240bcaa71872044c59b47ed952a11dc54e47df85fe0be454947d389363e423e8c48519c91f2e8ac917108ea2b123c9d157142a11e468a478fa5c63fa216dc9eb091211dc4f441bf837e0b6c616478d989211dc6294789861245023c1c8b9061d1db622f820c8ed319bc31881308ecf0d641a68c348eb7322467f472f937a11dc4db47279bbe0c3a37fc9b509122aea37ec5871b0506e60dc8bb08dcf0d9c46346e5a69a1f7236dcbef14951b3e34d83c6850b1b3c14246d99c063372367c04f060a0bb42718a808187030c5c682f3148d1b362a5854916791af62428be68d3b12145ec4285850a31cc1798a968d0b0d446454087804e020c043858c82631cdc098463f96aa13b451a46378d7a1f4a315c58b0c4518865a88479139918462c2846c8bd32d1c23b8b3e8bbf1c3c00845d78b6a1bd42c086248afb1664310457b802e468228ec51d05520a74795451da07e0a847a544fb83be1e4c96644ef93ba11e45ee405f803a017a025c61f009513a60e7857a881b073420644e789ce44ba08ec8e30239139e1a3892489cb184c41d44978b62125a178c72f05e1136e331881e8393072486d44ab8cc617a2251c72d1081124e0138838817b113405e44918c32184c013858c824b07e409244358002099a207c4e726cd1036272930a87af13c428e43c7a20218fa1e2c0270d990eae45389f88707276423c8bd286fb17142ea436d861627f21b5c023177d0d96220843320e10d866888479141d0d6e860844321790c8e25484b71e690c7617c82ff15410b6e1828a66858f0c1c1828ac6856f440436d42af8212014a142c30505da29fa132d0a51f5e088477442418e521b9c40b423d8b1e136a102c339194907ee0e78a9283bb48949a785490a962d2a0e3c4e10fbe2a9467885d7166906d647384e90a022ada0bec69926ad05ee7338a5722822efa0bbc6190e7218ac062924882b322a402b4009971200245bc411d823a13ec5e04153948e29647208a2c827b1ce437d41398c761732098c6ed0dde015a086c0ad016600ba076c4371de5000e0018a4681a304fc46b40c3860a0bb45214089a2d24bb2014cdef0805))) (q (q (ReplayFast.packedGroup 6 0xc52367c03500723a42365c9a30f1d1a1635c850c87c711a423380e11d610d1626591d0840b223c3c94101909604ac2cb810105c1062e1f1818a82bb0574102868506320d140ae46c39a1e11dc67d419b88ca100a06ec0dd03351a863f790e119d519e623680dd1c3119c64608d248a5b11dc4e4412f825e359a1e0c3c10d41127624e9191120614b21f1c3f107c60fbc77b420ba1da082c37346698a8e14e466146598b2e0b8207dd043204642e407d90b2840b081465e463598a214ec62146338a8e14e46224605954e01dc50245fd992219b4196832b0cd2384a190c3210629174638787170e3605622e5c7b121da040a2b7c30714750c065f18bb506762e92163c2c7199e0c2c18044918922182a10ec21d04463f52194c0a706510a662fc8327053215ba2bccdd30af116562a5851e802f005c6c844db8b2a136c5174595869a21f22b6c8e517622e8419d8bd08387070c41e41b98fd206e22b3c269124106ee01386350375156e39d80270cde19d42e2865289f3247432944f5a2160cbc07083ca89e733ec23c8a0a89b70d3c51e44d9938211e457740a38566028a145c5e70515135e95f88fb08c112f6289804a86b70d6c21f844121a912463be838e891720d4377859509211146436834f13fe0cdc4fa444b91d235e21a1c343069e323a202c7031a590eae1d589be87db494c83c43e9806a00ec75043d5a0124192156c2ad09ae122a1d5c479158d09e613c84f709ea2af21b6d0631da608847cb428b8b620a2c0f7436595a22a5c1858cd886470c8c182836c864726cc18389be86030b1c54a42f991b60eaa161ca0508f233c214fc2c3053d0ad627a852083f30d947f39064829b115c06041498b764b2206dc1ff04cd030e1de806e8097012c06d8679029245140a6404b8292030c0258923029a45d420481f884e338bc1d1840683f33b6c83e905f07da20ea0a4c04b011212f406d80c3009609c44028089004e34b4857918104da041c20481491c16101c1dd88310f3617f2061c04b03f20be439d90af2302117c061800105690be60fc80010096248c15acedb135e12f40a641f9809609c40fc8c62854b4a1c52a411182222782142c0b50e9909c60258e1a82071914081404b80961c0c0a6418b83163c241f28ef483170fcc1f390be829b0be44944145828a24541248245203105161388fd28207038c131404b8206062c0818acb00960514696804904d2000401380db029a36e40ff86a510c60f1c0ec80b121e9053602490ed04e905160818300820f096413341038096040c63186990d360a12081c04b0e76009c06d8269020607ac8ba86710cf24b048b285c50026005c631918107d21a643b68e0508120a7c19187a120c5040e025873b004e036c33886790b8a318c34d8d2d04ce43b43298c630d2e19c4000849310ca1ec4162404b8e06041c56581030096036c0a688191cba15fc6fa83072361041e38180db0cee460408180271a5a041c34d826d04ce07fc2bf82bf233620bc141810c820f012c0818d2d01b619c410490ed050a1a6415293011c7e041c26d82be8207012c06d9165056a15fc0819127159619dc02788a9060a0d3c2718ada8207012c40c80db22ca34b487682090afe0ad401391810cee099c19683d5080a1f6c1a7804f028a0a941018103105e043413643d584d2478409280fe84130964365419184ce09b406b82628097036c025819108a21c0c2bf82e709b209241ea84051f46082433b844a89b334b42bf82e7267e135e12382491ef511468ba92d30ae21c620c8c04b01b63a1c2048cf304fe2ab433b8ab103222a42225caad0bb62aba1fac85b080d0fae13480ffa13e196407f80fd0a4623da156c8fd1f4908261fa8aad0c062ac2025c0db0096062c33c9144831745d4180404b841218cc02582ad05cd012e10480db0a02062c281804b07d64bec3138d2d089e1142025c2690095082606d8501031634b422582e70afe09241238f7b0766096499f859110ba0822225c0db0a02062c69682b51be2112a228c4090f4621748bd910f0411062e69684510c66062c173824502a2308a228cd2d0afe11441738247049205447bd44518afe0ad433b86790c460e9c88a8df108122392156c2490afd05360a6814b055a172a025c5cb0b6a34b4339857f0096090c53b8c22889733cc5658405224e43b21f5c4550c4d0c062048cf285cf421477082211f49062e33b8679074e062a156c21f1d35052633886770cf2189c31192fb0be211441cb840700da216c8768897264e1b3a092c0b704d9036e17380db02f60fac17380db1c35044623c8be081b70b9c06d85f507d5036e092811105ce036c0a4840709ea0ab423c8acb076a2b02156c00113710526092811100020b9c06d89bf0812101c8ba8d2d1bde082c23c848304be2b1c55e844922150496173921907d60b9c90c811100020b9c06d8409080e45d40928d2d054a4cfc3c58c23029218ca092c56d0ab6475a088c2e7022205ec09281eb1c36135a092c2e7022205ec49482e71c3604460f882e7022214840928a730bb6036c1568a610602112c7e8821d1e110c0696e88bc855b0b9c0888521024a29cc2ed907d09ea29b2092c2e70222148490c850307d504461738111024a48641808ade824b04440f682e71bce135a088c2e70bea036c25e81ed0222176c7d1411183da) (ReplayFast.packedGroup 6 0x167220ec3170839123e18b8e3b062910962438a0e883b17d4565850d0e7d0dde805872120d508fe36a86fa847308fc11c85910bee0da408f40d1804e03421b3c7170e3e175c95d436384862dda17fc6bf1445074e6a38f7510c1066e2c585870ea505ae32583e5092103ce882839881c34134827905314de4122040c001011501fe0708af709022bb4040807f13810206070848915ed01fe0798aeb01c22bdc040807f08ee2bbc0e980d921d62fca079c8a501c3000403f888d06ce23542cc84d915da0e5c8f580170bbd020604089c100fe23542448aed082e2bda040c36701022bc2055c30506ed02060008af700fe235423b8aed15de074c06c853921d62bd203fc07f01022bda03fc48515d61e6c0008af7015611dc57780d9076a480c46a8aed253a2bd4578853900fd02ae78b8af30c5a18e43228af715c20d8c39888d509122bb44e080d9145a02ac57c868b0bb60c2c987890b02de208440d83a30fca200c94e8a090a322bd2055caf109ee073c1b388d515da020457b848908ee270457786410c7a0364055818115f62244723807f0fee48cc90187e307462bcc915842515c902ae0408af70912270423b8aef0e62235457683670e22223457180ab0a6e14e457a84190a66038405a816a81570bfc06c84f7039e15d403f87f724061d74579813509d10206000863909b101fe20c8af50c8a02ac20e840b145a073c06c863915ee1cc444684f70aea1fcc3f38c5515ce066c040807f01e61a720cdc44903350d9e57588ab090e234a0e9c8d515da074c20c8af506ce166457b8731091227049a18e0b145a0e8c57981cf09da15d4261848f15e10d9e46a844915d9074e46a8aed0456119c4e083a303a6121c2448aeb15ee1db41da859915e60fdc1fc8af1082e138c57d802d0fee1f8c9158ae5145a04d471784c9098a2be4344848d0e7612941fa83668b3300044e0848711aa28b400084d915d62bb42cc800109b218e45758aed09c21d84233841915ea1c64579850715f22bc418585390a3e2ba238cc0011382138438c476189c200044e083b515e61c6609a876115d116662cc926115e516661ff86390002270444683a3076e1c6457c84a52666166442587e091ab12042418af711a700044e048c98a3e32e20cac5f126c503fe0ca80fe83f707540fd48c5a0e6418483a84a920f5230e045804a91832f3424489d6821f06c408743c1878205da3bac3150eea0a4a45ecbb508ee2ef21b5c0b701fd035606a8840867f0cfc1b58bc2915f28c459c8ad5166d22ae4528aea915312145a348a5890a2bda34ed259005d13f61a68ccc89cf0d3459b436b89022f32069c3bd01a5008e1b584db09fa008c6708359165d0dae1b584fd00050cfe23e869c820b3d845de40d588ee041406a8b1b066e2ca206ac341069a323a069c58f2439032606a80d90192034a07bc4e706620cfc07b42a580020a92266c4cd18391ae635c88d4914730045e047818f020f3244fc4711a6503ee830908d20860a5c07d46a38d46172a44ed0cf224d22462a5854915f5223e0f2806d005d22262e5826690fb32c46358351069a2f8c23a81b890ef16ec9a04871999611dc66b4339a0c2032c79c4319863207da10ec21d119104165da8aef06722e92053c0a7020a0c94448486d84c222ba432c6630211047659d84811665002608e80088e0f430c1f98ef884af1c1c1d3400984ae0022431c2111ff1147628e8f1d113d0cfe5cf833f15d120ce6438263020647b2382c70f0e0a20ca198c33101ed21864308d468047008c1a7834d16c90abe9728481055d21867ea821120011d9e0ea8860821f06dc08780dc8caf091480a40ed81da3be224ec65713c504be24e812e84af1d9c12b486183a622923a8c027005e1d4405d485d84d22362425c84b0d7e021c204485b970214a2426c44f08d5212e136864f0ca209a42da80271096184c30e86ef091605642869104909709a432889068b4709a40ac41d183a2168a41ec013003e188241dc4af20b920e631d8eb09057006c376856a8a832d7c5ac854116c52096238848314311fbe3f7884c903f3a547a582211e25087610e8f0b043e3aaa40ac3b70c21029605286109013100c6f784048fdf14ec2a68d4e8ea31d440874425884a20c21e9c3d30e8906662a28198800b090c00246cba5c61b2a25ac4e109691fa60008624881b0c2420640e181c249ba1e0c64107811f7639493188fa704ec3e9470183d21c023dfc1e711111ede0eb88c2896f0794430438b85ee43ba0cbc1d7032d0a7625b838a833307340cc4005853a0012334c66911550efe1df8d5e85330c7414c43df87be1224451462187721c9a296ce4f1b190cf631084890a5a1882198c35309ce0cf458a428d851e0cc414647a1a24e14323cdc48913811c1e2f9911d248118d661380c1249e0a4a14cc29900ad18ce3ee81028623471c1884109851e0a34084918881ef139c61280f716f114863198634856b0ad42908a6c8d3f164c34f912c8ba31c1c2e843039362120c1814029805234b23c9c1dd23251e3e93e89c313ea0ce44e7476d876e190423343e388d637bc1f146a18fde1a82393c0dd08d91c6e34681331c0d13fe27f85011579177e01780dd11a50e3614085df06590d9e1b3838d170e442a38cc0771ced148628185208d431a8424090de8e1b21c420146df9106)) (q (ReplayFast.packedGroup 6 0x9a414c448b84d2122a365c2691091199613487248a1f09a4287463784d21c12302c2691839167e134883e82ef09a40bb413184d204c22c1c2690c6d160613488ca8ae709a445644f584d213d2106c269041914ce134888a8a4b09a433243d384d20f4a25bc269096d148e1348522873f09a41cf400d84d20032267c2690b3d131e1348582824f09a4093442984d216021f8c2690ae50f661348524838b09a40e243a984d210a21c3c26907510de61348378838309a40e0411f84d2047a04ac2690129016e134805a80af09a402b405384d2014a1c0c9c708f22cfa105c269098d056e0ad83868343022c133825907b20e045028aa719662f1c18283f109c2082c75f81a123563a820d0c305048606821f8c20b11850f6630283818466133a0e8c269116106861c08c5d03420742105c02704ce14cc67983d90c32184c10543d9811602243b3826704be17fc3ed86cb099e0fc41f783d9041e1e8c77e46cb99661464161834f23c615c43ad45338ca2193c04582670d96105c30c861324361bcc3d8877b0a651bce35581008d970b8c74384cf1a0a28145538cb3178e1814394834f1bfa068463244cf8116062c3bd84cf0a251abe36588590d5d1b2e24386ae868709a40c48123031e003219bc34319520cdc66843bf877e14fc2a585511a9d1a161008266801f20bc00741bd839a06f2007c07f001e228a339c6cb00020b12089c1130109138e13484e318c51896339867b0b1916fe09a873509da1cf227fc4ff11010e4e2228392830709a4265818289b309a426c45158f62099a269c44926510216312881f00c23cfc04284531e92018479f84d307fa15c47a344d380c24aa479f408580c23cfc02190f480c33d2c0428f4d0c960f9422084d31d2a145403085af0c4a3c4c5bf87bd0e9210fc2df462589a63a5428a8195235116fe4118f268a2b134c74a81f51e463c4c10a8f4a89a7134c3818f1289a701c40f5881e88cb01c4025443f848a302a1afc5bf03e506567a580ef1d2a207c11180591e59046e460848513bd02161af8e95032a010c04284310235065604281951e7d02161af8e950b863d0c077803d1e9635ec78985ad087e115479f874300760e3c3dc9107010a11947938dd908ba4bcc7a0446586be3a546bd8f131e9612fc10a8f22810b10fc22a8f4b06be3a546bd8f13010a087c796443f86be0e4474a435f80e246ac40f4195886210fc2198f491e8617c41af4085832a0214425419588ca212c07783cf1e7e134c0ca8f4a89a7134c3a38f1289a73cfc1e7884b01de3a540ac8f2704262dfc79187b9220e115c2278f491e8610e46ec8f4508b60d142044195800206541348001108a189c60f85ab1d2a1fec3dc910702b23c9c7a192cd1bb2145422d86f9107e4dac269878088cb212c79f846508663d0a232c269000210c431380ef0be218942fb843f1e92298c37983b508ca1a123a3c2b924251a7e71e8746827307942e2863b0d3e04e23f2c5b50fc2171409343d187a23c823e3c7c70492090c79447c79e3e091c78747b78e7647ea1bfc37f204d1e6e6728aa309ee40923b4c001018113ae2d484ea808301048ba83fe808301045d747539eaa0fcc3a946fb8636183a372c3e70ff51b7e2fd86e508c1195e67981aa8bbb00042ee437f86fe092432b4383815a06242cb8522818b163406285810df50abe15780010705136e21b90b508864b4c86440ff84d203fa055c1cd0155008601084da8c4303bc20445cf81de311a0fec26903f900b62a4802c8b0b01949a9415980020562237c0450176063c134846e89eb07943db43698b0a13d2105c3690ed104060f2820a8033006408044918b5e1242287c1d711ad136e009862089171ce42454235804e08d2238c5d710f1000e26d8002884f16d4441402d839e13dc01640a5885a029421343db8902227a1d3c48108e22d4212ec25d20d20f7476f425d87b60fcc76a425784561b2a0f3c47718e1056607785b50be6079c1d3879b02b2095c12e86de84af05642da83a70f36288c12b415986de16d41d3879b0dea1bbc95985f303ce20d402b81590f7e173c025831f0a1d1e6e0f385b50e6e17cc377882b04cd1e3e3ef867719251db6242886e8d871b0c23a84851a811d8603f88910aa22faa107c5b7041d1d4e74d83e51d2d1d0e79f83e51e951d064318fbe8e431e3c243815c8bc30f7c2a488468b8700f4077932a89d7192c22e87a7101e0eb62e187c70e860eb427585e08e3f01543a092aa8e3318e41d443c1804e0f02363c6c70a7a2262267c5b500da174c1e584cf07922fec0f286bb0b02163432f92490c8a37ba015d1070f8a015422e802b0761133633084cc8e27321c08190e910650df630d837d09251b6622889e28d3b492c95d811e8d133a1c425467f807e03bc04580838106017e134805e8cf309b4133863b04c50e0e1c1848308e2276a31ec55f184d18b638987ba8bef16dc20445ef85a20c52223c5f1088d17b63258fa2860f0c1c182830b192d0c1e5478307150d177e36c84811925175e00087ec8b3b1c4448b918080a3002c0288231049e45422ccc4570df20d7c11d8d570bda2004271c5b509c6049a299ca0519ca11cc6784519940a120c67244e98cf2359a271c5ef10e513662da92f12232222c33f44478b6e111c31244c38b6e4a6a1ccc4490731129602b812724ca) (ReplayFast.packedGroup 6 0x10d40d084050402057a0d0c08b12f616720afc73b0d6a10a474385b50c5206f424981a3080a174c3bd8403004e10d410182770b3210148d58001004e463c0d0815f043a0db425c86c103933cec1108e92837b1ad432f84c68347068c39d86b7085216d4013866f0b8a04c20d1d1ab0e761afc35b84290b6a18a422b844f00023a1c42582e30bfe009c263839f04ce1b142c18087057611ac0d184bf0f4606840de8f65110e088477a8f0709723a620dec76703160a7c25a87db263a17f46b08b1704821aba0d1c1ab01121f6c0ccc52902f30d3c357416f841a10120afc3eb0162048a09fc3f7247d04ee2f8932b089e1fa2099c0d90a1d033e428833304f1030e0008c7500020c141768a828123093c03940758c72094a039c0cf02de0b641eb83a100e60754399817902660d34240807504ce1eb440391490f620ee40af88a710a2317c9048885159901d60b7807302660f5c06781790f5a201c3d987f905b20e841a6848101de000423b8ced1a6e2b040e48c5f09c24b7c0488d310fa61a6406183bd00ea1022099c0730266033c03983a107ae05bc16c826702f20754399813b229220f4240813f02bd05e639980ab06ea2b4a0afc7b1074611ac8a480d70f5e1ecc3f187f90aea057c0ee87ef1a36075c0868423245602cc1d4859718fd057e05b9209077d04fe31f80b710a104ee32281338002120423b8ced016e2d32067c13b0266033c0b782d9074201cc000848108ee04fc0af867702f21ec423583b70836006a0bcc78d1a5e2d342df8ac082bf12045a08ab51a3616fc33b8c42827f0af4607413b819e0b641d080ef0a0e141416e413383ae033c39b82d9074201cc00080b7015a12046078ced027e035c32287b1107a0edc10584f5175a18ca067c16f074201cc06780b7026604ec240813f8002303c8a48cec8267120469040cf82de00041d0807301de04cc09d813f09c2012c18a92dd0a06033a09fc16f00e60754096813282770754946812c826705bc1b283a100e603bc60b84811a4204cc2868acb0096147c18b851b08ee06042ab8d348267452423b8d3480e7000460a816f159e0c141d083d705b201cc6a9813315ae147c9ac854d016e347a099c3d702de000416c83a1182a01cc567830522920f6c68f80b707064d64283869901860ef40008d530742141c0b78001159e02dc5ac82d9016a02bc34c802f047a1f4c24681991a95030e07784dd080204fc09d8075872e1d32039c001159e0c140778073190a01d48a483db1a3e02dc06184e11bce012c332830e818700045678133060a47943d7881d0f3a1d7439a81bd0d3e2c243328d51249a1a34358407580022b3c09991e50f5e1f8c3d98735039a0d7456b8d450a3e1a7c91583a30f6234cc1ed84631a3e068c05b817916b101ce0008acf060a47943d787e301de01cc34d86a51aa23514286827080e70004077807309c214146f3407380022b3c18291e50f561e7c3d987f90f5e1e643f1875d0e6a147c0398d3307b6347c05b8b59069a19346a5807503021e3458485bf03da3514155826104de387203ac5370da6107c00080d7016e2d64077869323ca1ebc3f1875d0f562b3c45c8d5100ea351406180b5005e126c3ca40c383fe030a03ac1cd06ba04d40af8e2f02f21d2a039c001159e0c140e68999132e19148a487b11a8a0e8c1db813502be38bc90b84c9098a354403980750d1e1a4407c811f1172169c36a86d30cee32ac6a58b81045a48821d0c00102de0e845678c151a020c14280851f08ea11f46998d1f0c8a155c6a5853f016e2d621d0c16f03aa0e8418284e687430e84273c485154d0e86000816f07ae121460692d9254e1eb440387b30c8a172468283a1090233921d0c6450e66155c67f83a1016e139a1d0c7650ff202dc59b83a10c9a30e433b8cf28b930d3c2408c5f19ca155c67f43d782de2dbc2e4800117ce1ccc52780ab0f5e1d7418283d709022f5405b87610a3e20148a48e9c87af293c0008e9d22922f942e783d717d1173e527800117ce45245f2815f09022f5405b86771d091726000862a8a0b19bc33a86310cee07c402586b70a660c3c08f86d50402216a17dc2fb14fe0b9453642fb85f60bbc61043839bce4d6216ec001182a0e0c15ec2dd057a303216ec001090a305215eca5f02de0b6428282e305f60bbc5ff8c030d3619dc34982dd183209441378c05057a02dc57e450582de000460a873314be1414609813509da02dc57e8e410e7a306433b8bfe8a0b000460a85070b9e11dc60843838902303a0cac525041905be0b78c31176e176459581290b920d4c0ca416f82de33646038001176e21c41c186770c8a14142ecc0b70002335c2408cc08a0b000466b8cdb0c062a5c0e7884309021b1c660855719a90e0e0008a97009e14041c18cb282df1aa454b8001180e335c0b78cb30bb214146598a9706ca01ec289907d010e3c220b7c6a90c5a334c1b28a970002335c39585db02de0e8c3d8800110e118b6000838399ae452423b8cca843f21ec4ea42198f7618b43a042118432084410f900284333f6410c8f7884d309a41c140c584d203123abc2690fc9133613484cc8e8709a43ab471984d21c6234ec2690d390f0613483c0894b09a4252459984d216621b5c26906d5034613480d08e4b09a43ba40a784d2029a35cc2690d711c16134886c8533)))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc74380471e5e16ec0238f2f2562011c7978f3b0892114c0638776808f011c79e91ab008e04ec79e4047808e192c79d40478712011c0e58f3a808f07dc0238f25097e3c841078f3a808f011c78881e9008e3c4401d85b302763cf422085e702d63cea09dcf1103ee0722023c0471d263cec07791a903e9011e02391ab1e7a091c7964047808e086c22084331e7a3ccc2dc813a84373cec2d585c70f7a1d2460591ab1e7907d6790821503ea3c420e5cf3d0e06072a107c21b1d25072e797844107ca192c2d48f11042a2dfc79087bd0e9210fc79286671e66072c3d340c79e723cf42188f3308b2083c79883f9018d083e32585e5079e16a422e820b0f9209cc3f58e9300160ff42098f37075a1f32105c5e50f9e1d24208853d0c1107de6bd897b07a1015e37a805683d3090c79641cb84923cb20d6c43103b506a60d481ad146106f63b681bc831b174c03684b68193112402480a100da174c0f28b5b017e029407880c9096d036e286804a809f0014171881901b617d42af80b9009e007405883c681b7036c64984830645013e027924a82df063405980ad0b2e148a06dc0010bbd0076009801d01b60ada09bc549156903a6105816e818f0fdc02540aba44e1daa03bca33015607dc5a184f1026e00044e3807703d2072c90b875f0e9e3a0c1d1838122c2031c07441e983d202aa0fbc1f71666121c4548001138d07de05581f7138e2c9c51983090a06122428f8479168e2cfc1da82e9045a083c588422d876a18e4352876f085e0774295873900ad083e59380ab146643943d7881d0a060bc20fbc001026f02ac5198503039e2d1c0968b2681574abc519813703ee083c1718b2702122d1c2428b330a3e08b44e38b4901562d0c96e8253061e06040ee40ab83ee2c9c084822d138e2d1c0558b40826f08b44e381f7168e2c9c2428b33021204dc5a4422d83ee12245a3420fa55e083c5938b49146607dc5a38109091222a408e89c7026f141c5a08b43015704d439880ab060a1ebc28f8137081e077413e83a303024d0a107c1f7168e12244e380ef009507de10781f7167e2c9c5a488a1266a01fc2b38b4b069e1e4a0b7c6390e764cd48f582670c0e11ac1db85f109c61f84387869b07f605ba107c1f7167e2d2445084e1041e4cd463187e10d3617cc444420f83ee2cfc00089c71692082c2438b328417000499a884b04ce181c23583b709ca083a0fbc00108f2271a0f4c30b146506b608a811914cd06a608a8117160506861df821c832f00cc9684195835a154429f8a2882cb1b5c2988499084104be04f8c2a824b19d43378631117104261d385e881f71df424b402585620c5c15886630cea1adc39b81e9004a0b2c13381a101ae117c13186d523e608e2012c28f0212009414c40c58cc6017433d85bb018a3ee4148863d0b122eb401280fb08b2309a07dc42d0abe4aec20b826c818b0594927805d0cf60014331848f083a099c12c8405189615ec147405d84da1ce4002805d249604f411f81f71ac2215c06292972586473c1588025053215ec33c804b21da2792062c05d04da1ce411f81f71ac2198c0f4924b018a001434182b10d0a0b7a02ec66303d209b42e28739000a1bc40c98a230d06015c07d82d705060b5436583d9080a017401e802e81f7064c0c6855f0e720654202803d1b0218d2070c6ef0dea013c02b84c70b6a0494873404f809e1974013800501c2063c0c4804501f603ac29180b704d2034460f86a681c31c5c2da804f01c229dc37786f5000a04bc0bec1910416099a097c0fb0df2065c00f85b5009e038453b924f0cba1c5c002914504ce06440ff8293057e1a0a07dc04f04d903860278124814b03ac287404f8cba1c5c01385b50c26122c2e880270c26187400085b50dde1bd437c80050a1a013c0138e5f0aba04bc0d48610809f000405282e9220a0b12002c675023e1bbc01380050c261bb42634005823e009c37786f90cde19d433b87370dc205d4116853300ae129422f817d0d2e1bb441b87bf2676178c927828d1cbe2e9c743804f03e20012027c0e1047a013c6bb80fa847b21441c4804f1aee421c5c088c5095241148168fcd052e0c6c1b140fba11a03ec7de824320450386290866917520384172823d0966129c844423d98fe14ec6414005800a14845d4909d2116425c1ce903a800b428c85e8fcf21a64334823902f0b560012027c04f096a2e0417d80e0845b047c3378675034209ac05b90e6841b009c2e241a1849e0b64318411f8cde19d433b8737004e047c36a924f0342129431890fe83431cdc08f823f0abe493c36a809f20720c74299804a823f047c0c780450cee068413680eb07e1047e137897b047a08b410680270cde19d439b8267009618c435a8057023e1bc48b9819684df08b4013866f0cea08f400082670c62064211ec1a104d908b610680270cde19d433b87372546118404f86310b221b44252869d0096157c81c420d8d6e1cdc013866f0cea19dc0d082670c62047c26b830f0402064208dc11b090e2302105c7050629080e28c81d588fa10920dec5dd0309068e36688eb1a0906862ad815f804e068c0af866f0c261bbc3ab415f834616d4013815f18c61f8485786950d2e1a642f886151d0e06846718369207210220d0c7550ce5057e0d18001004e1cec35a8429037a1d5c2da86290926) (ReplayFast.packedGroup 6 0x1362084c2af09fa0422129cfef1f5e084c77441b7959607ca08dc5b5084e188a082cbe7023629540828bed081a2ef208dcbf5177a295408d8305052d046e0db800502362fda0dbc07f036e152c5f341b7977a04145f68a5509da464c0db8296820b041452a411b8a922f9a082c10504a609aa082cbbd02362fd40828309052e02dc5ec854717cd046e082829b04b6046c14dc507020a0a6c889852d016e0aba14dcbe7020a190c171800517ee152414b8bbc841f0bdc38d410580fe0a7c5fb8bbd020a2e641778551052d04161518bf5053e2fdc03f8bbd0fe21eb4403810517ce0a6c9b2820e853f0a7c5c2867717ea0a8e03f8be709461ff43da90e517790a7e03f8be70e162ef214dc07f17ee15545de8729020a2eac36486e8852f147c5f384f714a906de5de81b7170a21040828297035e295418482ef17ea09445cc42979c760bb45cc41c387fe0344201412b85423b32011c0ef0096016409581ab0a52008c45b412b81de102402485bc8243206418a81f281cb16440e14019831e039402282bb000a453435b83f1061e161400c40e5862e009c0c480450242039405b80ad021a24341e940e584da063c02282bb07e204ac072829726660aec18b429782be0c5a149c1db080509360af93328487441c21e84148423009c39d815f09f1080e00e83c683830f1498241b786920d1c03f41b18b6210fa0d2c0ef228504ee2c3813a832f00ec0cb40a78362029a010c01f0041039600080e4833f0aec6f5419d86f61c7a0b5c5ab02d5034e00980d282ff1c5c35c416587de13aa015c3dd0055053e108859a8277164c40a4137866e0c0208ec1b70999029e0d280a681fb10641f140d191360e44000802712f616d430e86150116194432783fb038a0df424986ed122501de09d8001026e19cc2b8853700ee059c0eb811d01a24d0c0a780fd1796259c4aa8553129903f60eb800d0a6e0e6c3a180d9000204cc28583cb0c0a1bf41ad810d01fa03bc0c5824319c9053e2c9858b0b4205942c040d18a6e15c409b813b00ee04740b3839b0ce61d0c00087110c82283498180d10afa1264285835b01de27440a740d183ae19cc06c874301a2181208ec1670ce61d0c0eb80d900022eb40e0811d06ce4d0a08ec4d5117e4c0a03bc13b000201dc2a7847d023901de09d800100ee4a7c2a587d082ab071499d413b8ce61a8431c813b0406152c2a3807701c24c1209dc13b090e120c0a7ccef0a92339209dc13b0a9a11f4505413b942e152450741378276000409b847d090a213a09dc13708fa121c5098539141d04de09b8ce90a72339209bc483090214ec50380011a15038e3fb87f50eba1d8c0a7819f02fd01d603a8abb026e2afc54980e300ee498c2448351136a464c2428a9b09c22a8c0778407076a2142071c137157e2a4c14980e3044a2a4c09b8abf00ea2aec62c87ad0f0a292c301824c81c701d455d8137157e04ec03a8abb052e07ec5498137157e01d455d80e314ba292c1a7819d0fba2a2c3d6880718be0a6a071c0e30c8a040c0aa81d7016602b40c693428537324455c413b8c06292a09bc137154601d42428aba826f01d455d813b05362af4525807515762a4c09b8077105a1ecc3fc84a3156904de09b804f05362af403a818104f22a4c0fd8b7515361a2c7058ab6853719dc09b415580ea1bfa09dc489136904de5348a4b03da01d455d8a9304ce1f7c1a3813b062e04dc002807682773e5490990e2826f292c5348a93068e01d455d87330fbe0dc43d987a915361914235813b08161b1436981551571033e2f68fa480eb01d4171829b15262ad40678137157e15248c98293869e292a09bc78f00eb0a6c00089b500ea11e45598639026e4c1414986190c26212c0f9873904ce181c1fd86f3080904de5498075026e147a03ac27910a20a6c00089b508f201d45594137826e2afa14dcaa30002121c4da42998ce64d0c350429788ee2aca149c5b725610a3e2f7859e851b16ec17f4061854e0a8c030420d8b76198c106428b82be144a13ec6b50d762172048c09104cd09de1e48507079909c634d82b684df20941b042698d420ba416240e58c7618e4072425b816e0cfa129c11b229214b2123c51303e5090e300850b1ead052e6f785cd08d9047e01391ad013e06240c78701005e21a412d805a821f44242b04083a66e043c07780430105043e1af85bb22424cdc1fc80870086047c2dd814b004e091c121810f088e4aec134410f865e11a43308663021d090e0219337010e047c1fe824707f202142dd814b01de3a1c925826f04a6017415f824305b509be2dd814b21ea009c35982bf0cda1284369841f1d01091e2dd90f524e6052e2158680823f3a1c99b83f9010e02141fe92d30b7642bc077933321b2119c123811f0e5e1784829814b2145091e077824684d320f4898425381de0cf478d83de848f0f7c19e81150e5d090e042927b054e0a6c7c740578dde015a11fc841090a2c5a11ec129008e06a60d4881684733a140948046845b04a4742817b008d082e10587c883e7119476d873f045a07cc7cf422d88ca3b6c83e821512f63f92065c339019620ea10dc03b0d9d00e601c80371b49083e58481f7825202120fac0ef099d042e0858e7e83d30d3c22584830db1072e01b8249055237e20e4c245051504ee3c18316818f01242694047808e)) (q (ReplayFast.packedGroup 6 0x76038800109c2029c0e2872d08e21d9c00e810108f2083c6384101841e27ba053c73b0339017e270803f01a2000402f9335266613bc0dd849d0ece087c053834b0fb1029e39486870f661fe4723405f80be034497780a701f3157c09e40a7800203e401f817b0ece029a00ec0d105ea00743e040f981020fec28a405f81020fec28a82ae807f00fc10880f90102017c0008767007e08444bd850d189635fc0f080a7843e0444277849d16ce1ecc3fc862e80bf03440e0403f807e25ec0808c4b0422206201fc703007d01762188162807f017401f808100be44c202ec08102020784040810112f6312c0e881f307fa0344023800100ba19ec15f82ad014e07d40c981d30432053c2b084b90dc6214a02ec211057e0344000805d0ac507460008027020213848f880d1007a44c42c7806303a1058e068800102c63552080c0d10422143456582f503e6000408040f9924603e20e8c2f509b907164fe8479199d070e06882f4820300f408041b78e72067600080d1117505e601e83cf25e605f20bbc027112a484451b415580320faa080c5f5103247c410140f381a21eda072c911033903460bb815501ca04040688179098603ca0bcc0e501a2070a0bbc0e502020344149415581ca03442db81c281cb0a2c0fc40d182ee0554080823b002603940688d5707f6101403682771235055600980d1263e06dc202414b82f20772068c0e501a2052c31c81c50ba6194401381550f4507160098404829719441db8639004e05540a54177804e004c30c87390c2605dc31c81b7080a01b435581d0836f0344072417781ca004c0bb80d1080905de072861911261aac26340e5804e05dc0e280e50ace004c02781b681cb07e400081010c9e07f40728ce31aa903960fc8177020200042fb84090c52039441341fd83f204046ab801302ee0f34031804a838b07e4080876882ef07e401383bb038a193c0bb41c583f2040411d801306aa246a0bcc17903090406328864f038a185422a81010026101401381c307f61f8430e891a820311540e186510c2a186c01385d30202197c2c641f98002004c46141dd8eb213ca032c7b100c9075607b8124821b15a4086419989ee23220a8c8c7114d04360ee8eb88143381415888f880b7054469640538032014c53a826704be1012029c26714ea093c16c818f0312011402d800d00a600bc08681fd09a202c405086790e26076c38641918b6207ba0c0c5fb0591058e05081f8817f012405f4037806e07220afc2b9062d050e3e380848197032c023403980723c52098c3191d9503b68fe80ec82430d4c0824091812209b2089c12902250386941807e8117189c07080c080af19ac42686a0802b1c8c18a40138026015c34440138026113c04580150e8e057c02b851307c604c208dc0190251022e00a864f0ca2004c30d86150c3a015c17185ff030a046c279808b04ce1abc3b3834f02421c143628240824313cc357834f0ece0c5445a86c50ee21524161408b80ae004c00a861d023613cc0c2808b0e8e066208dc0570026005430e8759030a1abc1a78475090e26dc8ea8a188117015c045401580ae19ac8fa844f0027015c3508673002608ec6ab801502360482098c08b0cad04863a38057011606ac0af8cf28237015c14586a0802b009c99d83e28027015c35086730c72009c3098619002604c4679401380ae1a8433986390e721864309874700264be400a811b0782142c0d5411b87c61bcc27440158c32184c39c80270da6131c37383870dda0482009c0570d4219cc31c87390c32184c3a380270026005436984c70b4607443768509011606aa00ac0150d4219cc31c8e19091609a202bc01b028600040ac819100ae046c98f40578002056400d81430322060418a8267010e1d1c0b1805703fe0754459823f0a2609920eac2cb004e0564000832b252a05b405a8626830300040a186370a65015e00081590286064418782d100ae0dca07bc0f70daa00220b1c0b703ae006c13380d7000205640a18191183e3714029816302ce386412b4143804e00040a180b70c4e0d9c0c0816f061d050e3a3801b04ce0984043852918da00046588c6b069a06f208dc26702b2093c16c846b0be231b408d85ca82270d5c08940e981d233940a1800103a9050e68f87d101d3099c127807304da01d4127807319820c144b691e504de03a48a48d210286346a0f0d14904cd052e235826680cb081c032814a833b15bc517417d879e1e1c045877a824f17e419440f99c3607ca018c00f0e2a002200dc001003630a400d817d01de000402585b504f9006e01880270e6e049c30b8001106e006c31b856b04cd00c601880b7024d00c60be80ef009605f437c850d024e185c30f80270ba212ec0778159000218dc37a8057052e04a4341822d0cc2198c8bf8331224e0214175905320aa3b448279037200e00c425780f903c201cc12782290c8e0674825412780023a1c0778409080616d431b859f21ce049c467425b84e214320bec25b0dde1be437a80ef02b20004147840908aa0d9c299817c851f096c01386ef0dea16d435f829b051e185c14b8316851f0004147429b8d7e096c37c86ef0dea0564000829b06ce05f214dc6bf004e009437786f50b6a185c14b83130d26237a14bc1810b46143212dc5b50002009c12d92fb0baa160c33e425b8002) (ReplayFast.packedGroup 6 0x11040b540838106067c146812b0109024e0aa804a81230344977408f816207641ec408b811e024455684f7011632e40cc85950a922cec0028d0e811f2ab41828cb881173434556830b004a2ab46848246804b022c68780250cee2ab404884f70116343c01282e31a1a144c3968cb9033247942ca840d0a721ebc59d80771a0e342c1c58bad189a31ec24d80a081172ab4171809109ee15244644025955a32e40488c3d022e022c59d802500320212012c013066a0d2c6508d0f187e0094062408b987a04840488c3d023205d40fb40639dc2192c76f406180020a9408a8e9c80bf0d641a888bc80bb0efc2b28eb880af03bc149867280ab175c06182f303cd014623b8b92809f19dc0f8404187da192c83b403f87d60dac0568343052500f603685d304ed00d603b81a3016a48fc22c83eb010a06a433b8cf301de0fac04280e103524b5c0a2866704a5007e969801f00673ebc2b88fb0803f076c2298fb108aa3ed422484310092020c751800b027e192c2d48fab1f521ffc105827280171c0c7d9801f0106423c005803d006a00cc85685c3213600fc05d814d011a023c854901d00ae17ac1e7818708b6117484983fb214a12cc1ef403f806642b401f9055006a010402786268083007c01990ad0b86426c020901d0bd60264041908f086600fc82a803d0e063ecc01d85b30016009c22b80b12152015c1e7838f030e1ee422e9107212610e403183fb214200bc852877f01ea0214030829c808300cc856803f0e06027c12a8560806700fc019801f0e063ecc005805f0a2d00fe043801e806b00cc00f803d0e06002c06890ad0a2e0234043801c8067007c3818fb30106423c0058179007e00cc06890ad088225440308034807f19fc00f4033803e00cc01ac08720a900ce3818fb3003e020c847800b02f201844a884310882022c856401f803e42b4381802b802615fa00fc7030a5200fc3818fb3008215fc00f85b100563bb4019800b2212407402881ef0ee6440c8838035035a002c6ec809280a31c0c14a851d0596066c4328dcc807f17fc01f40358016116c01a909b03be11741278def212500d62248204803f1c0c7d985b10bfe3bb484792d508821fec3dc87c30f7a15fc020852922061f143bc8749019a017401a901d0bce06c4028801f08f602aa00fc7030a5215fc96a805521260ec42e0803f0a3a0b2c3cb801f095500fe381803f1f65015638185290afe3ecc8af809480a3015402885d3212502ae96a800b0156457c20189d681571c0c08d851c806b1c0c294802b00164422015c7031f663bb4019864901a242b42d8802b211e4b5422087fb0f7a010429487490922302c2f183b3203900ae00580d1215a00d40158703012f041c294402b8056034485686490e063ecc7768033203a072404ac03f0a3900ae38180410016034485680350056024e063909a80571c0c7d980d1215a16c43248eed20a220342bf852901f6457c80e9093013200aa01ac0c709b5002e0059175001601c485680831dda3ecc01980410a5200d404280930892114c05b909b215201fc7428295020e06446f0901d0ee6151404c82428127076c005407d83b611243d14071803608ca01acfb30016020c01f400b806a01c400580010c4e1be408090a880e3423c1f38071215a110403e8fb304263fcc2bf804100ba254418780eb01e20b2c167851d0a4601140c4809480fb002c847844100ea016408790552152051c07f8084801700d40058071025d002e005803581de3bb2005c07d213600d4049908f07ce002c8568159203a17ac04c818723563eca049c45b08ba4c7c849407d80fa00d607780351dd901f6077844f1dda024c8564035803642b4005d08f07ce01c42ff800b08b20f8c03e87a3006901f6847862108060d1407f8def2142021412784b100e5002e84785af08821b943de87490f861de43dc910300e2039c04984031bde093c05a844d2152044c99f807d203a002c2f382312582145a049c071006a047c22690a8806b4b548478eed006a45b43dc87c50882039c8498055074a04bc049845b075e13b425d850b2149024e847844125aa039c7768055074a00d48b687bd0e921f0c3bc87b90f8a392405a80b7022642a48f4909b08ba00ac59a83af012e024c0e781350155044e05b908f088217fc29b84590cce40743818fb30a2e125c02e807f0226033208fc11f263d04be7768ff304263ecc10b805920a9047e2ff853701d603c405b845925aa423c77680350882106420d8571214a1c740f192d7030607c48198fb3009a084c80e83b31fe5043e221807500b241540a391650109015e068805704d5040603b80d10036022a07dc2cb041103e6022811e8103149441140418afe14a400980412159017e09781eb003a043a026c0fb101500fe294857f00be013401f923f0576478409f878b08920fd202fd0ad25aa423c220811b00bb0a544a88041820e145a01fc083009a09d4041819f0afd007600e803f00ba17d400e81f3007e0204020805d1c3637d415a834703da3e5202ec0d109bd007604083fb0a2a00fc00080a7003a01743c489b1075611e417e8a6a80bb00043b3805f003a01743ee87ad0f0a0d3c4bd857b033a099c38486f7044a196c125405d814e0004040803f07fa03e4181805d036e346423c8a1681f3029c07c803f0d0103e606892ef01f1))) (q (q (ReplayFast.packedGroup 6 0x34a464081670282148a00ac01b0006006418a8c6d004e008401b400983f609e40008d17025a3332001c0eb01e2006c001831505820c5c14a815f002603bc00480070a52002c03282cb044200b402b8fa71f6a3e3c22085c70f72060c006c79104f63eb2004c0090a46099c07580f1004e006c0018315062e03bc000800d0082042414086dd02e205a4054828503fe479c1c68e23002a23b4947867b25ea0c84011400d8012148c133801b00060c5418b8c6d0f6208ac5ad8057001a02d420d80350206049c2308325002208d41dc817e806b009c0ff820102da1894007400d98da08ac13387b101d603c400d8003062a0034168818324590036081818108c20c9436f400984ce009c00d800302be0c5407780010d260b3c16685290012040c084400980021b7c23581088007006c0098267004e000c187800900b203bc003800b044200d47da400983aa0022001c01b0026017433b800d061a099c127802700b20b8c0008051000601ec0128063021201cc27b805f16b6114c90283bf1d76147c08389091179017e00d86bf00ad0146077805080bb006c186826700b203bc351804100a314a403290ed0059003601380ef0002001c028806301aa009c028806301de001c00d80590026000433b800d0146041403f847700be2f8a006c01b0cee00040778007004e01440318109016a0c3413380f100b2041c1b7805d003603bc1448287064a0c9c39285a5001a101a02ed34d00b9018e00d830d04ce03ac09d86a30b9608dc418405181de001c00d830d04ce093c02c82e3000200940398071020e19dc001887d00c60144113848524123ae48ee854080e3006c00980ef0002172c05181bc806b192c01a406581de007a02bc0ef00ad018e077810c80c3006c00980ef0002054456b895d1009015e204818b0049007e003800b0442007a016c0ef02fa100c012c01b000200b4012405588fe00b2028c01b002603bc2298059000622dc42a803b049201fc08a80ff0ea500d600088d103ed00c6077800707e6002a016c01b05c6000401887cb1962073439992a70f661fe423b8673000202dc59a802d105246dc96c402d8ce6000401686c3016e32c43e5803519ea2b546784035966a006c17185590cee33c409481c70b2900b600087cb005a4b62018c02700360b8c2408031016e02cc0568077204a138427f8051036900c6398801b000200c46628b2500b2015429f8035196d0156497801b15222c9490a82e30aea038c08a8cb28063120400d82e30106006c171803100fe02242ca8bc68063006c02c80af016a03641718055006210642ab8711006a147c02b857702ae14d4078837880af28c427b8b36806b006c00980010a6e481c11f803480ab006c17191e50f661fe4457801b05c647943d98765069a056c555920f1cc233fa028c0a50d320f0c740404f815a03bc06980a48083000406a403f877a0292018c0d9253900ae0008670803703bc025801b005600c462580b3015a096a018c01b0062036406b8def008100c600d81d701de02dc05980ad031a0a4c018402b803600ac01f8065008302dc02b403f8056006c0778d2d22ea100c018c001016e015c6368298805703bc014d0ed0809006e000801b005200ac082803121da019415282f300a100c601f80010056041401481e5003603bc35e86770062003c12884810d261b6a01fc02b1246006a015c01b01de00ac018c00b0446001a015c02903ca006c015803f0062002407b812504cd00c633b882f04a206bc0d38081006100fe8768065010a0152015c01b01de012c2fa881901ca0d043d08281060d00a600d80ef042e00a449185f5103203942608341060d00a600d80ef1a5a085c02780090006003c18282f30982233443a8b8c803700a40388029003603bc13f823d01de00a400d804b25ae00a4077827f2356006c0dc857e805300fc0778063005200ac8ba804f21c609fc00481b9001e100c8768def0ba60a0436e83e0805700a403080ef019e0884842802b008209fc1b6844112a20a5411c404180520184067822100824044015826700fe01840678221210a03bc1278b5b25a6136c049821d09f6150c039404181de000402d402b80c2033c11090850492002a014c063007e03bc0258703005200ac1e7807d04b900ae077804b007e018c381802900020414073808b07ee041c01586ad06ee01045ad8f7b0fae3e6a014c0ef00020414073827f06da022c28380290806474412c845b0d5a01041698fa4807f03bc01f840480c703bc202403f8e0600fa030c0ef00c501061109011048a421201fc26701de025c00d81e50096093c12c82ad00fe01041b683f7045a1ec401f8061008d0106077804b0712143407784030002041400d804b099608b4039803f0081025e07784bc812741bc3259070810b0c1417681bf0185020e03b879a807703bc01d83e50ca900ee0778706806f02cc0b7885e805703bc1734007800e1c0c7514007800e07ac04b4007801607ac76080071dc64b5401d802b1dde028c32585e708821242015c1eb0055001e0038e871ddd001e760800b0b5a07ac32582b30bce026430580a1101a204c88187790afe001c0cf8083006e0212003c5bb00163ba40038ee5080e05941cc8ee6800f002c2d68def22be093c7668007012607bc1508084814307ac294409988864b4c77540958076) (ReplayFast.packedGroup 6 0x6dc0688043005e000c0838def21da476c1bf814304be0b3c02a807309721b2c044849e8007008402c8091038600140db80d10a5e394c294836f0c1a09340478315062e21fc22540018042000c083843100b20244270800505c606dc0688009079e010c20190ed00da47441a2915f007a0b0416781550622000401c829500e202e40319059065a0dfc051800f071e002c3d287b904420032004c09104ce18ec1c340038042000c0088295014e0c5a001c0090086008402c8091038606dc1b78023049a0c5c294887f026e11e40014011886200241e7802100b203447298005080619241c282670c7603cc131831700ce009c29780390bce12440e489628013008402c81b7002218e4671824d062a0c5c288822f1c3a23b42948283010202e40044011804201640db80a90a51001601081b701a2012424a8029005a00440ed8453089202c4011802b0012099c01280df03fe01bc1fb800480230084008803700861254049805f0062026c03e8839003e09340108093013a00c40db831505960cac09b800308e6112a008c0370052008401680490162070c203800900460674447806b00ea1cec408801105620a4201bc029004200b424a8049036e0e6c22480b1005600240118267015207fc294402d814e058400c81b7062a0c5c0a48068805701849a24029809200ac0108077007e026c0ce807d0e76013a011c0a7062900169b88098800701ec01d800306760012010c04b00421cec0798091014a08441b78023080a20246f7890f0a162c74648889c8047008410881f10e76029410685bb027234b2010c0370046099c38180290092023496981db08d602c40228025005a096412f8020805b070c16f40218c76012c131802103fe08041fb839500a2227418f402984ce101412c80370e06036c0148021124606cc3ea402181a2008415680348053010c02280528047012c289804104ce00dc38181b70052100c02481db072a02c418f842b004600b40414041836e1a0201bc057008e012c0db80370082010c026405780ba208c202404d89c2018a020c703008e0344156403784ce00dc2028259008e008400d8703036e0344026844d043a015c07e804107aa0f9c0d1405783c601e4042404d88d60ab402040378e0606dc024808d006e024405081a0808f011402187d5090e015a022c05708f20b1a01bc453003500c604f8092804f0fac0588026805f010c1574021805e3b4c7438ee1008a3b5c01b8edd000e16ec0108047039645147504021805e3b4c7438031006e01147708edf0c9616a476b8edd000e1b8c43b91651d4209240108ebf0df604c4307402186de02ac0828021036e025a022c02f011a3b4a01bc02f25a63b4a018c02f1da63a1c7708437011a3b5a017c02f00ca3b82017c0311dba111401b91651d420fa400382490dc600bc02685791d7e192402d402f806e4594750800704920e24017403188820e24018403787121c0c75080370492001a01bcea11da6011c01b8edd097202cc1c940379da61104018c0af0bfe3b4c0188ed3006e011c38186671d42028c05a40318e063b7c2ff8ea10062041c3564031820e0252017ced31dbe02bc0228edd006202dc0238431087612c40178ed70a4e3b62022c4b9096612b402381f31db201141f586610116063c95283d9015902de76f8ed30062011c05ac27f12a202ce1548006806300c401b809f012b403404a40af9d663b7c10a87031d4102b60858525004d029606886528117069c08e407f80861c62032c0d10029018e04b80a500ca022c0a98e4d00fd014e0688043003a1014204840310d60d142e9933f0b0a014c38186cb055a032c0324043815e02b431c8043081200746718d38808702bc31c80b3008600741fc801700c502ce05780ad009502be05680d1010e101c20493350c72008418b831501a20bd431c8ce300920024012828305c203241f140ad81a24cd40f0850c8073086c0cb8038811f48a4076822109b50006000808e8157000407c40a98002052a052c001022102860008176813300040ee409780021272049c001017d023600080c68117000410f4089800207a2042c0010329009e013812281070004237408180021c8203ec0010cf101ee00086d880ef00048df4075804e1962039c00104dd01c6000875080cb00042774063804e1c9a030c02701b9005e000801680bf00043a2405d800228da02bc0010645015600082f880a3009c44b404f800215ca020c001030900fe0008866807700042284037800202f201ac001135d00c60009324805f0004613402d804e1baa015c0010119009601385968047009c2c7401b8002030200ac00104d9004e00081d88013009c017400580022752001c9d30003000c00484310736006c02c805500020414012801301de00ec42a82490061000e0048431004600ac00181d701d6006c02c80ad0166009c0778293000a063402780148057008c35f801a8047009c0048431000603bc0ed829300ae00fc28640098006000400480250046142c015895f0ce60e6c09983c302f9008e00180b7004500ae05b8002804700241cd80568013000c05b8008802b01840d540098012006c35f800303ae009c00d80eb00b202b405980ef0526063402788510355002613c80e900ea000c00d82e30002005468b8ccd001210348f2802b0f5e147c40e853905e2)) (q (ReplayFast.packedGroup 2 0x10240c5832d036e05740038267059e004c1ec8091020e0b2c196805901a2097c00d8017006a013c0a2817323c623d2004c021062e000c00280590002062c04881c3081206dc43f856d0a51000e18a802080030004001829301220022001c0010122000c004c07f0ce5000e01080010036006402c8091000a) (q (ReplayFast.packedGroup 1 0x2440108009020e000c1658001000a10240c5832d059e01640db800d04ce097c2b686cb000e002c1108032801b02440108009020e000c1658001000a) (ReplayFast.packedGroup 0 0x2a0004001801d0349000e0438001814e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28682 : (runProg 6 (evenMask 217) (s28682,get4 s28682 0) p28682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h40 h48 h70 h76 h84 h86 h88 h94 h96 h104 h106 h112 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R Z7392 u116 116),(R u1 Z3 1)⟩,⟨Z961,Z4859,Z961,Z961⟩,⟨(R Z1866 u104 104),(R Z5432 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2767,(R Z6282 u116 116),Z2767,Z2767⟩⟩,⟨⟨Z180,(R Z4098 u76 76),(R Z7682 u116 116),Z180⟩,⟨Z1262,(R Z4985 u76 76),Z1262,Z1262⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5622,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z6680 u116 116),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4432,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1409 20),(R Z5104 u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u48 Z2260 48),(R Z5771 u106 106),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3237 63),Z6861,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,Z4628,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5333 u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),Z6008,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3524,Z7193,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,Z7445,(R u65 Z26 65)⟩,⟨(R u20 Z986 20),(R Z4884 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1911,(R Z5514 u106 106),Z1911,Z1911⟩,⟨Z2800,Z6436,Z2800,Z2800⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4154,(R (R Z7720 u94 94) u116 116),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1296,(R (R Z5011 u76 76) u96 96),Z1296,Z1296⟩,⟨(R Z2133 u106 106),Z5669,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),Z6752,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z491,(R Z4488 u106 106),Z491,Z491⟩,⟨Z1470,Z5136,Z1470,Z1470⟩,⟨(R Z2316 u47 47),(R Z5800 u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3263 127),Z7056,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1763 u106 106),(R Z5353 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2538 113),Z6136,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3591,Z7234,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4008 u96 96),(R Z7586 u94 94),(R u65 Z64 65)⟩,⟨Z1075,(R (R Z4938 u76 76) u86 86),Z1075,Z1075⟩,⟨(R u40 Z1936 40),Z5550,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2849 127),(R Z6504 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z4271 u86 86) u96 96),Z7761,(R (R u70 Z297 70) u86 86)⟩,⟨Z1341,(R (R Z5029 u76 76) u106 106),Z1341,Z1341⟩,⟨Z2204,(R (R Z5718 u96 96) u106 106),Z2204,Z2204⟩,⟨Z3116,(R Z6782 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z557 79),(R Z4536 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1508,(R Z5158 u106 106),Z1508,Z1508⟩,⟨Z2354,Z5836,Z2354,Z2354⟩,⟨Z3319,(R Z7119 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),(R Z4752 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R (R Z5372 u86 86) u96 96),Z1808,Z1808⟩,⟨Z2594,Z6202,Z2594,Z2594⟩,⟨Z3639,Z7255,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4050 u76 76),Z7648,(R u65 Z117 65)⟩,⟨(R u88 Z1162 88),(R Z4966 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1983 40),(R Z5587 u96 96),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6584,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4334,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R Z5073 u86 86),Z1393,Z1393⟩,⟨Z2242,(R Z5752 u96 96),Z2242,Z2242⟩,⟨Z3177,Z6827,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4580,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5186,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2395 u106 106) u112 112),Z5968,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3437,Z7161,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4797 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1828,(R Z5395 u86 86),Z1828,Z1828⟩,⟨Z2668,Z6246,Z2668,Z2668⟩,⟨Z3718,(R Z7332 u94 94),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3793,Z7424,(R u1 Z7 1)⟩,⟨(R Z965 u84 84),Z4865,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5464,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2774,Z6310,Z2774,Z2774⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4116 u76 76),(R Z7691 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1268,(R Z4992 u76 76),Z1268,Z1268⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5637 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3018,(R Z6692 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4444 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z5112,Z1413,Z1413⟩,⟨(R (R Z2289 u106 106) u112 112),Z5777,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R Z6875 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4642,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1712,(R Z5339 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z6016,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R Z7199 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R Z7458 u116 116),(R u65 Z30 65)⟩,⟨Z1026,Z4897,Z1026,Z1026⟩,⟨Z1919,(R Z5525 u106 106),Z1919,Z1919⟩,⟨(R Z2804 u86 86),Z6456,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4164 u106 106),(R (R Z7727 u94 94) u116 116),(R u65 Z238 65)⟩,⟨Z1305,(R Z5015 u76 76),Z1305,Z1305⟩,⟨Z2138,Z5686,Z2138,Z2138⟩,⟨Z3071,Z6759,Z3071,Z3071⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4502,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1493,(R Z5140 u96 96),Z1493,Z1493⟩,⟨Z2328,Z5808,Z2328,Z2328⟩,⟨(R u63 Z3268 63),Z7080,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4724,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R Z5358 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2542 49),Z6172,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3613,(R Z7239 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4018,(R Z7633 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1094,(R (R Z4942 u76 76) u86 86),Z1094,Z1094⟩,⟨(R u70 Z1957 70),(R Z5559 u106 106),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2859,(R (R Z6521 u94 94) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),(R Z4282 u86 86),(R Z7812 u116 116),(R u15 Z308 15)⟩,⟨Z1366,(R Z5035 u76 76),Z1366,Z1366⟩,⟨(R Z2214 u47 47),(R Z5724 u96 96),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3128 63),Z6791,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z580,(R Z4550 u96 96),Z580,Z580⟩,⟨Z1512,Z5163,Z1512,Z1512⟩,⟨(R u48 Z2360 48),(R Z5842 u106 106),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3326,(R Z7124 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4760,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1814,(R Z5376 u86 86),Z1814,Z1814⟩,⟨(R u49 Z2610 49),Z6214,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3645,Z7270,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u76 76),(R Z7657 u116 116),(R u65 Z128 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4970 u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2025 u104 104),Z5596,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),Z6596,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4344 u106 106),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1397,(R (R Z5077 u86 86) u96 96),Z1397,Z1397⟩,⟨(R u48 Z2247 48),Z5756,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3200 u58 58),(R Z6834 u94 94),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z656 79),Z4590,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5316 u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2400 u106 106) u112 112),Z5980,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3460,Z7173,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4818,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1832,(R (R Z5401 u86 86) u106 106),Z1832,Z1832⟩,⟨(R u49 Z2713 49),Z6254,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3735,(R Z7340 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R Z7431 u116 116),(R u1 Z18 1)⟩,⟨(R u20 Z972 20),Z4870,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1892,(R Z5481 u106 106),Z1892,Z1892⟩,⟨Z2779,Z6404,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z206 1),Z4138,(R Z7695 u94 94),(R u1 Z206 1)⟩,⟨Z1286,(R (R Z5002 u76 76) u96 96),Z1286,Z1286⟩,⟨Z2086,(R (R Z5656 u96 96) u106 106),Z2086,Z2086⟩,⟨(R u63 Z3035 63),Z6731,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z459,Z4460,Z459,Z459⟩,⟨(R (R Z1443 u76 76) u96 96),Z5118,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5789 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3254 127),Z7041,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,(R Z4653 u106 106),Z710,Z710⟩,⟨Z1736,(R Z5343 u86 86),Z1736,Z1736⟩,⟨(R u113 Z2530 113),Z6024,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,(R Z7224 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z7481,(R u1 Z37 1)⟩,⟨Z1046,(R Z4911 u76 76),Z1046,Z1046⟩,⟨Z1924,(R (R Z5535 u96 96) u106 106),Z1924,Z1924⟩,⟨(R u63 Z2815 63),Z6474,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z282 70),Z4178,(R Z7738 u116 116),(R u70 Z282 70)⟩,⟨(R u122 Z1318 122),(R Z5020 u76 76),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2145,(R Z5709 u96 96),Z2145,Z2145⟩,⟨Z3096,Z6764,Z3096,Z3096⟩⟩,⟨⟨Z512,(R Z4516 u96 96),Z512,Z512⟩,⟨(R Z1497 u94 94),(R Z5147 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2344,(R Z5818 u106 106),Z2344,Z2344⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7109,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4737 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,(R (R Z5363 u86 86) u96 96),Z1788,Z1788⟩,⟨(R u49 Z2548 49),Z6186,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3617,(R Z7244 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z4028,(R Z7638 u94 94),Z88⟩,⟨Z1141,(R (R Z4946 u76 76) u86 86),Z1141,Z1141⟩,⟨Z1967,(R Z5567 u106 106),Z1967,Z1967⟩,⟨(R u88 Z2900 88),Z6540,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4296 u86 86),(R Z7840 u116 116),(R u15 Z320 15)⟩,⟨Z1376,(R (R Z5040 u76 76) u106 106),Z1376,Z1376⟩,⟨Z2224,(R Z5731 u96 96),Z2224,Z2224⟩,⟨(R u127 Z3152 127),(R Z6818 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z589,Z4558,Z589,Z589⟩,⟨Z1516,Z5169,Z1516,Z1516⟩,⟨(R u48 Z2364 48),(R Z5850 u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,Z7132,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),(R Z4785 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1819 40),(R Z5381 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2635 113),(R Z6222 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3668,(R Z7284 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,(R Z4076 u76 76),Z7665,Z141⟩,⟨Z1236,(R Z4974 u76 76),Z1236,Z1236⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5600 u96 96),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u122 Z2995 122),(R Z6620 u116 116),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4384,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1401,(R (R Z5081 u86 86) u106 106),Z1401,Z1401⟩,⟨Z2252,(R Z5761 u106 106),Z2252,Z2252⟩,⟨(R u122 Z3209 122),Z6839,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4600,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),(R Z5325 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z5988 u94 94),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3467,Z7179,Z3467,Z3467⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4828,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u40 Z1836 40),(R Z5407 u86 86),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2732 113),Z6262,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3756,(R Z7349 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7439 u94 94),(R u65 Z22 65)⟩,⟨(R u20 Z979 20),(R Z4876 u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1899,(R Z5493 u106 106),Z1899,Z1899⟩,⟨Z2790,Z6420,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z213 1),(R Z4146 u96 96),(R Z7708 u94 94),(R u1 Z213 1)⟩,⟨Z1290,(R (R Z5006 u76 76) u96 96),Z1290,Z1290⟩,⟨Z2121,(R Z5662 u96 96),Z2121,Z2121⟩,⟨(R u127 Z3050 127),Z6743,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z478,Z4478,Z478,Z478⟩,⟨Z1447,Z5129,Z1447,Z1447⟩,⟨Z2301,Z5795,Z2301,Z2301⟩,⟨(R u127 Z3258 127),Z7048,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4663 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1759 u106 106),(R Z5349 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2534 113),Z6108,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3566,Z7229,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3976 u76 76),Z7573,(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R Z4918 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1929,(R Z5544 u106 106),Z1929,Z1929⟩,⟨(R u127 Z2840 127),(R Z6484 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z291 70),(R Z4254 u86 86),Z7755,(R u70 Z291 70)⟩,⟨(R u122 Z1329 122),(R Z5024 u76 76),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2154,(R Z5714 u96 96),Z2154,Z2154⟩,⟨Z3107,Z6775,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z550 79),(R Z4524 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,Z5152,Z1503,Z1503⟩,⟨(R u48 Z2349 48),Z5825,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3292 127),Z7114,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4744 u76 76) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,(R (R Z5367 u86 86) u96 96),Z1798,Z1798⟩,⟨(R u113 Z2574 113),Z6194,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3632,Z7251,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,Z7643,(R u1 Z103 1)⟩,⟨(R u88 Z1156 88),(R (R Z4951 u76 76) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1971 u104 104),Z5575,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2929 49),(R Z6560 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4322,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1388,(R Z5045 u76 76),Z1388,Z1388⟩,⟨Z2237,(R (R Z5736 u96 96) u106 106),Z2237,Z2237⟩,⟨(R u127 Z3163 127),Z6823,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4566,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,(R Z5175 u106 106),Z1520,Z1520⟩,⟨Z2382,Z5960,Z2382,Z2382⟩,⟨Z3420,Z7141,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4790 u86 86),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u40 Z1823 40),(R Z5387 u86 86),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2664,Z6234,Z2664,Z2664⟩,⟨Z3697,(R Z7290 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4088 u76 76),Z7676,(R u20 Z160 20)⟩,⟨Z1254,(R (R Z4980 u76 76) u96 96),Z1254,Z1254⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5607 u96 96),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u122 Z3006 122),(R Z6662 u116 116),(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4416,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1405 20),(R Z5086 u86 86),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2256,Z5766,Z2256,Z2256⟩,⟨(R u122 Z3220 122),Z6846,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z678,Z4616,Z678,Z678⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5329 u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z5996,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,Z7186,Z3496,Z3496⟩⟩,⟨⟨Z917,(R Z4850 u96 96),Z917,Z917⟩,⟨Z1848,(R Z5417 u86 86),Z1848,Z1848⟩,⟨(R u113 Z2744 113),Z6274,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3762,(R Z7359 u116 116),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R Z7395 u116 116),(R u1 Z4 1)⟩,⟨Z962,Z4860,Z962,Z962⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5436 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2768,(R Z6284 u116 116),Z2768,Z2768⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4100 u76 76),Z7683,(R (R Z188 u76 76) u84 84)⟩,⟨Z1264,(R Z4988 u76 76),Z1264,Z1264⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5633 u106 106),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u122 (R Z3015 u106 106) 122),Z6682,(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4436,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z5105,Z1410,Z1410⟩,⟨(R u48 Z2261 48),(R Z5772 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6869,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4632,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5334 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2520 49),Z6010,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3527,Z7194,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,Z7449,(R u65 Z27 65)⟩,⟨(R u20 Z990 20),(R Z4886 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1912,Z5519,Z1912,Z1912⟩,⟨(R Z2801 u86 86),(R Z6438 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z4158,(R Z7723 u94 94),(R u65 Z232 65)⟩,⟨Z1299,(R Z5012 u76 76),Z1299,Z1299⟩,⟨(R Z2134 u106 106),Z5670,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6753 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z502,Z4492,Z502,Z502⟩,⟨Z1471,Z5137,Z1471,Z1471⟩,⟨(R Z2318 u47 47),(R Z5801 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3265 63),(R Z7057 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4688,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1765,(R Z5354 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2539 113),(R Z6158 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3594,(R Z7235 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,Z7593,(R u65 Z65 65)⟩,⟨Z1081,(R (R Z4939 u76 76) u86 86),Z1081,Z1081⟩,⟨(R u40 Z1938 40),(R Z5552 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2850 127),(R Z6512 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4274 u86 86),(R Z7766 u116 116),(R (R u70 Z298 70) u86 86)⟩,⟨Z1343,(R Z5030 u76 76),Z1343,Z1343⟩,⟨(R Z2210 u47 47),(R Z5720 u96 96),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3122 u116 116),Z6783,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z569,(R Z4542 u96 96),Z569,Z569⟩,⟨Z1509,Z5159,Z1509,Z1509⟩,⟨Z2355,(R Z5838 u106 106),Z2355,Z2355⟩,⟨Z3320,(R Z7120 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z759 15),Z4756,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z5373 u86 86),Z1809,Z1809⟩,⟨(R u49 Z2597 49),Z6204,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3641,(R Z7262 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4052 u76 76),(R Z7649 u116 116),(R u65 Z118 65)⟩,⟨Z1181,(R Z4967 u76 76),Z1181,Z1181⟩,⟨(R u40 Z1984 40),Z5589,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6588,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z346 79),Z4338,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,(R Z5074 u86 86),Z1394,Z1394⟩,⟨(R u48 Z2243 48),Z5753,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3197,(R Z6829 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),Z4582,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5191,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2396 u106 106) u112 112),Z5970,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3452,Z7163,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4798 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1829 40),(R Z5396 u86 86),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2700,Z6248,Z2700,Z2700⟩,⟨Z3719,Z7333,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3794,Z7425,(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z4867,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5465,Z1871,Z1871⟩,⟨Z2776,Z6330,Z2776,Z2776⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4120 u76 76),(R Z7692 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1282,(R Z4993 u76 76),Z1282,Z1282⟩,⟨(R u40 Z2053 40),(R Z5653 u96 96),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u63 Z3024 63),Z6696,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4448,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1414 20),Z5113,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5780,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R Z6878 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,Z4644,Z704,Z704⟩,⟨Z1733,(R Z5340 u86 86),Z1733,Z1733⟩,⟨(R u113 Z2527 113),(R Z6018 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3539,Z7200,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,Z7459,(R u65 Z31 65)⟩,⟨Z1027,Z4902,Z1027,Z1027⟩,⟨Z1920,Z5530,Z1920,Z1920⟩,⟨(R Z2805 u86 86),Z6460,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z4168,(R Z7728 u94 94),(R u65 Z239 65)⟩,⟨Z1309,(R Z5016 u76 76),Z1309,Z1309⟩,⟨Z2140,(R Z5690 u106 106),Z2140,Z2140⟩,⟨Z3091,Z6760,Z3091,Z3091⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4508,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),(R (R Z5141 u96 96) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2338,Z5810,Z2338,Z2338⟩,⟨(R u63 Z3269 63),(R Z7104 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4726,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1785,(R Z5360 u86 86),Z1785,Z1785⟩,⟨(R u49 Z2544 49),Z6174,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3614,(R Z7240 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R Z7634 u94 94),(R u65 Z69 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z4943 u76 76) u86 86),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z1958,Z5563,Z1958,Z1958⟩,⟨(R u40 Z2871 40),(R (R Z6522 u94 94) u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4288 u86 86) u106 106),(R Z7815 u116 116),(R u15 Z309 15)⟩,⟨Z1369,(R (R Z5036 u76 76) u106 106),Z1369,Z1369⟩,⟨Z2217,(R (R Z5725 u96 96) u106 106),Z2217,Z2217⟩,⟨(R u63 Z3138 63),Z6806,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z581,(R Z4552 u96 96),Z581,Z581⟩,⟨Z1513,Z5164,Z1513,Z1513⟩,⟨(R u48 Z2361 48),(R Z5844 u106 106),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3327,(R (R Z7125 u94 94) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z763 15),Z4763,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1815,(R Z5377 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2632 113),Z6216,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3661,Z7278,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4064 u76 76),Z7658,(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4971 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),Z5597,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),Z6612,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4358,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1398,(R Z5078 u86 86),Z1398,Z1398⟩,⟨(R u48 Z2248 48),Z5758,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3201,(R Z6835 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),Z4592,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1618,(R Z5317 u86 86),Z1618,Z1618⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5982,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3462,Z7176,Z3462,Z3462⟩⟩,⟨⟨Z864,Z4823,Z864,Z864⟩,⟨Z1833,(R (R Z5402 u86 86) u106 106),Z1833,Z1833⟩,⟨(R u49 Z2719 49),Z6256,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3739,Z7341,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,Z7432,(R u65 Z19 65)⟩,⟨(R u20 Z973 20),Z4871,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1894,(R Z5488 u106 106),Z1894,Z1894⟩,⟨Z2781,(R Z6408 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z207 1),Z4140,(R (R Z7702 u94 94) u116 116),(R u1 Z207 1)⟩,⟨Z1287,(R (R Z5003 u76 76) u96 96),Z1287,Z1287⟩,⟨Z2095,(R Z5658 u96 96),Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z6736,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,(R Z4470 u96 96),Z471,Z471⟩,⟨(R (R Z1444 u76 76) u84 84),Z5125,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5790,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3255 127),(R Z7042 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4654 u106 106),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1737,(R Z5344 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2531 113),Z6102,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3557,Z7225,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,Z7484,(R u1 Z38 1)⟩,⟨Z1048,(R Z4912 u76 76),Z1048,Z1048⟩,⟨(R u40 Z1925 40),(R Z5540 u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2826 63),Z6476,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z284 70),Z4180,Z7744,(R u70 Z284 70)⟩,⟨(R u122 Z1323 122),(R Z5021 u76 76),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2147,(R (R Z5710 u96 96) u106 106),Z2147,Z2147⟩,⟨(R Z3097 u58 58),Z6767,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4518 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,Z5148,Z1499,Z1499⟩,⟨Z2345,(R Z5820 u106 106),Z2345,Z2345⟩,⟨(R u63 Z3273 63),Z7110,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4740 u76 76) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,(R (R Z5364 u86 86) u96 96),Z1789,Z1789⟩,⟨(R u49 Z2551 49),Z6188,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3618,(R (R Z7245 u94 94) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4030,(R Z7639 u94 94),(R u1 Z91 1)⟩,⟨Z1142,(R (R Z4947 u76 76) u86 86),Z1142,Z1142⟩,⟨(R u70 Z1968 70),(R Z5569 u106 106),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6548,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4302 u86 86),(R Z7843 u116 116),(R u79 Z328 79)⟩,⟨Z1381,(R (R Z5041 u76 76) u106 106),Z1381,Z1381⟩,⟨Z2229,(R (R Z5732 u96 96) u106 106),Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z6819,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z590,Z4560,Z590,Z590⟩,⟨Z1517,Z5171,Z1517,Z1517⟩,⟨Z2365,(R Z5851 u106 106),Z2365,Z2365⟩,⟨Z3412,Z7133,Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4787 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1820,(R Z5382 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2636 113),(R Z6224 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3689,Z7285,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4080 u76 76) u96 96),Z7673,(R u20 Z149 20)⟩,⟨Z1239,(R Z4976 u76 76),Z1239,Z1239⟩,⟨(R u40 Z2034 40),(R (R Z5601 u96 96) u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u122 Z2998 122),Z6624,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4396 u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u20 Z1402 20),(R Z5082 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u48 Z2253 48),Z5762,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3211,Z6840,Z3211,Z3211⟩⟩,⟨⟨Z669,Z4604,Z669,Z669⟩,⟨Z1629,(R Z5326 u86 86),Z1629,Z1629⟩,⟨(R u48 (R u40 Z2468 40) 48),Z5990,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3488,Z7183,Z3488,Z3488⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4838 u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u40 Z1837 40),(R Z5411 u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2733 113),Z6264,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3758,(R (R Z7350 u94 94) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7440 u94 94),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),Z4877,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1900,Z5509,Z1900,Z1900⟩,⟨Z2791,Z6428,Z2791,Z2791⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4148 u96 96),(R (R Z7709 u94 94) u116 116),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1291,(R (R Z5007 u76 76) u96 96),Z1291,Z1291⟩,⟨Z2122,Z5663,Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R Z6745 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z480,Z4480,Z480,Z480⟩,⟨Z1452,Z5130,Z1452,Z1452⟩,⟨Z2302,(R Z5796 u106 106),Z2302,Z2302⟩,⟨(R u127 Z3259 127),Z7049,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4664 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1760 u106 106),(R Z5350 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2535 113),Z6122,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3572,Z7230,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3986 u86 86),(R Z7583 u94 94),(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),(R Z4919 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1930,Z5545,Z1930,Z1930⟩,⟨(R u127 Z2841 127),Z6488,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4262 u86 86),Z7757,(R (R u70 Z294 70) u86 86)⟩,⟨(R u122 Z1330 122),(R Z5026 u76 76),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2189,(R Z5715 u96 96),Z2189,Z2189⟩,⟨(R u122 Z3109 122),(R Z6776 u116 116),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4528 u96 96) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,Z5154,Z1504,Z1504⟩,⟨(R u48 Z2350 48),Z5829,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3295 127),(R Z7115 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4745 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R (R Z5368 u86 86) u96 96),Z1799,Z1799⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6196,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3633,Z7252,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,Z7644,(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),(R (R Z4955 u76 76) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1977,Z5579,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6562,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4326 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,(R Z5046 u76 76),Z1389,Z1389⟩,⟨Z2238,(R (R Z5737 u96 96) u106 106),Z2238,Z2238⟩,⟨(R u127 Z3164 127),Z6824,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4568,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1525,(R Z5176 u106 106),Z1525,Z1525⟩,⟨Z2383,Z5962,Z2383,Z2383⟩,⟨Z3432,Z7147,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4791 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1824 40),(R Z5389 u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u20 Z2665 20),Z6236,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3701,Z7295,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4090 u76 76),Z7678,(R u20 Z161 20)⟩,⟨Z1259,(R Z4981 u76 76),Z1259,Z1259⟩,⟨(R u40 Z2040 40),Z5614,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u122 Z3009 122),(R Z6664 u116 116),(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u1 Z426 1),Z4424,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1406,(R Z5087 u86 86),Z1406,Z1406⟩,⟨Z2257,Z5767,Z2257,Z2257⟩,⟨(R Z3227 u94 94),Z6851,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z681,(R Z4621 u106 106),Z681,Z681⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5330 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),Z5998,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3498,Z7190,Z3498,Z3498⟩⟩,⟨⟨(R u20 Z922 20),(R Z4851 u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1853,Z5418,Z1853,Z1853⟩,⟨(R u113 Z2745 113),Z6276,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3763,(R Z7367 u116 116),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R Z7412 u94 94),(R u1 Z5 1)⟩,⟨Z963,(R Z4861 u106 106),Z963,Z963⟩,⟨(R Z1868 u116 116),(R Z5447 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2769,Z6286,Z2769,Z2769⟩⟩,⟨⟨(R Z189 u76 76),(R Z4104 u76 76),(R Z7685 u116 116),(R Z189 u76 76)⟩,⟨Z1265,(R Z4989 u76 76),Z1265,Z1265⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5635 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u122 (R Z3016 u106 106) 122),Z6684,(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4438,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1411 20),Z5106,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2262,(R Z5773 u106 106),Z2262,Z2262⟩,⟨(R u127 Z3248 127),Z6872,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4638,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5337 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z7197,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R Z7450 u116 116),(R u65 Z28 65)⟩,⟨Z1023,(R Z4888 u106 106),Z1023,Z1023⟩,⟨Z1913,(R Z5521 u96 96),Z1913,Z1913⟩,⟨(R Z2802 u86 86),(R Z6440 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),Z4160,(R (R Z7724 u94 94) u116 116),(R u65 Z233 65)⟩,⟨Z1300,(R Z5013 u76 76),Z1300,Z1300⟩,⟨Z2135,Z5671,Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z6754,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4494,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1490,(R Z5138 u96 96),Z1490,Z1490⟩,⟨(R Z2319 u47 47),Z5804,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3266 63),Z7070,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4700,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,(R Z5355 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2540 113),(R Z6160 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3595,Z7236,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4014,Z7619,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1083,(R (R Z4940 u76 76) u86 86),Z1083,Z1083⟩,⟨Z1941,Z5554,Z1941,Z1941⟩,⟨(R u127 Z2852 127),(R Z6514 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4276 u86 86),(R Z7788 u116 116),(R (R u70 Z299 70) u86 86)⟩,⟨Z1356,(R Z5033 u76 76),Z1356,Z1356⟩,⟨(R Z2211 u47 47),(R Z5722 u96 96),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3124,Z6784,Z3124,Z3124⟩⟩,⟨⟨Z574,(R Z4544 u96 96),Z574,Z574⟩,⟨Z1510,Z5160,Z1510,Z1510⟩,⟨Z2358,(R Z5840 u106 106),Z2358,Z2358⟩,⟨Z3324,(R Z7122 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),(R Z4757 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,(R Z5374 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2598 49),Z6210,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3642,Z7263,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4058 u76 76) u86 86),Z7650,(R u65 Z126 65)⟩,⟨(R u88 Z1218 88),(R (R Z4968 u76 76) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2015,(R Z5591 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R Z6590 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,Z4340,Z349,Z349⟩,⟨Z1395,(R Z5075 u86 86),Z1395,Z1395⟩,⟨Z2245,(R Z5754 u106 106),Z2245,Z2245⟩,⟨(R Z3198 u58 58),(R Z6830 u94 94),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z647 79),Z4584,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5192,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5972,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3456,(R Z7164 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4815 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1830 40),(R (R Z5397 u86 86) u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2706 49),(R Z6250 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3722,Z7338,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,Z7426,(R u1 Z9 1)⟩,⟨(R Z967 u84 84),Z4868,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1873,(R Z5466 u106 106),Z1873,Z1873⟩,⟨Z2777,(R Z6338 u116 116),Z2777,Z2777⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4126 u86 86),(R Z7693 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1283,(R Z4997 u76 76),Z1283,Z1283⟩,⟨Z2083,(R Z5654 u96 96),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6702 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4450,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,Z5114,Z1424,Z1424⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5786,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R Z6881 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4649 u106 106),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1734,(R (R Z5341 u86 86) u96 96),Z1734,Z1734⟩,⟨(R u113 Z2528 113),(R Z6020 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3540,Z7215,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7475,(R u65 Z32 65)⟩,⟨Z1031,(R (R Z4905 u76 76) u86 86),Z1031,Z1031⟩,⟨Z1922,(R Z5532 u96 96),Z1922,Z1922⟩,⟨Z2806,Z6464,Z2806,Z2806⟩⟩,⟨⟨(R u70 Z275 70),Z4170,(R (R Z7730 u94 94) u116 116),(R u70 Z275 70)⟩,⟨(R Z1314 u58 58),(R Z5018 u76 76),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2141,(R Z5692 u106 106),Z2141,Z2141⟩,⟨(R Z3094 u58 58),(R Z6761 u116 116),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R Z510 u106 106),Z4510,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1495 u94 94),(R Z5145 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2342,Z5814,Z2342,Z2342⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7107 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4732,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R Z5361 u86 86),Z1786,Z1786⟩,⟨(R u49 Z2545 49),Z6182,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3615,(R Z7242 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4022 u106 106),(R Z7635 u94 94),(R u65 Z70 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z4944 u76 76) u86 86),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u70 Z1959 70),Z5564,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u40 Z2873 40),(R (R Z6524 u94 94) u116 116),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4290 u86 86),Z7833,(R u15 Z315 15)⟩,⟨Z1370,(R (R Z5037 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2219,(R Z5729 u96 96),Z2219,Z2219⟩,⟨(R u63 Z3140 63),(R Z6807 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z585,Z4554,Z585,Z585⟩,⟨Z1514,(R Z5165 u106 106),Z1514,Z1514⟩,⟨(R u48 Z2362 48),(R Z5845 u106 106),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R Z7126 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z764 15),Z4765,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,(R Z5379 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6218,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3663,Z7279,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4068 u76 76),Z7662,(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4972 u76 76) u106 106),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2028 u104 104),(R Z5598 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),Z6616,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4360,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1399 20),(R Z5079 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u48 Z2249 48),Z5759,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3203 u58 58),(R (R Z6836 u94 94) u116 116),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4594 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1619,(R Z5318 u86 86),Z1619,Z1619⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5984,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,(R Z7177 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u20 Z875 20),Z4824,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1834,(R Z5405 u86 86),Z1834,Z1834⟩,⟨(R u113 Z2727 113),Z6258,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3741,(R Z7343 u94 94),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7434 u94 94),(R u65 Z20 65)⟩,⟨(R u20 Z974 20),Z4873,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1896,(R Z5491 u106 106),Z1896,Z1896⟩,⟨Z2782,Z6410,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z211 1),Z4142,(R Z7703 u94 94),(R u1 Z211 1)⟩,⟨Z1288,(R (R Z5004 u76 76) u96 96),Z1288,Z1288⟩,⟨Z2107,(R Z5660 u96 96),Z2107,Z2107⟩,⟨(R u127 Z3045 127),(R Z6737 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R Z4472 u96 96),Z472,Z472⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5127 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2295,Z5793,Z2295,Z2295⟩,⟨(R u127 Z3256 127),Z7043,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4656 u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1750,(R (R Z5345 u86 86) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2532 113),Z6104,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3560,(R Z7227 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R Z7486 u116 116),(R u1 Z39 1)⟩,⟨Z1063,(R (R Z4914 u76 76) u106 106),Z1063,Z1063⟩,⟨(R u40 Z1926 40),(R Z5541 u96 96),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2834 127),Z6480,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 Z286 70),Z4184,(R Z7745 u116 116),(R u70 Z286 70)⟩,⟨(R u122 Z1324 122),(R (R Z5022 u76 76) u106 106),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2149,(R Z5711 u96 96),Z2149,Z2149⟩,⟨(R u122 Z3100 122),(R Z6768 u94 94),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4520 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1501,Z5149,Z1501,Z1501⟩,⟨Z2347,(R Z5821 u106 106),Z2347,Z2347⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7112,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4742 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R (R Z5365 u86 86) u96 96),Z1796,Z1796⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6190 u94 94),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3619,(R Z7246 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R (R Z7640 u94 94) u116 116),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R (R Z4949 u76 76) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u70 Z1969 70),(R Z5570 u106 106),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2912,Z6552,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),(R Z4304 u86 86),Z7844,(R u79 Z331 79)⟩,⟨Z1382,(R Z5042 u76 76),Z1382,Z1382⟩,⟨Z2230,(R (R Z5733 u96 96) u106 106),Z2230,Z2230⟩,⟨(R u127 Z3154 127),Z6820,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z591,(R Z4562 u106 106),Z591,Z591⟩,⟨Z1518,(R Z5172 u106 106),Z1518,Z1518⟩,⟨Z2367,(R Z5942 u116 116),Z2367,Z2367⟩,⟨Z3417,(R Z7134 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4788 u86 86) u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1821,(R (R Z5383 u86 86) u106 106),Z1821,Z1821⟩,⟨(R Z2645 u116 116),Z6226,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3690,(R Z7287 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4084 u76 76),Z7674,(R u20 Z155 20)⟩,⟨Z1242,(R Z4977 u76 76),Z1242,Z1242⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5605 u96 96),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u122 Z3002 122),Z6656,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z406,Z4400,Z406,Z406⟩,⟨(R u20 Z1403 20),(R Z5083 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u48 Z2254 48),Z5763,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u122 Z3214 122),Z6843,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z671,Z4610,Z671,Z671⟩,⟨(R Z1630 u24 24),(R Z5327 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5992,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3491,Z7184,Z3491,Z3491⟩⟩,⟨⟨(R Z914 u84 84),Z4848,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1838,(R Z5415 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2738 113),Z6270,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3759,(R Z7351 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R (R Z7441 u94 94) u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z984 20),Z4880,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1901,(R Z5510 u96 96),Z1901,Z1901⟩,⟨Z2793,Z6430,Z2793,Z2793⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4150,(R Z7718 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1293,(R (R Z5009 u76 76) u96 96),Z1293,Z1293⟩,⟨(R Z2130 u106 106),Z5664,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),Z6748,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z483,Z4482,Z483,Z483⟩,⟨Z1455,(R Z5131 u106 106),Z1455,Z1455⟩,⟨Z2312,(R Z5797 u106 106),Z2312,Z2312⟩,⟨(R u127 Z3260 127),(R Z7050 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4668 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1761,(R Z5351 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2536 113),Z6124,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,Z7232,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4002,(R Z7584 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1072 u86 86),(R Z4920 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1932,Z5548,Z1932,Z1932⟩,⟨(R u127 Z2846 127),(R Z6494 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4266 u86 86),Z7759,(R u70 Z295 70)⟩,⟨(R u122 Z1334 122),(R Z5027 u76 76),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2191,(R Z5716 u96 96),Z2191,Z2191⟩,⟨(R u122 Z3110 122),Z6777,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4532 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1505,Z5156,Z1505,Z1505⟩,⟨(R u48 Z2351 48),Z5831,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,Z7116,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),(R Z4748 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,(R (R Z5370 u86 86) u96 96),Z1800,Z1800⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6198,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3635,Z7253,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,Z7646,(R u65 Z115 65)⟩,⟨(R u88 Z1159 88),(R Z4957 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1978 40),Z5584,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6572,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4328 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,(R Z5050 u76 76),Z1390,Z1390⟩,⟨Z2240,(R Z5750 u96 96),Z2240,Z2240⟩,⟨(R u127 Z3165 127),Z6825,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4572,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2384,Z5964,Z2384,Z2384⟩,⟨Z3434,Z7158,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4792 u86 86) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1825 40),(R (R Z5390 u86 86) u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u20 Z2666 20),Z6242,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3703,(R Z7296 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z163,(R Z4092 u76 76),(R Z7679 u116 116),Z163⟩,⟨Z1260,(R Z4983 u76 76),Z1260,Z1260⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5615,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6676,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4426 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5095 u106 106),Z1407,Z1407⟩,⟨Z2258,(R Z5768 u106 106),Z2258,Z2258⟩,⟨(R u63 Z3232 63),(R Z6853 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,(R Z4624 u106 106),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5331 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),Z6000,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3517,(R Z7191 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z943,(R Z4857 u96 96),Z943,Z943⟩,⟨Z1859,Z5419,Z1859,Z1859⟩,⟨Z2750,Z6278,Z2750,Z2750⟩,⟨Z3764,(R Z7374 u116 116),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,(R Z7423 u94 94),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),Z4863,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5457 u96 96) u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2773,Z6288,Z2773,Z2773⟩⟩,⟨⟨(R Z190 u84 84),(R Z4112 u76 76),(R Z7689 u94 94),(R Z190 u84 84)⟩,⟨Z1267,(R (R Z4991 u76 76) u96 96),Z1267,Z1267⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5636 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u122 (R Z3017 u106 106) 122),(R Z6690 u116 116),(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4440,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1412 20),(R Z5108 u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2276,Z5776,Z2276,Z2276⟩,⟨(R u127 Z3249 127),Z6874,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z697 u6 6),Z4640,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5338 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6014,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3531,Z7198,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,Z7451,(R u65 Z29 65)⟩,⟨Z1025,Z4892,Z1025,Z1025⟩,⟨Z1918,Z5522,Z1918,Z1918⟩,⟨(R Z2803 u86 86),(R Z6452 u94 94),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4162 u106 106),(R Z7725 u94 94),(R u65 Z237 65)⟩,⟨Z1302,(R (R Z5014 u76 76) u106 106),Z1302,Z1302⟩,⟨Z2137,Z5679,Z2137,Z2137⟩,⟨Z3068,Z6755,Z3068,Z3068⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4496,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1491,(R Z5139 u96 96),Z1491,Z1491⟩,⟨Z2326,Z5805,Z2326,Z2326⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7071 u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4704,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,(R (R Z5356 u86 86) u106 106),Z1782,Z1782⟩,⟨Z2541,Z6170,Z2541,Z2541⟩,⟨Z3598,(R Z7238 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4016,Z7623,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1085,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1085,Z1085⟩,⟨Z1956,Z5557,Z1956,Z1956⟩,⟨Z2855,(R Z6520 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z300,(R Z4278 u86 86),(R Z7794 u116 116),Z300⟩,⟨Z1364,(R Z5034 u76 76),Z1364,Z1364⟩,⟨(R Z2212 u47 47),(R Z5723 u96 96),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3127 63),(R Z6790 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R Z4548 u96 96),Z579,Z579⟩,⟨Z1511,Z5162,Z1511,Z1511⟩,⟨(R u48 Z2359 48),(R Z5841 u106 106),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3325,(R Z7123 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),Z4759,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,(R (R Z5375 u86 86) u106 106),Z1813,Z1813⟩,⟨(R u49 Z2606 49),Z6212,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3644,Z7267,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4060 u76 76) u86 86),Z7655,(R u65 Z127 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4969 u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2024 u104 104),Z5595,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6592 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R Z4342 u106 106),Z353,Z353⟩,⟨(R u20 Z1396 20),(R Z5076 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2246,Z5755,Z2246,Z2246⟩,⟨(R Z3199 u58 58),(R Z6831 u94 94),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),Z4586,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5315 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2398 u112 112),Z5978,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3458,Z7165,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4816,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1831 40),(R (R Z5400 u86 86) u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2707 49),(R Z6252 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3733,Z7339,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3811,Z7429,(R u1 Z12 1)⟩,⟨Z969,(R Z4869 u106 106),Z969,Z969⟩,⟨Z1886,(R Z5474 u106 106),Z1886,Z1886⟩,⟨Z2778,(R Z6340 u116 116),Z2778,Z2778⟩⟩,⟨⟨Z194,Z4132,(R (R Z7694 u94 94) u116 116),Z194⟩,⟨Z1285,(R Z5000 u76 76),Z1285,Z1285⟩,⟨Z2084,(R Z5655 u96 96),Z2084,Z2084⟩,⟨(R u63 Z3030 63),(R Z6704 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z455,Z4452,Z455,Z455⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5116 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5787,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3253 127),Z7038,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4652 u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1735,(R Z5342 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2529 113),Z6022,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3542,(R Z7216 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7479,(R u65 Z34 65)⟩,⟨Z1032,(R (R Z4910 u76 76) u96 96),Z1032,Z1032⟩,⟨Z1923,(R Z5533 u96 96),Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z6472,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z277 70),Z4172,Z7736,(R u70 Z277 70)⟩,⟨Z1316,(R Z5019 u76 76),Z1316,Z1316⟩,⟨Z2143,(R Z5708 u96 96),Z2143,Z2143⟩,⟨(R Z3095 u58 58),Z6762,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4514 u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),(R Z5146 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2343,(R Z5817 u106 106),Z2343,Z2343⟩,⟨(R u63 Z3271 63),Z7108,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4735 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,(R Z5362 u86 86),Z1787,Z1787⟩,⟨(R u49 Z2547 49),Z6184,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3616,(R Z7243 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4024 u106 106),(R Z7637 u94 94),(R u65 Z71 65)⟩,⟨Z1129,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1129,Z1129⟩,⟨(R u70 Z1960 70),(R Z5566 u106 106),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u88 Z2889 88),Z6536,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4294 u86 86),Z7835,(R u15 Z318 15)⟩,⟨Z1375,(R (R Z5039 u76 76) u106 106),Z1375,Z1375⟩,⟨Z2223,(R Z5730 u96 96),Z2223,Z2223⟩,⟨(R u127 Z3151 127),Z6816,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z588,Z4556,Z588,Z588⟩,⟨Z1515,Z5167,Z1515,Z1515⟩,⟨(R u48 Z2363 48),(R Z5846 u106 106),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,Z7131,Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4767,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1818,(R Z5380 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2634 113),Z6220,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3665,Z7283,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,(R Z4072 u76 76),(R Z7664 u116 116),Z139⟩,⟨Z1235,(R Z4973 u76 76),Z1235,Z1235⟩,⟨Z2029,(R Z5599 u96 96),Z2029,Z2029⟩,⟨(R u122 Z2992 122),(R Z6618 u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4366,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1400,(R Z5080 u86 86),Z1400,Z1400⟩,⟨Z2251,Z5760,Z2251,Z2251⟩,⟨(R u122 Z3208 122),(R Z6837 u94 94),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4596 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R (R Z5320 u86 86) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,Z7178,Z3465,Z3465⟩⟩,⟨⟨Z889,(R Z4827 u96 96),Z889,Z889⟩,⟨(R u40 Z1835 40),(R Z5406 u86 86),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2731 113),Z6260,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3745,(R Z7348 u94 94),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7435 u94 94),(R u65 Z21 65)⟩,⟨(R u20 Z978 20),Z4875,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1897,(R Z5492 u106 106),Z1897,Z1897⟩,⟨Z2787,Z6416,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z212 1),Z4144,(R Z7707 u94 94),(R u1 Z212 1)⟩,⟨Z1289,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1289,Z1289⟩,⟨Z2108,(R Z5661 u96 96),Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z6738,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z475,Z4476,Z475,Z475⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5128,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2300,Z5794,Z2300,Z2300⟩,⟨(R u127 Z3257 127),Z7047,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4661 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1751,(R Z5346 u86 86),Z1751,Z1751⟩,⟨(R u113 Z2533 113),Z6106,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3561,Z7228,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R Z7567 u94 94),(R u1 Z43 1)⟩,⟨Z1064,(R Z4916 u76 76),Z1064,Z1064⟩,⟨(R u40 Z1927 40),Z5543,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2837 127),(R Z6482 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z288 70),Z4186,Z7754,(R u70 Z288 70)⟩,⟨Z1328,(R Z5023 u76 76),Z1328,Z1328⟩,⟨Z2151,(R Z5712 u96 96),Z2151,Z2151⟩,⟨(R u122 Z3101 122),Z6774,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4522 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1502,(R Z5150 u106 106),Z1502,Z1502⟩,⟨Z2348,(R Z5822 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3291 127),Z7113,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4743 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2573 113),(R Z6192 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3620,Z7249,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4038,(R Z7641 u94 94),(R u1 Z101 1)⟩,⟨(R Z1154 u24 24),(R (R Z4950 u76 76) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u70 Z1970 70),(R Z5571 u106 106),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u49 Z2926 49),(R Z6558 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4310 u86 86),(R Z7849 u116 116),(R u79 Z334 79)⟩,⟨Z1383,(R Z5044 u76 76),Z1383,Z1383⟩,⟨Z2236,(R (R Z5735 u96 96) u106 106),Z2236,Z2236⟩,⟨(R u127 Z3162 127),Z6821,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R Z4564 u106 106),Z618,Z618⟩,⟨Z1519,(R Z5173 u106 106),Z1519,Z1519⟩,⟨Z2373,Z5958,Z2373,Z2373⟩,⟨Z3418,Z7135,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z786 79),(R Z4789 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,(R Z5385 u86 86),Z1822,Z1822⟩,⟨(R u20 Z2654 20),Z6228,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3691,Z7288,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4086 u76 76),(R Z7675 u116 116),(R u20 Z158 20)⟩,⟨Z1251,(R Z4979 u76 76),Z1251,Z1251⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5606 u96 96),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u122 Z3004 122),Z6660,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4414,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z5085 u86 86),Z1404,Z1404⟩,⟨(R u48 Z2255 48),Z5765,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3217,(R Z6845 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z677,Z4612,Z677,Z677⟩,⟨(R Z1631 u24 24),(R Z5328 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2509 49),Z5994,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,(R Z7185 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z915 u86 86),(R Z4849 u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1846,(R Z5416 u86 86),Z1846,Z1846⟩,⟨(R u113 Z2739 113),Z6272,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3760,Z7354,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7442 u94 94),(R u65 Z25 65)⟩,⟨(R u20 Z985 20),Z4882,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1906,Z5511,Z1906,Z1906⟩,⟨Z2796,Z6432,Z2796,Z2796⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4152,(R Z7719 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1294,(R (R Z5010 u76 76) u96 96),Z1294,Z1294⟩,⟨(R Z2131 u106 106),(R Z5665 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),Z6749,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z484,(R Z4486 u106 106),Z484,Z484⟩,⟨Z1464,Z5135,Z1464,Z1464⟩,⟨Z2313,(R Z5799 u106 106),Z2313,Z2313⟩,⟨(R u127 Z3261 127),Z7051,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4672 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1762 u106 106),(R (R Z5352 u86 86) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2537 113),(R Z6128 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3589,Z7233,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4006 u96 96),(R (R Z7585 u94 94) u116 116),(R u65 Z63 65)⟩,⟨(R Z1074 u86 86),(R (R Z4937 u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1935 40),Z5549,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2847 127),(R Z6500 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z4270 u86 86) u96 96),(R Z7760 u116 116),(R (R u70 Z296 70) u86 86)⟩,⟨(R Z1335 u94 94),(R Z5028 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2203,(R Z5717 u96 96),Z2203,Z2203⟩,⟨(R u122 Z3113 122),Z6781,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4534 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,Z5157,Z1506,Z1506⟩,⟨(R u48 Z2352 48),Z5835,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,(R Z7118 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),(R Z4749 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1801,(R (R Z5371 u86 86) u96 96),Z1801,Z1801⟩,⟨(R u113 Z2577 113),Z6200,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3637,(R Z7254 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,Z7647,(R u65 Z116 65)⟩,⟨(R u88 Z1161 88),(R (R Z4959 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z1980 40),Z5586,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6580,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z343 79),Z4332,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,(R Z5054 u76 76),Z1392,Z1392⟩,⟨Z2241,(R Z5751 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z6826 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4578,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5184,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2394,Z5966,Z2394,Z2394⟩,⟨Z3436,Z7159,Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4796 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1826,(R Z5394 u86 86),Z1826,Z1826⟩,⟨(R u20 Z2667 20),Z6244,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3716,(R Z7304 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4096 u76 76) u106 106),Z7680,Z174⟩,⟨Z1261,(R (R Z4984 u76 76) u106 106),Z1261,Z1261⟩,⟨(R u40 Z2042 40),(R Z5618 u106 106),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u122 Z3013 122),(R Z6678 u116 116),(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4428 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1408 20),Z5103,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u48 Z2259 48),(R Z5769 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3233 63),Z6854,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z693 u6 6),Z4626,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5332 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),Z6006,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3521,Z7192,Z3521,Z3521⟩⟩,⟨⟨Z960,(R Z4858 u96 96),Z960,Z960⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5424 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2753,Z6280,Z2753,Z2753⟩,⟨Z3765,(R Z7389 u116 116),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28682 ok28682)
