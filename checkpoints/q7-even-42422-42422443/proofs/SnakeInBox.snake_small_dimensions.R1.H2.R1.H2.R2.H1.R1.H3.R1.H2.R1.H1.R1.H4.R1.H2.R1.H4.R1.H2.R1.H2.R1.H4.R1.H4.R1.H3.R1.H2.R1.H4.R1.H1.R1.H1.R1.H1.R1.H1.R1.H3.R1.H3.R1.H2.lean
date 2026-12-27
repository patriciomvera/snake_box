import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s30235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 7046766601) (lf 981894680399265820) (lf 7046766601) (lf 7046766601)) (node (lf 6241787917) (lf 115455096930316) (lf 6241787917) (lf 6241787917)) (node (lf 16309182643) (lf 1044942872669356044) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 10939727936) (lf 2885787659) (lf 2885787659)) (node (lf 7852171315) (lf 1008923970718318632) (lf 7852171315) (lf 7852171315)) (node (lf 1108007568553853078) (lf 1004406083345154104) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067049149) (lf 8560118003799113007142) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5838921751) (lf 927851484065415184) (lf 5838921751) (lf 5838921751)) (node (lf 12416630936) (lf 1135009369000771642) (lf 12416630936) (lf 12416630936)) (node (lf 106390194929471083827036192) (lf 1044956072647655516) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490065) (lf 846777890384609336) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 963853888912883736) (lf 778273) (lf 778273)) (node (lf 680003) (lf 981897976518230094) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 1044909887589253128) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359055) (lf 111056580640842) (lf 3359055) (lf 3359055)))) (node (node (node (lf 872488965) (lf 89620399194136) (lf 872488965) (lf 872488965)) (node (lf 892971) (lf 8855446047466539712540) (lf 892971) (lf 892971)) (node (lf 999912930287337614) (lf 122607894986772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443547829) (lf 120952453726220) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154255887) (lf 1080981569252753494) (lf 3154255887) (lf 3154255887)) (node (lf 134153036538034) (lf 1008901980485582894) (lf 134153036538034) (lf 134153036538034)) (node (lf 121510733439131) (lf 990895278490615868) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 91266713518118) (lf 974959) (lf 974959))) (node (node (lf 48932092846089) (lf 8265123208911926280208) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150620029082) (lf 123158724870208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 74772159496200) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 101162318168120) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 8855364980474223640600) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 1008926171352268890) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389533805) (lf 882796790993436684) (lf 8389533805) (lf 8389533805)) (node (lf 3539291) (lf 1098993765584830546) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764917767) (lf 13087211560) (lf 4764917767) (lf 4764917767)) (node (lf 16040452263) (lf 98964099989544) (lf 16040452263) (lf 16040452263)) (node (lf 12470404365078690807826) (lf 1004400584578973734) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621024345) (lf 1098971775351734292) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 44531361898509) (lf 8855121781696298680336) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 963880283500363828) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869853) (lf 1004418178912763974) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 882798992701292586) (lf 1958111) (lf 1958111))) (node (node (lf 10537361555) (lf 83567179005976) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 123153356161088) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564549) (lf 747672312182259720) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 103359999246396) (lf 3375413) (lf 3375413))) (node (node (lf 6510092321) (lf 981870486713860124) (lf 6510092321) (lf 6510092321)) (node (lf 110514207752328) (lf 122604673466376) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943791) (lf 1044928579017981964) (lf 16040943791) (lf 16040943791)) (lf 3260777))) (node (node (node (lf 9740061028098481635332) (lf 981884785264377910) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100617462112403) (lf 119852807749672) (lf 100617462112403) (lf 100617462112403)) (node (lf 14765670596) (lf 1099000915765919782) (lf 14765670596) (lf 14765670596)) (node (lf 16846315739) (lf 134148203872276) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 1080943082922639376) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 109963377115190) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520860) (lf 7248535632) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248952545) (lf 828760193877082162) (lf 17248952545) (lf 17248952545))) (node (node (lf 85835946946058649289785356) (lf 7896017195049270280216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551150149788) (lf 1008926176720978010) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040911047) (lf 7453367386077380771848) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 8560199085085080240196) (lf 3506497) (lf 3506497))) (node (node (lf 10847144907794660253702) (lf 819740902141902876) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1053962173196812426) (lf 122604674187272) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 1044936275599491084) (lf 1990771) (lf 1990771)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 1080953530431176720) (lf 1106053) (lf 1106053)) (node (lf 7181033515) (lf 1135017067730141212) (lf 7181033515) (lf 7181033515)) (node (lf 7315431437) (lf 14965997580) (lf 7315431437) (lf 7315431437)) (node (lf 68727597867061) (lf 108857557303308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624270987) (lf 117661167280214) (lf 13624270987) (lf 13624270987)) (node (lf 7852204085) (lf 1008926169741606952) (lf 7852204085) (lf 7852204085)) (node (lf 66526426882073) (lf 1004413779926663224) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104664395965) (lf 8117414160427787976742) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14429659287) (lf 109960827437072) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665770) (lf 109963646009402) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564941984) (lf 127558314983528) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 846777892263657528) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 83570937298968) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 9298167932724164952142) (lf 1728707) (lf 1728707)) (node (lf 131957033566408) (lf 103358119706636) (lf 131957033566408) (lf 131957033566408)) (node (lf 3293523) (lf 990902975944425546) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1409392645) (lf 85766403588124) (lf 1409392645) (lf 1409392645)) (node (lf 499725) (lf 9298239962830412316700) (lf 499725) (lf 499725)) (node (lf 6510223439) (lf 122608834625556) (lf 6510223439) (lf 6510223439)) (node (lf 8121147447) (lf 1044950569250865164) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 1080987066810892384) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 819754092523339828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 1004411581708681284) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 8560280133385698639910) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462601) (lf 702645107438092312) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222026805) (lf 981897974504865856) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 74774038544392) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 990893080339775544) (lf 3326245) (lf 3326245))) (node (node (lf 1826959) (lf 963853891194765336) (lf 1826959) (lf 1826959)) (node (lf 118210990497927) (lf 9298240000213807661152) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 945847186716147724) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 127550597431384) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208302727) (lf 963865988708352046) (lf 11208302727) (lf 11208302727)) (node (lf 1425552) (lf 1008906378532012072) (lf 1425552) (lf 1425552)) (node (lf 16309215443) (lf 1004410480183771174) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445145505848) (lf 1044932977064558612) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10035389073414974177288) (lf 702640711002193936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651826838) (lf 1135017069340753972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 1044943972181205062) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 1044928579018293290) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 981868287690604568) (lf 12550627475) (lf 12550627475)) (node (lf 4094074909) (lf 138546787582016) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 7453286321284087955464) (lf 15638241477) (lf 15638241477)) (node (lf 3522871) (lf 1098981670956695612) (lf 3522871) (lf 3522871))) (node (node (lf 10805780625) (lf 1134992876326158364) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 1004406080123928584) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 846774590507466764) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375473))) (node (node (node (lf 110511187370119) (lf 102265520652346) (lf 110511187370119) (lf 110511187370119)) (node (lf 102816619585683) (lf 138546787123240) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 93465736896554) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 134148203937812) (lf 16846119099) (lf 16846119099))) (node (node (lf 945853788618670227) (lf 900818891184701456) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339638497305) (lf 963880283634581558) (lf 31339638497305) (lf 31339638497305)) (node (lf 778327) (lf 122609640079442) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 9002857882564526833714) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736230924) (lf 819738699360550936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 1080987069293920352) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 891787498916200456) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 1044942872669454404) (lf 3195205) (lf 3195205))) (node (node (lf 819750800901554310) (lf 8855274910680699322396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315529803) (lf 105014500835340) (lf 7315529803) (lf 7315529803)) (node (lf 7986896979) (lf 891816085010481164) (lf 7986896979) (lf 7986896979)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 810737553325326360) (lf 1138823) (lf 1138823)) (node (lf 129205167022219) (lf 927827293198991388) (lf 129205167022219) (lf 129205167022219)) (node (lf 1695823) (lf 127558314950668) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798452) (lf 111056043720716) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 909820593553129611) (lf 138551888207996) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7852171285) (lf 1080987063388209192) (lf 7852171285) (lf 7852171285)) (node (lf 1549304248486510616) (lf 122607895248952) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1139548161054572732) (lf 8560172046994641551398) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429642887) (lf 8265069165716397735952) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 963872582892437562) (lf 103916399648923) (lf 103916399648923)) (node (lf 827459) (lf 747672307484426248) (lf 827459) (lf 827459)) (node (lf 3391773) (lf 8560172056890246201400) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 981894680130830360) (lf 1319063) (lf 1319063)) (node (lf 13490495621) (lf 981902374564741206) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 5368872972) (lf 16040943819) (lf 16040943819)) (node (lf 3490135) (lf 120952453791824) (lf 3490135) (lf 3490135)))) (node (node (node (lf 565253) (lf 1134996726765027356) (lf 565253) (lf 565253)) (node (lf 1351139265865924620) (lf 95665565057064) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 53331750412305) (lf 122609640030228) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781975) (lf 1044956066809085964) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 138549404860536) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 8264979113515059462196) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 122608700555332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 801734199408476202) (lf 2105535) (lf 2105535))) (node (node (lf 101165338640520) (lf 900805697581842456) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094124085) (lf 981902372551442496) (lf 4094124085) (lf 4094124085)) (node (lf 8929278100447367282850) (lf 6272640657369000624136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424553) (lf 7453367414664683094076) (lf 3424553) (lf 3424553))) (node (node (lf 2214830097) (lf 1008889887468552216) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 122606687084582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 801734195516096524) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 1099005860212736104) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 927840490224205876) (lf 11208417415) (lf 11208417415)) (node (lf 16107552912) (lf 109963645501480) (lf 16107552912) (lf 16107552912)) (node (lf 16309182611) (lf 1004418176765280294) (lf 16309182611) (lf 16309182611)) (node (lf 8389615707) (lf 101162317971476) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956873) (lf 702640714760290320) (lf 9731956873) (lf 9731956873)) (node (lf 31339772813353) (lf 963869284357554228) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890977949) (lf 1044946171204460618) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 1044928579018358826) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 1134990677302902808) (lf 14698373275) (lf 14698373275)) (node (lf 103916399665309) (lf 1080977173689270350) (lf 103916399665309) (lf 103916399665309)) (node (lf 7986815079) (lf 828737103596027912) (lf 7986815079) (lf 7986815079)) (node (lf 3473723) (lf 8560280145480326545468) (lf 3473723) (lf 3473723))) (node (node (lf 1368227) (lf 810733699129049116) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 909801897895477256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 97863783038988) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 1008908582051905594) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929061901273753084066) (lf 123158724870184) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215151126) (lf 1004411580500721714) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419804) (lf 1099005860212703252) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182836931263069331474) (lf 819734305072136208) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524816023593) (lf 8265069186607118663734) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 1099000918718709842) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 97863783284786) (lf 3178761) (lf 3178761))) (node (node (lf 120957017759898) (lf 819738703118647320) (lf 120957017759898) (lf 120957017759898)) (node (lf 11806208975238779568160) (lf 1135039060915486832) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642341) (lf 909801898767892488) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162439) (lf 107759388000324) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707295297670) (lf 963856087936139292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 122608163454988) (lf 5033730061) (lf 5033730061)) (node (lf 16577896691) (lf 990895278289027084) (lf 16577896691) (lf 16577896691)) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 927831143637172248) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 963856090218020892) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 134148203995148) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662517) (lf 111057922768908) (lf 16443662517) (lf 16443662517))) (node (node (lf 1946296333) (lf 113260637388878) (lf 1946296333) (lf 1946296333)) (node (lf 134702859460787) (lf 1135039055815114792) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357961242) (lf 1004410481660166204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 891803992932794406) (lf 1056863) (lf 1056863))) (node (node (lf 48930482233365) (lf 8265105194513416765456) (lf 48930482233365) (lf 48930482233365)) (node (lf 102816351084699) (lf 9298239979323086733370) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 846751500762972168) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 909828287046959160) (lf 3408159) (lf 3408159))) (node (node (lf 1269911) (lf 1135017067461705752) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 9298167937122211463254) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 134148203380748) (lf 15772246187) (lf 15772246187)) (node (lf 3342681) (lf 120953527566416) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617319431) (lf 13423108136) (lf 2617319431) (lf 2617319431)) (node (lf 11745452199) (lf 963869282075574312) (lf 11745452199) (lf 11745452199)) (node (lf 7583965201) (lf 7248535572) (lf 7583965201) (lf 7583965201)) (node (lf 66528440295513) (lf 134148204101644) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892706439) (lf 684626312492679184) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669463) (lf 1008905279020466228) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321755) (lf 122608700719172) (lf 6510321755) (lf 6510321755)) (node (lf 2056383) (lf 828755797172748330) (lf 2056383) (lf 2056383))) (node (node (lf 1946378251) (lf 9297861658262689251352) (lf 1946378251) (lf 1946378251)) (node (lf 8389107771) (lf 1135024762163740736) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 7748380183268449107976) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 891816087560699964) (lf 3162419) (lf 3162419))) (node (node (lf 4362346521) (lf 810733698323644444) (lf 4362346521) (lf 4362346521)) (node (lf 110514274869385) (lf 14965997631) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 891806189405683724) (lf 16175194343) (lf 16175194343)) (lf 3309923))) (node (node (node (lf 1122313) (lf 100066497396790) (lf 1122313) (lf 1122313)) (node (lf 30240126951443) (lf 102262634922024) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443482323) (lf 1044957720237375526) (lf 16443482323) (lf 16443482323)) (node (lf 16980599027) (lf 1098981670956531732) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 109960826781712) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 1008905280631341108) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386013) (lf 14965997648) (lf 16980386013) (lf 16980386013)) (node (lf 8657969217) (lf 9003056036550084984874) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 6715425574329711493144) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916332548252) (lf 1008923977697722454) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040927463) (lf 846751502105542664) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 1098981670956924988) (lf 3375425) (lf 3375425))) (node (node (lf 335877) (lf 810733702887145500) (lf 335877) (lf 335877)) (node (lf 129207314768011) (lf 122604674023432) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132188991568) (lf 909828284765110284) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3309941))) (node (node (node (lf 900803497552822404) (lf 113260637044800) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1482805) (lf 1008919572671741992) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 990896933328093234) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 765703203366191142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237015) (lf 927820693310537744) (lf 1237015) (lf 1237015)) (node (lf 101717040857240) (lf 109963645550650) (lf 101717040857240) (lf 101717040857240)) (node (lf 106390194929471084095537232) (lf 12818677848) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326217) (lf 1098976173398622258) (lf 3326217) (lf 3326217))) (node (node (lf 120958896832669) (lf 837753101628162072) (lf 120958896832669) (lf 120958896832669)) (node (lf 11806492703664705568800) (lf 8855401038958056620110) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196222757368004648) (lf 990866690986934280) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342663) (lf 909835983628353606) (lf 3342663) (lf 3342663))) (node (node (lf 31338833174537) (lf 85769960554524) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241787973) (lf 122608834625548) (lf 6241787973) (lf 6241787973)) (node (lf 16577880275) (lf 909834881834975244) (lf 16577880275) (lf 16577880275)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 783715955024183312) (lf 155653) (lf 155653)) (node (lf 10920940896786378440712) (lf 1008916278163537948) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7315529741) (lf 122609640030220) (lf 7315529741) (lf 7315529741)) (node (lf 9224480056519836713138) (lf 107759387836428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 13087211584) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 1080981565829988392) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 882806688410271800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 828753598149492774) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893331) (lf 981894679593959440) (lf 10268893331) (lf 10268893331)) (node (lf 12416614552) (lf 981894682412531770) (lf 12416614552) (lf 12416614552)) (node (lf 140752589668572) (lf 120953527591004) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178773) (lf 846777890921480248) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 981868287690801176) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 9298140911126400680014) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461640) (lf 91262015406092) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162451) (lf 1044946171204337738) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1409359877) (lf 107212585238552) (lf 1409359877) (lf 1409359877)) (node (lf 4093992973) (lf 1008892086491807772) (lf 4093992973) (lf 4093992973)) (node (lf 1071978770998050958) (lf 122608163454996) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135041812513980596) (lf 127550328799244) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301739535) (lf 117658683899990) (lf 5301739535) (lf 5301739535)) (node (lf 134153036562613) (lf 963880283097710638) (lf 134153036562613) (lf 134153036562613)) (node (lf 138003542139083) (lf 103361341546556) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 990883183661350950) (lf 974943) (lf 974943))) (node (node (lf 84626873552489231146975240) (lf 8855446040869469945872) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150619963546) (lf 131954818023488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 945830694041518088) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 1098979471933440056) (lf 3195173) (lf 3195173))) (node (node (lf 1564823) (lf 927825094175735832) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 9298167939321234718810) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389533805) (lf 891803990382395404) (lf 8389533805) (lf 8389533805)) (node (lf 3318163) (lf 1044956066809086040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 138549404860456) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 100059853537320) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512451469747699730) (lf 1004403883113906214) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66527500640313) (lf 846774590507466772) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 44531361898505) (lf 684626316250775568) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 1008916279774150708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 108858027212870) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 891806191956049962) (lf 1958079) (lf 1958079))) (node (node (lf 10537361547) (lf 109961363652632) (lf 10537361547) (lf 10537361547)) (node (lf 4362575901) (lf 1135030259721961536) (lf 4362575901) (lf 4362575901)) (node (lf 958565) (lf 6789167505832317108232) (lf 958565) (lf 958565)) (node (lf 3359031) (lf 990895278289190972) (lf 3359031) (lf 3359031))) (node (node (lf 10805813401) (lf 1008892084880736284) (lf 10805813401) (lf 10805813401)) (node (lf 1044945627757707400) (lf 1004393985495842824) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911055) (lf 93465736462348) (lf 16040911055) (lf 16040911055)) (lf 3309929))) (node (node (node (lf 9740061028098951421956) (lf 1008906383028650038) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 133602945179827) (lf 123151745286184) (lf 133602945179827) (lf 133602945179827)) (node (lf 16376365266) (lf 105014769614890) (lf 16376365266) (lf 16376365266)) (node (lf 16846315707) (lf 120952453791764) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 79172890591248) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 927841584031465526) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 14966161488) (lf 1826911) (lf 1826911)) (node (lf 141304157569248) (lf 828760195219259442) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 85837127663781805736280084) (lf 8264952076524132401176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 1080983770759037018) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 882780299124572168) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 909834884116725828) (lf 3522881) (lf 3522881))) (node (node (lf 10847144912192706764806) (lf 837755296893321244) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8634058124478159274122) (lf 1099000913752653832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986913395) (lf 101162317971468) (lf 7986913395) (lf 7986913395)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 89620398538776) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 8043708243428550230044) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315628045) (lf 120952655151116) (lf 7315628045) (lf 7315628045)) (node (lf 13724936103172250681444) (lf 1044943972181000204) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476885643) (lf 123158725419104) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 1080983764853276712) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769369) (lf 122607895183416) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153060609606975708) (lf 8560136018197622521894) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282159251) (lf 1135017066924834832) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 1135017069743407162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668512) (lf 134148204101727) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326229) (lf 9002857885863061717048) (lf 3326229) (lf 3326229))) (node (node (lf 778263) (lf 1134990677303099416) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 1080977168320561230) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 107756703088652) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 1044946171472969802) (lf 3342675) (lf 3342675)))) (node (node (node (lf 106501) (lf 819744752848519196) (lf 106501) (lf 106501)) (node (lf 892989) (lf 1134992876326813724) (lf 892989) (lf 892989)) (node (lf 7583965263) (lf 122609103093780) (lf 7583965263) (lf 7583965263)) (node (lf 7986667575) (lf 115455969345548) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 123156242038880) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 819754096281436212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 909834883244310596) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 1044926380263669798) (lf 2105591) (lf 2105591))) (node (node (lf 101715631349897) (lf 6715317487938654404632) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362575931) (lf 1008919572671742016) (lf 4362575931) (lf 4362575931)) (node (lf 1925283) (lf 1098953083653816328) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 9003002001051137835064) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 9298122867041077215256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 1135030259722158176) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 91265370996748) (lf 7584211051) (lf 7584211051)) (node (lf 3473761) (lf 1099005860212703320) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355786375) (lf 1008901984982138926) (lf 13355786375) (lf 13355786375)) (node (lf 1966254) (lf 1080963973643681832) (lf 1966254) (lf 1966254)) (node (lf 14430134419) (lf 1004411579695415334) (lf 14430134419) (lf 14430134419)) (node (lf 2056315) (lf 1098976173398310932) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512728588) (lf 900805697044971536) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653868811560468630) (lf 8265069185507607035956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 108858899685446) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 93465736773674) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 1008889885857480728) (lf 14698111123) (lf 14698111123)) (node (lf 8389107765) (lf 963883583377424462) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 801715505831755784) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 1044938474623008828) (lf 3359035) (lf 3359035))) (node (node (lf 15100813465) (lf 900815593455075356) (lf 15100813465) (lf 15100813465)) (node (lf 6107553867) (lf 882780300131205128) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 891810587452260364) (lf 1974385) (lf 1974385)) (lf 3457393))) (node (node (node (lf 84122371432581) (lf 109963646361658) (lf 84122371432581) (lf 84122371432581)) (node (lf 133603213631667) (lf 113263120072744) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 1004403883919212594) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 1044956066809085972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29139004465171) (lf 8264952072126085890064) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279119913) (lf 1008916279908368438) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 1044950569250971730) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 891810590002561074) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730843) (lf 900819991233216536) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 123158725066848) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 891787500258377736) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260741) (lf 107759387934788) (lf 3260741) (lf 3260741))) (node (node (lf 1035927981531652258) (lf 837755300651417628) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436432397) (lf 122606686879756) (lf 5436432397) (lf 5436432397)) (node (lf 8255332435) (lf 909830483788398604) (lf 8255332435) (lf 8255332435)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 819744752580083736) (lf 1204359) (lf 1204359)) (node (lf 837765199679471754) (lf 8043744272225569259548) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 12818677772) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250566708) (lf 111056580591628) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 15944059559947) (lf 1008919577168183374) (lf 15944059559947) (lf 15944059559947)) (node (lf 93091568025198314593337364) (lf 123153356161064) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 101162318291000) (lf 1794139) (lf 1794139)) (node (lf 1153060609204125884) (lf 882796793678037030) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14429905047) (lf 8855364976076177129488) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 981886981401952314) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 765686706262343688) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 882806689282687032) (lf 3490077) (lf 3490077))) (node (node (lf 1319055) (lf 1008916277895102488) (lf 1319055) (lf 1319055)) (node (lf 1026930679425286276) (lf 9298140915524447191126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 5905743884) (lf 16040943787) (lf 16040943787)) (node (lf 3178841) (lf 127550328864848) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221568645) (lf 100066497314856) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 819754091852234792) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 14965997588) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 120953527566348) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 684626310882066448) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 837768494790950964) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 990899676537126980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 9002812842170206535722) (lf 2056439) (lf 2056439))) (node (node (lf 828750302635278472) (lf 7895909108658213191704) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504349) (lf 1008923970718318656) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 882808886426894396) (lf 3391789) (lf 3391789))) (node (node (lf 4362346525) (lf 9298167903037351002136) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 122607492390962) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960527) (lf 828755793682972684) (lf 7449960527) (lf 7449960527)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 1008905283517022260) (lf 13355901063) (lf 13355901063)) (node (lf 1966224) (lf 963872580610506792) (lf 1966224) (lf 1966224)) (node (lf 133605361377491) (lf 122606687289382) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 1098979471933243412) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715081) (lf 9297861653864642740240) (lf 10805715081) (lf 10805715081)) (node (lf 31339772813337) (lf 8265123228703135580212) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353243) (lf 111057922941002) (lf 16980353243) (lf 16980353243)) (node (lf 8658034785) (lf 93465736839210) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 6641611576436974796824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021045) (lf 113263120416846) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274567) (lf 828737104132898824) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 990895279363031100) (lf 3506491) (lf 3506491))) (node (node (lf 1400995) (lf 7896017197248293535772) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 945830694914506760) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312605488510992464) (lf 846777889042399244) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3178869))) (node (node (node (lf 684626317392527492) (lf 102265521111098) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8929043885775664726162) (lf 131954818023464) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215052822) (lf 122607492530226) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419772) (lf 134148204101652) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182836929063844724740) (lf 837748699823554576) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023577) (lf 927841586850152502) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 120952655151192) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 945853784188928050) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853224602) (lf 837753097870065688) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11806492703664705601592) (lf 138551887888504) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642281) (lf 1044909887320621064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 990899677409542212) (lf 3211591) (lf 3211591))) (node (node (lf 3825541159) (lf 981870486714056732) (lf 3825541159) (lf 3825541159)) (node (lf 7315628107) (lf 107764957872140) (lf 7315628107) (lf 7315628107)) (node (lf 16846332147) (lf 1044938474622779404) (lf 16846332147) (lf 16846332147)) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 963859940656201752) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 8265123215508996046876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 122606686879764) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549861) (lf 1098989367538040844) (lf 16980549861) (lf 16980549861))) (node (node (lf 139277) (lf 1135020366734786638) (lf 139277) (lf 139277)) (node (lf 134702859493557) (lf 138546787581992) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608357357895706) (lf 1004411581171810364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 909818391442309158) (lf 1007735) (lf 1007735))) (node (node (lf 31337759285257) (lf 8855401004873196158992) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109979) (lf 1135009369001230394) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 882780298318807048) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 101160975990840) (lf 3473695) (lf 3473695))) (node (node (lf 1269903) (lf 7896134288639582126104) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 1080981566367072342) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1126030764498567338) (lf 765703198936973324) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391835) (lf 127550597431376) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764803079) (lf 119857706909736) (lf 4764803079) (lf 4764803079)) (node (lf 11745452175) (lf 981883680853491752) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192721) (lf 14966161428) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528306077785) (lf 801734195516096532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892968591) (lf 7600743184681767469072) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 98964100087860) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 1099000917779185732) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 846770193803214890) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 810731499300388888) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 1008926169741606976) (lf 68723570860061) (lf 68723570860061)) (node (lf 860261) (lf 747672310840082440) (lf 860261) (lf 860261)) (node (lf 3277107) (lf 909830484191166524) (lf 3277107) (lf 3277107))) (node (node (lf 6509830169) (lf 85766202261532) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147913) (lf 12818677855) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194319) (lf 93463857414156) (lf 16175194319) (lf 16175194319)) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 109963377926198) (lf 22541666230281) (lf 22541666230281)) (node (lf 11289920813158069854226) (lf 13422297128) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16443400389) (lf 105014501408806) (lf 16443400389) (lf 16443400389)) (node (lf 16980599019) (lf 108858899480596) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 927820693310341136) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 1080962874669400116) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 122610311200848) (lf 15101304989) (lf 15101304989)) (node (lf 8657838145) (lf 1098971775352274986) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 810731500105793560) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150198964) (lf 1080981571735781462) (lf 138551150198964) (lf 138551150198964)) (node (lf 16577798375) (lf 8117414143935113560072) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 891820485607211076) (lf 3408193) (lf 3408193))) (node (node (lf 1315106070263562244) (lf 9297969746852769595420) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1053962173398212802) (lf 1004423672310235144) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194345) (lf 101160438923276) (lf 16175194345) (lf 16175194345)) (lf 3342709))) (node (node (node (lf 900803498022609030) (lf 117658683621440) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825639475) (lf 1080977167783411752) (lf 3825639475) (lf 3825639475)) (node (lf 1108007568553951430) (lf 1004423675128807474) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792886373586534460) (lf 7231952430489609371686) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691192343) (lf 1008885487811166224) (lf 3691192343) (lf 3691192343)) (node (lf 12416630964) (lf 1008908577555349562) (lf 12416630964) (lf 12416630964)) (node (lf 106389051217826615441096736) (lf 7248535640) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3375377) (lf 8560280139982768406578) (lf 3375377) (lf 3375377))) (node (node (lf 270363) (lf 9297996766251510611992) (lf 270363) (lf 270363)) (node (lf 565315) (lf 963883578008715342) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 1044909887320686600) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162443) (lf 108858899562566) (lf 3162443) (lf 3162443))) (node (node (lf 57727112241161) (lf 1134992876326354972) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315529797) (lf 111063492804620) (lf 7315529797) (lf 7315529797)) (node (lf 16577880243) (lf 107757508788236) (lf 16577880243) (lf 16577880243)) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 927831143100301328) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 1080973872201596956) (lf 1400875) (lf 1400875)) (node (lf 7315628101) (lf 12818513932) (lf 7315628101) (lf 7315628101)) (node (lf 2007157) (lf 1098986069003108364) (lf 2007157) (lf 2007157))) (node (node (lf 2885804043) (lf 138549404860480) (lf 2885804043) (lf 2885804043)) (node (lf 4094107701) (lf 117655797940264) (lf 4094107701) (lf 4094107701)) (node (lf 66526963769431) (lf 1004410481391730744) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719037) (lf 846767994779959334) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893319) (lf 1008916277358231568) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 1008916280176803898) (lf 1531963) (lf 1531963)) (node (lf 123709958095008) (lf 122610311331932) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195157) (lf 8117414170323392626744) (lf 3195157) (lf 3195157))) (node (node (lf 221199) (lf 1008889885857677336) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 8855446074954330406990) (lf 1630403) (lf 1630403)) (node (lf 128108541542600) (lf 93461307097100) (lf 128108541542600) (lf 128108541542600)) (node (lf 3195219) (lf 111057922818122) (lf 3195219) (lf 3195219)))) (node (node (node (lf 73733) (lf 1134996726496591896) (lf 73733) (lf 73733)) (node (lf 7315365931) (lf 9298167905236374257692) (lf 7315365931) (lf 7315365931)) (node (lf 1071978770998018190) (lf 107758515421204) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 7248412684) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 1008926174237950042) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 1008916279371497518) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 122608163848252) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 1044926379995103270) (lf 909407) (lf 909407))) (node (node (lf 84628054252200188107210772) (lf 1008885489422041104) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 13422755904) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 74772696367112) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 101162318233656) (lf 3260709) (lf 3260709))) (node (node (lf 1826967) (lf 8265105198911463276568) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 1080983765390327898) (lf 113812943986823) (lf 113812943986823)) (node (lf 925805) (lf 909818389160312844) (lf 925805) (lf 925805)) (node (lf 3375457) (lf 120953527566424) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597689991) (lf 109962841055278) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 109963377033256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668770955282) (lf 1004406082137194534) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950943288) (lf 97861903990804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 44531361882121) (lf 702640709391581200) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 1080973873812209716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 122608834773062) (lf 8389402717) (lf 8389402717)) (node (lf 9445859000902036996286) (lf 909820590465564714) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550643867) (lf 927825091356852248) (lf 12550643867) (lf 12550643867)) (node (lf 8389140541) (lf 131949449314368) (lf 8389140541) (lf 8389140541)) (node (lf 827461) (lf 8117333079141820743688) (lf 827461) (lf 827461)) (node (lf 3408183) (lf 1044938474622943292) (lf 3408183) (lf 3408183))) (node (node (lf 10805813393) (lf 1080949679992406044) (lf 10805813393) (lf 10805813393)) (node (lf 127556839325832) (lf 1004400582565707784) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040911023) (lf 1098971775351734284) (lf 16040911023) (lf 16040911023)) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 100066497855542) (lf 84122371432583) (lf 84122371432583)) (node (lf 133603213615283) (lf 131948912050216) (lf 133603213615283) (lf 133603213615283)) (node (lf 16376283332) (lf 122606955724842) (lf 16376283332) (lf 16376283332)) (node (lf 16846250203) (lf 127550328864788) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 1134986279256391696) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 1008906378532094006) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 134155384815696) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 846774591849726002) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 8855247886883911794712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 119860190183514) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 882780301003620360) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 107758045757508) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 900822190524940316) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436432453) (lf 6375505932) (lf 5436432453) (lf 5436432453)) (node (lf 7852679251) (lf 1098979471933243404) (lf 7852679251) (lf 7852679251)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 107212584583192) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 8265069172313467502620) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285399777292) (lf 122610311200780) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 13724936103172250681396) (lf 108858899480588) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13624369291) (lf 131954818023491) (lf 13624369291) (lf 13624369291)) (node (lf 4094074901) (lf 119854821228584) (lf 4094074901) (lf 4094074901)) (node (lf 1549304248956297302) (lf 1004418177973239864) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153060609606975676) (lf 846767996659007526) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642899) (lf 7896134284241535614992) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 8265069188806141919290) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 134155384815724) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 882806687403638840) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614215221262) (lf 927851484602286104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 8265123247394833252438) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 108856348934156) (lf 7315742795) (lf 7315742795)) (node (lf 3359063) (lf 1098989367538319434) (lf 3359063) (lf 3359063)))) (node (node (node (lf 172037) (lf 837759151358033948) (lf 172037) (lf 172037)) (node (lf 892941) (lf 109962840096808) (lf 892941) (lf 892941)) (node (lf 5436465169) (lf 14965932052) (lf 5436465169) (lf 5436465169)) (node (lf 16577880279) (lf 127550328864780) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 1135030262339436640) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730988573316399126) (lf 837768491032854580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 1004418178778546244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 1098969576329019430) (lf 2105583) (lf 2105583))) (node (node (lf 87971199107208) (lf 6862891440528599253016) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738222026781) (lf 1080977167783411776) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 74772159561736) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 1044936275868319800) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 981868289704280088) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093634) (lf 1135039055815180400) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211047) (lf 1044926379994693644) (lf 7584211047) (lf 7584211047)) (node (lf 3490145) (lf 134148204101720) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 819754099167117364) (lf 11208351879) (lf 11208351879)) (node (lf 16107552912) (lf 100063611633704) (lf 16107552912) (lf 16107552912)) (node (lf 16309248211) (lf 1004413778718703654) (lf 16309248211) (lf 16309248211)) (node (lf 8389615731) (lf 846777889042399252) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035389081661512728584) (lf 7895909104260166680592) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1515577) (lf 927840487338524724) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 122608834936902) (lf 15101305051) (lf 15101305051)) (node (lf 8658067553) (lf 1098971775352045610) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627467) (lf 1080947480969150488) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 981897981886939214) (lf 68723570810909) (lf 68723570810909)) (node (lf 134155989721284) (lf 801715507710803976) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391803) (lf 103361341489212) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 8264925057125391384604) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 1004410478170505224) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 909824986230177804) (lf 62129856946281) (lf 62129856946281)) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 927843788759089210) (lf 110510650499205) (lf 110510650499205)) (node (lf 133603213598867) (lf 117661166649384) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106488855) (lf 882803389875388466) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 120953527566356) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 810727105817378832) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 109963377573942) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 115455969452114) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 7748542335944778924082) (lf 3326211) (lf 3326211))) (node (node (lf 121508719763613) (lf 7600878297068635340824) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564855) (lf 1135030264822464608) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 909801896888844296) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 1098986069003206724) (lf 3293509) (lf 3293509))) (node (node (lf 1035923583015338118) (lf 9297996768450533867548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241738821) (lf 105014769303564) (lf 6241738821) (lf 6241738821)) (node (lf 8255332403) (lf 103359462211596) (lf 8255332403) (lf 8255332403)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 89620398735384) (lf 1335431) (lf 1335431)) (node (lf 1053944579064422562) (lf 8265105201110486532124) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028331806791) (lf 7248535564) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980549875) (lf 990902974870536204) (lf 16980549875) (lf 16980549875))) (node (node (lf 1946263563) (lf 1008919579315667022) (lf 1946263563) (lf 1946263563)) (node (lf 103916265447603) (lf 1135030259721961512) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133398278219) (lf 122607895412792) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 7453376409769309945894) (lf 1056891) (lf 1056891))) (node (node (lf 7896026202252887867526) (lf 927820696129224720) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399583387) (lf 1008908579166224442) (lf 103916399583387) (lf 103916399583387)) (node (lf 843843) (lf 801715503818178568) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 891813888537444408) (lf 3522845) (lf 3522845))) (node (node (lf 1564833) (lf 1080973871933161496) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 8855446079352376918102) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 127550328307724) (lf 16846250187) (lf 16846250187)) (node (lf 3211609) (lf 7248478288) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13154451589) (lf 10939269160) (lf 13154451589) (lf 13154451589)) (node (lf 11142328850567594852366) (lf 98960341893160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7584096337) (lf 120959097602068) (lf 7584096337) (lf 7584096337)) (node (lf 16577650871) (lf 127550597431308) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 6641512492847125954576) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 109963242897460) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1044942872669577284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 6936804527508742930474) (lf 2056431) (lf 2056431))) (node (node (lf 101165808427144) (lf 8264843990133075312664) (lf 101165808427144) (lf 101165808427144)) (node (lf 68723570860085) (lf 1080981565829988416) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 6936723444023752441864) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 882808888305942588) (lf 3457325) (lf 3457325))) (node (node (lf 6509830173) (lf 1080947481506611224) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 107764958093380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 846770192460890124) (lf 7449731119) (lf 7449731119)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 98964100112436) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1008908577555300392) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 1004423674323501094) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332443) (lf 103359462211604) (lf 8255332443) (lf 8255332443))) (node (node (lf 87970662170760) (lf 819734300642836496) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136309) (lf 981883682867068980) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 1099000918181838922) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 990885383758381098) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286173) (lf 783709902341521432) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 1135020369217814606) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 8560117987306438590472) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 1044938474891575356) (lf 3522875) (lf 3522875))) (node (node (lf 1466531) (lf 8043591149838238384156) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 1004418174752014344) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242064) (lf 882806686598234124) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3195253))) (node (node (node (lf 7379382255801213173892) (lf 1135009371618508858) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8929061900174174208146) (lf 13422755880) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116164807) (lf 1004418177570586674) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 6789167522324991524902) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182836931262867980292) (lf 9297996761853464100880) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279021593) (lf 8265123229802647207990) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 122610311200856) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 990889780731117618) (lf 3260681) (lf 3260681))) (node (node (lf 990895282853224602) (lf 7896044216647034552344) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788228421268288241696) (lf 8043744299713359953998) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 74774039101448) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260743) (lf 1044942872938086468) (lf 3260743) (lf 3260743))) (node (node (lf 2751782921) (lf 1008892084880932892) (lf 2751782921) (lf 2751782921)) (node (lf 6241738765) (lf 107758515421196) (lf 6241738765) (lf 6241738765)) (node (lf 16443662547) (lf 103361341259788) (lf 16443662547) (lf 16443662547)) (lf 3506557)))) (node (node (node (node (lf 1597579) (lf 963877532842246168) (lf 1597579) (lf 1597579)) (node (lf 499755) (lf 981870488727535644) (lf 499755) (lf 499755)) (node (lf 131405532717199) (lf 122606955347988) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664461493) (lf 115454224498700) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237581) (lf 1008923975214694486) (lf 237581) (lf 237581)) (node (lf 103366442524850) (lf 810743598491795502) (lf 103366442524850) (lf 103366442524850)) (node (lf 121510733439179) (lf 1004418178241675324) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 91265371340838) (lf 1007727) (lf 1007727))) (node (node (lf 48929945329673) (lf 963849493148254224) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010609527555859234970) (lf 113263120072768) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 891787497707765768) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 990893079265935416) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 8043708241229526974488) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 9298239994716249522262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 828753594659684364) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440987) (lf 1099005860212703312) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617368583) (lf 123156241842216) (lf 2617368583) (lf 2617368583)) (node (lf 16040452267) (lf 1008905279020367912) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 134155384815636) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 93463857414164) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600842263877932630150) (lf 7895891089861657165840) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 1135006070465888308) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 122608834707526) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 846770194340085802) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 819738698689347608) (lf 6107144219) (lf 6107144219)) (node (lf 4362575925) (lf 119854821228608) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 8117315064743311228936) (lf 7852630117) (lf 7852630117)) (node (lf 3309875) (lf 8560199080687033729084) (lf 3309875) (lf 3309875))) (node (node (lf 4362346513) (lf 109961632088092) (lf 4362346513) (lf 4362346513)) (node (lf 128106595131529) (lf 74773166129160) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194287) (lf 93464394285068) (lf 16175194287) (lf 16175194287)) (lf 3178857))) (node (node (node (lf 9739988966106397196292) (lf 927841589735833654) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11289920815357093109778) (lf 113254932676648) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16443482309) (lf 91266713640998) (lf 16443482309) (lf 16443482309)) (node (lf 16980599003) (lf 120952453726228) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 963849490866176016) (lf 5570453523) (lf 5570453523)) (node (lf 31339772715033) (lf 1135006070466347060) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 127550328922192) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050865) (lf 828760193340211250) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 900818891721572376) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135011022429913244) (lf 117661166927958) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638257863) (lf 8560136001704948105224) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 909834882237677636) (lf 3440961) (lf 3440961))) (node (node (lf 1368103) (lf 819740898383806492) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1044909887320743944) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952553) (lf 101160975794188) (lf 17248952553) (lf 17248952553)) (lf 3375481))) (node (node (node (lf 900803498022609028) (lf 123156241842240) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4094074931) (lf 113257751363624) (lf 4094074931) (lf 4094074931)) (node (lf 999917328870719638) (lf 122607492759602) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067245789) (lf 828753596270444582) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838675991) (lf 79172890787856) (lf 5838675991) (lf 5838675991)) (node (lf 101717040857240) (lf 1080966172667019322) (lf 101717040857240) (lf 101717040857240)) (node (lf 106390194929471084095537184) (lf 14966161496) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408145) (lf 990889781804892210) (lf 3408145) (lf 3408145))) (node (node (lf 270359) (lf 109961363849240) (lf 270359) (lf 270359)) (node (lf 581699) (lf 8265123242996786741326) (lf 581699) (lf 581699)) (node (lf 132506789388489) (lf 74774039166984) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391821) (lf 1044943972449714246) (lf 3391821) (lf 3391821))) (node (node (lf 3825541129) (lf 927851484870721564) (lf 3825541129) (lf 3825541129)) (node (lf 5436383245) (lf 6375997452) (lf 5436383245) (lf 5436383245)) (node (lf 16846315731) (lf 107758045659148) (lf 16846315731) (lf 16846315731)) (lf 3408255))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 1008895936393117712) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 3959808043) (lf 109961632743452) (lf 3959808043) (lf 3959808043)) (node (lf 6241689613) (lf 6376062988) (lf 6241689613) (lf 6241689613)) (node (lf 68727597867123) (lf 108857020432396) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476787339) (lf 113263120769102) (lf 11476787339) (lf 11476787339)) (node (lf 3825639445) (lf 1135024762163740712) (lf 3825639445) (lf 3825639445)) (node (lf 53332287348761) (lf 1004411580903374904) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224522429) (lf 846767995316830246) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282175639) (lf 1080973871396290576) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 1080973874214862906) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564941984) (lf 127550597431391) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277077) (lf 8560136028093227171896) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 1080947480969347096) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 1008919574282502222) (lf 1663171) (lf 1663171)) (node (lf 131957033582792) (lf 101158828015628) (lf 131957033582792) (lf 131957033582792)) (node (lf 3277139) (lf 111057922883658) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630585349) (lf 89620666974236) (lf 4630585349) (lf 4630585349)) (node (lf 7315218445) (lf 1080949680529866780) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 122608700391444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 134148203872268) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 1008926176385433690) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855654) (lf 8265123225404600696878) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 891820484734795844) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 91266713583654) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210760) (lf 1080943083460100112) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 138551887888448) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1044909887320064008) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 1098979471933505592) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 8855401009271242670104) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 1080987063925211232) (lf 127008023060679) (lf 127008023060679)) (node (lf 1024109) (lf 91264834125836) (lf 1024109) (lf 1024109)) (node (lf 3408225) (lf 1098999263142838360) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134560903) (lf 927837191689322542) (lf 10134560903) (lf 10134560903)) (node (lf 16174669969) (lf 963870381587218472) (lf 16174669969) (lf 16174669969)) (node (lf 14698602707) (lf 882796792805621798) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950812216) (lf 97862440861716) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10035172900632860393480) (lf 6862891436130552741904) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 109963243356212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 1004423676470984774) (lf 6510321693) (lf 6510321693)) (node (lf 2105473) (lf 990885382684540970) (lf 2105473) (lf 2105473))) (node (node (lf 14698127515) (lf 963853888912687128) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 1135039055815114816) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 765686710691774472) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 103361341423676) (lf 3424567) (lf 3424567))) (node (node (lf 15100813469) (lf 85769960357916) (lf 15100813469) (lf 15100813469)) (node (lf 127556839309448) (lf 1004403881100640264) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040714415) (lf 828760191729549324) (lf 16040714415) (lf 16040714415)) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 1135007172595253302) (lf 110510650499207) (lf 110510650499207)) (node (lf 133602810945683) (lf 8053588008) (lf 133602810945683) (lf 133602810945683)) (node (lf 16376365252) (lf 105014769844266) (lf 16376365252) (lf 16376365252)) (node (lf 16846250171) (lf 7248478228) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 810727102059282448) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 100063611715638) (lf 66524816023605) (lf 66524816023605)) (node (lf 778331) (lf 115455096979538) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 8117414167024857743410) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 810731503863889944) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 1135026966287581274) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 7453376393276635529224) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 990899676335702084) (lf 3178821) (lf 3178821))) (node (node (lf 127005875364007) (lf 8264979100320919928860) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241787979) (lf 14965440524) (lf 6241787979) (lf 6241787979)) (node (lf 7852679219) (lf 882808885621522444) (lf 7852679219) (lf 7852679219)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 783715955561054232) (lf 1335429) (lf 1335429)) (node (lf 129204361715851) (lf 8855364982673246896156) (lf 129204361715851) (lf 129204361715851)) (node (lf 12249124504285802430476) (lf 127550328922124) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13724918087124272316468) (lf 1098987168514752524) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624500363) (lf 13423108216) (lf 13624500363) (lf 13624500363)) (node (lf 7852236853) (lf 1135026961187029032) (lf 7852236853) (lf 7852236853)) (node (lf 1549291054346977304) (lf 105015709204536) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153060609606779068) (lf 882796791798988838) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12282159239) (lf 8043708236831480463376) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 8265105217603160948794) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 74768132964360) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 8117450199120411656248) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 963880281621315608) (lf 1319067) (lf 1319067)) (node (lf 15369576645) (lf 8855419057754612645974) (lf 15369576645) (lf 15369576645)) (node (lf 7315742763) (lf 111055640625164) (lf 7315742763) (lf 7315742763)) (node (lf 3424599) (lf 115455969345616) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630683653) (lf 89620667170844) (lf 4630683653) (lf 4630683653)) (node (lf 7315365901) (lf 1008901980485435432) (lf 7315365901) (lf 7315365901)) (node (lf 62128917192783) (lf 115455096930324) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880247) (lf 7248478220) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 1135039058432458864) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 7896044232040197341236) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 107758515585092) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 801734197529428010) (lf 2105567) (lf 2105567))) (node (node (lf 101165808427158) (lf 702645109048705048) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723839311931) (lf 113257751363648) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 74774038609928) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 1098979471933669432) (lf 3326247) (lf 3326247))) (node (node (lf 2214830105) (lf 8855446045267516456984) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 122604673818632) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 91266713174028) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 1098999263142969436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 98966985769012) (lf 13355835527) (lf 13355835527)) (node (lf 16107552912) (lf 102258876825640) (lf 16107552912) (lf 16107552912)) (node (lf 14698569875) (lf 122606687223846) (lf 14698569875) (lf 14698569875)) (node (lf 8389615723) (lf 101160438923284) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035389081661512712200) (lf 8264843985735028801552) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35737953558581) (lf 8265105214304626065460) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218715) (lf 1099000917913403462) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 945849387484594218) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 83570937102360) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 1008919579651211342) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 1098981670956761148) (lf 3440955) (lf 3440955))) (node (node (lf 1008894837687255184) (lf 6862999529118679597084) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 50033081278475) (lf 1004411577682149384) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722695761) (lf 97861903990796) (lf 62129722695761) (lf 62129722695761)) (lf 3506545))) (node (node (node (lf 110511187370117) (lf 963872585778118714) (lf 110511187370117) (lf 110511187370117)) (node (lf 6863008549520194945170) (lf 119860189937704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 47834326425623) (lf 1004410480989077554) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366109) (lf 127550597431316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182728842672787832836) (lf 819734301314039824) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953443865) (lf 8043708257722201391158) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 122609640243282) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 1044932977064804402) (lf 3350935) (lf 3350935))) (node (node (lf 103364831715482) (lf 8264961083723387158552) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564847) (lf 131954818089072) (lf 1564847) (lf 1564847)) (node (lf 62129454243881) (lf 909801897425715208) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342661) (lf 990899676335767620) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981061849222) (lf 109961632284700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315480645) (lf 122607492284428) (lf 7315480645) (lf 7315480645)) (node (lf 7718199347) (lf 103359999082508) (lf 7718199347) (lf 7718199347)) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 107212584779800) (lf 1597575) (lf 1597575)) (node (lf 1053937981793255562) (lf 8855401011470265925660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644900102929465358) (lf 14966161420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576181) (lf 1044946171204288524) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946296333) (lf 1080977171206242382) (lf 1946296333) (lf 1946296333)) (node (lf 134702591025331) (lf 131949449314344) (lf 134702591025331) (lf 134702591025331)) (node (lf 104575551798932480008470554) (lf 1099000916973879352) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056879) (lf 891803991590617126) (lf 1056879) (lf 1056879))) (node (node (lf 1253401) (lf 8043744265628499492880) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 9298167921729048674362) (lf 138001394393259) (lf 138001394393259)) (node (lf 13060808272824844976194) (lf 828737101985054728) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3359007) (lf 909828285704781880) (lf 3359007) (lf 3359007))) (node (node (lf 1826977) (lf 109961364307992) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 1008923972329013334) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 7247921164) (lf 16846250155) (lf 16846250155)) (node (lf 3277145) (lf 134148203937872) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 13086752808) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 109963242799144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510223377) (lf 127550328922132) (lf 6510223377) (lf 6510223377)) (node (lf 1112522164304265398) (lf 1099005860212703244) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745222791) (lf 6715299469142098378768) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 963869282075672628) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 107759388057668) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 828755795293700138) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 702645112806801432) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 117655797940288) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 747672310303211528) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 891816085681651772) (lf 3359023) (lf 3359023))) (node (node (lf 2214797329) (lf 1134990677303558168) (lf 2214797329) (lf 2214797329)) (node (lf 128106595147973) (lf 122609640030271) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194347) (lf 882798990016725004) (lf 16175194347) (lf 16175194347)) (lf 3260771))) (node (node (node (lf 7305658333200028598407) (lf 837769597188259894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284441139) (lf 1080966172666970152) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832787653) (lf 1044926379995160614) (lf 14832787653) (lf 14832787653)) (node (lf 8255135803) (lf 103361341259796) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 79169132494864) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 8855446060660679245876) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 122609640030288) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 1044928579286925354) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237069845) (lf 783709906099617816) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100905971869) (lf 981902379933450326) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 828737105475076104) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 9003056046445689634876) (lf 3350935) (lf 3350935))) (node (node (lf 434217) (lf 8264952078723155656732) (lf 434217) (lf 434217)) (node (lf 129206509461643) (lf 74773166751752) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323209296) (lf 891813885987192844) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3277173))) (node (node (node (lf 900799099506311300) (lf 13423108160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061901273685835922) (lf 138551887888424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 122607492595762) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 8117333095634495160358) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182836931263069331460) (lf 109960826978320) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107974297) (lf 1008906380142968886) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555800657) (lf 127550328922200) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293449) (lf 1044932977064869938) (lf 3293449) (lf 3293449))) (node (node (lf 120958896808090) (lf 8264979098121896673304) (lf 120958896808090) (lf 120958896808090)) (node (lf 11806492703664705601568) (lf 8265105228598277226574) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282160193960349040680) (lf 1098953083654373384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293511) (lf 1098986069003436100) (lf 3293511) (lf 3293511))) (node (node (lf 7046766631) (lf 1080949679992602652) (lf 7046766631) (lf 7046766631)) (node (lf 7315480589) (lf 122608700391436) (lf 7315480589) (lf 7315480589)) (node (lf 16443662515) (lf 1098981670956531724) (lf 16443662515) (lf 16443662515)) (lf 3539325)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008895936929988632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352269) (lf 9298140883638609985564) (lf 352269) (lf 352269)) (node (lf 1071978770998051014) (lf 122607492284436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549813) (lf 5906235404) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973575) (lf 1008923977362178134) (lf 1140973575) (lf 1140973575)) (node (lf 134152768102578) (lf 109962840244270) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003542139091) (lf 122608163684412) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 1044926379995037734) (lf 1007711) (lf 1007711))) (node (node (lf 48932092846101) (lf 9298122862643030704144) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150620029098) (lf 119860189937728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 909801896485683208) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 1044936275599687736) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 8265069170114444247064) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 1135024762164019286) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 893035) (lf 846767993437601804) (lf 893035) (lf 893035)) (node (lf 3490139) (lf 134148204101712) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764852231) (lf 10939727912) (lf 4764852231) (lf 4764852231)) (node (lf 11745419407) (lf 1080962874132037672) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668972421186) (lf 1004396186532397094) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528305946681) (lf 93465736462356) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187857) (lf 8264825971336519286800) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 927851486481334324) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369947) (lf 945864779774967878) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 846770195682263082) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 837753097467265048) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 1080987063388209216) (lf 35738221977629) (lf 35738221977629)) (node (lf 893029) (lf 8560036922513145774088) (lf 893029) (lf 893029)) (node (lf 3326259) (lf 909830486070214716) (lf 3326259) (lf 3326259))) (node (node (lf 6509830161) (lf 963856087935942684) (lf 6509830161) (lf 6509830161)) (node (lf 127556839325892) (lf 122604673400840) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943823) (lf 990885382684229644) (lf 16040943823) (lf 16040943823)) (lf 3211625))) (node (node (node (lf 9740061023700435124228) (lf 963870386754863158) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816619602099) (lf 117653516058664) (lf 102816619602099) (lf 102816619602099)) (node (lf 134155184259268) (lf 122606687453222) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980598971) (lf 7248412692) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 1008885487810969616) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 837769590544482358) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353181) (lf 127558314950736) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 7748461271151486107698) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 7600869289869380583448) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198940) (lf 1135024767264325718) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638257831) (lf 846751503984590856) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 8117477227315245695044) (lf 3473729) (lf 3473729))) (node (node (lf 30239724216359) (lf 900819991501651996) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 74774039224328) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140753663541480) (lf 990893079265738764) (lf 140753663541480) (lf 140753663541480)) (lf 3408249))) (node (node (node (lf 1138699) (lf 131952334995520) (lf 1138699) (lf 1138699)) (node (lf 3557187605) (lf 981902372551442472) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568553951382) (lf 1099000916571226162) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245757) (lf 828753596807315494) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691175955) (lf 1134986279256588304) (lf 3691175955) (lf 3691175955)) (node (lf 101717040857240) (lf 102262634971194) (lf 101717040857240) (lf 101717040857240)) (node (lf 106390194929471084095471648) (lf 134155384815704) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457297) (lf 9003056040948131495986) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 927825091357048856) (lf 270351) (lf 270351)) (node (lf 614467) (lf 8855419053356566134862) (lf 614467) (lf 614467)) (node (lf 1080992019110461640) (lf 8560280116893024223240) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490125) (lf 1098987168515063878) (lf 3490125) (lf 3490125))) (node (node (lf 7046897705) (lf 963880281889751068) (lf 7046897705) (lf 7046897705)) (node (lf 7315628113) (lf 14965932044) (lf 7315628113) (lf 7315628113)) (node (lf 16846315699) (lf 990899676335603724) (lf 16846315699) (lf 16846315699)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p30235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ca22ac38908a907a60e881e887670e141d9448389e2120a240c4f1090111fe278847e85870db416142c786da0b1a13bc1d504ed09c60ea827084eb075413a421b83a6086a1dac38507690ec61c283b0875b0e141d643af870a0eba1efc38707bd0f861c383e088f713c423d447d89e211f225ac4ef096912c627784b0895f13bc25744b389de12ca7dec3871f79141627685048a0713b4281450989da1422292c3850a4941860e990609fdb13c47f6417983aa05e27f8c36d1fe13f8e0e88fe2a183049485fc7a90e1b1f8c3864aab81f2041c0848aab15a218ac15550bd820e04b285dc48715a142e6017838ca16f03d485ad04d071942ce06d8a4ca163151c2c090af8a46188a398c7e30e61421e084908702591e463d787908e8f1f8c3a350ad8e56096a855c14502dd42a601790a78c1e42961c6876d0fb1428e06c8a4ca14308ec0438216a13f1c243ec452580aa15a41da40b7816e02cc00f438d86f60e3200bc525002e07b284ec4e50db613f2283c4d90a0d25ae84e896b12860b64522496b85de25aa84ec97d15c20b7452d509b8212422284cc14f015606aa38ac7650e2941fe0e0907ea12f01c483450958cbe0c7a849c20d063d140627285009487157c2c249698b7216dc298493d86da041c16148378f521f863f187e0902f205c41b894105b624f241bc2f305c2290a40bc2f505be0bc44b4480d902e20341798836902f0bd41788816a123157c2c0508f84720852846c5310b021964804508b8d561acc3454a4d86f600bc079904d071925c65268970a0e341c44fc832b13d542262788631074e1202843c4f11f9641d43188480a10b072c0975083932e016c484508193120cac4bc48838dba402483985309083210444182ef104541fe27286db09fa404c7e3507d870e1664298432186d60c82573c1cb0a0d293657382ef05b22932573ca6705ba2b9a4b8c971129e0b5c4c4507ba0e641d283cc01300e541de13b801f041605341915075809207ba839c5670ac61b12838c33706862bfa837c65f0641402636e900892d725ac16b897ca0db0184835c7c30def1e8c37b5069839204ca833c2c9020e043c03c506583a2157c0f5432386d60c8a831c36b0cbe0c8a830c599011e086282fc6c90c1219d282ec5390af1416e2e285c10a61124623584908a171b8428550598912121c5b5495992b2048408e8d8692b3377408d8d9287db25641f68dff07de38ca1f6c95920b20fb4701505987e6256670c8e15080a37e2169c2d312b2416455482f31555416616c82e115752566169896712b20b6c4ad5057821211fa82ac3f507e23dca829c18f033204b23b6c7a30ed91c263d18708a0a317742ed86c4a09f0bd4307504d8ede1c2e3ab870aa0971484291866aa093146c28e866a9f9715a47e543778d9a0d8c0e0834506ed411e3678374a08b139436b843b09fd410e2f380d901e6096c820c7390e0540fe1c284f309e20ed281ec11d01e51ce63f48738a077072481cc0b101a940de0fe81f51cf504d62a1853f1eed04c60988191026940d6073845485530d9c15450338de61da2808c363202140c61c2804f01760ed2817c2af1f953e467b284051f2140b67b284091c3d40ae0a3814307b940a63ac87378ff61cda813c195034e0352812c7a70e231fc4388477b8ef61e0232cc65b0cb214c20f6c1d103d93f2e0e88fca9ebb3e147b5901b1eb93e167c283f107de38927c2cf85081238426b6c59507be0f6c00d86610a61358e6b18d7507de35b2811c5470b0140860c280caa03f197426b868ea03b04f424d501b87ee0fbc6fd442389e602ec21150198cc211342585017a02e3dac2038e24a02f10142058dfa9ecf38847cc84091ecd405627281c1202213fc809c7610f5b1ebc3d6501183820de2807c1c90259403632b813f0615402e1b58667201316dc362500789da136c28341798c02039c139417782ee063c0bc50058506036407a50038a76076a800c55700860e7a7ffc08b0a4e1494290821b0292007a7fec05f1fef1c8c379c7eb0de53c5e7fb8f169ff7197c3624ff98dba1a2a7fbcff71e493fd67fa8f249fef0fa478d4ff59bba100c78d4ff3838604ba375c6eb0fae18427f8c63502260b1a7f7c0db01e93fb631a811308fd3fae1c085e501b611127f4c0f51fcf1c94383c7c70e0d1c660c6879b0fe21c6203ec65d096101ee03e800900f53f96276850a9fc30e1c7f04fe38abe0ad402881ee9fc3166404783de9fbb199c18f472b8e721fa43e946939fba1caa211c5c708451a4634886a90d251cbe27984228ddf1bbc39747778f461dda7efc6a70bae1fe43bdc7fb0f911dc63f4877a8dcf1b9c3b84fdd8fd21ef27edc10903551e1e37587868f7f154c1ce46e98dd21efa39dc6eb0e751dce37487728e5b1fac3964fd98da2191a7ebc7e90e553f560678fd38f561bfe3e686fe82230434088801e9fa3043c085801e9f9f0414081801e9f9b19740a384b09f9701540f74fc98e961fec3f64fc786c60dda7e2c097018d3f0e7e182e7059e0b8c5264fc39f862b9c1688a669f870b541758a4285a73f0c16982ed05aa25a2169cfc315ce0b4c4c44fc385ce0b3c17289709f8306440cc81749f7f041c0994fbd8286051c1f04fbb96d210dc4834fb9886a10ac5a74fb78d621abc026805103553ed6012802d0056343a7d9c1c106e9) (ReplayFast.packedGroup 6 0x2acc5208437085223b456682470b7602c4212872f153a0e8c1d29061040e07b46a283ff080208c26a2c43711da2b1c85d896700e2137c6a281f51ced437e8238ad9064e27640da84c721da411c56c89d9098e290421b8ac711da437c8748966a24b18543455121a08e2b641938add1576070489084c521d5448e09f849aa2430d8456e904715b20c9c21b84c508522b1c4768acd038a42ec4b380712071447e0c981a10259447608382c8a237157c88b5119874614c288bc04903d9445636684c50b4e444e84984fea04340840b250d58dc24352888c5bd0bbd443e2af81eca1b743dc7e350d781fa049a867c6cf1f8d411e37e86e1219e434455d90cf0dfa1b8452089d903660c9c86a88ed0132141c0e5896721ae436c02d87610e021c4c82350cf8dfa1b848675047a08e031a886c1470965442e2b483b2a213071c28250fd8336035242ac13d0986194424d46fd8dfa1abc3638adb14820c9c42a8ad9086a1b8c87e8abb13b207048758ac71f8e12e43b0875f15aa16943d687cb1f9a14042e9844715a2121c4b3825300e208046ba5107896e141242aca4115b61bf436386df10aa44160e384db0a09406e3ab87f490ab2aec56e85a1064e21544ec84cb15561d6c3af87d70f9619ec33b869d0c9e193480d85d0a207259c81dc071207544060e181708bb30e8421286bb0901174e2ec86970ba543ee0da84fe955706cc87f46fd95b6290419386fd15b21b5c21a90fb15ba43f44ec8abb06c6070487985a521d61d743b0875f09721d1c3d687cb15aa14042ea85d909de3f340a384470b5e16c40ff81f715a22b3454e848706de02ec4b381c3155606aa87ec327036a131c87650fb886a1b5c19385a1098a43ec27f81c1157543ee3d387ab0fae1f2c87d46fd95b6290437e90fd21a2276287ec32721aa23b40d88099087243f437f875f157643fe36c8fc6a1fb421c067805b12cd1bf68618adb15ba16843658a41064e2764265908712ce06bc87c88ed013210e402d80cf0dfa1c043eb87cf21f719dc34e85d4a1f307347f250f78e021d8287ac4f1088e3f32868c4dd21a143ce36d8fc6a1e340940b250ef827a0592876cabb21d71b6c8728fc6a1d301c480790e78262041c17d50e5a02613fa871c5470b0943863e585d6a1bf0c9c85d8abb0db60bbc40050bb885210d45668adb016216ec2128abb074242ec83f50dd8ec61f4286dc4b70a0543660e68508a1af0bbc1b850d5839a141a869d0cb0a0143460e385088e1f1c3c3b050cfa1860d82866c4ff21971eb43e750c98abe41d2863c7870ed543163288498a17b172c1295099834204ca849c677211f1f5c3d3508783963f9283dc107025d41de0a38ad49fab06fc21b809b1faa13fa833c045008e06aa82ac5bb0849411e0c28164a07b0044039501d8a82429a80dc5370c1e15bc3e38516a02f070c0965015838642f2804c5bb0bbd40161d08480819b028c0664fc5899213f27d9c0e70c0209d27b3c7d70cf5220e0e888829adb075483b497183a2421a420c36d20cd205e0e8907a901b008c81e480186c640523ffd0171ecd1ff60d88fc48a0f13b428347fb89de42623fcc36f21251fc61fb90548fdf196c80447eb901a21023f4c1d1211d1f8e40b89708f9b0d8c82347bf89ce40723d7c37d0f7d1e8e1f4901a8f3f0e1c6b643d1805e40121bcc36306f108d61b4823486ff0dfc1e844ff89ca13fa1ccc37d07310e7e1be839e85570d9c155423786d208da156c36705590a9e1b382a686130d94184476586c63eca1bac36306e90dce1b1837286e30d8c1b844438702110a1cdc37d07350e761be839c887f0e0421f44418702110224bc4e7092d126e273849a882f13ac20b47178eca1c5a3b1c7650ec51d563b287548e931d943a4418d8f5e0632389c7af0e251dfe3d7877e8eaf1ebc3cf47018f5e1c02387c7af0e1d001e3ab80068e531d5c39446f98eae1be239fc7570e7d1e263d187888f971f343e547358f9a1cd23c7c7e30f1d1f5e3f887ee8f371fc43cd477d8fe21df23a6c7f10e991cce3f887328f6f1fec3db46ed8ff61bb23c6c7fb0f191e063fd87808e971fec3a547438ff61d0a3e3c7c70fad1e5e3e387968f2b1fac3ca47b38fd21eca372c7e90dc91e0e3f487828d4f200435347bb8ffa1a9a3dcc7ff0d4d1ede3fc86a68a2f1edc28b47b58f6a145a3d9c7b30a2d1c7e3dd85168e3b1ee428b418d8e3a063238dc71b03191c5e38f818c8ddb1c5c0c640078dda001a372c6e5000d0c2e1b2830a861b0d94186449989ce1262238c4e908e111ce2748472888b0e0422244fd89ca13f227cc4e509f113ee27284faa143074c850509d8382427284ac36b212901f6277807c8a1713b42854ae789da2b9a83ac1d120e9415e2789056a0fb074c83e506f86d641ba817c569205d41160df9044a0231b6c808502b870e40aa81ac6012069430e0e39006a01b0d94806500186fa400280cc4ef20313f761b58fdc9f9b135c7e6424586de0912213c4f3084d084e0e98212842f074c10b421583a608521c9c383072512b627784ac87c70e1c1f143dd870e0f721edc38707b510862798420883f13cc20f442589e61092162c36d05890b261b682c885970db4165432586d60c9218fc36b063d0c761b5831c83df07440f741eb83a207aa0f8c1d103e108660e9821884df0754137427383aa)) (q (ReplayFast.packedGroup 6 0x47d61b791f4a4230dac1b6920f81ce180413b520d877a482e0198392a41319b41af5207a13e03ca827c5e701b2481c12d873d0e721c243e9904f01e5481e16e82df01e6427c30752058bee09c2901c9d1139e0cbc4ed52018c761bf27f3c0f31fce400a8ffc55300760e7a8fec02d01e63f9c0ed505d8aa641728fdc031239947e62f780dd0885316e08f80f297d3316c1168be8a3ef179c30751f58bbe092a0cac1a3032a04b28f9c36d06de01240f451cf8912473a8f8c3650ca61eda86fc1bd21bd47be3b186a6a29f17fc8a746778ca619da8f6ce4f05223c8a8f5c099036205928f4c6e121b1479e30a861b20b547963558480a3c7066425a45178f0e145a8f0c1090259477e01281fd0a860a247fbc0611fee076a8eec1510cd212c28b9c6cd22e5476e05580ad003d47660a1814123af01ac032801e827343dc1bc4095812a04e40b251d58276194c18551d38c660b2a8e8c1bf0862458a155c62b02020aaa8e7c0fd0c4e11c28e6c5450719472e847867a8fef0cec3fb51c98916121c5cf51c79fa2007c13082c6a38b18a41708644a387355c08e8e5096a72dbc2178b52a383122c242847b131d46fe0da813d097a43c687884fca37b0b8407d8629055546ee7e58426a37316942d38ba8a36f46dc796863f1f6146de31d86431e5d46d64c991b3a0b22d628d8c5a30cf542fe0dd90bea227194488951afa35a2d74245898ea35b12142438996a357189c3234f5f87da1fc47af84091f11038607280e1035546a622784e0943f131426384b9143d469e223847aa34b1b4c0dd848b217d468e0a2835102dd46860dc83410d9e0b941ba519fa33e24942148914a33f10dc2168b86a33b1b3c32884bf2271466e1b5814503553aee05c85bb1d7546660a28322a177085c2df90baa32f171c05d8424a32b0cac1038d44a3270c348c8c74d0eb508d68148234a1e70704879518f8cae448a480c429086e24028abc14520dd16263db91568b0f161c28c8588a04306c4380871320413f4e7e980ca8e371c6c065518d888e11fa8c5c03903c546260d082caa30f165c10c5185836a10d48a051838ca219da8c0c4c50996288a8bfc14102e145ee0898480a2f30424240517389fa423c33a51138d9a444a8b8c4470d6612c289ec7a509fd3a260a581aa82c71c4c0b14add8d521ab456cc4b315ab066c39747158e2a05923fbc13b0ca61fdc0b24abb8ca21efc80d867693b3066c25948ed888e3fb237fc6e90ed11bf637f88ed0dfa05da4b3c1c7227923b637f896711da27624b3c6ff12ce276626f8adc92cf2aec37f84b70d9e169c4b38ad9038244e432884d515a9259e26d86fe91db0d1455d46ff91da259c8b98abb13b2131c37f4ac79ab607d4744496792ce45e425b8abb13b21bfe56383430dfd440e386875d06f1259e4b38adca17716643974adb8aca0eca4b3c9d915760d1c4b34acd839a142a37fc8ed0dfe10a456690bb2205259e37e85a7200d23b68b8917b11da45fc56d86dd12ce140c56c517f8dfe10ec56c917d8dbe140a8bdd17111da1bfc21b917989b22b628b8c8ed1576276437e8add068e45c404c84cb1be145de3708502a2e3259c56c89d9157606cc86787610e260d1c25b809902ca04f42668ad4a2df357c0fa8e8ca00f02746fa4967886e1bfe8b886fd02ee45dc37f9171038a2b744b38ad922de401c56d516f95ba2aec1a286fd22dd259e55d91710382259a8bbc4df22e3276404e9170a2eb07348a3517395b243ae0e68504a0c71e3c3d44ebb874a1092559c2211d752a7636e868e8dff1bf48b98abb02ee45cc8ba90d115b21b6c47681bf0dfa12dc26b90eb09fe0cac3d5809b15661bfc83181450cbe0c8c0658a9d041a082c05183e108462b328bacadd15760d1447686fd013637b26b9cd7303ee34da8b9c8ed13b2025c8b8c6fd15760d0c6f6516f8b463d1a8b6c79b0f4d45ae0e390078dc2401a8b4c7570935459e7e3816522cb1c4c3b051638146032a8b0c15b1ca944b6896838ca2bf1e343d28500a2bb05040b745fb8bf618da8adc1410286007a093c0fb024d45660d582bb04891c6e37f871a8ef71dec20b51578f921752831c1bf0dfa028406586fb0dfe1cdc3d584ff0d2e1b3411a8add040a081c559814520c5455635586b30d1d44ce36783452265454e3c0841692cf1b6c4b351518c5a1b128a7c5fb0d8945362da823492cf0d141bb896721d5452e2bc90778dd21c8a4b3c96715a31d843d6850092cf1bf425b8fc120ee12ec0c781c315aa259c2438ad12293111c25886b308fd41de37e84b7097641dc0ba51478dbe141a8a2c13b065a0592867c347219d450e35d8244a283132436684fea1db0d1c876513f8276194c186513d8dc214227edc4f11fb544ee36791399f8e44de33b91358fae1d6a899c1bd0136437a868c6df21a144c60e090eaa1a7434c2ea50bf8a0242fc09350478db2411a897c18521bd44b6394876ea2571cdc37d51298cae0f2c24d512786ea1c3c09351219fa20b22876c1b3099210ec87550e9820e0b1a86fcfc721ee032a823caab1f9b43742ea47f78cee1c5638a87f69cef08b46dd4d45827e195c1864a419b7a08b476946fd8dfa44848238ad9064e437c1aa8abb0db6070487987610f5a29048758501096e12e456a84ef1f9a051c2238ad1090e44044b34a41838243cc3ad8733158e) (ReplayFast.packedGroup 6 0x331c31d850d0a26183c3ec87091982036c9094c9b8ade00a42a985550a9e429c5f3811d1936119496792b7189642a60249258904718ec28685131045429e27884ef071240d45f38c9b8aa615542b78cc70c761434289860f0fa61ce42a7811d259e326c83c92b7189631c483a80d92515326e31d850d0a2642a22b7c5530aaa1434289854f09e213bc2b78cc1071240d422d85f5257641e422a802f01ae004c1c68a4d207e1d9c08e8c4b179e31c439c90a68adf326c2b78117251e1bf22b7c56f25aa4b4a96bc6f30e094b4e2aa8553259e1434012820103b61c9c38486f700c2001496952d58052154c2aa85130a9e4adc6259075009249641528c7101ba096c39e870925a72f9c909c02d01e5326e2b780290aa6155428685130a9e0a5c14d92bb005a036c64d80f30e061c1c39c872503b6080496792b7189631c4853d28b20e9326e08e92cf256e326c11492868adf00a42a985550a1a144c27684f109e641e495d80db005e29341c687670ede1e0c385844301ea121c244856f0536187c5d5834f19361494622456f8d821abc276856d242615bc853521389da28f2853c5df15ad00a60148be6904700c485340298aaa154c6218cc50c860694278819709de13cc08f812f104600a406d80d9198240d4903cc710a4a3102014c1a5032e04bc2a98555198a310c08f864309da26c427789ad0a1a144c52690790972304422e9287198e00a49039212998313c42798c510a4a3302968d03f006e0182967c4f109e62f3c2928bc2a403154c2aa92011989321e15782fa988713c42798c870a4a310a943c4f109e64a1a966cfd70de14b2e0fb820117854296308803121493fde01c8ff6a51f13b4278896192c24a3c4b14961890a122c4b052c9855e09c25f3cc3b17cd4b1e618928d183d1c3e092870f06e916762ce8574a58b15542a98cc4a58717943074c3b9876100c61652c188260e7295fc555007207ec0f04cdf89e213cc01d803919bd4af60e086db06f2404c84e52bb89e213cc2aa855318361494614513f940e12f45b5507989e213cc2aa8553195331242928ca8998b13c42798c530a4a3312684c04900f1337e62f85251999331e27884f318c214946674b7b89e213bc2798b9107962dea608c4f109e615542a98c550a4a331a3d0c00d20f10e76021855707391e7666f8c110806342238bc48b16f517b641b8648807b179c385854106f60a0c1e880d90c22183c0d7813d0bda097412d84c309320cec07d879d0f421d1c3aa8717237a00f489f522989da13c4277848924514ae6025903ea56f13c4279804b07720eba95ac4f109de13cc1ee83db00324ace2948454a56313bc27992af811e16641f152ad8bee09d2955c66d09c12d4e5a98b6a814f10d44d040a5814a029c37252a9a26a19ca953c30f06b54a9627884ef25194a8e06c85e70a8600b484fc0f3213e184294ec68f05361a2a8a6c0a922994a6e30f868aa53313c4279929b25322de494e84311235413682680eea5431e543b44235815216d411a529f89da13c4279929f123210a4486529f886e13b427884f3085a2dda94ec4f10352065c06a807116b54a660d484f1032e13cc217843b16964a64486529b835213b4278819709e62ddc5ca843316b2246494cc07101a94a5e36c8372a1c343843af51b389da13c424591b2a52b0efc03c52938f8e1f02948c2af05f14a3e2448acea51b0e2481a528b854a096a944c29103b54a1e5fc852517d54a1602583aea5071b3433d512f899644ba8b3c07104a544be21c809903621b2c1a3912f22cd4a063348151064549fe1a3833b12e544e63678651227117b62f6865304b949f624584c50c8e20dc27e510b80aa442a87ec35320dd3fee36e8ffaa08303642f3828301e6410412e4925831e43f248ec92512391e26384878901e61224221527b8086078293cc55f24b149de11c81eca4eb1d341854d47843e351a939c55d076149c62948218a4df0c3c830526d8f121cf2935c6bb0bbd49a631d848ca4cf182c2d08574a4cb085c29081eca4c716641f052618472085a92fc30f04e949762a9925b80760e7292cc2af03dd462e2aa918aa4af154c2bc5255855e09ca929c61d0d19346e1d683b500960f1a5f9c02b004a346a396c72d0e452fb65f98c1304420fbc5f652518daa0dd439f8646a49f0db417d524d8a86179c0ed825b0e721c82925c1b322cd492606e85ef08891f9e08e80608e7f1d8c3f3471f84ba1cfc38f52478daa191c922c7e70ec60de2042c6d506f100f6042803d000d490e30f835ea4831b9438150c7871a431c22151f58aa600ec2bb805f08660e725f4c6c30d622fa48fa523f8aa6173c2bb4bfb80be41ac2bb4bed97da48bc5fd523d8aa615da91dc0db01e548e6013838d2066017a375c6eb0ee948de2e58576a46b00ec0305233805a046c0fe8ff6a46314a4311512d806244b40ed522f86d60dbc916c599011e086a90fd0770aed2fa690f8be8a45700241c9522989162e32910c53705064882913c7870ee9452e29d914b200548964d684b91361488e36d84b910012496244848b1231247648e88c3090e249245bc8b705b622e27f3c0d904fe3f9a910c5e7242524064808b4f085a241290fc36d06de419290ec02d050e046c7f3521b8242018290cc5530731485e02583b2a42b1a241af52138c76183a904c1552411))) (q (q (ReplayFast.packedGroup 6 0xa4e12b8292977316fc2984bb78d6a1cba400c6db10012ece04684a507c1263e35686b50d151c6e0e487fb23ae1c662778e888cab12fc3289183233a1fd40bd91688c8304f40da81648c7306cc8a245e985b60b644d8458f8da646aa24bc7b10ec640421cbc5e704b5010636981bb22be473a01fc03f0082302422e8cf5081633f2020c03f0082046622e80eb981a34142018cda8083304427684f1032e067c27784b7008211ac0b880eb098e13045c640eb89da13c42778a1309722852020c03f08b6300c2008cd6807f2f9c5f5853918220f9c1ca856d005e0e343b7870b0e5200fc24b83bf00824a942fb811901ae036c1cb80eb200607fc64682af08df0a5c13941198a7200bc1c687690dd20f9c6088395149a09e408c81d720b9046695281a509da065c35e846e808330441ca856d092e0efc01f8beb0a7200bc1c6876b0f2e1dbc38587670232293408c8c1104fe0104639411981ae0464236404197661e0c373837d005213c427184ef01de163c63a846b09220e641cf848f16ae110c31c80a5008213dc32a86408b1f116463d815b17dd125e01f8beb0a72125c1e18c76892f00fc1f38beb0a724a9467480db149a09e41438c87192111be643812f2382264a236c0db01b231d21e1c0d90b1d0e5e07b80ef04f2035c06c811918ea17dc1398287055e323208cc4f109de024e2fa8454807f0f9c0498c11072a13c4277856d022e00fc2fa8455001a012494a403f97d614e4017838d0ed21ba401f8119022e00a42ba857705ea324428b8c090452327a08cc03f19b2173c67e403f97d6304401f846b18060ff466b403f872e2fac608839509da13c42b6803f077e2d6201fc539005e0e343b486e902321d9c373802907320e7c01f84f109de15b424585750b5e10bc36b84ff0f4a1e0420b83c307962d5a1e1c395077d0e5e25b846081272fac6088539005e0e343b787290e160e542b683c301260e5c25b846109e213bc1c4903508da2f6463b827f0add11b627785f509e2115406b8389206a13b408f811d178e2f1413f80f502ba41645e4829b15810e5e049839708b233d408e8bda872f024c0cb81a5025a30441ca856d07862fac29c802f071a1da4374876f0df21d9c3c186e709da13c4236811d17aa11ac06d839716b111b6373802f0a7230445ec820123ea33621cbc1bb072a00a427186bd23820474243857517aa2ebc1cc84430b5e10bc36b85e90bd61edc89e4093832e06940968c11072a15b41e18beb0a7200bc1c6876f0df21c2c3b384ed09e213bc279898f132226344c98bf71876024c06d91ad19d1024e1cb837d09c603bc05286e5036a04f41e7846d17722f64674805d08de10c4049871a88db138c236846b176e1c6424b4c3b832e069409684ed132613c44c78459235a33d25fbc4f109de12dc25e846101de17d406b845497d72fdc1168cb8976317dc3114b7b805a3fa40ed4b5d84720c3c88b852104291e368d5878d0fb91ee614381da8ddb1b4c8df451785360c0a1f3cc5307ce145c6248b5d17cd145e5f380310a720f9c6088bb106fa00a427684f109c613cc1c687670ede1dac3b486e70f061c2c3e387970dd22dec62a8c3b0a2e3144235844308822d2c5ac839f0bd21954052804117d6190607784910c8204f40da818d0dda1ee43d2841509fd145e27884ef071240d422c8516987713c427780db01b231449468c4097d70f9c01484ed09e213cc8d9857517d62d2c5ac842f189d2fae276905896f70f9c27684f109de2dec5ab84b916b12dee608853907ce13b427884ef08d631441c490351882036482c858f84fe29321f3cc11072a15b41f383be8a2f31049108c6087cf145c6268c1107ce163c62a43e78a2e0f9c626458f88ba331422b907916f5145e608837d072a00a42b692b1187e2fac61d8cc118be14d42c783bf08ba115c6308c5101b611ac2f2851708852d7627684f1032e067c2778b5d18aa2fac0b8815b13fe280c5008485227d2d7660884f108ba33145ae845720f311ac62843e787ce313a81fc0d90bce42b49104cc598c218ec6294cc198be31542058bea995310ac53c4c1198222f9a64dc4f109e632a2608cc111989316e100853b050e4874002923298233044967811d0402065c0d2812d09da13c44a58c45928e12144a74c11a50e30441168ccc982313cc2788525256e312462783fd250d020606d8c5a8053153c2aa855301024b3c95c8be70aaa154c04092cf0052153c625827f050e326c8548c4281030804040482388aa1192040c5550aa6020464d80290a2b09fc5f34081a58a016401482790aa615542a781a509da13c40cb84ef09e615b40408c43026604844118643132e331c2fb85150a4a0f0c22e9225182114560d286bd18960b2481f801304e5020696280590aa615540d2819717ce04740968081198e18ec4a7408197ce00a42fb828d0aaa154c9528cc117ce036c962811d004600a413c85150a9e13c427990790a4a40fc9688c45006e004c37892870dca09d4040830f187d41e662582af04e6004c92c4c9b89e213cc9034823851200a62a98555005233123ecc0331a1115be10081da8053154c2aa856f198e00a4411907880532f9c64d85530aaa15bc663863b240200a42a787d9214e115c27789ad09da26c425c8c10a14f06940cb812d05ee4adc83a8c4a8fb3326c2a985550ade) (ReplayFast.packedGroup 6 0x22d29b9d16526e14d5e12f9357064122de9b988b705e60b84477537391fa230c16c88f0a64b1aec9928bb8923b045c48e52ed9f661182892c6b50d5a449293ec6b50d7649f2495c92f05b624aa968c6c916853bee36186c101be4bb2735ce6b04fe3bea8dac08b23694276968909d103d4dc636a8374973727d457d833b1685269e5cd9371134e26ba9b8c48b09122e524d3c485134d4dbe2b083b4a2271684889536d88562832945c6d525153a5e01d80391d2d4dae5918b6f05e626529b4c1c1036a06ec49751b58b26086a5a3cd05235d2bf62b083ac8b9314642e449f7968e27dc19d8afca35f46bc8da531ba63a4c6a9b3c329067e0d044f65365930a06bc4fa470f81fa1c3a9a9c5f726a52a8e2428aa282d30cfc99d916502d12d2e242842916952cb6596843508562caa2e4c51b0b912c4e09e813b1625263e30d898e8a5b1ad435d852d0c06114400f53638b220f7a9b0c6d50f3718a43cd48db886e10a446d535f81c60c44137535d8b26085a90ed16924394d6e04581aaa6b32dbc2428b5aa1fb097c87e935783320b1a9aac3890706117a9a9c60108c913ee4f78b2109f62c7a900d20116414d460898601059500762db8215042e0d4c045801ca69f066c192534d85e6122c263909ca3d3136c8f444dd89ba47a2877c09d21dd4d2e00883b0a693164c10a53478f221d82990c4d526414d1630b8602a687187c34653418b82171435d83890c02416c0e882caa67f346c1df533d84c64cd22c1c5590b054cee0d9833f06e91e6e27590a90cae1e6a99cc2e50df94cde269901891071b0c35a86c10d7625a444181d303aa4cba99ac2c7058a043c0f651ef8ca647ba999c14d042d4cbe99782caa3df189c8f75331889211fa00ec5b70d6a0c8419181d504ca085c00e8968a65f0664192532d828a0d4412f8320a3e7187c8f9532b83a2075416253298d6a1ab41ab868c8f371e6c3dd53278ab21602992c3a1262d2ee62e18bb8a6474c742985321889a31ea387c1b90e1d4c7e35a86bb08921864301470f81da0cfc387531d87120e1423d460183aa0e243008530a3830b6c8e0531b8222120298cc44920ad4c5e224847aa62b11247f653138396142a27cc6cd09f14c460da88c88ecb070419f876489f3131427c46418212463227dc1b509f61e9c04e87110c814bd60438216a4fb12d40cc8482a24f03f4893520188522c728b9c2f32401443604e92f496f7036c5bd469b8d92131424581bb22e61a6c93e44d789ae4432987c30f04294c3608982caa6171b4c54b5309890e2a12983c277053d4a0e3eb9282a60b063c2585277a4ee2da2981c4c9068e4272980c25f21f94bfe12f90fd03320b2a97ec0fb19891d962638764a1cb1b6c3b2d0e50ec92e9e5c58429174d4bee3138472a5f31b5c28052f78f9a44d48c152f581da059a979c553229541ae01d906b24794bc61c792ef8c421532976c0e303553d9e7b3875aa5d700c40158e02a5d3044c16452e7804a00ac69452e586aa1a3a93dc55724f54b8e0c88fe4a50f038c94352e183664b7e1a387cca5bb1e6c3ad52db827a1c548c152d9861e0a7a0b3c16702f605a2929c6b50d5a494a847c4591fd940d62649035211e44a296ad28f00aa171c62a4b9b974e26d42438b9aa5a70c3c1af52d18daa449a470c8e111b64b3621788dea58b0bd44c352bb80a207ba525c94d14ca0b64525525f8532497a893c1b9224d4ac67d982ca967f253454b848915052cb659f842916594a560a88324a51f01540f649238aaa4afc34985769227244c2148922a5170dd439f8648a3e71ad435691f2a50f0c4413a527789162dba8faca9123ea2992926c6f100bd1bb624586eca483002c0088078a47f012402382caa4671b4c0dd848b0a01435e24490d6a43b04a4240520d838247d2903c315043148060dc9200a18343042805201891647d284ed09d20261d928fac6db15a21d92835d06b00bd47ce26c868aa3ab18f47d651cb81c211522f6c5ed0a0147063148648a37f0eec0259272a36720dc28051b1a48203d28d6c0df04e5462e966805ea30b07140b7517b8b4e2a628b4c04b0761457e2f380d904b94516534834f1375450606c8396a09f004410b4141828203a232ac6cf0ca90a2e145904e8a7314e4896513d85024932889c4bb22253f9e0168fe6a2531b2c8d850cf85ee41ea40bd1f3102d410e1419042987f038c61f4641897a19022b7c53b0add010624280408f7300b43dc503f850640fa7fdc36b1ff542b629a923ea15304fc89450a786862aaa83cc1fb23152fce0188bf2a0bb0cec8ea50598366433a81ac1b522811fe633387f88ecb1b6c3b24c59816241521f3c3e718b13fa60ea81d31dff0d6c744c361028a0c92738c5410719392624e83e09a0b18d48bd4cf58ab2156c3624ce98abe49da66dc5492419330626a8cc0998b18a4154496789a2259a660c44718f532e636b85a12396461264fcb61120610c45a64c7b828e12c2639c6bb0d6a180c4b44c5f833206440b84c558ac20ec2629c04f035502b60e280ad0355313e1168d74989b15540f04c4998923bfc1488e4898930a0413f8e70987f067c0ce8c3ba29e09d2606c4f3016206aa092c1b9024920760e883850ad2196240dc81b103a14c22c7c4850b1d228e451848711552fde0e081b913612f6e194832d13ad274e194832d13a5)) (q (ReplayFast.packedGroup 6 0x16f42dc8279017e0c8c30b82c90fc634cc9dd8e7f1e4a494c6a946178d764b542b18d0521fa46bc9a484fb94823b4a191d29b2746176c2dc85bd078a4a3c9c4801720d202fc35a86ad26861aec16487e30b7a09e41a9868926923b6200bd389201e4e8c18093610b7a4ccc94e84b7059a2b342dd85b90d861ad436085a9271224944f2832303a2077496a93c5002e185c68280ad064e46bc9b284d3139a27ac90084fa93d702744f549cd939a27ba9b0d3a30bb616f42dc9389078a4a3c4f2c9e506013b2e17889b093fb39dc76549cda0fe0dc450689cd0eb202a49c949e58d6a1ab435d939705960a5434649df86c6277c4fe8a0714024d844f253bf839a40e2754d3d505ae0bc457b4d3d9a7a08040fa8ea8a72f4ed418045638ac607aa984d3971681433636b90cd0ba9291652d8a7505b6291297fca5b14ea0bcc4a14c45988a411e24593089aff4f449cc4b3f859a16a435d830126ca4bfc6828d7f167e4fd453189c3277e411a9fac8011282122c5334d7f9afe4efc9c892bd14c94fce83f8a92a5371ad4356929a9cef088473b53f194b6200453853eb8452370a9edc53b00763ff29dac29705954e8e9f593a3017e1aec9dc93ed27b609e49da8d3727e208b468b53f1a4a6100c6ce53b584f24ed468953ef9bc63c841fe8f12a7d74fac9f6c23d049535069f681fd03e635029f6cd5703ea3a0a9f5d3a327724e9c35d93daa74f378c10f8eb89af735ec0fb8d3aa6671ad4356859326920d4c9d39332a7d34ecc689c22d1a254ece11681f527654f9e75081f51ae94f9610f8e78a76b08b49da53e394f610a45484ed39da6087c7174e1388060fa470953e188562e1a9d1d3b90d764e8c7dc53d9a7b23aac0fa8d80a7b308040fb8d40a7474e2414a824b059602bc9ec8300a71f4e3c9d153df868627129eeca630686270a9edd38904960b2405787e327b3072406a53d794b60d0c4de50ffa7a243fa9eacb4105be2b929e9ca6314920b6c54951f5838206d44dd4d7f9afe47d29e8d0dd27293af66f7821f1d7935fe6bf9391138535fe9c8904714c534f669e81f71afd4f3e0fa8daca31700e48c54ed99db2345c10f8d429db33b649d88e74a79b34440fb8d269db314ec2a18e37043e3b62740ce8106014f2e1518e81855e0a826aac45d0d1d34fe29d8fb09a673a0469981ff03e634fa699cd331aa93a060fe820103ea3a029e4cd6307ca0fec6b853c78a7614fc2a28f74a78b158c0f653c38b8e092a9e0c563048207b2699c1f71a6539d674182211ce94ec60fa93b0a75f179c308482389a6208a745c2c90fc535762f286109a6b3a2c6ae81f71a693a2e0fa82011d15494e0fa93ae939706cc4e582f105ae2bb230bc6b50d5a1a34929861712d13ee635a8fb8a77f298c4e1832d14a94ef653a8a71090a29b269bd3bd03fa34da9dece7d03ea3542537c301052a4c323cdca75145a296c5358a51148a29bc36a83690f3535ce9db8d729a6f07cc69b4b5188522d429ddca7514e2122c4a153b98482092a9dbc20103ea3a7a689c2211a2525b616d896ca76b4ebc9d9c2211b353b5e10f8ed69a8f351c69453b180723ff2520c22114814ebe01c93ad8a7e3ff60128ffd03b54de60ea9378a75700ec01c8da2a75300bc80e53a7852e1a329d2c53f03b5018e0128062a7474e8c4fa49eb93d6272a9d0c61d0a994e169d089ef066e2be29b2d38526c94a7635a86ad2539438636c90e115554e8e19b8afaa7430d0c19589e495c70b84571539f9e424da66f183eb1e310c8e1a9832293c33d341168dee925724ac4f050d38dae434a9b2d36926c94e761168df29d7f37d410f8ebea73738947a382231d954c8e35690f892570bcc49550d3886a16948694fb98d5a4d0a581cfb916d118e65018639160925be21a88008bd317a499182f312dd27ae0dc81b31261272e1b887610eb21c4c4f5874b0daa272c9258639027a2c0a9a2c6b50d764d129ccc6d906f14e5e599848913094e5636c85d4a197432c2e94ad195a240429c9c737046d4e4636b90d2a0270704280c6db0a02404c879538f86860cac4f3538d8db217429c5c6d90ba2437487f5333a12a4ccc83753898322068406a5195960a2d848ca8aa4939728044f2919513954e1e501848b12614e169b481b9036624d258bcb17065e0d1c4f34b17962e0cb451250a981ce119277dc651027a130c24c49e193c20b6449b4b139df609da508c1b9036624da4f5c7570e262c4c50889eb21522872589cb1302c94cee8c684e0a64717a457b51b5886a2e9a58dcb1b065e0d1c4f54b1b94560cb458d4f6786823d9c99d51b3a6324c8a47fc6d3090a46cc2c74755a4ea23fa3a2c7451989086e36186c10b26086c8da808703551d261b2862905aa095c35387490eaa4dfe662818383060c2a7afc4d30d151fc60a3910087db0fb47af87f10816101c7b14f6789963d9a3fbc0990fed078e02181e29f8b1b242458fc48e1f12243875275a6fe232419d88f28e8b49d43a248c786660cd44fd4329867e0ca446353838e161f12968c6d525a14e0698d91ae82d303b40b4537f865e0d1c463537d885a2e127cbc28d1cc13c8e78f863b1e453c6e78d8f970c7a3e4a9bdc1c10a014de677d801e8ecb1b6c3b245ed8da6189c24285eca6ef133c3455375a6ea4ddc47e82ed11714dde17282e711854dd637e88e705e6) (ReplayFast.packedGroup 6 0x4ff61fe83fb18294a86950848ca7f30a449d2443f8bca139c274843e98db31b48178c469a1713a4272811d091e4fe43c187929833342c2018c18a43313ac2749218a7f707fc3dc53f989ce13a406d8440a7ef1b84804425b8bde096a831d2f920c611ca9fac6d709fd43960e090e4a45b4d24916872ea4c7023c93153d580aa4f529f7c1cb0a094fb61ab8690a7c71b842dd8509032610929eac56907614f463188480a7870e2422580b6a30f0c5c8c353b98a42146c2c24271a29e09c29d1c13d23d54e8626584bf142517e62fe85f90d894e5e2af81ee9f933f2418653938be617c436243978bce03741cb926d08854d1632f8324a6830d147e3533d80b2016c09689a4992306f41958fc6991f324464781aaa6671a7433946498c4e122432452fb89b2140a802c3a1200a49160d08424a1c703f424492fa8b1f1b4c17392450b1d3c9e1d091968baf1a842eb4c6385e640425f6c5bb0dba177c0588c5926623c9c2dd872f09e61b742ae921717da438c6314c6780360f82631c1c52666318c0b88c670d154cce8c2868d18cf196c7de4c638d0205ac362847903552fb666d922f17da4ccc631840318cd4cce10f8beca66302c40e280d4a65316142ef4f27816231642dd86dd038a177c1dd80d49dc33b841408f26a6430d448cc531b8aca1b1298cd05302e14c5e0e88244a5fb450c165409388ce024c230404f809e0eba974c1bd1f8d4b4609c80caa1b706f486d80c695934b4455a834515914b4619e834b164d4ac603b80450096109294ec21904894a3e1d9804f0e5d48760258076a3e716541ed5159890224723a2c17d02f61d120c1c75d0eb21d1c3a581830551455e35a86a90bbd42362bd857d0cb13f360898d051fda1e6c9584fb989be3d8e30f86909737041c1814235846a43ca01fc03f0f3903de36c8fcd06e503c60e4812e800703dc00180f094530cbc5144b17962e2e6a7aeca950986270a78fc109025d3c5e011838c9da71b4c9684e718c5a4cc26ecc2e125f9346e31693168a0f072c2834b3f804e39c22b7c0250add2c4e330932089af197426b4aed8c5a4c62522c63525d11e6e2b4928e8f130d548ab461d81b61e2200ec36f22b1005e57680170f3629140e4907b003a034430e920a95db005c522806500d61e6c00e86bb27822104570c82318e529163cd801d002e1aec92092d5148a00cc03c80490096210498d87e3167e3fd2522c017003a49044ef93631d7d277e2e385bb0495208e522882305be0bc4570482395da0b5c592461d8a3a1874151829f06a62c4a3f5c1ff03e63a9200ec0170fd60ef41c1879b00ce01c435d801d0fc64cac9e082c504c6208c97889689047092c97889de803b1fac00b879b0d5a43e403883bd0d6a1ab441185bb0b7a4bc430f868b09a64d8400e939f13fa29be20183e91bb1208e1dc83bd0d6a1ab435d824b27da171c30f868b08ae134c23d93611e2e29bc4d347eb8d761e6c00b80711da61f8c99587eb00ce1b0c3608d1b0ab23c7c00b879b00e23b4c3f180670fd6346c1dd8d0500da1aec99591c700321ab435a851d0c3a208c3454d1b8d764e8468d92e91fe23fb408993c504c64d0278fd327211a16f499e4d1b8d764cac1df93a10ac2346c2e3933d17713b4e3cd8c729d7f3d743d1cf6307f61e8a73ecf1f03ee39f2639d3ef16972d2c1fd84031ba92d2e6ed84091e1929be4fe93a70b9e46924efc6bb0fc61fac99582c504c6416a4e5cddb043e3ada451c40707f2376a3cdc61f0f352206006801300f11e6e35a86ad0d1a29bc4408acd0b76228c17b8353064e4ca42de9333253a12dc2d484d30f3627f490089df013a272a537c8810b7a4ccc451801719521aec5378acd235e13ea451c61f11022b3494e85bd2666005c0338071195216ec36186b50d821ab435d868d052a4144537936f077e13ec1c185b90b6e1ad435d92f108ae180c63988219036228c410481b9036207c244889c9037122c242881a93cb36d475f4881a786005c4408c550d763b4c4f2917923e64fb45a549e59102005c01980790092011c4f24ed384961ab400b88810d7617149f68ed3243a43e45a5c4fb169627f2769c6ad11024fb49dc85c50b821aec87c85871da527f673b89fd043e3892769d3a1268a13ea743c4a102a52cfe8f991ae91034f0c30f86bb002e3a1c1de83b927721ab487c8071253a0b3402c86b50d1a4ca41938a6f13ca0c0407c824b27da220473b929d096e3e6c75081f7167d22061c184b725e2115c769905b1102269c6fcc4350856224a3d1c7a3080637e26dbc22d044236da743c6b50d5a3a1c2ac90230d1a005c9dc8071253a1aec9938a6f13ca0c0428e810b10453a1e7dc86bb2772005c033807114de3a1a6dac22b1b694d862c883daa34b08b41108dc09daf3b5c71a4f63a34a0fac1fe8f62a34b380c1f28e189b6b08b41108db4a13b07dc71148819102427440a8b2d234a21f29a8ca73086a29c29a2c30116a646ba9a1c61f05412d4e9a88fec96972d4c5a58b02a5ab003c00a807898ab012c62a529b825206aa929ca93150212244a550fd8742341276cc489170d3b4e1319344910322ac95e88809d0f4dbc1df4e7f9e9607dc7434d539d0a07dc7a24ca980924f12520c6b50d76120c4f5c1990961273625481528c2f4f8c191c4351951005e9d19389002e41a456686bb0bb6)))) (q (q (q (ReplayFast.packedGroup 6 0xf4c3978193034202c42298cd107762a0499e8bd107ca2f2a133cb8f08be07c460084e909ca0e0c133843f07420e9444e844f089a0e4400f8bb907aa02d4397443f870613a42728447113a113c226839108ae2ee44ec842507aa329a133cb8f08be144c60c84eb09d2153c5ee83b704ce2f5c67387d51985099e27484e5171e117c2898c190a9e2f741db84eb04ce1e1421f8bd3197e00ec1cd87750f2e123c08e8c2e84cf13a42728b8f08be300428981f11832153c5ee83b7114a1e54246848f04ce170c2ad857b084a2e540d080b108724562133c4e909ca22741db83830cc233b41c884e909ca22741db838307a60f5429882671d761602133c4e909ca22741c1801f02964cdc5cc8609159e099c296924501d1153e27584e907720ef48cb8cc919d610fc3c28773073240042a7911718ad114e27484e5100e24641d0845316612e3e5c98b8f09d6139444a889309d22ddc22f81f10a263004223839116ea0edc5eeccf717ba33ac6858c36977b052c00f4b93972607c25dbc43917092e4e27284eb09d22e4c5bb4b8f89d613942748b7708be07c46008b8f1727111c2324b8f89d6139444a889309d22ddc1dc803316eb111c68d91a708fa1acc3188199022214c41ec84b488bf13ac2728b4f03e2117c22387c096632ee420f842507a606849e8853088bf13a4272845f16b12bbe0cc81a1176e12d222fc1f1114a117c35d862d8d6a10648f1847e88bf22941d5838503e2300431681a10e5e2bbc2518661001e0e4c22f4aef8c5a07c4600846509ca04244c9920b19824e2450189050132301c5f2811d177918b645283ab070a07c460084e508fe1acc31688a70e5e243e1e9888b0a61229e0cd841b0969229623e847b03421aec21241f189ca139c48788a509d62df42748b8d114e07c46008aef18da4c94922847c95df243c48bc4e709ca2d82487d269121e1c4627484e717261c4459891052742245a487d26903e21a7c27584e703021a64487847f20ae06442828fe5096e1b8426d8aef1652282c4ce8b8117062dfc17983470b420dd689b837495df243c0f8847f03223f94370847b0a26300427383a107562bd42bf8d0715de482c9df4aef8a260fec65a490f83e21aac7f2819108fa072c28184b7218643e431886bb24d23004273890f07424ca457a490f89d6139c0c381810d322ca4505890f133a2e045c182f3068e47ac8b283748d4b319c29841f189ce13a40f88aef0d4a49a45c946a583e213a42738aef1662144c60c86a503021c443708b8f220a284c1a38b750cde4e2a5bac4e915de139c0f887111662245e27484e7220a284c1a386e1171e1a7c0c085a122751c4627484e71662140c87c90c3096e245c509834716ea1c443ad905896eb061c8f54aef988e30040f88aef16ea0e8427584e717be2e0c934c6df25f52f7e2758c47180207c45778b750742139c8828a0b16520d1c5ef81cd121e061c34c80990996492a5efc4eb0742139c8828a0b16521a7c0c085050a16451c25b8b7f170616845ef4b7596ea141428584570b020efa5bad10509d6139c0c381810322064c0e681cb09021aac35d850325f6109425b8b8316522e044ce8a0b121e0d1c179937323d52bbe9348fe50d5a142c27584e7228e2dd484483a721360684089842515de2ca45c1899d16fe0b6418085a119252dd6291852109d6139c2748b7508aa0e8c00c83e1083d49a627584e709d206440c9908916ea48861d185c30849311e0f88c470a26300427584e709d2488435686e10dbe2d5c5a68b6316ce10942d083ab0afe341a910c1f10a0643e486192fb096e486627381870d322c7c5b38a0112060d1c62ec09924952bd657a8b62988f064c7f286e1154f13ac2738aa7169a02c457ac43912052a9e2738b6283e3139c2728b6109ca139c45284eb16fa13a45c68389180231b4682919715ea2a9c2259325083e10940d0808901724f4400f81f107222a240ef8c4707f6317267dc41f08421aec679c1a10905276620f84210d6a276256ac4ad095e1ad456a4ced896a066c2104cd199a20f9465a4ccba4fa107a330c6610cca14c2659c5bb0e5d32bea008cb2981f246421c8b94981702c421247d5807610fc913839a8f8313a42728b588f331aec20c84828f27156c31685308aeb08e43cd451398161e642898403180d144e60c863b0f32173c29b94070f261e5c3ca87830f821f5421f85750a26183c1488c2e98171e646578c1907f6302c6078c2498171e642018c0a995f1e641fd8caf07fe115c6794ca78172007a5efc34722751e6667d8ca71802306427484e50c7612343c986e72432332c3cc8bdf0772482a3cccc1909d2139431d848d0f321ca49ff8c38994f32dc60c8537187200bc9508cfa98db13ac27384e909ca2e341d08b7c981f14dc0168291280e1e4c3cc87950dce1ca43ea921927f6076c9108ca7190607dc6364c0198324ff46008c0e98d3012c1dc8078980331a460a8ced0f0610fc6008c0b88ae0ffc6054ced89d213943c99269180d31a628d840307d6334c63484030802340c390878308ae10fc676526180660ee490e4c6998d20a4461c4c698056400c10f81f718d231740479260981f4ff42a48d070806303a9fed3fd196e100c5fa540789d213949345405a7fa32cca01c3ff196d50061fd8d02a54313a4272863b25420e329ffc2910add) (ReplayFast.packedGroup 6 0x51c21f8895112613a45bb817118be071448090890cc2330221fc1f10a9610fc0f8854b172510fe60a841d87f62fd220cc7150ce90e260d384eb09ca2d3a0d3c38903e2152c0d386ab0a7214b4253843f0d521064a02849d20ae3304310841c8833117c1c4c1a70d5614e498e843f0a2614b425384190d5a1aa42728447121e0e2229cc4e909ca129c2bf889d113e10fc20c81a70be62b741e9853117ae2e5436e81a70be610fc35481f10a722f4463d453983e217cc21f8bd30a7117ce2bf84e9094e139444e889f087e10640d386ad0d5207c422e845907120f4c2988b59094e069c35684e909ca0e8c21283bf016215ec607457f894e10fc0d381f10d3e061c27484e50a96151c5ac83c7280a1f543418b990c4213545cb8acf171e28541a6905f01da1fd44d2871300e247ac48c453989ca129c58b84e9142a2f7c5cc44e385e60d1c2bf92a926e1129e21f81a70d5207c42668505031e2f442584483868e129a21fc1a709ce10fc27185390dbe1c4416684830a5a26441798b1e8a73139427381a716c2139c27284e90a5a2e32271c1a709ce13a427284e3171a14b45b044e389c6069c36f871089c7069c37084e709c614b45b144e3834e1b7c21f81f10c0a1a7c27381810d3214b458f8b6709c6152c2a3857f196e341c2b9853906821f54253457f83e2181435181810d32173c46644e383e210640d386df087e188c13c84e70a5a2d9c3708aa715ea16843ca81cd0afe1414683845d0ae614e465b44838212421221fc43f09ce13a45c8443f834e139c2968b648833069c21f86df0832120c38844a78cea44d49b84483834e10fc0f885f50d5611fc7f69057032214140f8861908ba0bf41698b4b192510fe20c81f10bea069c35686ab09ce13a42728b8d0906099a20cc1f10bea069c354841923ba12c463d818f033214140f886150c3213a42728e711732285456784cb069a0d746504419834e07c425b8683099a135430c841915da14b420ec4e5171e280c4c980ed1585106634f8187030213a42728b99142a2b3c5cb834d20be1fd4389809d02c90e2620f88a70e5d099e6798424834f07c45da843f034e17d42f8826719f60e8448b8aef08fd099e0f881a70bea10fc271862d083222920d3c1a708be07c40d385472012147c28d85190be6107421f8bb509c6139424e84a50946229413388a707421f045b486bf08f21354310843903562e3c5018ac3120a07240768992834f10fc2f98389176a138c27281a7088e22941d0888a87130e241c383851995069e5dc85131662198429883d30e5e069c25386c48be7107421f8bb503e2139c27284590906229220ec43f176a139c272841d090610fc0f88bd11149120e1d08b60883b10fc20e844715a9107621f8bb50be6066c20e9171090517ce1e9843f03e21e543cc86b30d6a17cc21283a10f82003c28f839311411f061c381f10a62152c4504799887e1e641d08425088e29023ccc4e303e210fc3cc879507a60e1c3e085310a9650123e0c00f0a3e0e4ca0247998bea12c40cc819d0f324e4a21fcbb503e2139c27484e5171a227c44e8bcb087e2e6430a865d0c362ee456c83d30a622f7427284e9176a227c44e81f1087e2e6430d861509ce2e345e5865d17722b641e9853109c6066c0d3841b096233d43e0845b077d10fe5da84e909ca2f2c2738b8d03e22c4c56a845b087d2c4e5da84e509d22f2c5898c01172a16845eb889d113e139c5c681f109c60f4c20c94051776152c9c98530980313942748b950872246405885a109ce2e340f884250d6a5014681845b099631ec50a4bd789ca13a42e1843916b224641d18c0a96272f2c5da84e509d2227444f84e7171a07c42dd891f17ae2854589814717ca05c42dd84e509d2064c5eecbdd08492f96330853107a612ca5ebcbcb069e2f5c5efd209099632825eec3a316b12f5e27284e903e22ed42738b8d17962f4e8ee8bd188b650125e5cbb509ca13a42738b8d09a613545cc8a15069e07c45da84e509d2139c5c684d309aa28545cc845d096e181434f818703021a6433a87f50e262e4c0b24bb58a062ed426692690e212ed65da80bf0a0612dc7f290c30322064c2ec84cd24d248625dac50303e2139c22c84cd114a43e41d089029727100c1fe8cb6971f07c461c83fb08ba30924ecc1510cd20c820b4c2e502d1247e2a385de919b0de439fc73f0c89129e3598475114d120e0d381a109c61b1424183850756106c1d084e51116117c33044838906129c20f48a189c61f5445086c5094632ba450cbb507f62eea3eac3f928051e562e183ab084918b69c985f50be2068c23f454f87f6173c65a445f83e2152c21fc79519a60f9465b42678d7618b445241f183e2099c21f845f04ce07c4355854e8f2b0fa41fd8caa8a9f13348c681910a0914b635686ab2009144e291852707562cc2246c1cd099a141222fc26703e213ac274845f099a140c28286e1039a2de421c890c88bf117c13381f11802133493493550a0644242828add0dc2063c0c981cd07a6406421284e9091a10e45ad88a122311236274891f123623342d084cb1a05117e13381f10d5a10fe266850284cf10fc1338464887f099c5c781f1180213a42728389087e111c44e844d1772107c229c49d08cd10fe1c48267171e117c0f88513180213a427283a1074622742268bb90a62)) (q (ReplayFast.packedGroup 6 0xbd4178898a976b2b0c245895c972f4c0c4de4b9584be0c0a5c9c5650c6a485a0d3c13b098e0cdc04e81a68cef0cbc33b4a3b897228ea5c8c08d07c52e3e2dd8c5496a7132496f834725061d6a58cc2ed146928a631a8b5293ef39a41408e468c071aa430149e993ee28a44f48347163128a61968a28971b1a8c31d87109713146c9184a7b94f610c45484b8587ba3afa5c1c28715b92e0604380890b350f5e05a83d696ff47547d44b7586de02cc04681aa96b3270c4e3848b12512d2e7cf903f1de12cc62258464965331149294b1388063682351c6a31c6a1a8c71186a307f63802586c49d09c12bd6270849d08c92bc62168b2a870b0e141d393150a612bbe2168a7895db122c4a640ab816202ac1ef48d591ae0b6c46a43d787ae1cba56ec54522592b562dd936e959f02c46594499827a1262554c52507812a9e16f8aa89483041c95d4a15a16a000a505c635261926d61d08c0a935f199c192499d824248d20fcc03903f2486a251c59509460f824c8c08f0b32085a3c2c01107b91dce25191f28c170c141af459d88d6154c1be863b0bca1e14002839f0eea1b9c3b987c70f7a1ed42ce860a8f0b17942a9853d08d618ec22187850f061ba43e9926692330a0414782911c85245e48b827f051a3ba248bce5904fa392a487c1a1032601bc09648cd865a2aaa463c13b06760592453c4c325b512660da84bd27ea45b424c48a5842602d4916412785b2049a450cc05045a33e244fd20326ce231c4f1489d86d60d7a44ac5230a3a16123fbc4f122a11f968a782768fbf027492547dd88ce392423247d5847e07b23e6c5a52729033e0e28172819303240bf80ce8f8310d488940a7814e26bc215899e814f10a405347998d9e04f4261924a8e9318bc16482cb04c60c0a24dc4ff22da126a3a2c32d155604ec8c9474383d607a4290904e866b10ec865904481ff0cd407f47418426021c9ad47118e2238e470283fb1c4d1c560dc910284b710041ff8e0281bb037412d47118e220ff42048f9e8e233ddc2018f6c8d471a8c1fe84091f351a8e7ba84031ed11a7e10e8dc2883b0fec20e4699a05a100c1fd8dfc8ceb0bc49624671936a0bbc5a2462d9f3617d61f58f8a8be717cc7098f8107ee387a2f9cf951c5e0fac7c345cd85de26da2e2c5a50b4e2eb22bfc5210a3616022a7c5270a3e160229cc1d3262d144e682879b148913ae1b786e10b7a1b12272c2610585138e2a4855d076e1612268d15b02dd120e6db8ec1043e380a22fc1f71fcd10fe2aa8576883b0e2c3ff83fd07f238ca1d6c1b9037a22fa184c10706da1b14184911c8713041c1b68635148a1b14184c2cb05ee0c6c61f42a789e213cc1db8180852710ec53c418b88d647fa0c1c43527e903de36785a3266603da07fc2d504ae194c364860907121fb433980ff0e9e088418440ff8c12194c364825705aa0e243f686730cea18a43ee86450a6a1d04149802d03060eb43e68279054a1d1c1538dd9198a07dc2aa80f9031603fc3a485cd083a298c17d90851281107626480ef270615da1d6c2d504ae1d121c4c7430e964dfa0e3c147038e13440b941f186de171436241a7836a43c20c3c2991fe106062ae83ac8247048c0f893fd0302061c0a7c505031e116c0a74187824613340c0c1f127fa117427581a709ce048c59481f10c0a1a7c0c0869927de4424281899d14161b8436f8b8116fe138c5c1416389a244220a7c4b10d52140a091c1a703e213ac27484e516ee10fc22f8a0d0a720e241d38123237e0edc2b684eb09ce13945be8895112619842748b770c0a1a7c0c381810d32111c7f68af1083a267c0a786190c2a39c45658b89170e0664076834d238a40643f284b702c510762238605170e414c25884b709a604c45c482cd09062caa0a7c4e509d613a45bb84e716fa111c7f68af10ada181434f8699170e47143ee87df0e861f5c6ec8255029e054458682571596187c5c48461067612dc33a414f912a224c33084b5096241f425b84d3064a2e24586833b0ce9048e21f81a709d6139c2728b7d112a224c2748b770a720e241d38661075207c4223814f078e048c4cf905700e21aac35d89110bbe2eda0a7c45d072212c40a5c14f1779048e27484e509d6069c5bb838909ce2df422385390752117c50688951126060434c83c70246053c0a8814b161a007c0368461122212dc2698b89083a1fda091c4e909ca13ac0d38b770712139c5be8b870246463435d86ab1ce2111c7f68af10a2610fc44a88930a720e9c330845f141a07c425884b509a641f45c486230bbe15fc14d8b852502153c2f9412389ca13ac0d384e916ee0e242738b7d088e3fb45788513087e22544498539074e198422f8a0d03e2181434f818103161a640cc84b1096a12dc22e84d3078e3f845c480590afe107433887f30e1a1d1c0918dd901da09545658325053617ce586833b194515fe64183fb192514e627584e5034e2d3c27281a709d610fc44a889309d22ddc2738b7d0a720e445ba453989ca069c275843f112a224c2748b7709ce2df41e0853900de2dd229cc1a709d6139c2728b7d077e13a45bb8d0515e215b40f886050d3e1a644cf8b87238a1f7c3eb844708c212dc2698b89083a19c2289c2dd14f11076201841c88bf069c27584e709ca2df426a845e894f042480b445f89d613940d384e716fa) (ReplayFast.packedGroup 6 0x77c426450185ba0c0c2804849905a215c1a98866903f2164415879910c11c7e06c85e70e3d0b76401823305ba0922280c1d103a63504110850103ea07f473a450183a2074c6a181f31a610b7640182330a020b74566824a8a0307440e98501103608841168db303e6366a40dc1d3109220560e881d31021204e0fa93b3102339e410f8dae85bb074c27d8821102a206c180823685a30b4440982e910990b4616e82d11021206e409885f090e218a40cc4c3227114ae0d984c30f32089c89c450183a20754435436989c2118211bc80303a2074c0ef82d71ce9048e038920a801f003c00a812306d201e467b801b0a5608dc1dd83bd18b20f7c3d14237846e003c00a812306d201e467b852f03aa147c29581d10a4e074c8828501077213ec62c8819103e22b443e88ab05e6169c40d93a710d7282c18048198852226424588188a03074c24181d107f60ff435181f71b5d0da6091807103aa07441b4893d0a0116d66ce81f71bc1140640181d103a6208c42d81df1ce90da628f812300e2149c2c28237105a074c09483690536482c27d8b8d111d13760ce8c0e86d307540e882fb0a02226a091c845024613740e2903903a234cc0ea83011416005429383b50789048e67b8123046e20b4401836903aa005428f81d10a4e161469982cd06020c0c5058351076647a462c88771122222c443888f111221ac36a90110b6a47ba439c51d10e522a61ff88a897db00b49fc48b18cba3d7a387c6d50e1d226e7f4882c8e6b052439a45bf8a764fea1d6c1c1075913ae27684ea89cb042c27243d78b7e0f5a449c12319b922160918bfc89cf048c67040b7870608cc40180b6807b139c01e48798d9e3d9a439c52326a521c61c593c88e1f0bcc3874169837205a2437c34f206921b62628cb890d308049ed4853835e3f12428c6d52381137626e8845838a20969c4812c8a031acc16544dd89ba13d467b823703a2211428088250b4e3504181882106011406416832720fe14041fc83ff18b20edc7b84845838a10a481c88788a0310a4262889a89bb45ac0e28237105a200c456887d0a021d6439b8845112613748a648458a3e149c62c88452071140641683270d9e22c226ec1d7040e214c1a88870846f200c42882071b6e2fb426e81d50f1220b4193880303a221a4438886d038216d4054823703be215c505886f110a14042428872910b07543c48bed09ba2212428c8030466092441684dd17da0d5c0eb882d064e200c429884f046a2142605c43522612216438842910d920be778822d1b9d20b6416882f10eb137c0bb483181621cba11bd0f3205208da3dfc4bd0f7d20b64188ceb03aa074c41790951006081c416834310d121161dd85849063074c6da8ceb03a64faa417c82f19d519de32986cf0cee319c89d482f906207540e98345069e2114605882e906307540e9888519d60cac1a18875181620c26dbc803046609226d0c14709aa44021c3c437070d22c60ea81d11f8e0dcc87981b9059a20f4458881e9a37142c2704d13836644ea458c2d7127a218a412c825091622c2410c52f03aa147c29581d10a4e282c68582f71041342e0ea81d1141614bc28f852b0a4e24f44104d078c3e4fb244bc5a521fd203e1938172901342746d34803900633da403c345100b131489848039006225c12388091a0e201c123880f08522012683c803101e10dc404842d1125340e9a2835899f71b742ef4897912e33da454c3f30816384244bc8091006203c67d8897085222a267dc8091006203c6fc487b99b63afa40ac87d102a121c43d4cf99d0607dc7964c01a71a437494b48af83aa07440e9819903364bf2422c885067221a2404c80303a2074c422880890ff30049e6484b9b3a07d468b48478ca612fc1e591229013211c4078808909307cc9d3480983a649a440489fd085610e440248099012225c43f88af014610b48994847815e4c8c29c48458b7a09140c9850a901f02ec2e385389007092c67b880310962b34124480383a610dc2148803108a211c62c903b0742203c424848709f533de0e989fc99e7074c27d4ced838243fa675c1d313c9339e329913a99a710d4650c4c722611d4636585a30ce51a560a88ca08cf7073488345c18b82091233cc67b0d2a19e239ac26906490c3609f8657061a08c439a875099a3238c46e848511bd332e2a293b0999308e41254cc596da280c2618b6099872e4c88e4cbf86aa05ca65ac02f196932de01780db196b41341c64caf806601da655c4e10125329e6f691611e85328e0da81b3036223ea650c1d503a619a41924c93817602c4124452d8a5a4022641c439085622ea24bc6db092d1ed6327864d0f6931ee1158dea98db18a416d86468fbf04f426083430fbd319e0bd8fc8892f125c9bd4c5783764302623c42f17e9311636f90d88dd714dc37587ae987f0d248864c399a26351a61bce3b05023902617c2e905ea1bf23ccc3470f3130960cc812e983315cc7ef4c15a3224172607c19f0d89302e0a2831c980f07d475241e38aae078a48cc6b30d1913fe0df83879fa613fa1c1c383070e3afa48bc919122d301615b81ee980308049e74bf58b5e4e42463c099118d2f7e084847c8a0f1b7c2834bdd8b76107a5ebd1d1225645325e9c1c302e52f467368efd05063eba5e5c4350b4243325ded2d905452eee0e1919a976f))) (q (q (ReplayFast.packedGroup 6 0x14ec1008c11023a018437c87c5079e48dc6fc40ef807e381408c846d01de07840c54209807e08220c5c03f0f3a062c104cbe305222f020f0c0ef08da39d4640811908d600fc45f8e03079e0784209839b006e00ec10441e1917e13bc27981e10522306c615878524f1078601f84ef09e607843c28cd4879f0f9c6164209a4f22f0a0f0c03f117e145463f8be318c2062c93c879c81df1dd43cb87870ef21be4385846d08d60df45df8119007e35b427684f109e6380c0f08c3d17c6036c08e802301de00ec0038443088226944cd805d09220f3c2f584310da6220a0f0cbf1117e09e414885430bca2f040f092911835078601d87790dde1ddc1be855703ea1c740f0858b046608249878c1c977f046476c446d88da30ca08ccbe7190200fc08c8cdb08c9046623688bf04f213b427884f302320c0c9de807119a20f9c46d8aee87cf00fc1f3446d807e0a4467f43e78522339208cc03f1bfa22fc13c8119190e0f9a08cc1f70f3900fe08c8bef08da00fc3ce8be70a2a14ec5f58be1177e302408e8f17206632225f0c1f70a7610247248be119fa337c08e9239013232da5f7cbef17f304645f54bef97e235b407586890a2a09e45f78c771812087c9538c6497df11b401f879d0a762f9c0168bf11ada03ac344845904f20e343b386e717de2ec428c92b9199a08b46018e7517f12fbe28a8bef045a31f2236cbe7005a2fc46b680eb0d12116428a827909e6151c629845d0c4631d463b8c6f08da17842a28c95237e31c48634c9597e23f1445f4bf1992a32941168bf0823335b408c4c95851a2f9a644c025007207d40304c819ada03ac21e84591c0922fe45f8f81192e0a4461048bf9f02145463582791ada03ac0d286bd09de13cc2fb88bf007e07741648273003232043448bb10a36152c1f18c85192a0fbc64448bf9f02145463582791ada03ac2a38faf176122f645f88bd090a230a7e2c1a5032e04b428b4faf8d1232027c0c28717cd3dd614190a2804f3dd4017802717813dd6613802317993db696b921299033204610828518453206143828d19013d9e2ae83b49ebf11ac73a922723f10ba67af82e905c625f27afc94305ca296a721c1a9034a065c0cf8e4298df31bc13f8c268e5745043958e4a9dfb4acc1f14ee9825a46ba76cc1a5032e04b2760d13f16c933be25d89c0942b00bc50a4ccd99de39d46664ea5983607d45e04bc397b22f0c5ea8e7588d64002702c4ef09e2380c9468e05186139a61538c289c97150c14093ae96bf12145af4e4989e213bc63e928d19dd391e06c8c7e9c87323c5ec811b1865390608e811f178d38ee0ee92ca98e331d42358c709833189c3688c189c2707dc9de4e11802201da62bc0fd18ad38161488cf09c0737f461e8281183d37f6148827f18fd37e60d284ed032e13cc08e812d014d304601c803b182136762f285e7195a4a946374d6d9ada305c2008ce29adb0ffc2058bfe9a870b2416582f704e934c626288009a1712e40c144cf899e4362496d27f125a0cbc49741878536061a67bc2911b2d33ce71c821f1db533ae0058011011601cc095929a99c313d48da4cdd898a4392514ca29197f1e6c6824cb999721c5e38b89a3090a266a38bc4870e2d32e65bb8ed9133d319e2a290a498c709dc13982952501314e2a38bb097372e6c1654805886e2012607c489224d2ff60e18c252201221e2618886918f06c426588c697cb1cdc0964bcb80a6314a5dcc6d721f52e3604c902092d31b2c30482e70ce644d494b493d898a060a456c86302e11bee0a28cbe8d2f032c34b91530df522ae8739016912f16bc44b489b8f621d8c6314899856e18da448c0b9003d223e1a191308ecb10d43b2488b89aa051c5e948898d9e169c1a292f6910f04f486292dd25c1220e09e81b5093510ce21992cc8003000400280f2888b036c22245278a4e147c2c2487d801e20d21c4c19f071121de36585a12305219e2668509032246323f3c4c517951a9601187e68ac3158498d445188a217dc074438387061a92432c38317c919861c186608f270e0c3c9414b8706052a268c38309a1218e1c1915a90c30e0c890485f8706423242ec38326f1216e1c18bb88e370e0c38d48598706479a42bc38323ad213e1c191d8909b0e0c8ed48498706471a415c38320b5207e1c1896890370e0c6b646598706196240ac3831fa11cde1c18fce82230e0c088401f8706007a298c3830a6114be0eb89610df9127e2fe849f08a914ae82c84c30f3244e43b0875707ee2152280c1f71f350b46447888b090a2222007c8030a0236dc00782d10a56077c0e881d3046e2052295c2f7059a20b419388030a56219442c86d506e61d6439b914d10ba40ec42d4501900614bc0ef85008a5720b41938803040e215c42483510d2a20ac430852b10b114be16881d503a224f4007882d100614bc103821f10ae21241a88695103d14be28081d303e6206c1168db28a0307440e9881b046f08841168d9a801f075c16881d503a2003c49e884d046e213a007c1d303aa20b440182330492092c007835906c24d140cc82d10392147c29385010b0a01c40964501870620b440182330492092c007835906c21b74297851f0bbe220c17d42dda416119a168cdb719e60b74181880304660754293850101a60b4499a8d0b0d563f92168c80303a2074c16881d71cea) (ReplayFast.packedGroup 6 0x266e33084b292ef08ac4bac2291c5d25860a6801e9267034409948bf93ee0a4413f8ef89137226c143827b1c89226e727827f1db9220e6d381f31bb5205e5628abf085e2b0a406c4c9097628023f7c0e1003d1f960a687db8292007a23cc47915b51ee604683e08f3b1414281819123c91e2e08580e88f0f121c8694777832642623bac36d020e04ca3a0ce89063d1c7644d92328e0f072405781328e0b04f4365834f09861bfe8c1901b21891bd61878fb28de702dc12246c584722642028c051009a04ca360c3fd1e691af60698132878715141e146b78dfe47322a0c54121711abe14191408c1f02ec82a45f9811604ca2f5c5a50b4e2dc22f0c3df07ba1654258428b8a8609fc01691f705161f6c39487b88b3b0534099458b8d76159441883b08af33f0c51986fd05b628d2000c0011795158600085608aaf00046754271800209c2279c00116e913c60008bba89df00043a044ed80021f920f8c00103e10c2600083088923000461d446d800217e2221c001272502b600080ac8737000467a42a78002414212ec0011ff50826000914e83f300048cd40e18002038200ec0010039077e0009066835700043f741a5800241ca0cfc001102d065e000900a831700043624133800206aa08cc0010bf2472a079c3571f7103ae21190ba81af14dc30792930af1017614d83608003000402e83fd07f6305a040c5f724bd01760008ce308122ffa01fca19091624ca014c48b166d00065f58001256e2fe466d879d00ba00a46728cbd19c600fc66b85370b3900fe2368bea805301745f5800119b61abc5fc86c10bbe1e7427684f30052173c686863b007b33849f0402980ba2fac0008cdb0d5e2fe436085df0f3a4adc27684f109e6269c5d3863b199e34341f48cd5256a4a642358cf0804f121455181df15d100066b680eb0002009c0148bcc804f00045ec8027007a2f8a013c0310002009c5ec803f1ada03ac22c8bd5239a1dbc3858081178100a622e800117b200a45f14001804e0b3406b81a5032e04cc0fe803f09da13c4279800102422b7408c8cbb01e626942f5899a8233009c0fe803f15ba150c8ef83e7000a304401d91fd0f3a39a464d400181ae009c0fe8025059a00fc67f854303b61c9c3848209186600048ef40f58bca319a06bcd6d01d6117401381fd007e2b746588d6d01d6116401381fd004a00fc22e8add007e32b406b8c270dea1c1c04040d783f2267464d4027804e017666c839b1811009e02e80d7004e00f63028029179a00c48e6876b0f8e1d9c39c876f175e2f04232843d0232179c1e7818b007a48a2014c543007e35b4075845717822f5401685e501b603d4221846b179e4b3c153879d005218ec71d914a81eb00fc6b680eb09da13bc3c587830e161f4c7f78d5d02aa4aaa013cd6d01d62f8c22e8bc1179a009c6b680eb17c611645ea80db007e47343b3876f0e721c2c07a84911ada03ac22c8bd5007e0a6c14b8bc9178a0cdc2f7825c81af017406b85e109223b6435b84f1033e155c4d4811d187a187c14d8297173e308c19083391621155e2488ed901e61adc276819f0aae04742438c3d0c3e0a6c14b8bab18460c8419c8b148aaf35b407586b7033e155c22c861f05360a5c4db858b06420ce44bc40f3807e35b4075845708ba33c461e80db08d6009408e80f28bc3017406b803f1ada03ac2f084890d7a115c22e8cf1187a036c235802501e703cc66387050de6322235ec05d01ae12442f084891db212146b680eb0d6e13b40cf855708b2187c14d82971366162c190833912ed17862488ed909da13c42f089a5023a1adc27684f1033e30f430f829b052e2e64611832106722c3a2f0ced91ada03ac27884f30916266c2f0845d0bd710a467245e189223b646b680eb0d6e13c40cf855708b2187c14d829713560c844ba83390b1700fc64c8c9d184615148594557807e32ec61e84650a8a29349528e46892300fc0d284ed09e2065c37e812d12c1035e02e80d709210e5e1e0855d0b01035e27684f1034a065c0968b290602035c2c581a5032e04b43028465072e00fc10081f50f3a155c15385e101b620343818783088611ac63882af1895178660f82af1d490e5e1cb811d17cd0e5e012830104aa00fc0d284f10d7a13cc15282cb208614946188c2908d60e5a2c5cd6d01d6115c2c5803f0a8607d41f38add023a309a2c5c58b1ada03ac278845709e6178408e85ea8bc3009c27881a5032e04b427985e10bd72aa460d45e1a0860a94180458b9ada03ac2788457254a13cc5548c408a2b14742c040d7807e35b407581a509e2065c277850f0bc2179c2f2812d0a2a04741f3855708aa115c06b8a4d1b39155e63a8c51055e0c0228ac4f109de4b1a248c1a509da13c40cb8ee888832b0456181a9890a1bf202ec197034a30845e381a9033e01747208c8e80bb009401f8441190a017437a870708da48ec646446d9ada115c075405d804a35b407581a9034a065c0cf8c89188600ec02e80bf191e322c94f845708d63232220c03f1ada03ac2a290b3191a11649528c97079e31aa1f3c02503ea3fda1e7c5411ee90e6e2018cfc8413048472141e1a1220b2a0c5c03f179a40745f1411989e213bc5e2928d17a903be15282fc807f03bc640803f0232062c1538464831700fc6148291199d046608c8209004a11b43ce8be70052)) (q (ReplayFast.packedGroup 6 0x138c6828813221e0adc056818b18e2217c01f48139652204c61c4ccb860609e461c89fd09060f043cd83fd07f6332c6d74cc7848e084c1848acd09f6149c2898b29197332ec64ec1fd1871304e27d91af198e2d1c31a83030f3630cc165825f193a2792293d389201e21ea184ccdb197201c429382472236034406985dd0bb6304c1b6810706121dd438d891f071204642324c13842627f466d8483197201c49dc80d101a6208c75f83fd083a0fec65d8bb318262dd265cc21310f60a94123911b01a2034c4fe85dd0bb62b3427d8cb907760ef4682848316520ff41fd8dc31b5e076410e81d70a5e47340f989e50ece32ec28b82950e721c446cb91411ba100fe1af89e5271e2c048388485007d32e627d836d22364ee49208881235e331c5a3863502263fb450588ed0606138c2ae818b02660a5c18d860108ce054c26f904890f71f8c1808cba842721ec1098cb583922092109c24713222b3c65a887b19b215f42bd85dd0bb62b3465c8a29042617cc5948d0d27ce345c0fa8d6d9b5e0fac74d42138afa15ec0e985dd0bb633a415b801118e2084a686ccff07d2100c6d281f51a3d33fe1168d2103ea369a514c36d0c6a28a42cb818a99732b341238991159e32d443d8cd90afa15ec4928cb892eb25d47a64cfd9f2a08b470f4cb98a2626442f98991165232e467a899103a617742ed8cfd19d20044109821718e2165c15e8321064e33fc1a9852e99ff33fc2148d0d0b4e345c0908d5d9d96261268bcd2907d635c2686cbb7175533fe67f81fd1ae933fe45485a716722edc1779131136133f669b8d4107d2100c0f98da499b326449dc821725ea004406a9273039a2d1c2f94cb599b221ec67e90270afa15ec0e985dd0bb6091c0e48cb501aa31c4850852923c232b267ec2470fc60c0467bc99119eb3384678ca6f26d133ae1148de299cb08ac1168dd299c708b47894ce19bb6337e1168f2099b3091c4c893b925ea21ec9c480d5039a07243f183011d7e15242c28c75235e3fd243dc247132221ea516ca5b092e29c211aca3714b629c45358a2d067a08d266bc54b07253356045801e99a32a548098a68999f022c42b4ccd80f249040ef83150425088e666822f04463ae2666cf09044e3ad2663c4fb0a2646ba65eca0b27aa3412553c93b12820b9c4a745798af21bf41788aa699774e9c11682211b6532de69a822b27b132d610a85210b2e062c10a84ef0a52042431b489f9602227a658c49f08c932b62ad8636994b079400f49ed86560d144f64939925a24e2580c343069e0cdc5804c9da30a4e12585c215042614849a54af996162c9c19c8af899371b743464b0b868a0cac5854693a47a1a4c0f14c998a7641aa64bc44304120a821a5c33d06920d2c4fd4c95838a0d442774c8f850e0a247304c1b8342064c097495992b2306a646cfe30259322e045920699130834187862f0595319e1b08c6706bd321e0e2835e990b112c23e444d889a1382640ca4323a531fe52a865315292ea636986c91751307e1928663183d31f618781790bc2166a63bc44308da1192382c5a30e0931d62ae93d098e30dac0c58c23832e308a637c6bf03461202635c59b0f2531963598c6497e32fc42774c67852a0c92632c59b0c5d318693b899498a319a494a411580220452625cab90c122d0223cc479083604ca621c0010765310602881e8987b07140b84c1d8d0230724b0c73512c11d06317818a84d70d6c135874098770d7c00b835898670b241658c31852a0c0a5cbd3bd14b629dc5cb8a70985b0bdc8744c2b939229a44a88a9b269a2a52614c1a503dd309e15b818a96732ce45a14c238cc614c23fbc7f70c6214c216ac2d516812ce64c5848716712fbe5728bef168130860dd88b8983f199c2984bfb8a422fea08dc11b1a5e047c6be4b7fa36e2dfa4acc9591a1e047c6924c1d8d0e062a60dc9591a2d305e6ee863b1bc130468cb92ae876315841d8462f8c6618bc298491d8466200c1b7820b062a1cdc09948bd923a22f2259c661029612ca604c2190a5209da601c435180530162ca818a980710dc4894bff8fee41f25fdc5290c6d2fe631b818a822b006408a4bf1862a04ca5f7c2e1130911e6029847897d7021c05e4be79ffe04ca5f0cbe117ce3d5c31f8f4a97cf18f43218f4e97c7070c0b743f59bda3d0c1fa8f3a9197027404d88ca97c33c2c783863b1e052f667f08ebe97ab20b436e885f0d192f3e2b38c048237048408d8e66979b07bc4318815026505ce0cd819302e52ebe5e58baf13dd2f2e1a2834314112f2608e8f17196a1dbc00286f90d492f1e7408302978b28141a18b22978745141a1834513912f0614391fc977f070c7ed4bbb9e160a447264a35946a3d225dac74906012ebe1a78b26973f04ac5bac12902652c5601c855517f52c466f58de9082637b220cc863026504f609e865108312c3e29d853f1c692bce0cd81a101d12ba632c868a93ef19844fb4adb8e6e3fca108c211003d0b5616a8ae495830d84969829e957f2ed437e4aa9829612c216ccb2f05b22bca551c58506060c042ad93b48d731ae42594a4d8a8600b4944471f8a7e150c739458d8b1a1c7a51ac2911ca928ce67b8e38943305c41af4a019402383410f8ec2940308841168db88b07176c2c149f78b2a0f8a184c7750b0a156c18449a585360bea4cec61f05f5) (ReplayFast.packedGroup 6 0x205439b830083b3009458a403f8dba084c12385cb017e00fc53781d9046a3b5c500858d97ce30e211ac92527121ac405f88691efa38346b582010a764b9c1148b151e723a644f282351dd60a9464a83030a2e09e47bf858d1ff921a605f88691c6a2f9c69448699322249435880bf17e208d464a830304f22b24434862c97e34f645648c990c592b2668b8d7483b329bc01f8213048e316436e86e10b9602fc0ec8a011872088429f822d1b82080456441d9924a4e240ec8bf0962b07ec58a4bf18d6202fc29f822b045a37a468e8e0b13ca00941008dcb162a368c11a82a5192a0c0c28b82791c1e4eb42c6c005227908d618081c9188107663588bf1132224949c486b10d5602fc29f822d046a07640eb8df918f62794165858d192b07243ba8fb7010e49922c6c9e50a7e26441818517192a0d7c182858d0402321e1f48e168b1b0df46938d1f1a56343c68a85530b1908d61168205190e0bdc1e28234990f02fc1818279190e00ec9d64c87932234841f48d1e97e3249405f830105f6045c0e48279188208b47da887f0a7e4e9439387230dee1ba4031923d1a4d29be01f8213048e1aac35886dd0b9602fc5378bf1190e3b5c5008c3903fa32626b6c299176132669738c98990f02fc5f893891322321c16389e5199a35b470682291e7135b66b681fd03fe36026b6d2e71ada38d46948b0f20d535b611483eb1e7d2fc65f88f14990f0f144114bf19aae3cb45f3c53b25ce3772537c03f0426091c35586b10dba172c05f8a6f140230e465d81fd045a2c3c5644b918a6a41aa564c221004a41ac6e04a6fa71226444548a6f13ca0b1c41190970fc529be1168e4893cb0c3c64384ee915329bc670403f9bfa084c123803311522b2401f89911dae2be4038887b060613ec152896192c21a7e4f282290d3d258628b829512c2087c71c8d97207e37424b0ceb11db640fc71f482183ee4f9201fcac9115237f410982470d621b8459c8ac9115237f4019821301a2034c35486b10dba1b844fe8af900e2019c43d830309f634144108b91056a04cc4318961007d2be636e86a91c9a279457c9199175d2ce601980d101a62d7418183011672019c6828bf112ea33345c88be7222d333671282291e8d2fc61528bf10a2e0a5415a8b4b0be62e465948d6d17220fac0fb8e34972307dc7c54b4b9f3633f45a58e5e967300cc59c8b4712e92d760e98065025204cc277808b0fb52ce65f8812919992b264548dfd04260344069824718b21b8459c8ac91c1a3dec1f58f78967300cc4c88ed71976351c5c8807109f634147014ac99152084c06880d31bfa316435586a90dba1b8459c8b5d1b6232ec4f28d4715924d5c57c4b5d80e22d746828d8c9b6320b401989751b6227b4045877510464e7a6d8d24127012ce64548dfd0066084c1238c590d561b8459c89fd1976351c9958e0900e234146d84e0981a2034c3558e470eea2aca59cc0d101a61ac45f88b3900e22d740898d8d9b1a36c66d88e2f1c6a380c6f14db19b623e1c7928fa9082607fc702c94514fa0bcc52e4db196520fac67881ff1f1536367cd8e0519c12d763f1939e96731ac45f8819900661aac5ae8ccd104631048bc8f251e5a384c74148a9848e2ce44c888a889e313c45f88295053604a418082a50806382c6c68dcb1c1e40fc7044b398426091c62c86dd0dc237f459c803301a227f46da84f1052a0a6c726807110f613ec1528403044237046c28db1207e3712726c0d101a61ac472381df026604a403c48a9845a22a4724ce4318f70fa463d497792ee37ba454c213048e1ac43708c590dba37f406980d1167208b401984f1052a0a6c6c7813317e227f4723807100ce21ec27d88210296218c45483e909c23852723c6dd0d5620e4720887b156734245594e4180ca213c6e6c7e506bd363e0948301054a39041f485f31b9a386c70b903f1b1d39067118d911b9e389c81f8cfc9c77100c4fe4b3981a2034c3558b110066264465d8d47172201c427d8d051652169c59c8bb70b992e46355932b0d6221046849117020e1dd438d852117212c4667a8e41045608b46f98e3b162207fc5354e43845637b2720cd47006638ec42091171a12148c8748775219e4a1a71dcd4700e234141168e3b07d217cc7018e169c77388c702ccfd1c0707fc5944b5d8d621aac4208ccd16ba43a26fec213048e316435885cb0d6d36ce2938af900ce1342112cdb3044a374a278c35b06c20c0c09484f09a8f208c03887e28d6f02fc6ce86b71a8e36e65008d6193223afa6a3d3c725d61a8c75f89911bba351a35bcd9d01a603446b086b71c1a0ff47ad46b79ac24bac9e386a30aa63afc4c884831bfa36e435b85769b7307fc0fb8de31b7236ba6fec99107fa120a5f3c2b517cd35864fe8d611ed537e611688131a42388c6eec20120d536766ce8ebf132236ee1fd84829b73445c02481e9056a1484099808d07bd367611689fd1bf635864c88f8487c702340a583e29a1b0fa46b04cd985ea0bbc4fc4ccb820e403a663c2f505de2c92609c36106be2c0614a8c509567490440a8c3293f7149c4f24839801e20e24f6c737025d204e1168e068d831b046fa4527960227b44f1833913f50c26559822f044a36ea109c3092712403c10983090a4e13ec5668925204e4e242ee85db048e02fc609857b0afa331c18188211996))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10247994bf18daa0dca5f6c6b318d52f9e1fd84031bcd2e560a488569723340c1b04b8f8eea023442b4b759a6e3504201884a96bb35041fd90371a9d2ce64318dcc962b37942058f2a962307f40f98d3a931f263c58841a597d20692588d125103d065e29085290c6e065a585c1c901a201ac7208b7495f332fc5054acf85f601c46654acd995a19841534ac98d9e19cc89a91a0932f331c4be82f1132d279629b8b14901b33144068a09097a2d9a4edca7714e213244de49d1839a03524e7c62f007d1ae60a584ae833b067435c495b9ab608047a848a98332024440a48a3869627441a289da90fb12e426389c090f70cdc4e8485d85e60d144a8484185e64fca2dcc4c50b71208653b834514b50c6e18d80e304ed204e1958343139d1ee61b68815003e04cc07182ca8dcb3af4114821d1b791b0e0a587b88d6f0f9470b46b188ce11940b584a109c11a4e1b0835f04be30b22faca890982270a1dac011076916e626589c285b730bc16d82e305d6262216dc2db0df916360198c68821b043464245799cf607dc78842db85ea0bc44ad426b91463c741fe8dde848f16f4654421584c21e2a109cfc30af10766494895112821e644a440ad8d621b0c2ef40538a762c52012ca6915360bcc4a8402180a632d41098053004a14d412380210f3601ac0388841042600840388b8f0bbe01ac57c8025839220941238991159e0084038802506d62c2a029c2db0426014c1808303054a02b476b896109f502b61098053060609e418082db0a6a091c010879b03b24e2461980ac83b3091c4c8805306020db40ec8020815b084c12380210f3614d401f836d017e02b410a80d3038a06ac2938f551d1a357c29d93b080a70b6c1098535048e00843cd858d148a0b240298ad50bbe1b841358ed71976380c27d426b842614d412380210f361634164938906da09aa2c6c24710f61f8c67b45358d5649aa277c0e108c90b6e16d853509de36d49c486bb0b7113be29a824705b616dc97a80d5039200849a4899127121aec3cd803f060213ba29ac2db0b761aec1238021171e012c03883b926de35846da887b0226163216dc2130bbe1aac16d93890a6a36d42dcd00f0b1b091c010879b186621ea29ac2db2712084c2ef86e10dba1ac4355824700421e6c29a858d0596279465b900f0f3602b401f81c50a4e169c615458da712403c18045358426091c01085df0d560b6c4c893890f360b2483484ef8fc622a21d7c52107690b6e10985df0d56091c010879b075e36d416d83b9006613ba16dc3af05b513c61af836104be0c92277ce4d10810ebe01082130bbe1ac4123826b9322076601283b91d7d02b6277803f85922e5416540258042012c06880d3048e26445679169075e148410b808b1fb64902010c21304d6009401f85df048e172c05f80ad1efa38346b58a01004214ec9ae8b1500224f1474c40ad842609ac01282470b9602fc056858d015a26445f38ac8815b3e6c76b89910be900961358213007e177c12385cb017e0094500935d00224f140568535045a368c0ec8d1c815b08b470540258b96084c123803f0bbe09ac49293890d861ad405f80250ac64f1400880ad26ba30e46da91a518760c941578cbb1f6a07f45c840258b96084c123826b017e00944c88c39234a4fa47da8b90804b08b458784f10b720fa40128d1e8b73009469044f1990e388a135c213007e177c2db82470b9632a413584f11efa383474c8a010aaa07dc29d8229005615dc79c87c5261e1ca4775900304fe396a278c21304d61adc2788ed713fa091c01f85df006632a406880d30d6a172c2dc8b0f1b5e370c02181f7247a1ef43738fd7258240040f18c4d1c3211a4152820710f6351c0388de314a21a4c9908017159a2e5a2dcc21304d613c476b89fd048e00fc2ef85b7195231642e585b908020f6c29d821f104239e476a923d093a1ef476786e71cea13ea349c6bb06060bec03281290eea0b2c046885c8b730fac10f8ec489e3172c1098247007e177c654826b0b6e26449ae807f0d2617d437285b919e22c3c27882a51a8d1b961098247007e177c4c886c304d61adc5668b388b73172c10982470b6e32a49ae807f0d2626442dc86bb07d633c46a38229266a4c3c79f45f58bea38d2349c37d1c4a3e6c6668ea10a7600ac0fb930f008648f477887bd0f8a3f5c372872903c6096480144f19b5e07fc349426b8426034401f85df0d86034c1358b111402091c9ae808b02664d2440985b7006616e435a86bb17da21f45ae8301002e0ac4278832097db100c6eb822b1a8e37a49879334962309ac1238db884d72b341354841997621046a342db9b7627f2135cbf10426091c01f85df195216e42db86b50d76316435b8b1113fa36d4135887d0536469471d82211b3636146e281f7215a41dc5f6426b806632ec6a382db266a21041c7853104c609aa588c03301a2034c36186b50d7626449ae93491622022c43e8b5d045a04cc18082b106420a6c6c746b78b96084c1238c59007e177c36186b697e343541098247007e177c62c80171952034406986bb10fa367458889911976351c88e8a4509f629be2978b2890fb32a406880d30d861aec18182fb00d601c4094877516ba20e41658db5109e0c4461d486984423b22419c3e907f63cc216dc87d001e20fc99582db106500960128ddc846b) (ReplayFast.packedGroup 6 0x3440758421060234148ba84330be508d611988031aa60d7c59c820b046a04ca66acf8f1d423bc47af8f7a846316941184ccd87d63e22158c2b106053266666822d1c850ac606980d1056201b4033882d0602335415042b180da019c0698c5305611a7e6da869e85630c0c010824b01a20c0415880171bad0ac606880d3193201b4033882d003e008406980d10561375e9e5824485630c041258dd709e60ac41504dd7812205344fd4dcb8a4241d42e04d538466200c1af8b39064a04cc35a82b50489350e59484331aa530166028252870716441c183a3198d3476010824a9933037c150481b81be206a35bc3fd0d6d1ee658d89f881d7012c18080eb0496094c06880d300da326487c86ab0d5a163411988031a3a1ee46ee82449a3b012c18080eb0496094c06880d300da326488290eb21f21aac35486ad0dbe34741578cc9063e27ea68ec233100634741af8c670266082c40a4d1d983a2ce264ccd1d193203ac125825300da034c068830306020eec2c6804b1a8608cc4018017048a33549a14d4398a6092c119880306060c046e58d43048a33546eb88151bbb023c75f4dd78466200c09991d302964cfc6e6d2630845372e08986352676282c14b84669a3b3264075824b0466200c12980d301a20c0c180858d056a04cc61693cb0c3e01b402582331006052c06980d109c2024c036804b02960e8463d8ebe993303ac129806d01a2092c18183010b1a012c14a8d1d1416350c1228c9906a6370e8308ebe9933094c068824b06020c0c14a8a0b0a2e08cc40180d30dc62ce4099810b057232626a1c9df26dd326664c818a9a3b145c075824b0466200c129806d01a60344180858d009609045e782b502662ce460e846699ab0ac406f8cd5026532ae0108c0481d703ac37080210776301688882488463027411846b1930212144c443af88621c5a075c04b00421e84693830306020eec2c682490d620a5c14d8c05075e282c2de861f1956276429a82cb034203aa602c3030d620a6c14b830107760ebc29a82cb170f06646a143af80421ac41dd824904720c0c14d8301054a163434c86a31b6a2582075c24520c203ac1d782188e9305b40b581328d63008412485bd0f42349c180858d0d621d240898a728e9300842c6846508ce09242de87a11a4e0eec3a48a73980a3afa3a4c47519f64cea358c24906060c04358819103420ad408991a3048a49c468e46b188ce1354124830306021ac453987491a3929ce1d08b848d63119c26f823f27961ac40b68132945b29c45398a6b085e28b25bbc1d510c510ce4d380a7086610ac5bb8b869b830c0468285a5134d319635d8c649b7b1464857402f805e42da071c01f01bf037c071480b907e202c17988349b73051c6dc4dbb862205ac1ae4db989aa30f2663c59107b5301623284670fba12749594ac58dfa28dc2b98ac4963316441f0498788b612c24aec97f130e10bc4c245918b2230121f8cf6907e23e0a174ccc705d2257455a4aa7a50a485c2e1883085b70b6c5538b1905e64ce258ccb1914cd2af61a783431579086e210841f232e064c0d0821a9b6311342324da388060fa470a4d9d88fa120422b86ab21b129ee53d89909b37136c0bb48e1806223826c6c4c7141131be63787f68e830db43a04d8b9e8638840ac8e5c8ceb465c5ec43f187e2388a338c671129a363453246718cea19c22e6c5cd169129ee8cb8fe091c300ac0168d8a8a2b148c28a4433885e1c5a149c8e114f6238421982929b1f216c2124d8d85e62a5a4cbc99725fd35ee12f83210d6600fa607c6d5181d35ae2338465099a11526b0c3851a09318e23282a101ce318c22a4d43832205ba62bc48718ad225e2158896981f0bcc6074c6d820e350a444c4bf1111314e41684d090270cf44094877897e21da439c6d518d9198e294887284cb198c1324ba98da22ea2237c5f708dd1c1e1b78706899f1b7c26745ff852e314a18dc5ff063506960ee81a481ef0d1407b4677865e19da62ec34318b92d4e0da8b529abb18d47e6458f8382163a6adc1c32631248e0fd892290934cac4244d4f88461e6a4cfc42d086e467c4cf8b7789122dda6a3c2f511f934ae146828f1ca5349e005903c8d331a647b88e2f07fa3e522abc0870aad347e7b88f6507fe3dba68ec46508ce135422a4c8f991e47b268bc00b1c21345691f87b892bb0bbc4ae40dda49249b406e4cf79da61b345a44ccb99ee332a640cc810b09343e17989ba9a070bc417789a299ef357417782f51681332e5318a9305e6252a663c2e9146d128627084a108c9312e6258b4290c34cac430499b896a115c4cd49e784d6279c2008dd497df11b423f45e98bd22fba071c0e302650996132831e97b7287c8724ab1937a29dc1a38a5a93cf09ac787433f93ce0cfc55c833315f50cfe5ed833f1561279e4fa8bdb13cd33165248a95147a2a4c07f8a54997f4c7c40f43758d9e0dd20b3d16502cd32de30d881e89f3131427c4cb1937e0d1c543409388c203840494c999962119a27cc6cd212613e23fbc7f7031532564268fda98b30d4c62c405194820724028870703d9321674281f51ab131ee04683dc98d715f42984c598cbe3162634c14d1fb5316630f8c9a85c70b8c17886fc989b1b7467d86b50d1d310625b8176985b0714068806700da1062603cd7b0402301a615cf471bda)) (q (ReplayFast.packedGroup 6 0x47c2d28d2e84af0ddc12b8aec86ef332c54882571295046e08d91c28553144c83240f793ce0b6c07b4151982e379207bc2a902a203dc3dc837709ee14bc191c437004222f41918429117514be0108d3703ae14bc45a8f210646026c110895f1d6e2f5c11c895289ef075c4b1437780422ca4459894b06461b4c4a2843101463c84115822d21be2502154c6fd02a2075c4a7415185b63fd416d80f70f720084537815105520ddc24581d711d60c8c2168aca86ef0aa40eb86fc855303dc0a8802114de1ee4154848b11be2bbc191c0211b6e3aec2dd83a1084a04341e080b50722007a154c8e3086e2a4a0a8cd51023a393a07bc2db02a203dc4b18b1f12c903de0a886fd01ee30bc1548ad709163fd2154c0f7185e3fd407b8c2f04af16948e1415183ae03de16d8ff505b60c8c59487b901ee43f44768ac915da05444a08945067a070444b41518376122c12b8a6714fa2a3454d833d085e444a07bc2a906462ca43dc837702a22bb407b8257129e250419e8bf103821d843d687651a1624a487a894884af2ca40dd848b14ce40443b087ad0eca342c4e390f5151903de576860509ee03da0a8c32316522a4c4a58a9114c62924368833d17e21d743b087470e26376412a825714aa194432f878913861f7c61f8a89096e111c0a884b08ca3298c19e8a91152a19442d1864b12d113de245893d15350dde1918b290f722d2c576837709162504129833d0382169421a88971afe25142d489b486ef0ddc5a58aed06462ca44a78a67127606ec80890f50ec22a343d68d0a86ef2d2c5768323130e253c54d8a67037613dc1bb4b4b86462ca43dc894b1522298c19e81b902a6225c7938a789277253c4e381bb098e10d49fa9025187d0aa619182db05510c8e37e8a3d091624ea154cb290f720aa4811855b0aba11ec22d83c085531ee459482a921fa2b2457685a506463c82564c94b1522298c53c833d0372225a154c2a915da169456442a98ada2a4c4a58a9114c62924368833d17e218a407d875d0e8e1f8415482810c892c7e2d284351e412bb65768a9695933cbc1488e50930f122c4a689510c12168c7974651929618145488a63152a168c19e81b927322b243ad8c7f0ca21f5c544912902a212dc4c383c684f709ec1448ef8957f08f49ae40f7928203dc4a8493d8b46470a27bc7610f5a24f207bd0110eb61f5c1a280f709ee44a2559c0af02a52a9e539910a8f730ba43dc8ff494e73fb47e5847b08fa159c95d49e785b63fd24efc23302a5212e116884a939b037c13a49619ba608b478447db8b4a45ea135c9e704d63c323dcd3bb03ae2afa3cac41f08421aec8c446e3952610ec471431f863e0c8410587da88a7114c232433b8f722bfc19d8b488497036406d8ef2807f00fc124c36f02a73474124410b986e09fc1488eb281d73bd413f8e62807f03ac03d92d52482220401080d101a6092c2c3830106060a9401f86350226341423f81331ce216344ef8b1f08461e54977907d0a6209142ca8591205e042c28b84670d0e1a6403d80210b0e17ac4b086a282174f2c18f861f08b2273488486e2807f0c04075803f0a2e22049208a7300f6034c440924125aa00cc00f81df18aa2aca01fc0eb007e49a48d78974807f0c0c18080eb00f6008412580d124820b3401f89df242e2a9c88582450a42418412f89d907c100fe03d80210496034c440924125aa30b4019801f1a1220540ef810b1b3643ac87c84cd0d5600fc0a9410b80f600841258587185a00cc6849197235e2d2c0854d43a0c2108a66ac2291c69315628d920a969740ac2f9410b975e042a559cd0900f6008412580d125aa2acc6459142963f277c5c9807b0042092c068924122d24f54290803f25392bc69ce8f5493bf277c62a4a2d87be3afa25dcb27164212ec58f410b9cfe28b2075c10b15e200841808303052e2d2c075810b19aa2bc24bbd177099a2e124bac975045a25da66ac0210492145c616c6750d3d2d2e66d80330a6a48fc0394af1821603ac12980d101a601b418083030a2e0a5c578824b1992282c616854b1696335422e90ea9a2b07dc6cf4cd5a0c2336c1259197199220b403680d30be6350c30f8db2969720b43fc820b169530b633a824a969718bc68a4af18216145c34f47ff9dca09fc72a45018a023a82147c28f1f2d042e075810b083b3414180425b8ffe107412d42b188724df2085c2b1077a042c3d08d2714e5267e12f8c710d6618bc106934f0b810ac608582b1049123e64cf8437085223e24cfcaf111f513ae4cf88bc84b7096c7b984031bfd10ce2ef900926c50ac615891570a6a13ac2de80eb232e0c0408587a11a4e36dc219803300e6205405b8049007e091461990610be622f44cf8c98886703ac1df42b184a6042e0858302846b07dc756410b8562042c01080eb0496465c010824b0466200c180806d00ce034c0688fe1046a04cc15a82450d6a005c9b08db918cd08d60a58c7a82170c0c06880eb056201b403380d300420a54180823504960d5c1198803185a22b408582b5057222a411e85f301a20c0468284210042441437184330316127c6e08cd4846b0c04158829500da019c06980d1004203ac6a9824b046a2d2c2f94db59c4608b47cd4b4b854a00846829175134e3afc2d28cdb1695354e18082b1052a0344036806701a6008412582350042) (ReplayFast.packedGroup 6 0x2d42317c62f14a902e6210841f01724f12158cc03056105be0cd819302dd244e5918b71068e2812488ca9b069a271a44cca73113105e60bc8460851f0a3c56284411f250ac615889110856244a448cba90d9a1b5c5d640b5816a224253ad1af180d29be06f84ec8beb21f42fa4a5597360bea524c7c71c9528d67b083eb1c01279e40a82ca93bb4d1c87141e18c5e07824d9cfed05f526c60fa82011f46424475140c9813203223fbc6b30d761afc3fb49aba32e3f2c2e3498785ee00fa147c28f14690efe8648fcb077d236e6818b2f05ea236a25ac661096925ee2d38a7692d32ecc65944778072155423b434f92d22d0c1a789f492d30d141a18a2487b30f6400f46118b4e1842173c1cb1f7d0b5632c868c859f0b5416782e715ed17e639b8056810f021c2fc48b9844238f21ebc31105850ed61eb83b484c7098c43747e991721fa24b2c61f1ff11bae2f286ea87df3ccc79d83ef1e8d258e0108db7197d24ae46b920d11bd0b8604b892b13ba24bc17089f887f3347c1fc83fb1f4922a60d088a892bf064c0b84939816e04ca172c95f05ca24e44c242e585da0b945a0495f8dfa2ae4179896292730b9c4d8492da45e2ffa27cc5a70ca613e2461c4c919dd18564d589b3090a26da23bd06d0aed048630a861b0a6102f623284770241022604480bc8f2731d4298879317dd22e645c82ef1a8d22e645c82f11185236e681897e8a5f341429742e385c6296c51b82e714e9060694781808eef2a4c53182e7147919ae46d8aef11bd17c67908f1d0816376a19dcb17062e122c0c34317925a24e44c5832d12f5061e58d833a81ef03dc0c387772626274412941d98b2e19aa0c3c0f702a6061c4a981d8830f03dc0a9818703b3257c1294187830e07644cb8cba83b3061c9dc80f70dc23f940c881530466200c0ec8239062e1f8c61982c30c5e0c3c2a48dc2862f03dc0c386e1218609240ec926906be0c5c1cd85850a9231ca0c3c0f724d215ec2be80f70dc23f940c790c30bb6054c119880303b20d7c63886b3030e15f407b86e10bb6054c11988030af6430c0ec835f18e20d8410685310be22ef20c3c4f1030d076609881d901ee25860a9895f815e27420ecc0f703b21d968b5825283b3076407b84d90ec925660a989538dc244423b2d17704a5076607b876504a61b8428184cd023625640ec47658eca24f6191869e9277042468293d103dd07960f2815291ab235447148b594721bf42428a3c81ef04c407b47658eca184a175c55d18850b8e1718b2505d62ad23a1c20f04891cb68cb81528adf109405c910e85270e6c29842258a92424208dc09d0136231207bc225023603dc13c84fb064622d40a98233052602fc49d42939f5235f4753856f0e5a4afa112c743044a15242c0855b2122138c2a785150afe046c27d8cfd2142363c7fa8b1105264e24745493b845a14fc69293b11b5522d63a182528b8f171c45a48eb91b210dc53848bb801a0e4a3a1c11b0e860c8c27d474382361d0c4cb8ff4916b02ec12247e99166238c17988d68e87046c7fa87e302a616f43a183c50fd209144ba85350be649bc16247e9948a0684818863305911d0e08d8ff51622008411284e319fa054c665860f11b5144e25b907e844b046c34c412188ca119c23a933a8237048408d8b291a660c8c65c411b824208943a185131972046a289c2390a2615823a1c1211a6629141128187277614b45228fe10e85046e010811b129622cc04d84371b2236d46708c5b1a411d0e3f18cf4830f1f8c65d41218242151c11280211b6e09242ee85db0886061c59491af0af614c43a187e9064632723f4d1af0af62ca465c8d3720fa22ea191c23902a50aa62118152830f061c09085472776265c5218b74830f08942ee81210492176c2218547004236dc07b857b0a621d0c19182a90d3e061c3f143238242151c11280211b6e177412485db088615ec29883230e851ee61d78cca82431fa40908996864729143f14121844a176c2ee8249004236dc07b857d0af61ee411287e9116a165c61c89fd02420c8c66548bb8bb6008475f84eb09c6107a45ac22504921fa407b82a7116a18d43f148b58a522ca4656829f057a1d923f4c22519c2184c65d85db0bba092401080f70e8622d49dd88bb03160c5c3f48b74917746bc9dd8cbb1b6e1e4c31a85490ac22d7245ac5db0bba09240108db70afa15ec3dcc53104120a7a3a1cce119761664678456184721d0a287c18b0ac218da12bc01100263a1c00042258f72089412b850f0ce121be31782c48f73095c3dc8224909733a411c904e8f73332464e478982a6094c05782448ecb35040f981fd045a3442126d197049919461cb8586844b095c65d8cc91a82212c12b4223844608946f1461399ca33ac4b042a984720aa2306cbab09122e62297d2bb0901046e08d822d12b1143e2d28d4089ef168c5b643778c26143c30643359a9e149212bc0f706ee2bb427b8257129e0cd430f85a5236d0cd612b894f09ee0ddc57680f704f225442d18435098a46dc302886f0a5e190c19a8d811cde018c96b80028a5f46dc7968d571e5239442b8845d17923c4a27bc37715da03dc12b894f09ee18fc297861f0b4a1942297c94f0c7e2bb459493bb12a2168c2978651886a3e7a297c54f0afe151c6b087e289ef0ddc58f8aec84af0ddc57682570242))) (q (q (ReplayFast.packedGroup 6 0x83e0d080e9016900060008db708ce119410886dd1162073c26f868d06060bec1b6820f06b2054c16a85bd054e31dc3a0863508aa083439a421180020c0c23284671b6e0bec1b6810704ae34140a9821106c2405c3a4806f2785084698982110179095e000830305f6041c1b6846508ce36dc107815304ae0d841ad816b09aa1d24946823b047e26bc317425780020c0c17d810704ae084680b80690421095e00083032626119c57a8ebe8423405c0e1806f18a5083e2be854c839f217c8ab40ad84423712000c1cf05ee083c23384d5015a000403783bb077e054c1b785bd143e183c5c240018386119488f9053032a0f04253800115aa095a056c1cf08ce083c26a82f7078e02b40a983bf00de16f450f8aad1709083e0e7846508ce0bdc9898db7041e0a5416a857d04222cc4223896309c2217c1248153054e11d41e083bf144908460e7846708ca083c16a857d0af60bdc9898db7066a01a403782110dba054c1b785bd183a31dc65642119b621adc8d4835f042214c219ac1cf08ce119410782d50afa15ec17b93131b6e06541e083350dba217c2ed850e866b36dc6d88acd09c10b569898535078e02b40a9812b025201bc2de8c1d0941083e0e7846508ce4c4c6db820f0af615f419a844709c21b7416a4335839e119c232820f05ee4c4c6db8335025604a4034806f05421674331921112fe318c25087ee866b073c232846705ee06541e082a12152159424f82a6841f4c4c8ab83c7015a054c64d8938839f36dc576857d007e0c041e0836d039e119c232820f02264c541c28b31103e0cd414a8bba866b00fc1e083a906020a841578db7006a007c0598152841f119c26a846506020db46db928d05420d440b5816d00023d9c56a820f0836095e2ee8118841f0cd455e84231149073e1c1829515da0c041b6803f078215f42bd8db7006a073c31a8af907520e1459881ab003e0d7c59c820f183d073e1c1846508ce0a54576830106da00fc1e0857d0af636dc226845324c6073c934850b06be063c60f41cf839e2bd436e8c5904ae3d9c56a841b0231113614a803f07820c042be857b1b6e0cd45cd844d24d21b845e4835e889b0cd41b68db7039e054c2ee8423133e095c7b3438395da0c0401f857d0af611949e582a10cc642a4159825f0c020db40d58db70afa207c23383c10af600d422688ed075202f468d801f0dc2063c0c980b3070628a4048444d88ca11546b5845308992bb657683c6930b0eb45d18984979b0db466383dd07b60adc059430986124e6a5e4c15318e20adc4cf46c197ce1b02512c06900de289249cc12b025201bc250c4a1235224e25ddc74915f200d49e14bab9a7a21fc20593d8962f2c5c6f94abd98ca0b2c0d0810f19663d9a42dcd0d1ac9113623284671b6e073c22691a9017a095c42d48a3957a228a5d4ce27052236425d1c1bf18412e861a2837497371aec50582cb021e2b5258bcd1903f6367a4f8c9f913ea12144f84a25803e287e00c85570de525fe23284d30cc642a422a450f88da143a35bcc1309c107c631981f087e31adc1f8496d92da25fa2fec7f70bfa31ba50dc06917c9275e4ea89d68b7316e458b89c89123224450f8a25097e286a09cc1bd0272031a2bbc5370aed28ae8c08a2b098e2eaa58bc4c715292bce7b383c0862f0c5c02d8754946b2c5c21b87548d6f1adc51a49f3848a2bcc37943a38746363a409c9f5097227ca030d0030a76487a002c6f7000a018216cc81305b123d63fb91b29123131c47a463187fe368a1d3c631074d1d0e27a88908b271b3c9a040b381661d0a121c59304852e6625b83ec971f12dc12d4b8b862231f2420c2ef10812dfe0e88bcc9547151c5514b7b89d230625bcc6bb17d9266e330899a90bb0bc442e4b7583922e3a5aec1d3191104f6261813c8f0f06ec3c34b519d524f4a23cc6bf08f12b8e1668b7e8b5716ac2d687b293c72a3425e8a9290b7216c7b3481385e62b8a1d2c3a50bf50d2669082011c4505d6431817486630d24409833113c52afe55f818a8fff1ffc6c5459d88ca42a4908920f016a167400f4b4b91520b1a58fc09d0136233a556cdcd0b8d21ee409887b1559090e12192f4963717a421b88b6850b0a146958bba962301bc034801e8fef1aac3fb42e585ca10dc9ba4af7944613045d04aef9e363c8c31f86431f390e5e1cb83c6959306fc9884a1d898e12e450e4285850e0a141448e5891df0bc416f88ee84df037c13748f589962b221d3c3a708f51d563aa927511ea0cb44694525a06214941224a17973a0d1c50b4aed930e0c0256bc1430121275625c84c713a9170e39784210b860eca493c049195d246e0cd86c3084124564e189c7090a26fa05cc4230f3602e242dc0b510b61cba3c6c78d0912245421c842d17152456493842b12291e363c68439085a2de23c6c91b08562432239c4890c4e03f43c684728f3b2b5c22b879c95af11ec23e86ab25c52ade0ad8b7a955f00b40158d908fff1ffc65349d3955e274c55b462f8c5e0bea565d2550a4649623f7cdb70aae2fac3f743e3833610941f145fd8bfa11ea189c2b30626062a2fdc0b5084915962b285fa959313045d147ff82ba057c6c845f98bf2007a13ec7ff051a09f472244c995362a4c26489c6920b3eec21c84351209191e3698646956b2a545348a9b0e3a2542539cb03086a) (ReplayFast.packedGroup 6 0x136c08181072416146428e851f15b6061c1a89306830f072409781a3034201c40328021030d04b6096807103de009c028829f2416147428c80210392433c0979075020609dc5de81530f1226ac35690f914e627f20f7c12d01a201c4905851f0a3a336c035802700a2072412489ed003209ec8a38fe506c21aa4142812f0dfa06640838be104e607ba13dc027039204b4032806b00e2482c28f89ed0a3a14640108cdb00a2061e00c812f033204240838c4304e609ec2e18a7b069a323c45f8c49030e10d49ac427b84f64ef40eb844084f709ec56288171f2509ee13d8ee0869b2b140ca412d81ee009e1a6806b00ca04a4013838516ee04b21c2c34d00d60724013806500e204a4905851f109e22b422b80e9109a0dbe124813286bb277c401434d908a009a18dc21f044228ca031c9d500c50b468ee906104321994256426584ca14c2147cab301a907be48b832110f506568d28ed6804f009c65a40eb90d23e6a013c0eb00e204a4028802705ee0a84905851d00d601940e480d102a60924383831b1035009e075882d004201c466d802708ae01ac0328051039226cc0ca91472416146428d83b305f603443ba891b14e60a3a0cac051004201c466d924f01d620b4035806503920bec0688775075a227c905851b0a3a1b0c4e68917158a0e12075c071004e115c035806502520724075905717be1aac35986bf07623034905851b0a3e1b0c2c540eb81d60bdc0388027032a1a1c00b86812416146428e824917f106560ca889d161503ae66d802708ae26cc1938027096e01c416680510392045c01080eb05f606540f7835d0cda451c2248441277a31240c393590ae610d48728b2483df072406883ad0ee90656038883881d7009c038806b0252072401080eb06da0acc0ca8c1d241614749438707181a17220cac1d503920d746dd8269109a1dd2075c12926be07249278932804f01ac09480510392118c07582f7004e20b40ca844b109a215c150921118d2483a0cac05108c60a84091d21108dd009e010807101d6161c17b805108c610f416681c9052a009c223844b12e24fbc091801710720924035884d10ae0724010840f1fb5048e0ce8071101a045c0ca8122833b003c41388351076221c421419597d231e461a845f1a01048e035884d00ca072459c8fda804f03ac01082f700a2118c09493ef004e005c124812303a607443c44123824601ac03281c901a2054c070813310ae1154045852303de1bca013c0eb064e0084038858705ee0144231850f06de2fa445093bd05a20d34406819d089e215c51583d5004e2c0c0c3819516d1143e075829500e20144094850f1616003c4ed450f80e2045c2a682d10a1d15367318ef51f4e00b430590408a1f01ac0328183967204b6383815281d7060c416805108c604a416682fb249e0a94250812d01d51286038806b0392112c42688571fb62dd40a68fb31aba108c65e40eb80a2118c416812300e211bc9f7880d01d5112645f8ac51f5639949518ef683070d84028846300d604a416682fb249e0a9409684490896060c57c8a0b0e0e074442b814d06b1060e0e481d504ea0c4464a412d8392451c3368cdb00a2118c038802108de03ac0968ac508823eac732872b1ded04b62378071004222fc62482d1030e048c09640eb99b600840758441277a39ac0c3935903062f4224fc695024511be0ea81232519103e0458788863f0c7c0a941238392113c3fd885680a3152c028812302610eb60a68b94870b3cf47aa83f71be50d365f481f71a0106565018aa5164216c48704187a77a04165b4857316d503ae2c380eb158a3e8a028c051020904b60968ec0830715cc2e78801164904b624289ff097a2d5a082c54b0392482c412405188ba01c4829910108ba127c0e4807120a60e4422d8051203247742578105053620b45f2808f13f504162a5862280a311749f7849f00a200844488acf053646e41a78f5280c7275c2608ad280a301c4829845d2202127c031810508ba116c09691dd09ea01c40e4905323c2065451580510536061c09ecf53045a37c2096c49f00c6041422e84f5112201c40e4905323c20654166860500a20a6c27a8891004204b44f8896f144d04b6010874309ea22440da812d168a2eb45d2834716a604f42018bda825b06d41c58021086a060c3d3877d0b8a39b47a98159081d014627a80710c0a00846de86fd2162014469e891512222a6c4368a9680c7041427a8071223e07248298775025a040c237845d08b6152c08b849f159e09e414d8bd31456008405f8d791362018a082c1c900e204b4082905323c20e44166845d08b6152c3028021093e1284242834d05362f4c4168be5070a2cd45418b9d142e13144ad9091158d0e1641683850d72023c34f4385890a13d4448850f0da613d421a838503060eb40e089f0870b15cc1c2450fa3ea297c5438a7f19621f021a6c54b08ba01c424f84a1090a13d482981c923c2065430280210c4636f480c9101112242c40288d3d15062a1c51c8915069a21b2250c4a1053625d2250d11f0392414c3ba82fa893f01c488f81c920a61dd44ce444d898e12e450940639cc635e41258f6d00c5106e27a84c710250eb62638bb8870b1ea43d587e10f96175c3224383875a2e8a19ac3ad130a06dc47d42d582863ef45fd8b1884af2a44108c5a11529)) (q (ReplayFast.packedGroup 6 0x74c00f856b016605ec54d855114b115ae33181528aa3009c4a78a6703720b343f18a45150a13a401086710d960b6c13c8653065e3f1c3ae87590eb61e3c3eb85a30ea2143c06b938b0b5216bc3c4856b14f9035e36580d70b5a15448f8450f950a009c4a780fd0bca179c2f184710a1e2ca488289c682f701b416680270fc60b6c272806703a6007c059817b14d20b3401387e3148a297c31384e905b6008433881530b4618f43318a4f0672098a331c6630416097c35d86b5265d18f601085a90b5e1e2452e856b811e20c2131c6530da247c43e487ed0ba218f4339417b8042009c33886d100da0b343f182db09ca019c0e9801f016629141b182f312a2251c274862702a621742d1817b0f12198c102808f127e19dc4188653096e25143a285af12521624884842f199505ee522894709d20d8c35d85a9058a095412f893f0ca647c43dd87590e9a164c0bd830a83a7003c40540b3804e0b6c01080170166074c3c440b3804e0b6c3f182cd016614a428e82628167009c16d801700421e240a9802705b6005c03682cd0fc61394033801f022a02cc2b592f110dd15ae013806d059a1f8c16d84e500ce007c04780171062034c2ce8087022a0afc5ec92f10b1a15ac34a46b9804e00844ae46b794ca298c52e81bb188d1a56298882b01651a363608c2a8d0f009c01086710856236c53e4683804e1d920f5c6b30d5606940f54665a33e23e4178866a8cc70064005820b0de5191601383028c5f0b3407b407580960ee403a4079822a094a03bc077004e01e2305c0d10d79180e3558a548c03107c39783b9223d175e35589188b930c0c980830085271a0c33e8443052516ae36a8644818f06f406344459b6e003400988ac882f197c97243cd9056093a0b2cc7b02e1029606d80230aa61b9c3c185ab0f66497422283cd014a105a060c185018205922e2c09d13e911d60108db70bba15241db855d08da14c42c8847524560eca000c02100010cc60fc83308b87009c12945818372122431382f3248d153e5b492bd1645145628a86d72615145654886d11525085e57983c683df085c0c54115822a0eec0f743a799c6375208ac115004e336c01f8c7284f73a3c5898e92822b336c06980d104b63afc2e1827b2236151c16680270042161c28a857f0a9e16742c093271b1e2ecc1ef84590ab60e9c7f08773026604540c5886f0d062ec414c869e84f7151c75f825b059a009c0108233232e19d4401827b0afe1f8c9939091003a21ba2e1ccdb02a6465c33a871105121a6431f8ebf04b6009c010857f0ce20f6c24189fd0b4a127401883fd203a1794715459d86da1f8a2c5d187157d15366c282211b2d147e013803e8a1f305482c44ef8c3e22c226ecf911f2912b603d80f68957133422388670a121acc982427183160acc13842838506457a254c00d002601da107c19b041d07ae15b81ea8943130c89d449f94ca4af4548446fa70e281a22fc391006911562d089b688a71aac30142178b2e085a225cea1276235d2224c3431659110659083431405103e5038b2516ca1e645b943e3964628145b1879916e10ec67cf822d1c4d0eb67cc822d1c410e1650389ff091224c21b5ca1d15ed0d3601189e486632734165431188a6498a132c22d1d41022e0458b408393278c4e3403d807a2e9a038c08d00e213720cfccbb03fe06520cecd43135504d62a2813481bf0884766408b965e10bc5a2407189560f82035c08b01be0c6460440658482309a013c065039204bc65a8071004e041c5704065996a04a403281c901a20924099815300d6213a0c3d36d1441060e50284351405048e7ee826481270d2c4514065824601c40498065004e0724068877515c1039601080e48247019407b4105820a29c2078c1f31d21024e032819901e101ae119880280cb32d403880210b0e024c0c18123030e072465a914705ee2e24416806b00ca009c06887750d863afa0c3c12305ee0db40498183105a008465a80710252009c23284a108de245c56286a28247092417d8cb50126060c0918619052e009c0e492ef105a01c40358065025203440a9871b02664fbc7f2882b08b21aac82b818720ea442c29083e31d7d061e4f98aad17b1060e0e48cb5228e01ac0328129059a009c1b0829b08ce11942668182812732d4049802100e2161a049c187105a32d4094819d05ee067c17b836d196a01c4094802701a2054c38d809309c20db430d88590d0619f40c5874117260adc33a85c081270db401381c908c21284049419f86da20b4038802700421194250846f122e2b142208f4b045238b20cec24905f632d40c38123105a187c3108619196a04a406881530e3620ac270812901a21c6c0e48133004e0084230809301c20672091c82d00d604a401381c90542119433190a904ee048c908884d075a3f6a0cec971081e215a0c3ccb500d604a40e4819d05ee0db40688153026622bc0c3419d996a04a401382fb0536119c232819d09c20d7c1b5849e833b009c14d8467002e1a1c340819f049204a401381c9004203440a9878909de04cc29c8cce830710f40ce818284f7129463d41ef8042161a0d1d10b048a171c57e40e5a07229ca028c0e500a1061e1ac8315029205341888ca525f904b6198887a80a302342548efc804f0724013812d026201c466d806b00ca314c0288bfd025e) (ReplayFast.packedGroup 6 0x8466481d30ce21f8c45483c9029a03e4665414da4d243ac26684e48117009c3f180b30042332406b813b11b603ac17a80a900da019c06880d303a61674431813302262cdc882802705b600843388ccb011606ec2438bf50b460c241ab8b488277035c07582f50152009c036806701a2034c0598149278200843388425136a02e41ca8b3701fa04ec8828ccb0376121c3c384350d42418a09dc02707920bd418282db004219c43f182cd19b241c407c8ccb21f245d4355813b09c903e636b8487034d03ae05480d7004e01b403380d101a602cc0a482db004219c43f182cd022a26242b980f9125e054c664833701d63c9c2118981029a332c2428ed11c5a089c7d4414d8792009c87c91750d5613e409dc3d5109103ae05980270042332408a80d70ce202a44c488db085615cc07540f9804e02cc03380d101ae008433880a9131215cc9e0811501f210942c686a281f3009c036806701a2034c059814901520454010867103a6035c4c487e30b3a218c099881505760c8c04881131302189c07c89830cae15cc44986d106ca236c2d78b7b0f6e1ae43e490d10ba2168c5db40f98ae6224c368836507aa236c21585a50b5e3bbc76483070b1102a606b802700da019c06880d30166052418281d3004219c43f1859d05e20bbc054893710c604cc40a832301220f2407c89ad07aa1a1c46d85af2102225c3e6817f0ef503e6249802700da034c068806701ae0bc417780a9126e02cc0a48305004219c48828ccb244a420460540a981ae0bc401382ef00da019c06880d3059a16743f180210ce20b6c0e980b3029205344d484e90db20d9446687610eb21d5c054801f102a212438c86250d5618cc4d691170cae1edc2d789a308460f247f287bf199502a601080270ce201b403380d101a602cc0a488cd0ebe1f2c3b087570eb20cb40d9813b01ae0bc417782cd0b3a1f8c16d81d3029a26a427486d9060a0d940ba89ad0ff603e40c6817b047215d4047821b12ae02a446d417b82960bbc01080270ce21b64178809107aa334c46d8687199616bc2ea84cf08a905d63a584e906ca1f8c32b900d1a8a0954102817511520f243df8855199649a44db41758fc616741668133058e023431280b90f6e16bc46d414d804e18d47f881131092095409987fb026e218c4d68175126d035e013806d00ce034406980b30292074c16d80210ce21f8c2ce82cd01ae25040a689470c6a3fc4089884904aa04cc3fd813710c6252449481758cae0cb446691910615053601080270ce2035c4a786d1128201b403380d101a602cc0a481d30fc6167423484e90c4e054c11c81e7029a007c40a8b7f0e3205ec494414d92820cac4a7814d12522b5c1e4817512a2168c13185af128a0f5432a894882eb0b6c868835719962ca42898174829b253c3688941036605344a2842307aa05ee3ef8948829b2504195889681af035c013806d00ce034406980b30292074c0a68327066e13444dd414d804e035c0a681bb035e332c88289ba829b035c53380270fc605340898a5f0c4e122427480b3004233240e9806d11520f2440a806701a2034c0a486710b4a05ec53083d514ba1adc2d784cf04c629a20bdc5a514ce1b4409f865702f626ec8828ccb086a12e424d417b94ce122404e81a7114e332c8a38a68829b009c010867101ae299c368806d00ce034406981d30b3a04cc0a5886314c226ec2d2809d114e1bb453491751995035e013806d00ce074c010867105e61b6406b814b10c62a343ef89c681af009c01086710b4a01b403380b3004e1f8c06980d10b3a04cc08982bb0582074c40a81b9004219c436c82f302920b6c166832b19923f1c5a5876107921d5c06b8a9b039212dc0bd8c4506ae05320e4c2f3004e463c54684cf165221020bdc021004e19c425b8c4502ee053666581c90aa20f5453e40d78042009c33886d903720cac7e3875b0fae1d743c7875905e61f8c06980d10b3a04cc0898a8509d20c1416d8279022a19b4329913b0ea212dc28780d714323d520a4c0270292053452c8a4f05e624fa0a6c02703a60b6c01086710fc61674166825f0fca04cc98082c1199231445a58325063a0f24325832706a205342508a6714d229840bd89ba89430bcc5088a9b151a271c2d184a0829b25044a889491252168c2618d128293009c0e982db0fc6167419c825f029a007c07081490f15053601382db0fc6097c0108671029a33249808091063a31441e4832706a2139427c82f1142226dc49b89ad0b46206227cc989131624bc4c1817b8da205ea272c2ef05ea33645a48b3d0d9605ee2d184c3157502ce01381d305b61f8c166806700da139400f856b02f602cc19cc33905de0bd457f433992f20bc44b940b382f601b416680270fc60b6c272806703a6007c0598a45004219c408a836506721b442b982f505e22edc44989810ca6189c27c87b70f92168c2e844f985e20bd42d785b111b6255421183d515590ce60bd80b3004e17340bd80270fc60b6c03682cd09ca019c0e9801f0ad602cc01086710ca6168c19c84f905de16b48828ccb17ee10d488a45ad86be401c49b45518b5e10bc67644f9859a009c3f18a45166e262419c80210ce2168c16d806d09ca019c0e9801f0ad602cc27c8ccb220a0d7c80389f889f30ce421a848709f105ee01387e305b601b416684e500ce)))) (q (q (q (ReplayFast.packedGroup 6 0x7b62a581ed03cf0abc15e82bb03cd07b62fb854b0cfe1a140a981f1003506960d281ec82e705cc1ab83550d0a19fc120827104a617dc0ea8cb6848305cc1aa85f706ae1a2413a800d002607540bf87a101ed079e2fb81d50bda0b2440f824082e7186c12986dd09be105c0b98f63240905ce26f82530dba105c0b98fc10bee07548aa82630c6615ac0e1830303cd18ce14b81e783ce0b222f1c5e302a518760108db7103d121e1198803105509ee11e934880534c2435884870051063613d818c8c2309ec353460b84f61eda2f6c6850cfe062a2f3d0c91919179608384188bc7019418044e78d521b7477f4185830a3172267c547088614c2255c4ab0d561aa4267427b910a08b42734005823a00120e4c543039103c6078827a8bab01bc56d45d1804e25aa0fcc1f90ad511160e180270889128e35a84a30e5d16360048011143515c60de92d086672f8c0a180d08107163404140a591920ccc473404182123fca011c1bb01fa189c36892f920c642fc3d487a500761f843c080fd0c4e06ec83180410da246ac2f68c57217e17942b88023014a493219ac6d50e7e0cd2185c30b0d3d173618782708483090412745ad8b5a1a42170c2e1116d16d6116854c8b5f399c1168d928b5b0d6432f868a810f021c8c3459194ce125c54945798b5a39f21fdc5910b69020e041857881e303c41fe84091d4103c66d783fb1b4d020e04180f08b5b07cc0ff8e9e8b3b07cc0ff8eaa8b2307cc0ff8dac8b1b163467c84090b6916360f981ff1b5a1024755424984922e7a06bc24901ad11d61248474810f0924043429384920a4a2c5c2490c150cc612483308b1309242c54271849209c2035c24900d50196124806484df0924137431384920c4a16ac24905a915ce1248a6e8adf09243c9456b84922732175c24905d5159e12487488aaf09242c845518492331a29ec249192d144e1248c1c8a1f0924614450984922efa08cc249023113e6124855689db0924276449184921242221c249088513a61248718873709241cd42a784920a9a104c2490411038612480e083bf09240ef41ab849206aa0c5c249031513961208ca8887710ec80944d184921b7432e839a899f463422389ea894309240108db71ff206ac09041e783ce054a093c1b9024d126e9f88a77098a29c224cc6b3184511b65398021120111561799370883309240e184188843041c7f941a78dc2069a183c033060d0fb64f484390ea9022e8cb899101150f5e2dd91970add07be72b8e55080636220f5c24919d208e400881eb03dd0f2e1e58229045a3d621e5ce39045637da1d2c19907ad0e0e38a81248703150c148800485b30b644b689a286fb14fc1f34333866623ca0afc1151cfa15e41fe85b482b3056472b8d9702be39b21b6c38101b646c20d4c1a913a5057601080271299056e24e926282b3056c0ae81591c65056e6fa815b1ea50cde0ce8152866b06cc0424073800e01ca196c51f04a50cae01f812b1fc90c7646c842d14d50c6e2718000861741844c889d918210c1e02583b900ed0bd63b68b3e85df22e472f410b8636042a165cb9305950a161b686350355098e32c868e8397388c1ff8e3104c6388c1ff8e31050a36540a481cb0926498c0ca42c18d8a0652142c45d1c6d098e22b8e2884b30a649564005805a29348fe80050e4d094606c85e7213d072e148853d0bca3fac3c187d30c21072639287c70e4e00b414885e50c3a4b0a0a4c1490806321a0a4c1491c45006e00d8694802b00540e541418dbe072203ac03300e9040e0818140848701343ea423b866a13d41c14227822a01ea0e0c1c109ea4d940138ac88437199c5c541e38b7a267a0e9c5671131072e00483a4830315740c041c98cba4dda0d3c1cb099a142207fccc5090a291c54380ff14a5061e0c384350852283a0d1c007004229ca0bfc1c31159037e06f8f9e82f705ec36986d5164105ee5b586db164905d680c886482a31914129414d84f20c0a0a5ce611b32100c739414987ee3e0a09dc13b09961314501413b9b1a2db2030c55500c104ce0cd895e809f442c2e3804f0345043e08782c28227319487440f9804e0942071c25302a616f412240d78386009c6db806f00d204a43a488ac81a3070c0138db717c645745889052816708ec0a940a9897212fc54a408b883e090c210408383fe15e2036c24908d9019e07b80078a3e001a00ec01d045a08ac6cf401d9d1a08a46d7400780ce02a400e8027022a02cc2c6806d1dc63c541be8e8300863c846f18f2d197633e429d802b14f63c6404192c10ef21bbc394800703c609640ed406d816602a400e8115004208b406b8dda80cf007406980d100ce01b40458cf503aa48bc04780e281d70a1437e40d788060ffc2da8de11bbe173c22e8151152d02ce00e8c7281530084664808b9976007606b80eb05ea02a4013806d00ce034406980b302924f0416d80210ce21f8c2ce82cd02a633240458cd9026603e47f686351fe2044c21e8849003a1fec0468d05167a163432b870509320fb45a484d9199504ce06b80eb05ea04ec34340f98152035c07582f5166e02a406b80eb05ea009c0e9806700da034c068859d02ea04cc0a58b3d01660524182808b20e2336409d88db004219c407c8ccb079605320bac0eb01ae022c66c802700da019c06880d30166052418282f520e2) (ReplayFast.packedGroup 6 0x1934148842d0e424ea43b8837f081903ce07989c7098e162c54b80f3138e13d40da86e3067906d627a858b0a2a2a5c07989c7036a009c2c887b1177213f421793bb165202c453e45918ec6429c533458b8042238c07989c7086e131c19ec88f14cd03ce19e8a970042238c21b833d152e008447185b114ce03cc54d834510090cf62e5825314ce0cf42c588071535162e19e802714ce03cc189830310020d5c62044d7847a086432d818a867b008421a8a9681e713d419e88e301e62a3453386db01ee016425c8fd4867b009c189859100ce4eea079c4f501e6009c189894f0b2243d482340f394ce238c12982fd064e44c405f84f5107e131c25c89c7151a135c87a8a670792176407986fd01360cf42c5901314fa2ca49de83d50baa03da2ecc2530b6313d4166802111c610dc53385911a62200454d84b709722a340a390f522022ca2264c4c9152e2a6c4e38a670b6244bc47145b194ce0d1c82c875b0fae43ac43b84cd1519132654b8a9b14ce271c0d98a93099228c42d887e689932a5c4e38a6715362a4c87688e3004e13241a3907f22624eec594842f1e4e29f2058c0b1000e4e242ec463d83be01ca319c98f19f517f693080f68ad700cc03941f183e208b41148d5e8a1f150c29f8f9e834b19fc342850f00ca06922b1ce33043e3b5227cc57b18d513b6276829e89bb176c2674031806200ac6fd408d816a007c046872e87f3024c1b0802c866b189429a856d06690f2e1fc84dc8727443c9e285de811b02341b743198b2e0a9a127c631049e38ca168c90517ba2402151c8370c8d03ae3cd8563084900b6075845d0ad600b4075845d06320a8c28f817708b6336c1589157153a1a7c27c82d1112204f218cd3ef007d03ae016851f005a0a8c66d80eb193225d41e5919f0c762bc2075c32b0dc20cb2016c30719b600cc01683930a9603aa016c1ef0546336c003802d13c203ac22d845d02ee0c643ce917727de109a18cc0070546336c019882d05620c648ab8069153a2aa444886651e090c6615884eb0a6a11ea151c2a307721cb2151d20b0a36152c15185fd06323d1c1168dec863300cc18c89048bfb482c2a580330a9203ac01f8027210e1ab4958456b9e8e3d0c2058dec854700cc010856a805b3d042fe802c81d70a8c075402d9e8a3cdc7808633050e00b497946339e8a07fc78040eb97c203aa18cc69f01a6009c03b924103be086418c82a1007e0b6c309462f95e208ac66a41d5809607522fecf010c863d122f0c11f178101ce03980768b83070465189f48b6b2ab411c89aa8b373f8c1208c72844f089c07b458b837a028c34b90de8aef1e7c63d83dd26c22e041b7439788ba0e5a255c4cd0955042608491488737412c1cd4571873616122a6c5b50a9a087c71f424f8c623332054c0a9049e2a3a2b5c5bb2561159604782d124c513c69058519242d12a608e8d9085af235447782d68863009c18044278f1a320c4d0842d11810d9e1b3836306ca2b7a11bc23710210b5e47188fd05ae23c220fc63b24ad105e3028462879b394472784031b0d06161b088cb175e37cc0c283cc82cf132c0b39058830b01644658361175e105c52d88d914ee26f436790db0996061220bc07b022e12a468a81ff0092249c6e98acb1bce07bc1e18dc8879b0d845d788cb1be637bc2e58d1901ee0b3420f84171bd208042a98361175e25ec52d8a77146e26f41e6857710f1107e1b08baf02a608cc4658d191be62c5c6cf897b14b629dc51b89bd124614dc43c441786c22ebc16688cb205e3724100897b14b629dc51b89bd050221e21e6c03b0f861bdc35281ee875f0c8c27843a1823e285219cc0211b6e1864310881e83c72edc4a882f314d1033616683a1079a177416d87e3148a00843f48db70626430c11d8ccb02a612b407b857b00b20eec0f19197082e00a45948717075e1b6c19c80cd21ee324220bcccb082e236c21881f31d39105e66584170862381220bcf950b4e2ad21e6c0210afa12b21d0c2cd004212b42ee87e302a60c8c01087e90c5e0eec8618d0509f6183c3dc89fc8627137c68382da83cb002400881e510c10bf636e901e857f13348bb42758dba00041c78ae884e71b54138c0a30ae109a60c78c2484c706f4928424f898a2a2210dc1770536118a0f8cd29045634620f6c29510d50756022842682f314a42fe41738dc213342a840e7804e0a5c181400d82e600340138516801b05cc14c8689001a039c0bc417382e603da073c1730c36039c14c85f703aa0acc18185ed004e207c006839682e71a2414c80e7000e00340bc92ed04d20c3c30d86850cfe17dc0ea815303e2121c09085ed06260af42e086f3121e0b6c13540e78bee0a6407391ad250e1a240bc800d004e0bf40f340e781ce17b415f82b30bee0a649438173001a079e2c580f682e71a2414c92ed061e039c2f682b305c632ea073c15303aa2162006c299001a05cc1ac400d8a9617dc0ea81e704d2003440f8cfb134a0902006c1ed0bda17dc14c92870d12079c073807d04d20064006830f0a9607549348393049e04343fb83a10435093e2b286370a420f8420f82b113f907b62fb854b03aa0f320f3c5f7053209cc0f68299061e152c2fb92870d121a1433f81d503ce098c12781f10b8e121c298859b08b61782131c54b0d0a17dc0ea881f062633ec120ccdb01ed)) (q (ReplayFast.packedGroup 6 0x422c21285508197008c01283570606030e0118025096e341c25b802302ee008c0e1802504a61b740a984b700d6030c065926302ca171c8808c5f1f7a196c16a8065025d032e0118025096e01ac061844502a6094c2de81c30df61b742488d5b096e054c11988030266440412986dd01da038c02480cb00de218a076c4b72202050c62f813303861bec64584d70646148428d8529173218dc90580d70585030e25b81c302a6094c2de86dd23c23c7c880813301ae030c065838905f5032e4938b9881873ef493182851b9501ae6d0806b06ae0c4c87a90d1060602a65948ff480d701ac17e825280d7051c0674025804a13140658a71096e008c0618db7004a131406580a914c6237c12980ed0206028c53c806b02ce2a02035c025098a032c06188df096e008c53180a904a603b40bf8ccb0206028c53c80a1145e183c1ca894b012a1b3c035866f08e5040e89988de81db12dc01180c3004a131406580a911d60ffc035c17f1296298c367806b068a298a065c0c304a645ac0114025804644140618023096e02a44728a95086e29a4065802501da254454a80fd89160252076c1bf0db62b42065ca9511160c9c6688109150e121404a40c3804612dc01080270cf602a40a380c3152a2a644a88435013e29a48b98094818719ec0548023096e13140108a910d96009c4a58257028e298c04f806b812a01ac3ae875b0f1e1f5c0be91dd18fe105c339409f838a203a03ec327038d008e25b80230b7243ac01185b9096e01f44e484bf0186270203ec0230b72132c26088e50206026447284b7012a4fbc5348bc312a2078c36a80fd0912027c1c1815700f9027e0d8870f013d030e9f789290926042c46280950912030c15f89c48187168421c8f94813f027c05182f300d6189c2448c0f0eba1d84131928b01861e3c06586eb21c501f607e8363036206343b0806b0129008e09f802324d212dc2fa807d04a61b74531865d107a25944c78ff9012a1ddc0c58605066901f6013894b035e00845488a6327ba2aac04e875d0ec21e3c389807d026e05840768a3d0c3e02540be846280fb00845488aab0eba1e3c013894b00fa02540bec43d088e473c540413f804649a44e14023896e13d4263887d0cba04fc494809516b206244e2843502fa343c27a8b59012a24a44148023137e111c7f6851882fb06ec0c489c5086a4be43d487e1012a05f4302861f13720bb47ec86a121a5062604a882700423fe454e8965131e231430285ed137210dc31282ed054648ca09fc4b709ea21f42638027118a10dc32e813f088e24540be845b079505f63488ff9064e271421d89ba827f13d401388c50cba04fc348908b1ff20c9c32089c51376245421d413f8cba12c40c78199025e0b3404a8027118a06fc302861f11fe26cc4df410b937e12ac4e04103951e12ac54341018f42349c0198049003d034682c92dd10a902de1929243172100560688683020200541ab8ab90386137c0b8814322fe0d541ab80271b6e054c12986dd131e422c26b8491021500563418b210d062d0c00a80d1064e009c47d81c302fa2bec1ad83650ca6433c14a817f08be2b945a084b709aa18a47698b3b0136169c09f9183061a1bfc3fa87ed040a081c21e87570c162a84081918f108e16a437980b7079246ec595417d8d062d0c08080d1004e23ec1a88c4b0136169c71c4101802a034414d817c802b0344013868311f6070c78f8b33002a2ff425b84df09aa2d0c59d812f1836041c0808ab916860b3c04d85a71bc504065728605064e0d4430c862115f6026c2d3830d0cf2081410387f315421d1c243824503ba2d44155401597fa005426f86831572009c47d809b1896052c1438de4802b070c867868301a20d5c5a1835115f6070c78f8b33064e009c47d8ae5020218ac14f8255031205c400a8b511975062626a8b3b201a026c2d3874f0ea60c343a38757040a081c1568847154207742e38b2a81a31a0c5f1814301a22c820bec68302fa2d0c26f8683038605c46ad8bfd0336035c590417d8cda0d843418ab903ae298a065c7910e0211c40c4817d019514663f183011fe90ed629083b483c315fc0f0451598ca279a27ecb151e5d13c6321809482ff009c6db845f038613c40bf445f80de117a278c0271b6e1632084c147021113462b18221045a36fa264c529195a155a25cd1b715c63fd224cc5bd0de507960f2884888ab1b6c67b442fa1360a1447a8121071e0002206c6a909310eae0ff8b8280e3155c03841b58a3206d21d1c3b909e100360068d6c80d706e422a4015833601aa009c013002903fe13c80fe86ff4d845e642d5828e0b5219ec59d19f10a4e2a38292818306c40604123905a048a133d35916d106d629183a280d7063c035418384be0b0a079c4f5036a008407984c7030503ce07984b7036a051c61e41b581e613d423684b7120a06d432e85bb15b23fe41e98db70242134431941b5886e131448541678b76111c66086b30d52099c1d58661123e118a079c437086a12e4481802116c5025e04d809d11a1025604a80f31526025c93484c8812f03cc8828a92812b03cc5498095138e434454d8a670042238c0de85a7068a46744b38a8c812b299c04a8a9b01e649a454940958042238c0de85930eb61f5c3b0877f0e26025c3cc83430b4e059c265913b0cf2408404a8a4d0c9e) (ReplayFast.packedGroup 6 0x29414d8547023216142ae8153232e11b464c41238dc22b9a08cc0a5004a4c4c08c82f7052e0a6c0138db7059a18142b6861909f2054c3fc819d0a4e326434f88f9233e165c5f882a70eba18943f085aa824300940138db70246029408c812126261864270857b0a8e198419c845905ee1774153863703a62f7c1dd9053223e12d449680e28247151c2c2845d0ab615740a982a7232e1dcc75f4121804a029414d81190a8e0ccc4458585038617748d1839a8233187c052c025004e36dc2a382fb014a17dc15785ff056618740d5825d09f20a4c63688bb25d9029601282fb020e009c6db8547190215ec0528b89024d029601282fb020e046480b9053014a151c640857b004e36dc090815306b208345c84119804a0bec05286890a8e041c640857b004e36dc42f84a1056e0484217898f0dba01a41de83bb025601bc2308123023202cc5c085150aee183c0a941238966113c1ec40a5804a151c17d810719024c4c2bd80271b6e0664093885f153a423c26f84d308ba116405283bb025601bc09185771d7d048e1079054814b009c829906f12ea1a3419f81a904fa10dc19480a4804b145c012897481cf35c40fa8e9a804b039c1808303052e00940918a0b0c3e18640d785170336151c010857b20fa054c75f81bb08461174293917709d60fd2091c6190a2e20b42a3855f21220adc18c8530804b06bc28b882d01ce15ec18081270bba009415b85571d7e145c41681af01ce15ec2a385dd0bb60c0401282b7031619840938557048632cc181861f0042066c1db845d0a5e45dc275889102ad0096073830106060a5c2a381af0af6145c091861f105a049c010803f0336282c0e58b290676071c0128c85076e1e5427541cb8042142c0c980e2838f2ca419d916f190a13ac1ff83d309c22b1a073c25301ce151c28b882d0602078401f9388837720b43fc812683332e246de8198835f06bc2a385850aba156c28b819b0376116c22e861f08f625d48d7838522ee17ac0ac41bb8376151c2c2855b0b0e0a9c75f877304b506ee2a385850aba1cb20d7c1af0a8e16142ae851705fe2d1c4ba41afa772145c41685470b0a15646de829322f9066e18185470536066c5218b871545066e14d816f02ee151c0dd857b03360c042ee908f08ba054c01f85b70a520f041da81af17b214920d7c0211966128c83e81ae8377151c03c8396835f178c071419b853606664168126831316542ee82a7057a1322012c189062e00920c6c55f148203342cd41899ac621c442d41399f662952064c1b106e21d843808713013203240608138830f0164173417d8e1a1e3c3f081618216435c01d816082cf13147ea41658d9a13141c341618d9e0d8c32490e30b02189c29b923d0aa6181c3de86e90dce1ecc3da87af0b6618420aec0d11df6125489c41579d8e08747a1414b9c5a01846d54143939e0c02096c12d0cbe024a09fc8eb00424d42093c5dd09b9049624892c90032461c07140fd8136027446488cf19ba234a075c535090101360f4804d01d5033e5bc8c651959027e1298a65019e43ac54880fd013e4f7c011907e819f027c4e2815d037212dc0678a9101fa0d0c83f40cf89b2133454c8a8b068e14aa04fc023004e04940678a4b013e136c54880fd093d027e0118027024a033c5258a9902ba06e404f813f14ae194c093413f804e1f6c7a98f2906a20be204fc12515320cbc04f814514ad049601390d106262a4407e8124819f033c52b815d03722a64329832f024f2a64011812681fb03f40ae41278fb644ea067c095019e2a6426f835502ed033e0ae82f3028a06e43368127265a0d44067864b096e1f6c5d0412782ba0bcc51f860906821a6c8828a90824b008c95e410b837227740424103964a0d1c50340ff81fe242c5b68b270e3a2db4010843516e103fe5b684370e3a2c9a056c22d015903ee04a80ff116902264c8935d03a901460288f771f3e0ff471c4051811201440198cdb00ee3ec4024823481131c4466d81031c72014401f802701362362028c0891e5e00fc7cf8051024a3ab2044c2cd021602240a582cd000e0eec1de8f9f1eee2e0c0f98ead2236157c5209197210a1992044c14b01123ddc07d8fb1170607cc756804919d233ca085cfb1097207fc04a40fb807e3cbc0ff80891eee2e0c0a54089807e3cbc0038075077a12e47bf8fb101f607fc92b87c50e5216fc0a54051825204ac0348051026a3ddc044810b1f6102268fd87690dd207dc21f85cb22cd01467d680070772336c7bf8fb101f607dc02887bd217a10fa028c6e71fae0e7480092c11cea49ec20884691f1a3e84119805101120dba092ce39043e0c8c76d410b99b61c42081c4b9012903ee29f8d3e81db11240c340cb96de0bcc59140c3804e008463040a9839638d2035c2f301f621444398127237a0d34092402587de20cc79f83e51e69008e25b8023004a01ac06180ed06ae032c081835506ae054c05781c5015209bc01090d100ce4d4444d40a9804e0c4c868810b0c6a02a2085c1c522fe0d54013831318be0f341638259052213f2081c3570c8903b625b81770045030e01184b7018605da065c023004a434451d8a3c8187008c25b80250186032c076831321a209ac22d85fd18be11f405440ed82a6094c09983130b7a01ac07681530466200c319825281db1b7413584e319ea))) (q (q (ReplayFast.packedGroup 6 0x142c8bb81910592055c0b98cf482af0b6421688b682a305340a893130042349c4bb41518dc240241dd850b032641520a6c021262601ea093d31309c1047e3b387390d5e3abc1108ef081fb00846db863281b7047423b4091930e36f2018c15301220e2c0908023004200c408d91051932026c19380da812303f40338091023e000407b411f812203f41dd867513f903f601880fd00b2021c0188cdf006236d404b80950c8603d207ec0f712a602444fe82391ae602541e38c991b6a03f431d83b108ba054207ecc99064e0b340108031013624aa07ac22d1f29025e01889fd064603d2048c0310122025c07e8023080e048207ec021006227f464c809b06460c9c06d80f58af24edc04340db91ae44c446f40978122008401880970716336c090802302360eb426f80f7059a126a04bcebf2772096c5d980670e22177401880b30812096c75f8091004227f464c822917b219d40ad926320c23e3c24981a9061e11e4417816d05020374269809702360b7c07e40918062036c75f825b012227f206dc021071604848b5811a806332640188e2700f2019c71189fd0646369c2aa88091c4a172c06d854507160dec21f8f8504b6167c3de906102b61ecc1878e1d0bde373a018c605175203d469080db00620bd4393403181b615141c58031024e076a07ace251c86181406d814d1bb62ea408f8dcf052a055c33680f51c3a1bd44fe4157829a055c712411f81b6364408f83ce829b364470f863f05120b3406d80790756074c1458e231b9e025437e88832236432412382bd047e0aec12f851301af159c1af407982a6036c1c58031023e01e470391fb0ede1be406b81c91a42053491a41c983920cb46ed41c981ae364406d8b8303fe075a06bc0db1b2247ec3b787291c4e29340e4832d01ae220a0e4c1c91a41053602c81fd069200946ed4079829a03dc0a68ddb01b601e471183ab1b21053619680db0a8a047c69089fd0aea369c12983e7004e05320e4c0db17522b74093c9fd03ea0c8c6d3411f9c3e049c6ed811f1b21049e08b84a9007e348206dcdfb0242387c6c880371c4e150c52687230dd2036c08b811f023a376c6908cdb03aa388c20f8e0681b7387c6c880371c4e04846fd80db0c76388c66d83811a41036e7128d91006e389c0908a4d1752387c39287c7039238746fd83770cde115c71040379b2200dc6c8827f051a373c6f681271bf500de01b80db1bf500de6fd8aaf0242077408b81e31a42387c08f8ddb004a07547128e23161e381c9d292f30e421224373803683c704840ee811d1c3d07768fe853b03af019c71140379c4604846fd80331c3e17846ed81d51c0e154c1cf803700e5075628f807481b7036c22d8e1c82af39dc64c8ddb0646369c29f81d504f20a546c88aaf1b9e075c0fa8157007e045c2d3825083af293439285a7149107561ad8361254e0c140aa8dcf1b220a0c39e873b0e121c941e88121149905460a9823d00ce0a6c0ea8cfb02a1075614d835b06c20514880851683a738842028e248233026408c418782064daa0c1c997004e094c081c9970206031c989802111ee10dc59041039046265c17182cd13fa041c0108323223a060c29a93b90432345c07b40c7818e265c01381d3020610dc5b54103818e0bc409f40c7932e1a0c01381d510460b3417181d302060bc453b89bd156241643b087130e02132c04c80c1030e031a081cb730d9e06f434181031f8e1d843898a07020e132c04c88c723d6103c58481370cd2097c0c183af06410756283899683a723641788908836306c40de89ee839711547ea41c79ab60d82026d197009906ee0e1850905d506be019863c8357009c01f93be8353082c2c4419b89263d7446184bd139106661008e34831718548e4860c80ab07bc4ba811d03e101260248055078906262a48a4282b315242c24157810e3482090c1530166048406b8cdb0a0208b440441278a960032090c15301ae0482092c209052a0c3c09285cc824333fc9f340d7847227f2059cf6b045a37ea043c9fd1932313c196803f025604a405980210492021c18a8c8b0a36035c6028cdb004a00042b840d782521b741af835b01ae159c14d82dc823310b48b141138226100c2008f288227378c1ff8dde819f1ffc318815881231334931400b8022002c039406780ce044c75f80cf004a044c07b83bb004202446938db70bba176c22184f90aae166408c83bf07ae0af41ee8c5118e6033416d829d242a096a08cc0211b6e17742ed8443019e13e42cc8025022602442a3812118e60b4c34f848309f609e4006854d023e096c07884590231048609082c3001a1a7a090c1a101c5044e0128240819f008404880250959019e01280cf00ce094a067c091004a089a05bc02327e102462a380b7012215742c240b7804a03dc01280910a8e160c06780271a2e336c05b40cf9836109205bd3b9145902966a683e91a910246012813100de0eec1de806904d2306c0138db7014a17742ed857b20aa133c0908a41272e33a449d8419019e007c0488ce90b2a02da067c5db004e36dc2ee84cf0886009413485470032033c4fb80b7831202dc18540cf804e36dc01285470226033c13081ab0c4504865ec80251836009c071411995ba15140f983cd21660f0c76f40a5804a01e40984025804a170c052829b024205dc01281210246) (ReplayFast.packedGroup 6 0x357c06282010056017c01c803b003a15d479c40638c36187c32f86b300c645e482b881d0271018e33e867f02ee1974056861f025a0dac03180270c0a197c0538b1f1bea0fcc34f90611bd502b633f861f0cfa05dc096813c815702b467940a78836163c226405b80b6242a04bc6dd0b76144c573900900ce4ee42d681530386108c05d833109e6051a02dc1030042016c04b8b6722d62db40539222812f016c5b981030042259c5b68097014e125c4008b5f096e042202dc1bd02060de43b08701141204645aa805b096e04ec9f193f709c62e3a02dc0ab037a040c1bc8761141229dc0108bcb01922e3402d8999034e029a055ca090fbe2d9a053c90b086e2db2050cda5045a3a6a029c5cb00a5025e5b980ff133101f604b8a9f014201f204bc1bf036e06c4590868312f901f604d816480d7094c035807d1646025c5028b690db61f7c5b14097800a001c03e81c501c901f603e8b23220a28140358b63098606cc3cc80d1068e0fdc89c406b814e01ac03ed26916e101ae2e180a709562d6c04b806b00fa02aa035c5c3132a01ac59140ab96de1b244ca81b7111a2c8c0c392e9181e1d743b1805b02f9029e59180a7064e025c5b4843716de1c744ca888b1789029e04b8b69086e404c0538b710156328450240aba1ea099a053c097100a2da204bc9071646029c5b89175012d029e4838027132a01ac0b181c5000a001c0724097800a2da40618b23018e03cc2a7406b83721b3c33689131f8e1d843d68a0500d62da44298b6e80d7281404b87990cda0f8c0dc86cf12263f1c3ac874b0eba1f843a3878f0e1a1d8c44684ab099a2d6c5b780cb181e058438791cf0912016c21e806b23ba037482e8b06812f027450240898016021e2188007051e07340139389127a24946bd9185000a008434f827b20c220c405380ed00a902060cc8d2880f3001c0028075a7b2100c43f404181de021a002c007004201e40058c4f13fa0c8c13280051b6a14ec100822d0056009c05f8075010e09e407740058016001c010804100f20e2c09080250a1e03d462783b1045a397c148800480e7001c4b040418166002c003856d059a01040108079171e3afc204857f0ba602ac3e787d113a203543d68763035a07149fa93990b89011e322800b81ee001e28f800718e6002c003c0070305002e1c58059008e002c0394047804e45d400387d9022a016401080470bd60cf2005c3070016465c0d1407382420202005c027006601cc00581a3011232ea023c027000e020404b80cd008e012c4a1809502a6296c607919714da36740d140cd804e15aa04bc007064e4f5c43a88208103020404b80070a3e034c0198115004e22043ec8073035e326406685d1021e0e9404a825915dd025e07b8d2d004e025c6ac80df0a2e35da06fc0971ab235d40208027149a1c943e385a31c9630c46a540cd8042337c03c40818102033464c83270042001c03c80b30082009c4a1809d0b4a101c4de835106ae296c5288a770372339a066c0410b4a35d2040c081004e0b6c1818d508103001c28f8c99004e28dc44082e9191e226c04089ca812f08ac6ba4087a31641e203ac0bf0895010603a8021004e027c3388121004e021c4e5830306120a6c020408782a608e404381210716057c69b408782a608e4090838b00420cb43288d7280eb0084013851b013e19c403c89fd012e337c425808703ea0992020c0270612272c06f830308620a5417782a5023e1502017c07503860084066802f028a077c0208caf18e5010603a806f038600bc0668c1b215632ec48e8152805f03340a88021005e05cc2dd92b1006631ca017c041048e01d403480211b6e01bc43180cd038600bc60d812f0eea09bc0c685df0ac2139c111404180ea01a40108db700de218c02080cd005e054407581010dba3fd407d803118e6336c19e840307f504060668c7319b632aa075c0750386306c3ba40cd80ea070c017907b042501d60668153006200843d08db718e633c40198075020229ec24c40cd805e054401082e50061020e7938152805f055c09a8083148a00846db8041005e15f41dd80cd02a61e842ee80670bb632ec0bc84f9041a13b2017c0211b6e020c0208d270f4204d452287e3005e01cc088804b01d500be1e6827902aa00cc9e383a71976184c1a8802f0432036429482771dc608b46e3408382ae020c0e18135004236dc60d85d502fe433c26a8151004200c40a980e30b6a023c3328cf08107055c0a8802101060eec066803102a63fd430784ea8107054401081a1010601d4018872d09d5020e0a881a1026a020c59441a182ae04d40a880211fea072c80486ab00622c6c16481a10375072e7fa81510042199401841bba0aa0ee434c4135826a00840a88059084207545a882d702ae05fc26f84b7039504d60108db702020c8c13c815503a604d40dd81d5864632ea0e9c0211b6e0404191827902aa019c9e38cbb037713ec2a683a1090506a66598172828f05cc1eb80bb0376051c1f0415782063fd40ab81a8839341540b941a982a205cc0458cba82af055c60d826902a20c1c65d8323035206ec2848083277906a60ab80211976184c1918cc302a60c1c1e6811702a205cc4658dd50786371c187819c82e711b4018415b806240242364157804201ea0a8c15119b61b842ef84e50a6a4fdc01880212626)) (q (ReplayFast.packedGroup 6 0x2d3c3058205082a09147e58a00807b016c0a94029838605dc1ad8019828a05c2009c0790382042407a4007896e134c8778006801f003c0418018801f003c2dd801319f61b7406682a702a6019c84585d70c1e108c05d83bb09c601a48298bcf006a2ab42e383d5093a041402f80e9003d00660078019005200f409840698262003a014c153017606ea00cc00f003200a401e8c1b20aa0eec63986a303fe13c201ec019005216ec007806f2626004c0958129011a324c27480db01c20da2014c3a30e59006600781310032044c1e34019801e04c488f905509c6455c2dd801319660064829922107220e3c2ef802918ce1a7a014c08f20c2498c83e801f00be09b4227845108a500661c8911f1b42038c9318fcb01a1003e00781110a6a16ec67d8019078e00a44708ff5005e172c27d897506462b041b087eb053209e416280e5029500a6007811100320f1c017805927ee033c2dd85df0d8e14b467d80310052021c0c58593068a1d84389870118e62e3c3518167007a190c511403d81821ff200cc00f02224fdc29a85bb19f600c401e8033005e0ee41fc80c90116006465d81e500d210dc2f4403d81ee003e088803f078a0e5416693f70a5a16ec67d80310b960c0c13c8fb5001e15d427d80871652062c04d85a70101003e00780751651003e60380950296003c06284031af9003e0078039021600f2088c111048200c407b815118e6332c21b80ae8227019c000411180ce054c18d860e821f1b748888392821306f4005405b833a05ca002c00500b50416002812482030d740a140ff86ba17e207dc00505a103e61ae84f8811b0d7404640f5800a1702077c35d02f103b6002818481d70d7413a40e5800a0b82071c35d0bc9037e1ae840c81bb001408d40db86ba106206ac0050cc9034e002831c81a3001407140cf800a08ea066c35d039d032e00284ea81930d742fd40b586ba02d2063c0051195030e1ae856e817f00148cf40b3800a19aa058c005210502be00287e8815b0d745bc40a786ba266a04fc0051a2d027600288f881130d746324087800a22f203dc35d17c901e60028ca280e70d74330406b800a4872034c005116d01860028c9e80bf0d7439b4055800a094a023c00511d1007e1ae801e807b001446e4039800a235a013c0051219008600288f6802f001446c4011800a237a007c0051165002e00288ce800f2484002c005038a001c1474005800a0084007809f086a00440058017001e2f0c013807326ca008404f856d059a08445318a9518021a742dc8374801f005c00780390a9200f2020c1f51b0500f600580072712009c01083030602078414a80888073002c00b802508ce11940088073000a2c343d14017800e002c0238089052a0044492803903a20c8c00b83c50ad20d7c9788c1e8073005c00383c50016011c044802703da01cc166800500420e5403c809f012a10d45408a630216252a016c03904022bc2008c02d0082001c9c4800b004e00840a98c3b06b202bc29c8295007a41841918423060207b402a85870afe078410c85490022085a02ac03d0646054c0209061084601cc002802100f2185a01ec00b02a601041ac8295053602bc61d8073004e00841228301054a0adc2898467044a00f400b80b1000a009c01084fb09a215340ca80ab134e40fc2e784011ba100f60108467044a01cc0028021007a014e27d81950c7602aa020c007124a002c01385c8802f008400b806a805b02240234017805a123400b402d800a00b402980550082002c1668027085626345a681b9111101562158b5480a7005c0d5800a8083005c0058005085606ac58e403785362e22016d175002f0014236800b059a001c013933126ca01044c98b2114061b649cc87610eb61c4c3ab87330882005c5b684f702ba2d84118813b013a08140164017808e010400393310042005c4188105006d010621a8004806f00840058587010e0b3401381950582023c2cc821903da00dc1a98b96806f00840058587000e009c0f68a74805b05a431c8ac316024a02015c19b151e230c544401d91b63812006c45d003a152c015800d105e0e2c01b845b0be200b41168f98805b00941c5812108163e6c7c78e5f04fe14ec55b402b993200762a5845b08ba007401393ef1b6e044c012804100aa00b448282b10722083c0da805f20a605d40bb889120a6009c01682b1120a36dc01583ed00a6307c35a92630c01017e01383b9049900b60bb80271b6e455c029920b006600b4034831f1469014e0bb8027022e414c258889100a5015614b8bb080a705dc1908a3503de2bc4773895b1fcd010622e829b038e152c0138db70256482c0198069115a017200ec45d003a145c089401d88ba05dc020845b0226009402985f3019e11bc01f83c5007e3ed434f862f03e215d400e805f086a0d3c02a893480bf080429d806101b60d2c0f740538aca1a7a020c45d220a053c08980410be6498c02e86e48083140c355845b0a0a064423f86ad032643ac0a79177084e1cbc931805d0d3d00ae578802b1be100ee003807a8073357c6ac84031a3100ae20180390de23f5c0168d5f018a15b41e2803b0d3e00ac2ba801d00a64afc11980f8807700b46af803b018a0804459802d00a900ee016869f011224949c480271abe0314100802b0ada0f140f385750082007201cc69f005a) (q (ReplayFast.packedGroup 6 0xc0c00c40098012054a00ac00308ba3132004c015003a007c004802506c211740bf40258012007c2de801d002a152c00c80010d1217b417d817f056e0ae40448b5d06b1002600f8015003a006400980030042001466b845b00ba117400489b3034a141c5d593bc803f007400a80190006007c002845d02460094076401f803a0054001800126260ccc00f9053004a1174049845b005a12bc06e802b1be1009600e801500321b740318d54803f0ccc00a801d0006117462683f8803b00c4989801d0166003c09f401d800614d400c801d11560bec989800100ea02e40b98049021e024c349802c803b00840079313006202fc00dc01300060004014863b00a2100c1f48e1a802b000475f4013800217ca005c6e1000f32ac001c00b000e0e4400192690032142c0c7931322ee17742be830109c6115c01c819303220cac2bd802502a6004c0328bc701be035a009c057176a006c00f400b8032044c003c0011d7e000c2ee8fe50326064400c93130a0622549dc8549031215c42669269020207640684003806200bc0078001002a00dc0178007003215ec01280350a92115c075801d006200048298003014e22441274007802a00bc0078031017e00d42bd8549003a176c00c80250ada0b340008463096e00ec8298003013a029c0098127010a2f542898761064e1894389928b004e00f4003800a807b10b450693a316f900ee017800f0062000401bc0cb0be5005600c802f006a0edc08685db0bba00541c8857b0a9200740008037223e45e405681eb02a6006c07f4037803200bc01a83b7083900be000802e806b007401885db003200940008035006e03ec0b981811662010201cc301042a0c0a01bc1130031007600c80250086008200cc019001e00c40008cf101aa4c4c057842d003900ce09f80b6804f10a421b8485004d006601080f6800300c400080190066023c7f090610d8a10cc00793f7027e34cc43f93d9045e34d4937860306a2031a019c019000200c434f8c39032a00cc00793f7201204fc65c81fb02a608dc8cb89ab205e139c14d82f7007a02c2019c019000200c40198cb912b202ca019c0190d3e32ac36e8033182600dc6d08516806f00c40a9895300a602fa019c0190d3e054c0ca803112a602fc65586dd006e0f6a00cc033004a00e434f8019008a05cc01d93b907b501160228019007200cc34f81530bb61774000857d0af60c0417d879f00060a9c88f9053048a319c5e784ef0f09011600c803900661a7c0a985db0bba0094000803106fe00ec0b9857d0af601cc153806509f618d4122911f019500ee4b381411825006601c80330d3e176c0a985c713560ad42a680bb0bba003c8cb804f0c6a01c41b7855708d201940008c39004a13ec7f680c3003214cc5f98483071a1dac3cb8467023a1a040b6848f09ea02f201cc033004a3f8453d800f0aba0564188403381ee00060188021001e3f840198cdb00ce13ec05580011976054431f80be8003000401040338042003c7f0869f00620654019803f0256054c0949313195613cc36e80bf07be00de01b803c80670084007803102a2067c0594011807220040084021808a00cc010810318e500be1548172804301140198ebf008a00cc04f8021277200943ee4021829a05cc2dd802f008a00cc01d803104b633ec351813f024e2bd425281f7049203c412180910041011603b804500d605340e4402f80760014017404399b60002020c0b5196500f6055863b09f500a61f881490c5a02a2010cfcb009900662ed8474802b1474077400380aa17742ed80190052129c01082f7004a000c29e80f9032e447c00a400382a6006401080310bba176c2be800f0af600a417b80250ada0b3434181c3022e0c9c14a8351007a138c22f85e7223e01ec122807f0036418403680030be609e4020804307d60fa4706404184f2055405980bf013a2fc43ae8731008208b41f580e680833ed402080a504063d7c6914041a7560f9c020836d1b51000e13c81550096011c13c81550005012e2a1853f1efd010e6b38e9506fa3de2001c5111f6a000c05080430e3e46c41b680d91dd9000e286804b0ef21c2c001871e8097104c92d92c1073211ac69c40478a223ed42d7824b000646c43818e970dce34ec6b492c11add00f608980188053006401280288043006401280210053336c00080548043405417d401980aa001600c800506a20bdc341803c800b00140e1801902d60bec3ba8683192605ca00cc019000a1a0c0b982f702a613542da40198032001425b868303864574855816f170e008402c804b05f62e4c014805b1f66245c0bd80471faa2b0a02dc1c313662a9c1d98523066100a622c92ad154e0b2a010c16f17c61a0c0b9800512d22e1c0b780190d06070c29493b903f2056c253910b0c05006634181730b7605bc212400582ee006400280fd00510016341800480331a0c00c800586ae001200cc02500321a0c1ad889505f6422c083809702e500660e18018802b070c17b857305410016018805b02ee070c0b8814506b605ec17b87f100be001400a8021164e48040ce807c800b05dc1938137059a0dcc00287610eae431421e821a80bf0cdc030405b82ee070c0b8814506b605ec17b8367064e1fc409982cd09760dcc0028759006203cc3a58b6b232a2c145b08aeb0b7a06743298d450c52) (ReplayFast.packedGroup 3 0x2a80070016000c010911f00021b840d4400380164c4c0078003017e00c2001c0050032002400582f7000600c400683c51f9601d2006c0011d7e00c400c8009059a006c14d80150019001600c800b059a0254002800f262602cc0118011013600440098a7904e6298a009c6d3100213fc0518a5c800b002c00c8005012a000c1668033002e296c4de93f70daa0264069827114d5002e00c803f003a002c00780190026000c166800100623afc1e280b3017e032c1d48075021e0c8c0068052803b000c4ac80310026000c0008173277602e403a40098012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30235 : (runProg 6 (evenMask 217) (s30235,get4 s30235 0) p30235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h70 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z986 18),(R Z5152 u36 36),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u38 Z1939 38),(R Z6079 u70 70),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2958 113),(R Z6998 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4546 u96 96) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1297 18),(R Z5299 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2240 u108 108),Z6452,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3213,Z7340,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z531 15),(R Z4860 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5662 u96 96),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2479,Z6690,Z2479,Z2479⟩,⟨Z3397,(R Z7636 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),(R Z5006 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5830 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6881 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3680,(R (R Z7798 u104 104) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4114 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z5187,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R Z2025 u104 104),(R Z6124 u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3011 106),(R (R Z7018 u70 70) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4682,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5460 u96 96),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2328,Z6519,Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R (R Z7381 u104 104) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z585,Z4894,Z585,Z585⟩,⟨Z1496,(R (R Z5713 u36 36) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2530 113),(R (R Z6724 u70 70) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R (R Z7671 u104 104) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),Z5033,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R Z5864 u124 124),Z1796,Z1796⟩,⟨(R u38 Z2767 38),(R Z6922 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3741,(R Z7842 u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4248 u84 84) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1162 88),(R (R Z5233 u84 84) u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2105 u42 42),Z6244,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3088,(R Z7081 u74 74),Z3088,Z3088⟩⟩,⟨⟨Z357,Z4748,Z357,Z357⟩,⟨Z1387,(R Z5545 u36 36),Z1387,Z1387⟩,⟨(R u38 Z2357 38),Z6580,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3260 127),(R Z7451 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4926 u84 84) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1513,(R (R Z5748 u96 96) u124 124),Z1513,Z1513⟩,⟨(R u49 Z2549 49),(R Z6777 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3563,(R (R Z7713 u104 104) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z768 15),(R Z5068 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5960 u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2847 127),(R Z6943 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3797⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4450,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1264,(R (R Z5263 u84 84) u96 96),Z1264,Z1264⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z6292,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z7157 u74 74) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4781 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R (R Z5598 u36 36) u96 96),Z1404,Z1404⟩,⟨(R Z2398 u102 102),(R (R Z6647 u104 104) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3298 127),(R Z7573 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z692,Z4973,Z692,Z692⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5779 u36 36),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),Z6840,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,Z7745,Z3618,Z3618⟩⟩,⟨⟨(R Z940 u17 17),(R Z5125 u124 124),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1922 u102 102),(R Z6024 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,(R Z6979 u70 70),Z2912,Z2912⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1027 22),(R Z5156 u36 36),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u38 Z1943 38),(R (R Z6084 u70 70) u108 108),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2978,(R (R Z7004 u70 70) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z233 65),(R Z4566 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1303 18),(R Z5303 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2252,Z6464,Z2252,Z2252⟩,⟨Z3222,Z7349,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4866 u36 36) u124 124),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1469,(R (R Z5670 u36 36) u124 124),Z1469,Z1469⟩,⟨(R Z2504 u104 104),(R Z6704 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3418,(R Z7641 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5010 u96 96) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5834,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6890 u70 70) u74 74),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3704,(R Z7813 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4123 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z5191,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u38 Z2032 38),(R Z6136 u74 74),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3025 63),(R Z7024 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4710,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R Z5510 u96 96),Z1364,Z1364⟩,⟨Z2339,Z6536,Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z7392,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z599,(R Z4904 u84 84),Z599,Z599⟩,⟨Z1501,(R Z5727 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2534 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R Z7683 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z755 79),(R Z5045 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1800,Z5870,Z1800,Z1800⟩,⟨Z2806,(R Z6926 u70 70),Z2806,Z2806⟩,⟨Z3760,(R (R Z7846 u108 108) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4346,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5243 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2112 106),Z6256,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3096,(R Z7104 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R Z376 u24 24),(R Z4757 u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1392,(R Z5550 u36 36),Z1392,Z1392⟩,⟨Z2364,Z6591,Z2364,Z2364⟩,⟨(R u63 Z3265 63),(R Z7471 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4932 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1517 22),(R (R Z5752 u96 96) u124 124),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2570 113),Z6810,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3579,(R Z7717 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z789 79),(R Z5072 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨Z2855,(R Z6960 u70 70),Z2855,Z2855⟩,Z3826⟩⟩,⟨⟨⟨Z176,(R Z4470 u96 96),Z176,Z176⟩,⟨Z1273,(R (R Z5267 u84 84) u96 96),Z1273,Z1273⟩,⟨Z2189,(R Z6343 u118 118),Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R (R Z7166 u74 74) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4816 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1408,(R Z5611 u36 36),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6656 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z7587,Z3320,Z3320⟩⟩,⟨⟨Z697,(R Z4980 u96 96),Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5783 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6851 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3633,(R Z7751 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R Z964 u84 84),Z5135,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1927 38),(R Z6038 u70 70),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2926 49),(R Z6983 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4066,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1069,(R Z5170 u124 124),Z1069,Z1069⟩,⟨Z1977,(R Z6092 u70 70),Z1977,Z1977⟩,⟨(R Z2990 u42 42),(R (R Z7009 u70 70) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4586 u36 36),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u18 Z1308 18),(R Z5307 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6476 u108 108),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3228 u118 118),Z7359,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4879,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R Z5696 u124 124),Z1479,Z1479⟩,⟨(R u49 Z2512 49),(R Z6715 u70 70),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3452,Z7649,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),(R Z5016 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1753 106),(R Z5855 u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2738 113),(R (R (R Z6894 u70 70) u74 74) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3722,(R (R Z7823 u104 104) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4186,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5220 u84 84) u124 124),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2039,(R Z6148 u74 74),Z2039,Z2039⟩,⟨(R u127 Z3061 127),(R Z7031 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4730 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,Z5528,Z1370,Z1370⟩,⟨Z2344,(R Z6552 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3252 127),(R Z7421 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4911 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u22 Z1505 22),(R Z5738 u96 96),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2540 113),Z6764,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3510,Z7689,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z760 15),(R Z5052 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,Z5890,Z1814,Z1814⟩,⟨(R u63 Z2815 63),(R Z6933 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,(R Z7852 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4390,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5248 u36 36) u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2119 106),Z6272,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3127 63),(R (R Z7116 u74 74) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4766 u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1396,(R Z5575 u124 124),Z1396,Z1396⟩,⟨Z2378,Z6619,Z2378,Z2378⟩,⟨(R u63 Z3269 63),(R Z7480 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4936 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1532,(R Z5765 u36 36),Z1532,Z1532⟩,⟨(R u49 Z2596 49),(R Z6822 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3594,Z7727,Z3594,Z3594⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5104 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z5999,Z1897,Z1897⟩,⟨(R Z2881 u24 24),(R (R Z6969 u70 70) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3832⟩⟩,⟨⟨⟨Z185,Z4498,Z185,Z185⟩,⟨Z1283,(R (R Z5273 u36 36) u84 84),Z1283,Z1283⟩,⟨Z2212,Z6416,Z2212,Z2212⟩,⟨Z3198,(R Z7171 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R Z482 u42 42),(R Z4836 u124 124),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1412,Z5628,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6672,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R (R Z7616 u104 104) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z4989 u124 124),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R Z1627 u24 24),(R Z5787 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2658,(R Z6861 u118 118),Z2658,Z2658⟩,⟨Z3642,(R (R Z7761 u108 108) u118 118),Z3642,Z3642⟩⟩,⟨⟨Z969,(R Z5142 u96 96),Z969,Z969⟩,⟨(R u38 Z1931 38),(R Z6060 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2940 113),(R Z6988 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4090,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),(R Z5181 u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2015,(R Z6099 u70 70),Z2015,Z2015⟩,⟨(R u106 Z3001 106),(R (R Z7014 u70 70) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4642 u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1321,(R Z5311 u84 84),Z1321,Z1321⟩,⟨Z2318,Z6496,Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z7368 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z578,Z4890,Z578,Z578⟩,⟨Z1490,Z5706,Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R Z6720 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R Z7665 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z747 79),(R Z5020 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),Z5859,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R (R Z6900 u70 70) u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3732,(R (R Z7828 u104 104) u118 118),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4214 u36 36) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1156 88),(R Z5229 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u38 Z2046 38),(R (R Z6163 u74 74) u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3079,(R (R Z7036 u70 70) u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z344 79),(R Z4740 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1377,(R Z5538 u96 96),Z1377,Z1377⟩,⟨(R u38 Z2350 38),(R Z6564 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3256 127),(R Z7432 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4920,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u22 Z1509 22),(R Z5742 u96 96),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2544 49),Z6773,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,(R Z7703 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z764 15),(R Z5059 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1848,(R Z5934 u108 108),Z1848,Z1848⟩,⟨(R u127 Z2837 127),(R Z6937 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩⟩,⟨⟨⟨Z141,(R Z4426 u96 96),Z141,Z141⟩,⟨Z1238,(R (R Z5256 u84 84) u124 124),Z1238,Z1238⟩,⟨(R u106 Z2168 106),Z6284,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3151 127),(R Z7127 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4774 u36 36) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,(R Z5582 u124 124),Z1400,Z1400⟩,⟨(R u106 Z2386 106),(R (R Z6636 u104 104) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3273 63),Z7487,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,Z4966,Z688,Z688⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5775 u36 36),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),(R Z6832 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3614,(R Z7732 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z5113 u124 124),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1917,(R Z6012 u108 108),Z1917,Z1917⟩,⟨(R Z2885 u24 24),(R Z6974 u70 70),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3848⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4522 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1288,(R Z5288 u84 84),Z1288,Z1288⟩,⟨Z2235,Z6434,Z2235,Z2235⟩,⟨Z3202,(R Z7305 u118 118),Z3202,Z3202⟩⟩,⟨⟨Z512,(R Z4851 u96 96),Z512,Z512⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5653 u36 36) u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2475,(R (R Z6682 u108 108) u118 118),Z2475,Z2475⟩,⟨Z3359,(R Z7626 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z5000 u124 124),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R Z1631 u24 24),Z5825,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2671 u36 36),(R Z6874 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3651,(R Z7774 u118 118),Z3651,Z3651⟩⟩,⟨⟨Z978,(R (R Z5146 u96 96) u124 124),Z978,Z978⟩,⟨(R u38 Z1935 38),(R Z6068 u70 70),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2952 113),(R Z6993 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z995 u24 24),(R Z5153 u36 36),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z1940 38),(R Z6080 u70 70),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2961,(R (R Z6999 u70 70) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4548 u96 96) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1298,(R Z5300 u84 84),Z1298,Z1298⟩,⟨Z2241,Z6455,Z2241,Z2241⟩,⟨Z3215,(R Z7341 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z539 79),(R Z4863 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R Z5667 u36 36),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6695 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3412,(R Z7638 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),(R Z5007 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5831,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2696 u84 84),(R (R Z6885 u70 70) u74 74),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3697,(R Z7800 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4116 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1084 22),(R Z5188 u124 124),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2027 u104 104),(R Z6128 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3013 u124 124),(R (R Z7019 u70 70) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4686 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5467 u36 36),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2329,(R Z6527 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3242 63),(R Z7388 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z586,Z4898,Z586,Z586⟩,⟨Z1497,(R (R Z5714 u36 36) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2531 113),(R Z6725 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,(R Z7672 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z752 79),(R Z5034 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,Z5865,Z1797,Z1797⟩,⟨(R u22 Z2768 22),(R Z6923 u70 70),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3756,(R Z7843 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4250 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,(R (R Z5236 u84 84) u96 96),Z1171,Z1171⟩,⟨(R Z2107 u42 42),Z6248,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3091,(R Z7096 u74 74),Z3091,Z3091⟩⟩,⟨⟨Z360,(R Z4749 u124 124),Z360,Z360⟩,⟨Z1388,(R Z5547 u36 36),Z1388,Z1388⟩,⟨Z2358,(R Z6583 u108 108),Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z7459 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4927 u36 36) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1514 22),(R Z5749 u96 96),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6781,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3572,(R Z7714 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z785 79),(R Z5069 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1868 u108 108),Z5968,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2849 127),(R (R Z6944 u70 70) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4454,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1265,(R (R Z5264 u84 84) u96 96),Z1265,Z1265⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6322 u104 104),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7163 u74 74) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4782 u84 84) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,(R Z5600 u96 96),Z1405,Z1405⟩,⟨Z2401,(R (R Z6648 u104 104) u118 118),Z2401,Z2401⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7576 u118 118),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z694,Z4975,Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5780 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6841 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,(R Z7746 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R Z941 u17 17),(R Z5127 u96 96),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1923,Z6028,Z1923,Z1923⟩,⟨(R u49 Z2914 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4054 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,Z5167,Z1063,Z1063⟩,⟨(R u38 Z1944 38),(R Z6087 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2986 u42 42),(R Z7006 u70 70),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4574 u36 36),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,(R Z5304 u84 84),Z1304,Z1304⟩,⟨Z2261,(R Z6468 u104 104),Z2261,Z2261⟩,⟨(R Z3224 u118 118),Z7350,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4867 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R Z5671 u36 36),Z1470,Z1470⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6711 u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3420,Z7642,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z737 15),(R Z5011 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,(R Z5835 u124 124),Z1712,Z1712⟩,⟨Z2700,(R (R Z6891 u70 70) u74 74),Z2700,Z2700⟩,⟨Z3706,(R Z7815 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4138,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5192 u124 124),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u38 Z2033 38),(R Z6140 u74 74),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3037 63),(R (R Z7025 u70 70) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4714 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R Z5519 u124 124),Z1366,Z1366⟩,⟨Z2341,Z6539,Z2341,Z2341⟩,⟨(R u127 Z3249 127),(R Z7395 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z608,Z4908,Z608,Z608⟩,⟨(R u22 Z1502 22),(R Z5728 u96 96),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2536 113),(R Z6730 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,Z7684,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),Z5046,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R Z5871 u124 124),Z1808,Z1808⟩,⟨(R u63 Z2808 63),(R (R Z6927 u70 70) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3761,(R Z7847 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4354,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5244 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2113 106),Z6260,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3124,(R Z7106 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R Z377 u24 24),(R Z4758 u36 36),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1393,Z5562,Z1393,Z1393⟩,⟨(R u38 Z2368 38),(R Z6595 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3266 63),(R (R Z7472 u104 104) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4933 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1518 22),(R Z5762 u36 36),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2575 113),(R Z6811 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,(R Z7724 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z791 79),(R Z5092 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1873 38),Z5991,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2859,(R Z6962 u70 70),Z2859,Z2859⟩,Z3829⟩⟩,⟨⟨⟨Z178,(R Z4474 u36 36),Z178,Z178⟩,⟨Z1274,(R (R Z5269 u36 36) u84 84),Z1274,Z1274⟩,⟨Z2191,Z6404,Z2191,Z2191⟩,⟨Z3175,(R Z7167 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z465,Z4822,Z465,Z465⟩,⟨Z1409,(R Z5613 u36 36),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6663,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R Z7603 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z707,(R Z4981 u36 36),Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5784 u36 36) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R Z6854 u118 118),Z2645,Z2645⟩,⟨Z3637,(R (R Z7752 u104 104) u118 118),Z3637,Z3637⟩⟩,⟨⟨(R Z965 u84 84),(R Z5136 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1928 38),(R Z6040 u70 70),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2929 49),(R Z6984 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),Z5178,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,(R (R Z6094 u70 70) u118 118),Z1978,Z1978⟩,⟨(R Z2991 u42 42),(R (R Z7011 u70 70) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z249,Z4634,Z249,Z249⟩,⟨Z1311,(R (R Z5308 u84 84) u124 124),Z1311,Z1311⟩,⟨Z2295,(R Z6487 u118 118),Z2295,Z2295⟩,⟨(R Z3229 u118 118),(R Z7360 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4880,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R Z5700 u124 124),Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R Z6716 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,(R Z7650 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z744 79),(R Z5017 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1761 u102 102),Z5856,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2739 113),(R (R (R Z6896 u70 70) u74 74) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3725,(R (R Z7824 u104 104) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4202 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z5222 u84 84),Z1129,Z1129⟩,⟨Z2040,(R (R Z6152 u74 74) u108 108),Z2040,Z2040⟩,⟨(R u127 Z3062 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4734 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5530 u124 124),Z1371,Z1371⟩,⟨Z2345,Z6555,Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z7422,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4915,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1506,(R Z5739 u96 96),Z1506,Z1506⟩,⟨Z2541,Z6767,Z2541,Z2541⟩,⟨Z3528,(R Z7690 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z761 15),Z5053,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1815,Z5902,Z1815,Z1815⟩,⟨(R u63 Z2820 63),(R Z6934 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4406,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5252 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2121,(R Z6276 u108 108),Z2121,Z2121⟩,⟨(R u63 Z3128 63),(R Z7117 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4767,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1397,Z5577,Z1397,Z1397⟩,⟨(R u106 Z2380 106),(R Z6623 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3270 63),(R (R Z7481 u108 108) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,Z4952,Z669,Z669⟩,⟨Z1533,(R (R Z5766 u36 36) u124 124),Z1533,Z1533⟩,⟨(R u49 Z2597 49),(R Z6824 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,(R Z7728 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5109,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z6007,Z1911,Z1911⟩,⟨(R Z2882 u24 24),(R Z6971 u70 70),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3842⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4506 u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1285,(R (R Z5274 u36 36) u84 84),Z1285,Z1285⟩,⟨Z2214,(R Z6424 u104 104),Z2214,Z2214⟩,⟨Z3199,(R (R Z7172 u74 74) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R Z483 u42 42),(R Z4838 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1413,(R Z5630 u124 124),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6675 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R Z7618 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z720 u74 74),(R Z4991 u96 96),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1628 u24 24),(R (R Z5788 u36 36) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2665,(R Z6866 u104 104),Z2665,Z2665⟩,⟨Z3644,(R Z7764 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u18 Z972 18),(R Z5143 u96 96),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u38 Z1932 38),(R Z6062 u70 70),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2943 113),(R Z6989 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4098,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,Z5183,Z1075,Z1075⟩,⟨Z2016,(R Z6108 u74 74),Z2016,Z2016⟩,⟨(R u106 Z3008 106),(R Z7015 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),Z4646,(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨Z1327,(R (R Z5312 u84 84) u124 124),Z1327,Z1327⟩,⟨Z2319,Z6500,Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z7375 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z579,Z4891,Z579,Z579⟩,⟨Z1492,(R Z5707 u124 124),Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R Z6721 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,(R (R Z7668 u104 104) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z748 79),Z5030,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R Z5860 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2750 u118 118),(R Z6917 u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3735,(R (R Z7830 u104 104) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4234 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1158 88),(R Z5230 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2050,(R (R Z6164 u74 74) u118 118),Z2050,Z2050⟩,⟨Z3085,(R Z7069 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z346 79),Z4743,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,(R (R Z5540 u96 96) u124 124),Z1381,Z1381⟩,⟨Z2351,Z6568,Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z7437 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4923 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R Z5743 u96 96),Z1510,Z1510⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6774 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3559,(R Z7705 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5062 u84 84) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1854,(R Z5947 u118 118),Z1854,Z1854⟩,⟨(R u127 Z2840 127),(R (R Z6939 u70 70) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩⟩,⟨⟨⟨Z158,(R Z4430 u36 36),Z158,Z158⟩,⟨(R Z1259 u17 17),(R (R (R Z5258 u36 36) u84 84) u96 96),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 Z2170 106),(R Z6286 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3152 127),(R (R Z7143 u74 74) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4776 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,(R Z5584 u124 124),Z1401,Z1401⟩,⟨(R u106 Z2387 106),(R Z6640 u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3274 63),(R Z7488 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,(R Z4968 u96 96),Z689,Z689⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5776 u36 36),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2622 113),Z6835,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3615,(R Z7739 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5114,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1918 u102 102),Z6016,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2892 88),(R (R Z6975 u70 70) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3849⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4530 u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u18 Z1290 18),(R Z5289 u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2236 u108 108),Z6436,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3203,Z7333,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z518 15),(R Z4855 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5659 u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2476,(R (R Z6683 u108 108) u118 118),Z2476,Z2476⟩,⟨Z3392,Z7627,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z726 15),Z5001,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5826 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2679,(R Z6875 u108 108),Z2679,Z2679⟩,⟨Z3661,(R (R Z7780 u104 104) u118 118),Z3661,Z3661⟩⟩,⟨⟨Z980,(R Z5147 u96 96),Z980,Z980⟩,⟨(R u38 Z1936 38),(R Z6070 u70 70),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2953 113),(R (R Z6994 u70 70) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4018,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R Z5154 u36 36),Z1023,Z1023⟩,⟨(R u38 Z1941 38),(R (R Z6082 u70 70) u108 108),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2965,(R Z7000 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z206 1),(R Z4550 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u18 Z1299 18),(R (R Z5301 u84 84) u124 124),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2248,Z6456,Z2248,Z2248⟩,⟨Z3216,(R Z7346 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z543 79),(R Z4864 u36 36),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,(R Z5668 u36 36),Z1447,Z1447⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6696 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3413,Z7639,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z732 15),(R Z5008 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5832,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z6886 u70 70) u74 74),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3699,(R (R Z7801 u104 104) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4118,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u22 Z1085 22),Z5189,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2028 u104 104),(R Z6131 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),Z4694,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,(R Z5469 u36 36),Z1341,Z1341⟩,⟨Z2330,(R Z6528 u118 118),Z2330,Z2330⟩,⟨(R u63 Z3244 63),(R Z7389 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z588,(R Z4899 u124 124),Z588,Z588⟩,⟨Z1499,(R (R (R Z5715 u36 36) u96 96) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R (R Z6726 u70 70) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R (R Z7680 u108 108) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z753 79),Z5043,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,(R Z5866 u124 124),Z1798,Z1798⟩,⟨(R u38 (R u22 Z2769 22) 38),(R Z6924 u70 70),(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,⟨Z3758,(R (R Z7844 u108 108) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4330 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,(R (R Z5237 u36 36) u84 84),Z1181,Z1181⟩,⟨(R Z2108 u42 42),Z6252,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3093,(R (R Z7100 u74 74) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z366,(R Z4751 u84 84),Z366,Z366⟩,⟨Z1389,(R Z5548 u36 36),Z1389,Z1389⟩,⟨(R u38 Z2362 38),(R Z6584 u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3263 127),(R Z7466 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4929 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1515 22),(R (R Z5750 u96 96) u124 124),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6789,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3574,(R Z7715 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z786 79),(R Z5070 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5980,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2850 127),(R Z6945 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3800⟩⟩,⟨⟨⟨Z172,(R Z4462 u124 124),Z172,Z172⟩,⟨Z1268,(R (R Z5265 u84 84) u96 96),Z1268,Z1268⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6332 u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7164 u74 74) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4783 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,(R Z5604 u96 96),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6652 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R Z7581 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z695,Z4976,Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5781 u36 36) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6846 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,(R (R Z7749 u104 104) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z960,(R Z5128 u36 36),Z960,Z960⟩,⟨(R u38 Z1925 38),(R (R Z6031 u70 70) u74 74),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2920 49),(R Z6981 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4056 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,Z5168,Z1064,Z1064⟩,⟨(R u38 Z1949 38),(R Z6088 u70 70),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2988 u42 42),(R (R Z7007 u70 70) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4579 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1305 18),(R (R Z5305 u84 84) u124 124),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6472,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3225 u118 118),(R Z7351 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4877,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5683,Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z6712 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R Z7645 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z741 15),(R Z5013 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5853,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2706 49),(R (R Z6892 u70 70) u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3716,(R Z7817 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4142,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5212 u36 36) u84 84),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u38 Z2034 38),(R (R Z6144 u74 74) u104 104),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3056 127),(R (R Z7028 u70 70) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4718,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1367,(R Z5521 u96 96),Z1367,Z1367⟩,⟨Z2342,Z6548,Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R Z7397 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4909,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1503,(R Z5729 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2537 113),(R (R Z6741 u74 74) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7685 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z5049 u124 124),Z758,Z758⟩,⟨Z1812,(R Z5872 u124 124),Z1812,Z1812⟩,⟨(R u63 Z2811 63),(R Z6929 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3762,(R (R Z7848 u108 108) u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4370,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5245 u84 84) u124 124),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2115 106),Z6264,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3125 63),(R Z7107 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4762,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1394,(R Z5564 u124 124),Z1394,Z1394⟩,⟨(R u106 Z2375 106),(R Z6596 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3267 63),(R Z7473 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4934 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z5763 u36 36),Z1519,Z1519⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6816 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3591,(R (R Z7725 u108 108) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z793 79),Z5098,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,Z5992,Z1885,Z1885⟩,⟨Z2860,(R Z6963 u70 70),Z2860,Z2860⟩,Z3830⟩⟩,⟨⟨⟨Z180,Z4482,Z180,Z180⟩,⟨Z1280,(R (R Z5271 u36 36) u84 84),Z1280,Z1280⟩,⟨Z2198,Z6411,Z2198,Z2198⟩,⟨Z3177,(R (R Z7168 u74 74) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z471,(R Z4824 u124 124),Z471,Z471⟩,⟨Z1410,(R (R Z5615 u36 36) u124 124),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6667 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,Z7606,Z3327,Z3327⟩⟩,⟨⟨Z713,Z4983,Z713,Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5785 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R Z6856 u104 104),Z2647,Z2647⟩,⟨Z3639,(R Z7753 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R Z966 u84 84),Z5137,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1929 38),(R Z6042 u70 70),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2930 49),(R (R Z6985 u70 70) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4078 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),Z5179,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1983,(R (R Z6095 u70 70) u118 118),Z1983,Z1983⟩,⟨(R u106 Z2997 106),(R Z7012 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u38 Z256 38),Z4636,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1315,(R Z5309 u84 84),Z1315,Z1315⟩,⟨Z2300,(R Z6488 u118 118),Z2300,Z2300⟩,⟨(R u63 Z3232 63),Z7362,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z562,(R Z4881 u124 124),Z562,Z562⟩,⟨Z1481,(R Z5703 u124 124),Z1481,Z1481⟩,⟨(R u49 Z2516 49),(R Z6718 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3458,(R Z7658 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z745 79),(R Z5018 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z5857,Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R (R Z6898 u70 70) u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3726,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),(R (R Z4210 u84 84) u96 96),(R (R (R Z87 u70 70) u74 74) u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨(R Z1153 u24 24),(R (R Z5224 u84 84) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u38 Z2044 38),(R Z6154 u74 74),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3063 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4737,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R (R Z5532 u36 36) u96 96),Z1375,Z1375⟩,⟨Z2347,Z6559,Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7423,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4917,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1507,(R Z5740 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2542 49),Z6768,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3531,(R Z7695 u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z762 15),(R Z5054 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z5915,Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R Z6935 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4415 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z5254 u84 84),Z1235,Z1235⟩,⟨Z2135,Z6280,Z2135,Z2135⟩,⟨(R u63 Z3136 63),(R (R Z7121 u74 74) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4771 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1398,(R Z5579 u124 124),Z1398,Z1398⟩,⟨(R u106 Z2381 106),Z6628,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3271 63),(R Z7484 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z671,(R Z4955 u96 96),Z671,Z671⟩,⟨Z1536,(R Z5767 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6826,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,(R Z7730 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5110,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,Z6008,Z1912,Z1912⟩,⟨(R Z2883 u24 24),(R Z6972 u70 70),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3843⟩⟩,⟨⟨⟨Z189,Z4510,Z189,Z189⟩,⟨Z1286,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1286,Z1286⟩,⟨Z2229,Z6428,Z2229,Z2229⟩,⟨Z3200,Z7295,Z3200,Z3200⟩⟩,⟨⟨(R Z484 u42 42),Z4848,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1414,Z5643,Z1414,Z1414⟩,⟨Z2454,(R Z6676 u108 108),Z2454,Z2454⟩,⟨Z3355,(R Z7623 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z721 u70 70),Z4996,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1629,Z5823,Z1629,Z1629⟩,⟨(R Z2668 u36 36),(R (R Z6867 u104 104) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3647,(R Z7766 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u18 Z973 18),(R Z5144 u96 96),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u38 Z1933 38),(R Z6063 u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2946 113),(R (R Z6990 u70 70) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4100,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5185 u124 124),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2019,(R Z6112 u74 74),Z2019,Z2019⟩,⟨Z3009,(R (R Z7016 u70 70) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),Z4678,(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5429 u124 124),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2326,Z6512,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R (R Z7378 u104 104) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z580,(R Z4892 u124 124),Z580,Z580⟩,⟨Z1494,(R (R Z5709 u36 36) u96 96),Z1494,Z1494⟩,⟨(R u113 Z2527 113),(R Z6722 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R Z7669 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),Z5031,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),Z5861,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2755,(R Z6920 u70 70),Z2755,Z2755⟩,⟨Z3737,(R Z7831 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4238 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1159 88),(R Z5231 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,(R Z6168 u74 74),Z2083,Z2083⟩,⟨Z3086,(R (R Z7075 u74 74) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z349,Z4745,Z349,Z349⟩,⟨Z1382,(R Z5541 u96 96),Z1382,Z1382⟩,⟨Z2352,(R Z6576 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R Z7439 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4924 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1511 22),(R (R Z5745 u96 96) u124 124),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2546 49),Z6775,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3560,Z7709,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5063 u36 36) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1860,(R Z5955 u70 70),Z1860,Z1860⟩,⟨(R u127 Z2841 127),(R (R Z6941 u70 70) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4438,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1260 u17 17),(R (R Z5260 u84 84) u96 96),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u106 Z2179 106),(R Z6287 u118 118),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3153 127),(R (R Z7154 u74 74) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4778 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1402,(R Z5586 u124 124),Z1402,Z1402⟩,⟨Z2390,(R Z6643 u104 104),Z2390,Z2390⟩,⟨(R u127 Z3292 127),(R Z7571 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,(R Z4969 u36 36),Z690,Z690⟩,⟨(R Z1549 u96 96),(R (R Z5777 u36 36) u124 124),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2623 113),Z6836,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3616,(R Z7741 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z917,(R Z5116 u96 96),Z917,Z917⟩,⟨(R Z1919 u102 102),Z6019,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2903 88),(R (R Z6977 u70 70) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3858⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z4538 u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u18 Z1293 18),(R (R Z5290 u84 84) u124 124),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2237 u108 108),(R Z6444 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3209,(R Z7336 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4857 u96 96) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5660 u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2477,(R (R Z6684 u108 108) u118 118),Z2477,Z2477⟩,⟨Z3393,(R Z7628 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5002 u36 36) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5828,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2685,(R (R Z6876 u108 108) u118 118),Z2685,Z2685⟩,⟨Z3672,(R Z7794 u118 118),Z3672,Z3672⟩⟩,⟨⟨(R u18 Z984 18),(R Z5149 u36 36),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u38 Z1937 38),(R (R Z6075 u70 70) u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2955 113),(R (R Z6996 u70 70) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4034,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 Z1025 22),(R (R Z5155 u36 36) u124 124),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u38 Z1942 38),(R (R Z6083 u70 70) u108 108),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2966,(R (R Z7002 u70 70) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z232 65),(R Z4558 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1302 18),(R Z5302 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2249,Z6460,Z2249,Z2249⟩,⟨Z3219,(R Z7348 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z544 79),(R Z4865 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1465,(R Z5669 u36 36),Z1465,Z1465⟩,⟨(R Z2503 u108 108),(R Z6703 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3417,Z7640,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),(R Z5009 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5833 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6889 u70 70) u74 74),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3703,(R (R Z7810 u108 108) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4122 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1086 22),(R Z5190 u124 124),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2029,(R Z6132 u74 74),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R (R Z7021 u70 70) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4696,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1363,Z5499,Z1363,Z1363⟩,⟨Z2338,Z6535,Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R (R Z7390 u108 108) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z590,(R Z4901 u124 124),Z590,Z590⟩,⟨Z1500,(R (R Z5716 u36 36) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2533 113),(R Z6728 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R Z7681 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),Z5044,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,(R Z5869 u124 124),Z1799,Z1799⟩,⟨(R u38 (R u22 Z2773 22) 38),(R (R Z6925 u70 70) u104 104),(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,⟨Z3759,(R Z7845 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4338,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1218 88),(R Z5241 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2110 106),Z6255,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3094,(R (R Z7102 u74 74) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R Z374 u24 24),Z4756,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1390,(R (R Z5549 u36 36) u124 124),Z1390,Z1390⟩,⟨(R u38 Z2363 38),Z6588,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3264,(R Z7470 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z648 79),(R Z4931 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R Z5751 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2569 113),(R Z6791 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3575,(R (R Z7716 u104 104) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5071 u84 84) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5984,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u127 Z2852 127),(R Z6959 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩⟩,⟨⟨⟨Z174,Z4466,Z174,Z174⟩,⟨Z1271,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1271,Z1271⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z6342 u118 118),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3165 127),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4815 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,(R (R Z5606 u96 96) u124 124),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6655 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,Z7584,Z3318,Z3318⟩⟩,⟨⟨Z696,(R Z4977 u124 124),Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5782 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z6848,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,(R Z7750 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z961,Z5134,Z961,Z961⟩,⟨(R u38 Z1926 38),(R (R Z6032 u70 70) u74 74),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2921 49),(R Z6982 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1065,Z5169,Z1065,Z1065⟩,⟨(R u38 Z1950 38),(R Z6091 u70 70),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2989 u42 42),(R Z7008 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4582 u36 36) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1306 18),(R Z5306 u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6474 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3227 u118 118),(R Z7355 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4878,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5694,Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R (R Z6713 u70 70) u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,Z7648,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),(R Z5015 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1752 106),Z5854,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2707 49),(R (R Z6893 u70 70) u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3719,(R (R Z7821 u104 104) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4146 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1096 22),(R Z5218 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2038,(R Z6147 u74 74),Z2038,Z2038⟩,⟨(R u127 Z3057 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4726,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,Z5526,Z1369,Z1369⟩,⟨Z2343,(R Z6551 u108 108),Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R Z7416 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4910 u96 96),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1504,(R (R Z5730 u96 96) u124 124),Z1504,Z1504⟩,⟨(R u113 Z2538 113),(R (R Z6746 u74 74) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,(R Z7687 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z759 15),Z5051,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1813,Z5874,Z1813,Z1813⟩,⟨(R u63 Z2814 63),(R (R Z6930 u70 70) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,(R Z7851 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4378 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5247 u84 84) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2116 106),(R Z6268 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3126 63),(R (R Z7111 u74 74) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4764,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1395,Z5573,Z1395,Z1395⟩,⟨Z2377,Z6600,Z2377,Z2377⟩,⟨(R u63 Z3268 63),(R Z7477 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4935 u84 84) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1520 22),(R Z5764 u36 36),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2594,Z6819,Z2594,Z2594⟩,⟨Z3593,(R Z7726 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R Z810 u96 96),Z5103,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1886,Z5996,Z1886,Z1886⟩,⟨Z2871,(R (R Z6964 u70 70) u104 104),Z2871,Z2871⟩,Z3831⟩⟩,⟨⟨⟨Z182,Z4490,Z182,Z182⟩,⟨Z1282,(R (R Z5272 u36 36) u84 84),Z1282,Z1282⟩,⟨Z2204,Z6412,Z2204,Z2204⟩,⟨Z3194,(R (R Z7170 u74 74) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R Z481 u42 42),(R Z4827 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1411,Z5627,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6668 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R Z7615 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4987,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5786 u36 36) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2654,(R Z6858 u108 108),Z2654,Z2654⟩,⟨Z3641,(R Z7759 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5138 u36 36) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1930 38),(R Z6052 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2932 49),(R (R Z6987 u70 70) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4080 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),Z5180,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2001,(R (R Z6096 u70 70) u118 118),Z2001,Z2001⟩,⟨Z2998,(R Z7013 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u22 Z261 22),Z4638,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1318,(R (R Z5310 u84 84) u124 124),Z1318,Z1318⟩,⟨Z2317,Z6492,Z2317,Z2317⟩,⟨(R u63 Z3234 63),(R Z7365 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z565,Z4889,Z565,Z565⟩,⟨Z1482,Z5704,Z1482,Z1482⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6719 u70 70),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3460,(R Z7662 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5019 u36 36) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,(R Z5858 u124 124),Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R (R (R Z6899 u70 70) u74 74) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3729,(R (R Z7826 u104 104) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4212 u84 84) u96 96),Z88,Z88⟩,⟨(R Z1154 u24 24),(R (R Z5225 u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u38 Z2045 38),(R Z6159 u74 74),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3068 u124 124),(R Z7035 u70 70),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4738,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,(R Z5536 u96 96),Z1376,Z1376⟩,⟨Z2348,(R Z6563 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R Z7427 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,(R Z4919 u124 124),Z618,Z618⟩,⟨(R u22 Z1508 22),(R (R Z5741 u96 96) u124 124),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2543 49),(R Z6772 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,(R Z7698 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z763 15),(R Z5056 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1847,Z5930,Z1847,Z1847⟩,⟨(R u127 Z2834 127),(R Z6936 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩⟩,⟨⟨⟨Z139,Z4422,Z139,Z139⟩,⟨Z1236,(R Z5255 u84 84),Z1236,Z1236⟩,⟨(R u106 Z2167 106),Z6283,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3140 63),(R (R Z7126 u74 74) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,(R (R Z4773 u84 84) u96 96),Z406,Z406⟩,⟨Z1399,Z5581,Z1399,Z1399⟩,⟨Z2384,(R Z6632 u104 104),Z2384,Z2384⟩,⟨(R u63 Z3272 63),(R Z7486 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z678,(R Z4964 u124 124),Z678,Z678⟩,⟨Z1545,(R Z5774 u36 36),Z1545,Z1545⟩,⟨(R u49 Z2610 49),(R Z6827 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,Z7731,Z3613,Z3613⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z5111,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1913,(R Z6011 u108 108),Z1913,Z1913⟩,⟨(R Z2884 u24 24),(R Z6973 u70 70),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3847⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4514 u36 36) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1287,(R (R Z5276 u36 36) u84 84),Z1287,Z1287⟩,⟨Z2230,(R Z6432 u108 108),Z2230,Z2230⟩,⟨Z3201,Z7303,Z3201,Z3201⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4849 u36 36) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1423,(R Z5648 u124 124),Z1423,Z1423⟩,⟨Z2465,(R Z6679 u108 108),Z2465,Z2465⟩,⟨Z3357,(R Z7624 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4998,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R Z1630 u24 24),Z5824,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2670 u36 36),(R Z6868 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3649,(R Z7768 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u18 Z974 18),(R Z5145 u96 96),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u38 Z1934 38),(R Z6064 u70 70),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2947 113),(R Z6991 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4106,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z5186,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R Z2024 u104 104),(R Z6120 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3010 106),(R (R (R Z7017 u70 70) u104 104) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4680,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5454 u36 36) u96 96),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2327,(R Z6516 u108 108),Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R Z7380 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z581,Z4893,Z581,Z581⟩,⟨Z1495,(R (R Z5712 u36 36) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2529 113),(R Z6723 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,(R Z7670 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),Z5032,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R Z5862 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 (R u22 Z2763 22) 38),(R Z6921 u70 70),(R u38 (R u22 Z2763 22) 38),(R u38 (R u22 Z2763 22) 38)⟩,⟨Z3739,(R (R Z7832 u104 104) u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4246 u84 84) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1161 88),(R Z5232 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2104 u42 42),Z6236,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3087,(R (R Z7080 u74 74) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z353,Z4747,Z353,Z353⟩,⟨Z1383,(R Z5543 u36 36),Z1383,Z1383⟩,⟨(R u38 Z2356 38),Z6579,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3259 127),(R Z7442 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4925 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,(R Z5747 u96 96),Z1512,Z1512⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6776,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3561,(R Z7710 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z767 15),(R Z5067 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5956 u70 70),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z2846 127),(R Z6942 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3794⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4446,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1262,(R (R Z5262 u84 84) u96 96),Z1262,Z1262⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6288 u118 118),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3154 127),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4780 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5587 u96 96),Z1403,Z1403⟩,⟨(R u106 Z2393 106),(R Z6644 u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3293 127),Z7572,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,Z4971,Z691,Z691⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5778 u36 36),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2624 113),(R Z6837 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3617,Z7744,Z3617,Z3617⟩⟩,⟨⟨Z922,(R Z5117 u36 36),Z922,Z922⟩,⟨(R Z1920 u102 102),(R Z6023 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6978 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3859⟩⟩,⟨⟨⟨Z194,(R Z4542 u96 96),Z194,Z194⟩,⟨(R u18 Z1296 18),(R Z5298 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2238 u108 108),Z6448,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3210,(R Z7338 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z524 15),(R Z4858 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1444 u84 84) u124 124),(R (R Z5661 u96 96) u124 124),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨Z2478,(R Z6688 u108 108),Z2478,Z2478⟩,⟨Z3395,Z7631,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R Z5004 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5829,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u124 124),Z6878,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3677,(R Z7796 u118 118),Z3677,Z3677⟩⟩,⟨⟨(R u18 Z985 18),(R Z5151 u36 36),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u38 Z1938 38),(R (R Z6076 u70 70) u104 104),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2956 113),(R Z6997 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30235 ok30235)
