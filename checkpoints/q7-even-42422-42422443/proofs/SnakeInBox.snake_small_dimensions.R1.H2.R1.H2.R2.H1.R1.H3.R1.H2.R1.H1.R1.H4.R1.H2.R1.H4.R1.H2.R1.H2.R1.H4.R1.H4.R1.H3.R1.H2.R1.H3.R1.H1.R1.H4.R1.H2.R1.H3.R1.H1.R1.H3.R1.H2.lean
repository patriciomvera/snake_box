import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 882786898073387028) (lf 57349)) (node (lf 1319069) (lf 1117012567442522202) (lf 1319069) (lf 1319069)) (node (lf 129207314768011) (lf 9298023806540972556346) (lf 129207314768011) (lf 129207314768011)) (node (lf 1639378441600868452) (lf 1004423675128807474) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1122437) (lf 3506535) (lf 1098969576328855590) (lf 1122437)) (node (lf 11745452175) (lf 927820693713305616) (lf 11745452175) (lf 11745452175)) (node (lf 64327135158341) (lf 1080981572004216918) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798647) (lf 1099000917913403462) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 89620666974236) (lf 7453376419664914595896) (lf 1543675923)) (node (lf 101717107859607) (lf 8043708243428550230044) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 12818677855) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 747672308961034248) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 1008908582051905594) (lf 1098986069003272260) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 117653516222504) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 860261) (lf 105013293056020) (lf 860261) (lf 860261)) (node (lf 3219847) (lf 828739303156154380) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3211591) (lf 81371108933652) (lf 1204363)) (node (lf 30239724216359) (lf 702640712344371216) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 927853686309896256) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 105015709368376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3252619) (lf 909820588183748650) (lf 13624500363)) (node (lf 3959873587) (lf 9150566924451595370512) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 1117005965339295822) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 1044950569250971730) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 990893079266000952) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 9150566931048665137180) (lf 8120705081) (lf 8120705081)) (node (lf 139103053652125) (lf 891817738707189768) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056863) (lf 7305739390291907379208) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663780156267462668) (lf 1008913531800387648) (lf 127550597431384) (lf 85837127663780156267462668)) (node (lf 1459221260487139394) (lf 1135039055815114792) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6912794663) (lf 990873288258060308) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 6567788569145960087572) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 801732000385220646) (lf 9463472261)) (node (lf 31338833174537) (lf 1080943082922639376) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583948817) (lf 1080969471202066496) (lf 7583948817) (lf 7583948817)) (node (lf 16846332147) (lf 14966161468) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758505101) (lf 3383707) (lf 909824986230259762) (lf 13758505101)) (node (lf 3825623061) (lf 1134992876326158364) (lf 3825623061) (lf 3825623061)) (node (lf 66526426882133) (lf 981902372551442516) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185273) (lf 1044957723861254236) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1499287) (lf 819750800632234030) (lf 1098986069003108412) (lf 1499287)) (node (lf 94905178124558541550665770) (lf 927841584031383592) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 122604674187272) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 1098953083654209544) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 123158994116704) (lf 270359) (lf 270359)) (node (lf 13893165191) (lf 1116988373153251374) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 122606687060006) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473695) (lf 6789203541226405904404) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 91265371176998) (lf 13355786375)) (node (lf 15772115115) (lf 918839886764048400) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 9298239982621621616704) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566549) (lf 107759388057668) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 882806686598266936) (lf 13892706443)) (node (lf 7852236821) (lf 864776895999770652) (lf 7852236821) (lf 7852236821)) (node (lf 121510733439131) (lf 8855419057754612645974) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 630578718649188360) (lf 16980599027) (lf 16980599027))) (node (node (lf 101165808402580) (lf 112162401181750) (lf 127550328864828) (lf 101165808402580)) (node (lf 68723570860061) (lf 1116998268757737512) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 76972190007308) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 666609714691473420) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 123156241842260) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 1080976072969682998) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1004423674591936554) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 8560117993903508357140) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 9002902902068126203924) (lf 90119)) (node (lf 1319057) (lf 1117015863829921888) (lf 1319057) (lf 1319057)) (node (lf 8634058123378647646346) (lf 8265069188806141919290) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960495) (lf 1098983324385181746) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033271307) (lf 3309929) (lf 9003056034351061729318) (lf 5033271307)) (node (lf 16040452239) (lf 9298086833846011674640) (lf 16040452239) (lf 16040452239)) (node (lf 64327672078421) (lf 1080983771027472474) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130775) (lf 990902975072010314) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 864780749122306076) (lf 891813888537444408) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 9298086840443081441308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 666607518017028104) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 747672312182259720) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 1135009371618508858) (lf 1098986069003436100) (lf 8043618171440365453450)) (node (lf 17248559289) (lf 138546787287080) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 882786897200971796) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 9002839847275296391180) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3162443) (lf 9003056024455457079316) (lf 1597587)) (node (lf 10847144907794660253702) (lf 9150287701274697891856) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100949364644899552838074382) (lf 1080976073640771648) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194665) (lf 107764957872188) (lf 7584194665) (lf 7584194665))) (node (node (lf 15944059559941) (lf 3449251) (lf 1098971775351881770) (lf 15944059559941)) (node (lf 63225878470707) (lf 9150666003643397701648) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426781003799) (lf 8855401038958056620110) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950943320) (lf 1098993770618060882) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182981046450943836164) (lf 95668450738216) (lf 8560280143281303289912) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 9298167905236374257692) (lf 136902151184567) (lf 136902151184567)) (node (lf 9298167940976811278492) (lf 1004413776705437704) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 974959) (lf 8117396129536604045320) (lf 974959) (lf 974959))) (node (node (lf 121506572230797) (lf 1116999922857476160) (lf 9003056064037875679324) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 8855274920576303972398) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 105013293449236) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 7453232284685629177876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 7305739406784581795878) (lf 13221601413)) (node (lf 7046766601) (lf 783705505637187600) (lf 7046766601) (lf 7046766601)) (node (lf 184725470298128) (lf 8265105220901695832128) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577880243) (lf 1004411581708681284) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758603405) (lf 3506559) (lf 97863783120946) (lf 13758603405)) (node (lf 7852236851) (lf 6863008536317934354460) (lf 7852236851) (lf 7852236851)) (node (lf 1549291054346977364) (lf 1135024762163740756) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1121531563521933496) (lf 1099000919389798492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159239) (lf 112161864310830) (lf 1098987168514752572) (lf 12282159239)) (node (lf 138001260109995) (lf 1116992771199516712) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589668572) (lf 860268902083624972) (lf 140752589668572) (lf 140752589668572)) (node (lf 1958111) (lf 945830694444744712) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 138552156643452) (lf 221199) (lf 221199)) (node (lf 127007486173319) (lf 9298167915131978907694) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196226605860044840) (lf 1004418176765280294) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195173) (lf 7748434233061047418900) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 1098969576328626214) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 8043645186436697161744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 981897982155374670) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 909835982755938374) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 101160975827000) (lf 7600842263877932630150)) (node (lf 31339772796951) (lf 8855301932278463594524) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410684874907) (lf 9150593984532266614870) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 6567707497755597504520) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 1008906383028650038) (lf 120953527566396) (lf 1269787)) (node (lf 8389107741) (lf 117661435084840) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1044957718492545036) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 9002677717688710758412) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 136352529055828) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 1080963973643927606) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 1098971775352168490) (lf 16040943819) (lf 16040943819)) (node (lf 3375413) (lf 891794094777925652) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 9002920916466635718676) (lf 1138821)) (node (lf 15101075617) (lf 1117024659922944112) (lf 15101075617) (lf 15101075617)) (node (lf 121509793849485) (lf 1080966172667183162) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 891817741928415288) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3244397) (lf 828755793951522858) (lf 9597722763)) (node (lf 1581231) (lf 1080943082922999824) (lf 1581231) (lf 1581231)) (node (lf 64327403610133) (lf 1135030265090900064) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 111057922941002) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 927831143905607708) (lf 8560199078488010473528) (lf 10403094675)) (node (lf 1515577) (lf 1080949679992766492) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 860285394489851912) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 6789203534629336137736) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537050976269) (lf 927848738507571264) (lf 1098989367538319434) (lf 33537050976269)) (node (lf 581699) (lf 1117010363385823272) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 909808494965243924) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 1044912086343712780) (lf 3211529) (lf 3211529)))) (node (node (node (lf 73733) (lf 3342667) (lf 765703200144965670) (lf 73733)) (node (lf 819750800901554310) (lf 837748699420753936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532684431) (lf 7896134310629814681664) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248952553) (lf 122609103093820) (lf 17248952553) (lf 17248952553))) (node (node (lf 1206980094170578948) (lf 3219847) (lf 7305739413381651562546) (lf 1206980094170578948)) (node (lf 133602945163411) (lf 864776894657396764) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215052822) (lf 8855419053356566134862) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 122610311200856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 117660831105064) (lf 9003056044246666379320) (lf 1237015)) (node (lf 1531963) (lf 927837185984806952) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 122604674023432) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 882780298319200264) (lf 2105595) (lf 2105595))) (node (node (lf 121506572181645) (lf 113263389466702) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 112161863663662) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1098983322371915796) (lf 16577781959) (lf 16577781959)) (node (lf 3227927) (lf 747678909252026388) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 8117396146029278461990) (lf 2617319431)) (node (lf 58827831894059) (lf 819734302656217104) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026200147) (lf 8265123235300205346880) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 107758515585092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 10939293736) (lf 9002893911361545863218) (lf 5301739535)) (node (lf 499769) (lf 837755298235498524) (lf 499769) (lf 499769)) (node (lf 1794139) (lf 1135026961187029076) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 1099005865245966440) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416376981) (lf 1008901984982138926) (lf 111057922768956) (lf 12416376981)) (node (lf 1126004372998078618) (lf 1116994970222805032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589668512) (lf 860285394758287372) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105473) (lf 1098953083654438920) (lf 2105473) (lf 2105473))) (node (node (lf 778255) (lf 1008919577168183374) (lf 778255) (lf 778255)) (node (lf 15637995657) (lf 7600923349557583544374) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 1044926379995160614) (lf 16712016103) (lf 16712016103)) (node (lf 3162407) (lf 9002812830075578630164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541129293831) (lf 3490145) (lf 9002893904764476096550) (lf 22541129293831)) (node (lf 25841409253391) (lf 9298023783451228373008) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 1135020369486250062) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908754148) (lf 122608834773062) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 2214731789) (lf 963877532305375248) (lf 1098979471933276216) (lf 2214731789)) (node (lf 65424633258023) (lf 112160655704092) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 9150593986731289870426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 7453151213295266594824) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 1135007172595253302) (lf 134148204101692) (lf 6107144219)) (node (lf 516143) (lf 138552156323880) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1099000914021089292) (lf 1925283) (lf 1925283)) (node (lf 17249018081) (lf 801717703512834060) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627507527822) (lf 981902379597906006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 9150593966940080570422) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 97862910705714) (lf 15772246187) (lf 15772246187)) (node (lf 3408183) (lf 990873288056471572) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 945837292856688660) (lf 1138823)) (node (lf 335877) (lf 6862891436130552741904) (lf 335877) (lf 335877)) (node (lf 112713499443340) (lf 8855446063959214129210) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943791) (lf 1004418177973239864) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3457393) (lf 828755795830571050) (lf 11476787339)) (node (lf 1974465) (lf 8855401004873196158992) (lf 1974465) (lf 1974465)) (node (lf 64327135043605) (lf 963883575726997582) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 115461539430482) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 8117513249515194957880) (lf 14161207443)) (node (lf 35737953558569) (lf 8265105201110486532124) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 105012487749640) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105000128732) (lf 801715507710803976) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 85835946946058649289785356) (lf 963877535526600768) (lf 9003002015344788996178) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1080987063388209192) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1004418175557320724) (lf 7047274567) (lf 7047274567)) (node (lf 3440907) (lf 1044912086343942156) (lf 3440907) (lf 3440907)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 801731997163995174) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 79170474672144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 9150512907644345892928) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 120952655151164) (lf 7852679219) (lf 7852679219))) (node (node (lf 13758472331) (lf 3441021) (lf 8560118010396182773810) (lf 13758472331)) (node (lf 1089971177395601554) (lf 981870486713860124) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951382) (lf 9150593980134220103758) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775456441) (lf 14966161496) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 123158389325864) (lf 107758045659196) (lf 5838921751)) (node (lf 67624059232299) (lf 1008901980485435432) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843423) (lf 1044909887320743944) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 74772696760328) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489084556) (lf 117661435977814) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736546106338197510) (lf 963865983540953134) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 801731999512805414) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 765693304540315668) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 882796790993616934) (lf 4765048839)) (node (lf 12550791339) (lf 8043618164838932889616) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222141603906) (lf 8855446067257749012544) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 1044942878508122180) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 1098976173398622258) (lf 9731956875)) (node (lf 958521) (lf 9150422815860589019164) (lf 958521) (lf 958521)) (node (lf 104576584825608357357961242) (lf 1117024657037197396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332443) (lf 134148204101727) (lf 8255332443) (lf 8255332443))) (node (node (lf 12416360585) (lf 1135002774548742190) (lf 1044950569250865212) (lf 12416360585)) (node (lf 35738222026781) (lf 963875879145439272) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 122604942229516) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 9003056017858387312648) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 1117005968225271886) (lf 1319055) (lf 1319055)) (node (lf 127556637982856) (lf 9150449851752004452406) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712081641) (lf 122606687453222) (lf 16712081641) (lf 16712081641)) (node (lf 3244331) (lf 7453313349478921994260) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188972292462395396) (lf 3228003) (lf 9002956955159259398182) (lf 1188972292462395396)) (node (lf 11142328850567594852390) (lf 1008918476381487120) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369429) (lf 131955086458964) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 1044957722384859206) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 1008913528579162128) (lf 8117450199120411656248) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 1080976071224852508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 9298240000213807661152) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 666607518889443336) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361547) (lf 112163273785402) (lf 9002956971651933814852) (lf 10537361547)) (node (lf 1564847) (lf 1008919572671741992) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1004396185324437524) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 7231952416195958210572) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830173) (lf 1117010368419266646) (lf 6509830173) (lf 6509830173)) (node (lf 120410282221707) (lf 7896071256936496496698) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408036) (lf 1004411580500721714) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 7748515297854340235284) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 9002893894868871446548) (lf 90117)) (node (lf 10805813393) (lf 1135026963804553306) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478226456770) (lf 112162668970042) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 1044940128856637490) (lf 1957999) (lf 1957999))) (node (node (lf 1187977) (lf 3178857) (lf 8560280133385698639910) (lf 1187977)) (node (lf 16040452267) (lf 7896134284241535614992) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 1117010369023246422) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 1004418179181199434) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 783715955829489692) (lf 891813887195267128) (lf 3422724115)) (node (lf 135802102669479) (lf 8265069172313467502620) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 134153237332063) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 747672310840082440) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 9003002007648207601732) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 123151745450024) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852630117) (lf 81370236289044) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 8117396131735627300876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3227975) (lf 1098959680724205588) (lf 1335435)) (node (lf 25841275035655) (lf 8043483056850111528976) (lf 25841275035655) (lf 25841275035655)) (node (lf 5302214727) (lf 112163071623232) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 122607895412792) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 990885382684377130) (lf 7453250302387237781643)) (node (lf 7717969971) (lf 9298140877041540218896) (lf 7717969971) (lf 7717969971)) (node (lf 48934106587159) (lf 1135020364117213262) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528305946681) (lf 1044957723190165586) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 1116982328255512604) (lf 1044936275599753272) (lf 1220629)) (node (lf 8120639529) (lf 9298140883638609985564) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520908) (lf 1004411577682149384) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007735) (lf 7453313342881852227592) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 1080969474624847936) (lf 1099005860212703320) (lf 85837127663781805736230924)) (node (lf 1459212463387459588) (lf 1135043453861691432) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 108203214782563847118569510) (lf 1004423673115541524) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375377) (lf 6789149498030877360148) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3195219) (lf 9002812839971183280166) (lf 10000343173)) (node (lf 57727112241161) (lf 1116971880478474256) (lf 57727112241161) (lf 57727112241161)) (node (lf 7584096273) (lf 1116998268757901376) (lf 7584096273) (lf 7584096273)) (node (lf 16443662547) (lf 134153237332028) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246853) (lf 3408255) (lf 97862440943666) (lf 10537246853)) (node (lf 7852204083) (lf 783712102706954268) (lf 7852204083) (lf 7852204083)) (node (lf 66526963769431) (lf 1008923970718318676) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284712) (lf 120953527591004) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1761431) (lf 837765199141748782) (lf 108857557303356) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 100061195714600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321753) (lf 1098983321566609416) (lf 6510321753) (lf 6510321753)) (node (lf 2023663) (lf 7748515291257270468616) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 131955086876784) (lf 270351) (lf 270351)) (node (lf 15503909063) (lf 1135002771931168814) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044900) (lf 1004410480183771174) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490079) (lf 801722101559345172) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 990883183661121574) (lf 11208351879)) (node (lf 15771984011) (lf 7600923328666862616592) (lf 15771984011) (lf 15771984011)) (node (lf 120410953375891) (lf 9298276011418640646208) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 1098986074036666436) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 891813885987225656) (lf 11745222791)) (node (lf 958485) (lf 7896071240443822080028) (lf 958485) (lf 958485)) (node (lf 138003542139083) (lf 9150566962934502342742) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 7231754255613330292744) (lf 16980599019) (lf 16980599019))) (node (node (lf 101165137297544) (lf 112163273752630) (lf 7248478268) (lf 101165137297544)) (node (lf 4362575901) (lf 1135012667535654952) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 122604942458892) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 7231790286609372577804) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 123158389325908) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 1117004869988712502) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 1044940128319766570) (lf 7449960523) (lf 7449960523)) (node (lf 3506479) (lf 828743702544842772) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 909808494495481876) (lf 155659)) (node (lf 1581217) (lf 1117015865977405536) (lf 1581217) (lf 1581217)) (node (lf 8634058124478159274122) (lf 8855364999165921312826) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 1099000916571226162) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885902347) (lf 3342697) (lf 1098969576329019430) (lf 2885902347)) (node (lf 96218744414351) (lf 963849490866536464) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076821) (lf 1135026966556016730) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 1004423676739420234) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 878307490923020316) (lf 9002902921859335503928) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 963856087936303132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861204) (lf 1004384089891045384) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792886373586534460) (lf 9002758780282980319240) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 112163072270400) (lf 9002920943954426413126) (lf 1286173)) (node (lf 1153027620231119008) (lf 981902372551442472) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 958565) (lf 1004410478975811604) (lf 958565) (lf 958565)) (node (lf 3318163) (lf 882782497342455820) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 1098959680724369428) (lf 7158066364012550996100)) (node (lf 10847144912192706764806) (lf 9297861653864642740240) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131405532717255) (lf 1117004870659801152) (lf 131405532717255) (lf 131405532717255)) (node (lf 8657969261) (lf 107758515421244) (lf 8657969261) (lf 8657969261))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 1098971775352274986) (lf 9887580933094851559428)) (node (lf 11289920815357227327506) (lf 9298239956233342550032) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 103367511432038939215151174) (lf 9150548944137946316878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950943288) (lf 1098993765584724050) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312403) (lf 102265520603176) (lf 990893080339775544) (lf 10537312403)) (node (lf 16711622839) (lf 9298239962830412316700) (lf 16711622839) (lf 16711622839)) (node (lf 1135028616763637916) (lf 945830694914506760) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 974943) (lf 8560117987306438590472) (lf 974943) (lf 974943))) (node (node (lf 88521223348365) (lf 1135012670153392192) (lf 1099005860212736104) (lf 88521223348365)) (node (lf 15369609413) (lf 9150422825756193669166) (lf 15369609413) (lf 15369609413)) (node (lf 15638257831) (lf 81371108990996) (lf 15638257831) (lf 15638257831)) (node (lf 3490067) (lf 7748380189865518874644) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 7453313359374526644262) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 8043564121643404345360) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1728595) (lf 8855401031261475225664) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1004413780731969604) (lf 16846315731) (lf 16846315731))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 1098976173398392882) (lf 7526974222789667537028)) (node (lf 417813) (lf 7084387479601361141788) (lf 417813) (lf 417813)) (node (lf 1549304248486510676) (lf 1008926169741606996) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1153058410315186360) (lf 127556167499880) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642887) (lf 112163273687086) (lf 111056580591676) (lf 14429642887)) (node (lf 138001260109979) (lf 864793387331960872) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709958095008) (lf 666609717040283660) (lf 123709958095008) (lf 123709958095008)) (node (lf 1958079) (lf 8117513223126915891208) (lf 1958079) (lf 1958079))) (node (node (lf 778267) (lf 138552156905596) (lf 778267) (lf 778267)) (node (lf 8486466157489704943750) (lf 9298276001523035996206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860028456) (lf 122606687289382) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227941) (lf 801722103438393364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 7748515307749944885286) (lf 13356032135)) (node (lf 1400973) (lf 8265006115321614434320) (lf 1400973) (lf 1400973)) (node (lf 981902380672499858) (lf 1008919579919646798) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 1004413780866187334) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 89619862028304) (lf 990893079265771576) (lf 1187857)) (node (lf 65424767508531) (lf 9150449837458353291292) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675210) (lf 9298167937122211463254) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 6789068426640514777096) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 1008913531129298998) (lf 1098999263142838332) (lf 1946378259)) (node (lf 532543) (lf 123158993305640) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 76973062479884) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 6789149493632830849036) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826967) (lf 138549404860500) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 8043744286519220420662) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 860288695843356722) (lf 16040943787) (lf 16040943787)) (node (lf 3391797) (lf 909808493555843092) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 945837291514511380) (lf 1204357)) (node (lf 1368227) (lf 1135039058432458864) (lf 1368227) (lf 1368227)) (node (lf 121509793800333) (lf 1135009369000935482) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 1004411580903374904) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3309933) (lf 7231952432688632627242) (lf 10403029131)) (node (lf 1433745) (lf 1116971880478834704) (lf 1433745) (lf 1433745)) (node (lf 64327672045637) (lf 1117024662674407536) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 122609103372362) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 89620667334684) (lf 909828287046959160) (lf 12013707411)) (node (lf 4362543159) (lf 1116978477548601372) (lf 4362543159) (lf 4362543159)) (node (lf 123709890977949) (lf 1004400582565707784) (lf 123709890977949) (lf 123709890977949)) (node (lf 140754468946164) (lf 801715504489578504) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 51129237020685) (lf 105564055699520) (lf 990907372917162066) (lf 51129237020685)) (node (lf 614467) (lf 1008926169741606952) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1004413777510744084) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 1098955282677465100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 7453250308979743342630) (lf 4630585349)) (node (lf 1035927981531652258) (lf 864770297587630096) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998051014) (lf 8043708263219759530048) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541480) (lf 122609640030268) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1206980094371930116) (lf 3375485) (lf 7748461271151486107698) (lf 1206980094371930116)) (node (lf 133603213598867) (lf 112160655343644) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164807) (lf 9150566958536455831630) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 127550328922200) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691175955) (lf 119857706909736) (lf 1098979471933669432) (lf 3691175955)) (node (lf 33539064487979) (lf 95663149137960) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 990866691188293640) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 891787497708158984) (lf 2105591) (lf 2105591))) (node (node (lf 720662262378037388) (lf 13691543636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834057990151) (lf 1008918478394753070) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 1098959680724262932) (lf 16577781927) (lf 16577781927)) (node (lf 3326231) (lf 9002758786880050085908) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 8560118003799113007142) (lf 4764803079)) (node (lf 1342130966965370923) (lf 8043600150440423374864) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 63228026216531) (lf 8855419045659984740416) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 122608700555332) (lf 2007157) (lf 2007157))) (node (node (lf 3154239499) (lf 102265520676922) (lf 9002902918560800620594) (lf 3154239499)) (node (lf 4094107669) (lf 7896044218846057807900) (lf 4094107669) (lf 4094107669)) (node (lf 51133398278219) (lf 1080987063388209236) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 1099005860212703327) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416376969) (lf 1008913530592428078) (lf 1098989367538040892) (lf 12416376969)) (node (lf 1126004372998013082) (lf 112163071459368) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 1004400582834143244) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 8560280116893024223240) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 1008919579315667022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15637979273) (lf 864791189650931766) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803301) (lf 1044957720237375526) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375401) (lf 828743699323617300) (lf 3375401) (lf 3375401)))) (node (node (node (lf 22541129293829) (lf 3514795) (lf 9002902911963730853926) (lf 22541129293829)) (node (lf 61026049810471) (lf 927853683088670736) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076883) (lf 117661435084884) (lf 51133264076883) (lf 51133264076883)) (node (lf 138555110105316) (lf 990900776048754758) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10035172900632860393480) (lf 981874338628845584) (lf 7305793459875714990136) (lf 10035172900632860393480)) (node (lf 93694038668630720082395158) (lf 963882480913006620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 9298167939321234718810) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 666607517547266056) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 864793393975787578) (lf 945863679793578052) (lf 3959644179)) (node (lf 1581247) (lf 113255335444520) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 860278798225293332) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 7231925394598193938444) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 1008923975214694486) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 918839889582620730) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126030764498567338) (lf 122607492366386) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424567) (lf 1044916484390223892) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 9002956945263654748180) (lf 1204359)) (node (lf 827433) (lf 7084252365015470014480) (lf 827433) (lf 827433)) (node (lf 120960038027404) (lf 9298167921729048674362) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040911055) (lf 105015709204536) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3482023) (lf 8560118005998136262698) (lf 13624270987)) (node (lf 1974417) (lf 9150548910053085855760) (lf 1974417) (lf 1974417)) (node (lf 102762974726248130400632852) (lf 981897974504915022) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393817) (lf 115455096979538) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12013756563) (lf 981874339434151964) (lf 8560235107285029503032) (lf 12013756563)) (node (lf 66524816023607) (lf 9150548916650155622428) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218701) (lf 74773166522376) (lf 139103322218701) (lf 139103322218701)) (node (lf 140754468896988) (lf 9002812823478508863496) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 85837127537679366701088780) (lf 981890282822516800) (lf 1098993765584830546) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 1117015860944044072) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 105013293285396) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 1098955282677694476) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3260753) (lf 7231925408891845099558) (lf 172037)) (node (lf 3825541159) (lf 963849490866176016) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092016033906830) (lf 9298086860234290741312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 122610311200828) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940485) (lf 3506557) (lf 828760195219259442) (lf 9731940485)) (node (lf 1089973376418857106) (lf 1008892084880736284) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553853078) (lf 9298167932724164952142) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 134148203995224) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10256777044238822162438) (lf 131952334995496) (lf 990899676335603772) (lf 10256777044238822162438)) (node (lf 32439015923739) (lf 1135002771930857512) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 1044957718224109576) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 990866690986704904) (lf 2056439) (lf 2056439))) (node (node (lf 990878240020267148) (lf 119860458971226) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 981880382318870574) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 1004400584578973734) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 8560054943508725055508) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 891803990382575654) (lf 9597689991)) (node (lf 11745452171) (lf 8264979093723850162192) (lf 11745452171) (lf 11745452171)) (node (lf 102157552558725185994768402) (lf 9150593972437638709312) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 1044942872669577284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 89619861667856) (lf 9003001997752602951730) (lf 9731956871)) (node (lf 7852204053) (lf 9297996768450533867548) (lf 7852204053) (lf 7852204053)) (node (lf 104576584825608357357895706) (lf 1135039055815114836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332411) (lf 134155384815724) (lf 8255332411) (lf 8255332411))) (node (node (lf 12416458889) (lf 837769597188259894) (lf 115455969345596) (lf 12416458889)) (node (lf 68723839311931) (lf 981890277923356712) (lf 68723839311931) (lf 68723839311931)) (node (lf 13060808272824844976194) (lf 1004411577950584844) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658034801) (lf 1098953083654602760) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 1135020366734786638) (lf 1564833) (lf 1564833)) (node (lf 127556637982856) (lf 927853685638807606) (lf 127556637982856) (lf 127556637982856)) (node (lf 1117024664621465828) (lf 1098983323579875366) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 7748461254658811691028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188972292932182020) (lf 3309923) (lf 990883183661350950) (lf 1188972292932182020)) (node (lf 11142328850567594852366) (lf 1080976070419546128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995625029) (lf 136353133035604) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 108858899685446) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 1080953530431176720) (lf 8560172056890246201400) (lf 10805715085)) (node (lf 101717107957927) (lf 1117004868243882012) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 9298276029010826690656) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 9002677715489687502856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 927843788759089210) (lf 990899676335767620) (lf 12550643867)) (node (lf 1581121) (lf 1080977167783411752) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 860285395295158292) (lf 7315726437) (lf 7315726437)) (node (lf 9482761497348356702400) (lf 7305739392490930634764) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 4362346513) (lf 1135024766928781398) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 8265006138411358617658) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329750628) (lf 1004413779524010034) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3391803) (lf 882786896731209748) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 891794095985967124) (lf 155653)) (node (lf 12953329821) (lf 1080987066810892384) (lf 12953329821) (lf 12953329821)) (node (lf 8043708269824413548682) (lf 1008918479200059450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 1044957721042681906) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3211625) (lf 9003001991155533185062) (lf 1138699)) (node (lf 11745419407) (lf 8265069165716397735952) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 1135024767532761174) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 111057050468426) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 819744752848519196) (lf 8117459206319666413624) (lf 5570207763)) (node (lf 100617327796375) (lf 8855364982673246896156) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 1004379691844468744) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 8117315064743311228936) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 1044942872938086468) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 131948912214056) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 122605479100436) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 8560117989505461846028) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3260743) (lf 9003001981259928535060) (lf 1597579)) (node (lf 56628003282983) (lf 8264843985735028801552) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449731147) (lf 963882483328925760) (lf 7449731147) (lf 7449731147)) (node (lf 62129856946281) (lf 1098979471933562936) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 3408249) (lf 1044928579018129450) (lf 1155085)) (node (lf 3959840787) (lf 9150593946049359642640) (lf 3959840787) (lf 3959840787)) (node (lf 65426915254343) (lf 8043744299713359953998) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926621024345) (lf 115455969452114) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1946329107) (lf 1116999920441557020) (lf 101162318233656) (lf 1946329107)) (node (lf 66524816023593) (lf 8855446047466539712540) (lf 66524816023593) (lf 66524816023593)) (node (lf 1008927827197264028) (lf 909832137216704520) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1007727) (lf 7748461248061741924360) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 1080971125838446656) (lf 134148204101720) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 9150404811357684154414) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040927463) (lf 1044916484390510612) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 747678906030800916) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 828753594928267302) (lf 13221568645)) (node (lf 3825541129) (lf 1134986279256391696) (lf 3825541129) (lf 3825541129)) (node (lf 184725470445646) (lf 1135012667535818816) (lf 184725470445646) (lf 184725470445646)) (node (lf 16443662515) (lf 134155384815676) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093893) (lf 3441023) (lf 990889780730888242) (lf 112710479093893)) (node (lf 499763) (lf 8264925057125391384604) (lf 499763) (lf 499763)) (node (lf 66526963769429) (lf 1080981565829988436) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812360888) (lf 122610311331932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159251) (lf 864786796906020910) (lf 990900775847247932) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1008906378532012072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8657838169) (lf 1098953083654496264) (lf 8657838169) (lf 8657838169)) (node (lf 2023647) (lf 882780299661443080) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 131955087138928) (lf 778273) (lf 778273)) (node (lf 14430036103) (lf 8265105211006091182126) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040680) (lf 1004411579695415334) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522847) (lf 7231925398996240449556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 1044926379994873894) (lf 13355835527)) (node (lf 102816082649227) (lf 864770298930003984) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 113263388557390) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 1098986069003329604) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 112161125957648) (lf 909828284765143096) (lf 13892706439)) (node (lf 11363716799950966112276) (lf 8043645193033766928412) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510733373595) (lf 9298140915524447191126) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 8117197971152999383048) (lf 16980599003) (lf 16980599003))) (node (node (lf 101165808402568) (lf 963877534855512118) (lf 134148203937852) (lf 101165808402568)) (node (lf 8389140541) (lf 113263388508200) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 1004423672578670604) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 666609716570521612) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 131952334995540) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 9150512902146787754038) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255266891) (lf 93465736896554) (lf 8255266891) (lf 8255266891)) (node (lf 3522863) (lf 9002839851673342902292) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 9518817189505810874372) (lf 3506497) (lf 8560199058696801173524) (lf 9518817189505810874372)) (node (lf 1843361) (lf 1135030262339436640) (lf 1843361) (lf 1843361)) (node (lf 121509793849541) (lf 9298086856935755857978) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 105015708975160) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3178861) (lf 801734196187250730) (lf 5033517067)) (node (lf 131403384971431) (lf 981863889644453904) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 1080987069562355808) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 1044946171204460618) (lf 16577880279) (lf 16577880279))) (node (node (lf 82814444134824463330082835) (lf 112161126055964) (lf 909828285704781880) (lf 82814444134824463330082835)) (node (lf 9076653869361651826838) (lf 981870486714220572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366271999406669852) (lf 860278797419986952) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245789) (lf 6789167505832317108232) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944730714125) (lf 112163273834560) (lf 1098987168515063878) (lf 15944730714125)) (node (lf 1597507) (lf 1008923970718318632) (lf 1597507) (lf 1597507)) (node (lf 827461) (lf 891794096455729172) (lf 827461) (lf 827461)) (node (lf 3326211) (lf 76971720015884) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3244363) (lf 6567806593440074252326) (lf 872488965)) (node (lf 100617059360903) (lf 783705503087001616) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 1135019269169315904) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 122608700391484) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1206973497100812292) (lf 3539321) (lf 828760191998033970) (lf 1206973497100812292)) (node (lf 102816619585683) (lf 783712100156768284) (lf 102816619585683) (lf 102816619585683)) (node (lf 103366625961301253300994070) (lf 9298122896727891165262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950812216) (lf 1099000918718709842) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312389) (lf 105564055535656) (lf 9003002001051137835064) (lf 10537312389)) (node (lf 16711688377) (lf 9298275991627431346204) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232406172) (lf 1004418174752014344) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 909407) (lf 828737105475076104) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 1135014321366990912) (lf 121506840682645) (lf 121506840682645)) (node (lf 13758931077) (lf 864786791604420654) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 122605479493652) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 747678907909849108) (lf 3227925) (lf 3227925)))) (node (node (node (lf 882786900221427845) (lf 3408215) (lf 7748461264554416341030) (lf 882786900221427845)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 9150548936441364922432) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 945863680263340100) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 89619861889040) (lf 8560172053591711318066) (lf 1171471)) (node (lf 958515) (lf 918836589034422300) (lf 958515) (lf 958515)) (node (lf 1549304248956297302) (lf 1080983764853276756) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410180968632) (lf 127550597431391) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429905047) (lf 95668451049518) (lf 990902974870536252) (lf 14429905047)) (node (lf 855786745484361882) (lf 1008908577555300392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 1004384090159480844) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1827007) (lf 9002956938666584981512) (lf 1827007) (lf 1827007))) (node (node (lf 188431) (lf 113260637093966) (lf 188431) (lf 188431)) (node (lf 15637995717) (lf 918836590779252790) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803303) (lf 1004423674323501094) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 8560090972305744085012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 882796792335859750) (lf 7305658333200028598407)) (node (lf 1392780) (lf 8855301925681393827856) (lf 1392780) (lf 1392780)) (node (lf 1089988771729391762) (lf 1080977173957705806) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105330) (lf 1004418178912763974) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1140973581) (lf 79170474893328) (lf 1044936275599523896) (lf 1140973581)) (node (lf 65424767508503) (lf 9298023790048298139676) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191345281055680184474) (lf 9150666042126304673878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 666607515668217864) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 1080963977066709046) (lf 127550597431356) (lf 1946378251)) (node (lf 516155) (lf 131955086458920) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1098983321835044876) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 747674507984289804) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 138546787287107) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 8265105215404137693238) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 1004403883919212594) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 945837291111677972) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 8117513229723985657876) (lf 1335429)) (node (lf 1400995) (lf 1135043458626453624) (lf 1400995) (lf 1400995)) (node (lf 120960038027460) (lf 8043744288718243676218) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 909832140437930040) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3342701) (lf 7305739408983605051434) (lf 11476770955)) (node (lf 1974447) (lf 1134986279256752144) (lf 1974447) (lf 1974447)) (node (lf 51132995510293) (lf 1135039061183922288) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 1098989367538212938) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 107212853379100) (lf 9002920936257845018680) (lf 14161191059)) (node (lf 3825655849) (lf 1134992876326518812) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766861) (lf 860288693024784392) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606975708) (lf 7231925392399170682888) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569877) (lf 107215269298240) (lf 115455969394770) (lf 51131384569877)) (node (lf 680003) (lf 1080983764853276712) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 945860935041040404) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293449) (lf 9002893890470824935436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 765703203366191142) (lf 1409392645)) (node (lf 1035923583015338118) (lf 112159850037264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 999912930287337614) (lf 8265069192104676802624) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 12818513980) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 3391869) (lf 828760193877082162) (lf 9731940491)) (node (lf 837769598262853778) (lf 927827290380107804) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951430) (lf 9298140911126400680014) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 127558314950744) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691175943) (lf 123156241842216) (lf 891820483057057852) (lf 3691175943)) (node (lf 67624059232307) (lf 963865983540641832) (lf 67624059232307) (lf 67624059232307)) (node (lf 778327) (lf 1004423672310235144) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 909801896486076424) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 13691805780) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504854511682) (lf 1080976072432812078) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 1099000914557960212) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 6567806583544469602324) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 828753598149492774) (lf 2617434119)) (node (lf 1342130966160039946) (lf 9150404794865009737744) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 50033618214931) (lf 9150566950839874437184) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306159701) (lf 990899676537126980) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154239495) (lf 105564055560256) (lf 9002920932959310135346) (lf 3154239495)) (node (lf 7852236857) (lf 8264979100320919928860) (lf 7852236857) (lf 7852236857)) (node (lf 104576584825608357357961290) (lf 1117015860944044116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615707) (lf 1099005867393450088) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805747849) (lf 1080959579020197934) (lf 115454627168316) (lf 10805747849)) (node (lf 9224227823600260169882) (lf 927847081589604392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 105012756185100) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 9003001974662858768392) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 1080977171206242382) (lf 1319067) (lf 1319067)) (node (lf 15570878660) (lf 8265006136212335362102) (lf 15570878660) (lf 15570878660)) (node (lf 16175145189) (lf 105014501408806) (lf 16175145189) (lf 16175145189)) (node (lf 3424553) (lf 7231952420594004721684) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188959098322862084) (lf 3162467) (lf 9002920926362240368678) (lf 1188959098322862084)) (node (lf 61026049810447) (lf 112159850397712) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933972369477) (lf 119860458373204) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 1004423676470984774) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 981891930814890000) (lf 7748515317645549535288) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 981896879422521372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 9298276025712291807322) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8117233999950018412552) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 878307492936286266) (lf 8117513256112264724548) (lf 6107389979)) (node (lf 1564859) (lf 963883575726948392) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1004393986301149204) (lf 1990819) (lf 1990819)) (node (lf 17248952545) (lf 9002812825677532119052) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214830097) (lf 1008923977362178134) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 7600923351756606799930) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930667) (lf 882810542271004722) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473719) (lf 81371108704276) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 990873288056700948) (lf 1335431)) (node (lf 160535408869380) (lf 918820095554453520) (lf 160535408869380) (lf 160535408869380)) (node (lf 990904631520952460) (lf 9298239979323086733370) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 122607895248952) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3424627) (lf 828755797172748330) (lf 11476885643)) (node (lf 131954281660560) (lf 8265123208911926280208) (lf 131954281660560) (lf 131954281660560)) (node (lf 102762974726248130400518164) (lf 1008919572671791182) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440295513) (lf 122609640079442) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161240211) (lf 1008895937198424092) (lf 945857084065988664) (lf 14161240211)) (node (lf 66524279136297) (lf 8265123215508996046876) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890863261) (lf 122604673794056) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056887) (lf 828737102253850632) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 981891934036115520) (lf 1044956066809086040) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 1135030259721961512) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 81370236518420) (lf 7986798663) (lf 7986798663)) (node (lf 3244301) (lf 9003056020057410568204) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 7453286337776762372134) (lf 4630683653)) (node (lf 2751782921) (lf 981863889644093456) (lf 2751782921) (lf 2751782921)) (node (lf 7584096335) (lf 981890277923520576) (lf 7584096335) (lf 7584096335)) (node (lf 111830139851395719213236274) (lf 127550328922172) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10537279629) (lf 3539325) (lf 9002839868166017318962) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 1080949679992406044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 9150666037728258162766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 134155384815704) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237139) (lf 136350381572136) (lf 1044942872669356092) (lf 1237139)) (node (lf 67623924949035) (lf 864791188308672552) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 105012488142856) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 1044909887320457224) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489035404) (lf 119860459233370) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14430101703) (lf 1008901980485746734) (lf 14430101703) (lf 14430101703)) (node (lf 62129454243881) (lf 860288695038050342) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522845) (lf 765693307761541140) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 909818389160493094) (lf 10134560903)) (node (lf 15772016811) (lf 8855274904083629555728) (lf 15772016811) (lf 15772016811)) (node (lf 102158438002440724053245970) (lf 9298167925027583557696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389599349) (lf 1044957722250641476) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892722831) (lf 819744752043212816) (lf 9003056040948131495986) (lf 13892722831)) (node (lf 499733) (lf 918839887569354780) (lf 499733) (lf 499733)) (node (lf 121510733439179) (lf 1135043453861691476) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266907) (lf 5460866824533992112136) (lf 8255266907) (lf 8255266907))) (node (node (lf 828750302433935496) (lf 864791194952532022) (lf 1098993765584617532) (lf 828750302433935496)) (node (lf 4094124061) (lf 1008911876090232872) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 945832893937762316) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 6124985642184786214924) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 117660831105108) (lf 1826977) (lf 1826977)) (node (lf 15570878600) (lf 112162400534582) (lf 15570878600) (lf 15570878600)) (node (lf 1925227) (lf 1098969576328912934) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 828743701202665492) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9731907719) (lf 3342691) (lf 1044926379995103270) (lf 9731907719)) (node (lf 11142328850567594819598) (lf 1117004867438575632) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045651) (lf 138552156323924) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896951) (lf 122608834936902) (lf 7986896951) (lf 7986896951))) (node (node (lf 720655664502898824) (lf 1116982327450206224) (lf 882806689282687032) (lf 720655664502898824)) (node (lf 101717107957911) (lf 1135019266753396764) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 12818571324) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 6567788562548890320904) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 963872585778118714) (lf 1044942872669519940) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 1117005965339246632) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 1004400583371014164) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 7453313345080875483148) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 1008926174237950042) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 8855301948771138011194) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868458) (lf 105015306551346) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440955) (lf 8117450179329202356244) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 8560181044298291658772) (lf 548869)) (node (lf 15100813469) (lf 1080987068958376032) (lf 15100813469) (lf 15100813469)) (node (lf 8634004080183119200394) (lf 1135019268766662714) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 122607492759602) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3228009) (lf 1044926380263669798) (lf 2885787659)) (node (lf 16040452263) (lf 9150512881256066826256) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 1008926176989413466) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 122609103208522) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 837759151358033948) (lf 8560181064089500958776) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 9150512887853136592924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 860268901815189512) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 8560036922513145774088) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1116994973108994106) (lf 9003056050843736145988) (lf 14698373275)) (node (lf 12953526433) (lf 136347495596072) (lf 12953526433) (lf 12953526433)) (node (lf 893029) (lf 882810540257738772) (lf 893029) (lf 893029)) (node (lf 3285391) (lf 828739304498331660) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1044916484659019796) (lf 1335443)) (node (lf 56628540203047) (lf 8855139796094808195088) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731143) (lf 1008918479602712640) (lf 7449731143) (lf 7449731143)) (node (lf 7584211053) (lf 1099000916973879352) (lf 7584211053) (lf 7584211053))) (node (node (lf 15944059559947) (lf 3424633) (lf 93465736609834) (lf 15944059559947)) (node (lf 7718002739) (lf 9298167898639304491024) (lf 7718002739) (lf 7718002739)) (node (lf 48934106488855) (lf 8265105228598277226574) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 122609640243282) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5704491029) (lf 1134996726765027356) (lf 1098979471933505592) (lf 5704491029)) (node (lf 12953526455) (lf 9150593952646429409308) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520860) (lf 909801897895477256) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 828737104132898824) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230805) (lf 1116998271643877440) (lf 1044956067077619804) (lf 121506572230805)) (node (lf 11953940565910645915652) (lf 8264979110216524578862) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 1044957719029415956) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 7231871355800711905300) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 7231952430489609371686) (lf 10000375941)) (node (lf 7046897705) (lf 918829991159250960) (lf 7046897705) (lf 7046897705)) (node (lf 184724396556304) (lf 8043744292016778559552) (lf 184724396556304) (lf 184724396556304)) (node (lf 16577880275) (lf 891820484734795844) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472325) (lf 3473791) (lf 1044932977064640562) (lf 13758472325)) (node (lf 4094058517) (lf 9150368772665060474908) (lf 4094058517) (lf 4094058517)) (node (lf 12691900407449987498068) (lf 1117010363385823316) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1153058410315284664) (lf 1098999263142862940) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 878307492130979886) (lf 1044943972181000252) (lf 14429642899)) (node (lf 102816351084699) (lf 1080963973643681832) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537184) (lf 1099000913752653832) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 9002893888271801679880) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 136353133650040) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 8265123225404600696878) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004648) (lf 1004413778718703654) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178789) (lf 7305712375291212873748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3293533) (lf 91266713354278) (lf 11208417415)) (node (lf 129205167055019) (lf 7896071233846752313360) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361344659) (lf 963883583645859918) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 1099000917779185732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 112163273441296) (lf 945857082320977976) (lf 13892968591)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 8855446079352376918102) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 6124985639985762959368) (lf 16980598971) (lf 16980598971))) (node (node (lf 101165808386184) (lf 981884785264377910) (lf 1044956066809086012) (lf 101165808386184)) (node (lf 68723839311901) (lf 13690896424) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 1044912086343999500) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 8559955859918876213260) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 131954482479188) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 1008906378532257846) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 1098983323848310826) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 882786895388966932) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 909808495837659156) (lf 1106053)) (node (lf 15100813457) (lf 1135030264486920288) (lf 15100813457) (lf 15100813457)) (node (lf 112713566560397) (lf 1008908577555513402) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 122607895019576) (lf 16175194347) (lf 16175194347))) (node (node (lf 80396297311661228071944203) (lf 3195245) (lf 9002812842170206535722) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 1008885487811330064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1117015866581385312) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 1044957722653294666) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 112163273539612) (lf 8117477220718175928376) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1008892084881096732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977997) (lf 1004393985495842824) (lf 123709890977997) (lf 123709890977997)) (node (lf 141304224719069) (lf 765686707470549000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18143888187405) (lf 927847087293972544) (lf 9002956974950468698186) (lf 18143888187405)) (node (lf 565315) (lf 1080981565829988392) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1004411578487455764) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 990868890009960460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 6789167522324991524902) (lf 1409359877)) (node (lf 127005338427527) (lf 819734300642836496) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405532717199) (lf 927847081992372288) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194345) (lf 122608834625596) (lf 16175194345) (lf 16175194345))) (node (node (lf 1206980094371930122) (lf 3187075) (lf 7231952437086679138354) (lf 1206980094371930122)) (node (lf 133603213631667) (lf 837755296490520604) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 8265123242996786741326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 120952655151192) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85771907383428) (lf 13691543592) (lf 1044936275868319800) (lf 85771907383428)) (node (lf 136352328261814) (lf 112161863352360) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 74773166751752) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 9002839845076273135624) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682637) (lf 113263389204558) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026932878448541828) (lf 927853685101936686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 1098959680724000788) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 8560036929110215540756) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3424599) (lf 828753596807315494) (lf 1105927)) (node (lf 32438747488267) (lf 918834389205827600) (lf 32438747488267) (lf 32438747488267)) (node (lf 63227757764691) (lf 9298122889031309770816) (lf 63227757764691) (lf 63227757764691)) (node (lf 16309182643) (lf 1004418178778546244) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 89620667195420) (lf 882803390747803698) (lf 3154255887)) (node (lf 7852154901) (lf 7600896313666168111132) (lf 7852154901) (lf 7852154901)) (node (lf 1549304248956297300) (lf 1117012562409111636) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2056315) (lf 127558314983528) (lf 2056315) (lf 2056315))) (node (node (lf 10134659209) (lf 981880387217866798) (lf 1044946171204288572) (lf 10134659209)) (node (lf 1126004372998078634) (lf 1080966172666970152) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564941984) (lf 1004393985764278284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 1044909887320686600) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778263) (lf 963883583041880142) (lf 778263) (lf 778263)) (node (lf 13356277897) (lf 918839889314185270) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 1044940128051331110) (lf 16175145191) (lf 16175145191)) (node (lf 3326245) (lf 801722104780570644) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3440993) (lf 8560172046994641551398) (lf 1122313)) (node (lf 1433647) (lf 9150449830861283524624) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 1117005970976735310) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136355885498596) (lf 108858027212870) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1140957193) (lf 107212048072720) (lf 101162318004280) (lf 1140957193)) (node (lf 30239992635415) (lf 927853683893977116) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 8855446081551400173658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 7231790284410349322248) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 1116992774085738550) (lf 1099005860212703292) (lf 3959660571)) (node (lf 516151) (lf 136353133035560) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1098955282677751820) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 8560036924712169029644) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 138551552344148) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 8265123229802647207990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 105015306321970) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 81369766526996) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 8560235087493820203028) (lf 1597573)) (node (lf 1466531) (lf 702640709391581200) (lf 1466531) (lf 1466531)) (node (lf 990904631520952460) (lf 8265105217603160948794) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 1004413779926663224) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3285391) (lf 7453313361573549899818) (lf 13624254603)) (node (lf 1581201) (lf 8265105194513416765456) (lf 1581201) (lf 1581201)) (node (lf 64327672045589) (lf 1135043459230433400) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 1099000918181838922) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 963859940924637212) (lf 945857082723811384) (lf 12013723795)) (node (lf 8120639543) (lf 8043744272225569259548) (lf 8120639543) (lf 8120639543)) (node (lf 121510733389981) (lf 74771019038728) (lf 121510733389981) (lf 121510733389981)) (node (lf 140754468946140) (lf 8560090965708674318344) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 51131384569869) (lf 963875884313002048) (lf 1098993765584666706) (lf 51131384569869)) (node (lf 1614019) (lf 1117012562409111592) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 945837291984273428) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 990868890010189836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3211601) (lf 6789203551122010554406) (lf 106501)) (node (lf 1035927981061849222) (lf 927820693310341136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998050958) (lf 8855365002464456196160) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 14965997628) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 3416479) (lf 8117396152626348228658) (lf 10537246859)) (node (lf 1089973376620322978) (lf 85767544438812) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999917328870719638) (lf 8855446074954330406990) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554745) (lf 7248535640) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838659591) (lf 123151745310760) (lf 945863679390810172) (lf 5838659591)) (node (lf 33539064422427) (lf 981880382318559272) (lf 33539064422427) (lf 33539064422427)) (node (lf 778319) (lf 1044940126038065160) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 945830694041911304) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489084564) (lf 117661435715670) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027664488512300269574) (lf 927837186387722286) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 860285396503117862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 6789167512429386874900) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3227993) (lf 9002839861568947552294) (lf 4764917767)) (node (lf 1342130966965346314) (lf 7084387473004291375120) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 63228026183699) (lf 9298140903429819285568) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389566579) (lf 1004423676336767044) (lf 8389566579) (lf 8389566579))) (node (node (lf 5301985295) (lf 13691543619) (lf 97863783350322) (lf 5301985295)) (node (lf 466965) (lf 8855274910680699322396) (lf 466965) (lf 466965)) (node (lf 104575551798932480008470554) (lf 1135030259721961556) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 134153237332076) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416458901) (lf 1116988376039227438) (lf 990907372917112892) (lf 12416458901)) (node (lf 4362575931) (lf 105558753935400) (lf 4362575931) (lf 4362575931)) (node (lf 876647) (lf 76972189777932) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 1044909887589253128) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 1080977173353726030) (lf 1319063) (lf 1319063)) (node (lf 13289160840) (lf 8855301946572114755638) (lf 13289160840) (lf 13289160840)) (node (lf 16712016101) (lf 91266713640998) (lf 16712016101) (lf 16712016101)) (node (lf 3162411) (lf 7305739396888977145876) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3195235) (lf 8117513239619590307878) (lf 9740061023700435124228)) (node (lf 11142112669538808283150) (lf 963882480107700240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610195) (lf 123158993305684) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147495) (lf 1044943972181205062) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520417976457) (lf 1008895936393117712) (lf 882806687940509752) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 1008918477186793500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 9150666047623862812768) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084845) (lf 8559955857719852957704) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361555) (lf 112162669617210) (lf 945863681135755332) (lf 10537361555)) (node (lf 1564855) (lf 981897974504865832) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 860280997248581652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 828739301277106188) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346525) (lf 1080981571400237142) (lf 4362346525) (lf 4362346525)) (node (lf 129207314784459) (lf 864793388674187322) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429788193594314408036) (lf 891817741525762098) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 1098959680723976212) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1044916484390453268) (lf 1597575)) (node (lf 1368103) (lf 7600761199080276983824) (lf 1368103) (lf 1368103)) (node (lf 120960037978252) (lf 9298276008120105762874) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040714415) (lf 1004423675531460664) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 3277173) (lf 882798990016872490) (lf 13624369291)) (node (lf 1466419) (lf 8855419019271705673744) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1080977167783460942) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 1004423677276291154) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 9002956965054864048184) (lf 14161436819)) (node (lf 4362543145) (lf 8855419025868775440412) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 882810539452432392) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056879) (lf 7231952413996934955016) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 1008911880586788928) (lf 1098999263142838360) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 1117024657037197352) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 122605479329812) (lf 7986798631) (lf 7986798631)) (node (lf 3293453) (lf 1098955282677858316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 565253) (lf 3342673) (lf 8560090982201348735014) (lf 565253)) (node (lf 7046766631) (lf 1008885487810969616) (lf 7046766631) (lf 7046766631)) (node (lf 6510206993) (lf 1008911876090396736) (lf 6510206993) (lf 6510206993)) (node (lf 16577896691) (lf 7248535612) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479126669) (lf 3359103) (lf 882803388063383602) (lf 112710479126669)) (node (lf 466995) (lf 1116978477548240924) (lf 466995) (lf 466995)) (node (lf 53332287348821) (lf 9298239990318203011150) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641238713) (lf 1044956066809110620) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237127) (lf 138549404860456) (lf 107759387836476) (lf 1237127)) (node (lf 67623924883483) (lf 112162400288808) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827023) (lf 74774039224328) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 74774038937608) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 123158993854560) (lf 270363) (lf 270363)) (node (lf 15503843527) (lf 1080959575597416494) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 1004403883113906214) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359007) (lf 9002776801278559600660) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 945847186716327974) (lf 11208302727)) (node (lf 12550758539) (lf 9297996761853464100880) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020455122562727954) (lf 9150666030031676768320) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131093) (lf 107764958199876) (lf 8121131093) (lf 8121131093))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 1098976173398786098) (lf 11745222795)) (node (lf 958525) (lf 7600923335263932383260) (lf 958525) (lf 958525)) (node (lf 138003542139091) (lf 8265123247394833252438) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 6789032397843495747592) (lf 8255135803) (lf 8255135803))) (node (node (lf 87970997764232) (lf 878307492667850806) (lf 120952453791804) (lf 87970997764232)) (node (lf 8389107771) (lf 1080969471201902632) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 1004418175020449804) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 6789068428839538032652) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 119857706909780) (lf 1269911) (lf 1269911)) (node (lf 15570862216) (lf 1008918478931623990) (lf 15570862216) (lf 15570862216)) (node (lf 7315742795) (lf 1099000915765919782) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 8117396136133673811988) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1122439) (lf 3424615) (lf 91266713583654) (lf 1122439)) (node (lf 11745452199) (lf 1135019265948090384) (lf 11745452199) (lf 11745452199)) (node (lf 51132995624981) (lf 1008923977966157910) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 1098987168514957382) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 1134996725959720976) (lf 9002893914660080746552) (lf 1204243)) (node (lf 135802102669491) (lf 927827290783072284) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 122610311200831) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 6789149491433807593480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 981886984287633466) (lf 107759388000324) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 1135020364117164072) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 1004403881905946644) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 7748461250260765179916) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 1008926176385433690) (lf 6510092321) (lf 6510092321)) (node (lf 129206509461643) (lf 9150449853951027707962) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441399517284) (lf 122607492595762) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506491) (lf 8560172037099036901396) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p38625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8343b5854ca43b012490e435186ea0d42988c1d503be0572987c46f08d2051c25d43af881a0eba986c20103be06da985c11508dd4c26981930780be08da982c53b0a7a11a2981c5b30b5e1d3a980c20102b94bf61ce811508d9455e2419156a5f74bec97e52ff8dce0d4297ed15708f2457a97dc48b08fe06548aa525d8ed2497297cc76d07154bde1ce846ca5eb01e4979c8890f2b21a43ca52f184120592977c14106194bb610985ab04654bae067827c86a70dd41a952e986ea1b9c1a952e782f606e2972c7530cba1c1a971d2d725b94b8630e86190aed4b7e25084ca87470e3c1d152dd810e095a2a8c7750aa14b6e2bf83a6a5b3178404392af04ae4b5e901879aa5ab1cec39886caa5a71d5438352d1828612e28f9c3930bce47cc96552cf80720ea2966c1d503be057a965c08d04ad0ea62c283a8a59316142f0838f010e00e412b87d70751206e434881aa58f07540ef8164a58b18c4317874ea58720743d7c8030f5d47662da91d8a583049c0ce52bf8e821cf4117828ea57b13142a352bb86e61de4108838aa5731de42a752b78eda1c5a95ac60706e2033c13d52b38eb20e0238dc0c9017a02dc38d806300554ac61c7858507494abe0439240a55b49fc3b3874ea5570e6429f853d07954a8e3bc92a2a5531ae4360874ea54f0a3c04d80e7080d4a9604682548fcf22bc3f352a38a7208442a852a184124a7e06e80fca53b091411e904682cf162c2c3918882c7058c0eb8166a537047c23842f786de0bda94cc033074a01d494bc7911029499e1b59266a52b00cc1d252938732019407383ca846b084c035828704694a4617d91d8a51f00ac8ef82b106154a3604b8404a517110c21e8a72a51320143eec8c10fb94a1e0ed81ed01f94a1643687b7916e1eda941c20b2503050c0b241cd8cf6073293fc6e30dc215da93ec5e90c4149ee1098234a4f3025c20351d98426476293bc58f0d7e176a93ac6e50a321c5a939c17109b549c6303822104f910de29f80e7086d49be04b8408a4db146438c526b901a21c64398870a4d30dbc18c926783fe0e120e6c36f0442181c13e81cd05f14996023810f0055498e0a0820b064e0592930c6df02ea0d0a92fc3750dde4976307874ea4b714ec1ba86f10e9d4966327811f057106f631f85770d0e19ba0ddc1bb03aa06f291bc55b246e17fa92bc5a100b20eea92ac09d0ada15ac2b3826902fe00aa929c23d24a3087403b924f8f921e4645887908eff1dfc891858f244949360298078a49718a42fc46cd9026220c1d3865f0b8d1b2636687330d9149263b48710a48f155c2fd5245a4461f2a921c24904394906016923f81de02b2448c8170c521e163c288910bf548f640f8812a47716e42ca52398ab648de44688af10e948d631492338bbe17ea918c5e10bf548be37e8554a45b08040b0477fa1d21dfc915c2df224d48a61d285ff244f205c911c8a11121386e2cc878b8c5217123bfd2270efe164c87b803f0af215942ae8e1b1c3a087411f8249209e3c9c02f8235050a1e2c7ee82dd21d11f5e91187d68f1715942b1804300560554087477f8b2643dc01f838f0af20e9489280850032164c87b803f0af215942ae881310361dfc3c587d70f9a087411f904f046a09fc13791fb2131489e3e6878b1036164c87b803f071e15e41d25225a24e0b7c87448299052488e4578812a44305540a781f0a43f15cc2b0921d88260eba90dc695029a12e290cc1f903a6151c3df88c110d5485e41488af0f35485635a86bb0e9d484e0c980b2a4231b94277520b8a721542300c39b241517f62d5830100ce08da2aac6010aaa17f2907c15702a207c2906c5df0bfd482e2f880a1080d47de2ab85c4821f044408781f0886f187c21b51b98a7e187c21d471b834a06ac05b81f1021e46e238cc7190e621c6a8dcc213019600ac0d281ab2371474610b91d0800f001c00191f6a41314fc21b51eba3d61f5a903c8af105148161cb83ae903f1dfc40f51e9872e47a2901c8af0fad4806010812ea3ff208441551f58bc247d28fec00323f7178412a4845828607c23c3c787108947e60038001110b16641dc47818f022212410c781104147de2ef83eaa3eb22342ff51f387d647c641787daa3df17fc8f6c82923d722bc44651e98b260eba8f3c113025d20be3c5882ea3cb1d6c35647d1915e1f423ecc8a10fb1478e08a812e8cc7198c26486b08f4f226c3d351e1828e052c01551df8292051401551dd827e04f401551db8dca05f427751d980d608da8ebc53b07e210da5ecc7f9118222ca1c1c36b07052d2604c828104d119ce08982b88cdb19cc2b0866c967b2cf41908313063e2d2259ecb3d17b20c545b04b3d862e0c8c59e51d595262a3c2618a8aa3a7474c239848721e9474e87b847b222d474608986450571473e0eb81df03714736100814102c9472e39c8737034e06b40f851c983b207840dc51c785be44b28dfc2130ad20abc11c51bda37e471c8de4f719ee20b347c951c785b20afc86551c58e721cc412f8352a37f0b448df51c3873a45744da89bd089a26e28e0c7390e6205ec1a851bda37a46fe16f82c5217946f685682cd21e146ee876862921dd46e603381f0a36f46dc26284c119bd46de67884bf19c546be02491aea36b011c09751b388ea121c80a51b1871e123c1d151af881e0eba8d6c1ff0701) (ReplayFast.packedGroup 6 0x149a02ec05b00ba07c2975c7890f654b6e0e98878a57b184c21c52b98c2618ca959c3bd09754a9e3ab85070a8d4a9608f864f05754a66007801b025d4a5638385830e114a3e1bc93628e37011c38d46cd8b121b32939c4ff267949a61ce930ea4bb084c989525386ee4a3a90cc531243148a61c79228909b19e4426521386ee4bba8f9c213261146c61c79298a35b0e6c95341cd863a0732465c03124a523261099356918f084c99048c5a6864caa461c533262d23063ae92bc917f00d490948b786ea4d7245ac533267122c601992da915f1b8c92e48a9811a47ca1d7c39b075d22861b892ea913f14e495c489d86d64aca1d4c38f0751226e1c792949133179c95248858a6649ca439c391110921a63b29268870b0dac1c2427b86e209ea1f7c39307dd0ed61c883b487770e441dd42f986de0be213ec37104f909de1b8827687d70e4c1f542f586de0bd2179c36f05e50d061b6834084f30dc413c486186d646b21c0c36b07010dfe1b5837e86fb0dac1be43a5871e0e92408c03d23610e861c783a088bb0e5422e43b787220eda1dcc391077111661ca845888b70e5422d44d78a66135a26dc53309b5135629984d48f5720443d5480f9022203a400c81110011fde40887f68fcb20443f241d390e6074a086c8730219212643988488f7721cc3dd483390e620ca401c87310c11ea643987a88277200c09d400d900600323e7c8030f9d1e8640187a08f2f200c3cb478990d21e22433c86910cd20f6434883c8f3f21a43cf4897913622623f0c89b0fc118f6454863c8b4722a42d148479152211a3f6c8a90fd9213e454884e910322dc45a485d916e21723fdc8b70ff51fae45b87ea90eb230443a479991821e6242dc8c110b5212e460884a8ff323043fc47ef91821fba43fc897113d219644b886490b3225c42c4839914220e2416c8a110591e76450879c90ab22c442a4837916220da3e0c8af0f811df6457877c908322bc420472f918e1cba43ec8cb0e5d21ee461872e90f323243974877918a1cba43ac8bf0e5d18f644e863c8b4721fc2d147c59102168a2adc8790ab51f0e43b855a8f8321d42ad47bf90fa156a3d9c87b0ab5074e3e181d28f631f040e947ab8f8a074a3ccc7bf03a504ee3d9813a8f1b1ec409d410d8f560432047c799011d00363c6800c8f131e2400647838f0600323bec77d00194dbe20f8408a6db012c902434386da0d0a1a2c36d0689136629984d8895714d425544af8a6a12ba256c535095912c629a84b0885314dc21443e987260fa21f6c39307d90f9e1c983e688bf0e5422f45478a62151a8d9c48f23654d260ff9348a66f0dd499b52118a7648422a8c5390aa14be61b992f8a60f084c983521d872e4872968c53d25a14c5610a9314a5ff0dd497f530b873a4c2a948c5b525214dae3b29266a597179c96552bf81c64afa946c39b25194a6e327929aa4df0e6c937526186da498293cc39b24f1495e1c89256a43f012490f51db8a32476a147c379051d10ee29f843aa35f0e6c8d744eb8a7613aa205c39b081510161cd840488070e6c2014673842e19ca21ac53f086910ce29f8432887314fc21c430986ee0c22186c37706190c3e1bb830e88d30e74234435586ea0d521a7c375069d0d361ba834c846f084c11b4233842608ca11cc21304712d2610a8b48856b085c15a42b9842e0ae2238c39d08e111ae1ce846a8463084c11844bd8a7a12f225dc53d097512e629e84b8860f0ddc183430b86ee0c2a15ec21705790ade10b82b68577085c15d4269842a09a21e5c3990795101e1cd840688130e6c204446f873a11ba25ac53d096912de29e84b687170dcc1c551d78c26475a279c53b09e513be29d84ee89db14ec27644f18a7613c22a5c5390a95152629c85488a9f14e42a7535187324d429a5c32b26954c161ce9304a43714f490d5259842e49622fec2130bf94da602591e8a6cf163c33542358b6a08d29b2d06d1f6642042479070a6c7045408792d125254d862c785db26bf15a433547d591521f52428c87310a11fce45487f2a6bb09641a6535b82f606ca9acc15907bd4d5e031934f24f54d561068164a6a7017c03583daa6a301ac2da83caa69f038c06f802a874f0e3c1d3534d8ad6007c93d534b86ee1a2c0a0830aa69314c43b28546a38b060c8e25347a66218ca9a1d34308ee12442468ff8a68b0d6499f5343a68612142408ffaa687404c24c9172a6831b9428c871488db0e74236506da68241b424c8faca68312442468fa6a67f141498c533b82864c8a426c75d0a6a4ce4226885b10ba230445b886b109a4cec95e533d82de14d499c844d10b6217446088b70f6a21340ce933b838212ba3dec8110f794c660ff9318a67305d436f844d09b14cde373834ea66b13142608c48a66713142608b8ca66318443078576a65b0ddc0a083069deb21bc453c8a9114d3b9629881f90a0a151a76ed32d1dca06540cb8edc9dcb3bd40c88ee4a65f16ac2ed532d9dda3b840c98f3aa657400c8c0847922f14ca6399873b0e2111b6327846ca64f05e405b81b2a64b1da438953238a7a1a441e184baa64314f48ec93070d2212ea98fcdb51d5a120c733531d841a0582236c11f08d94c6e27f850519e14c6629887650a8e49ac1c1531782e2113426b5315873617c42bb531384da09fc11982310ace0064134454d8a72)) (q (ReplayFast.packedGroup 6 0x642b3859704d21f042f08de2979b021c05642a7a9da0a9ca538d1e854f0a9ca538d3c854f0a9c01f8bcd103e348640983a4979b53541bb8379046208cca53804f0032159c6908d25080e108443942a7807e0e3c15385df05464c22153d4d506ee0de42cb85990472017c69042a386ea0ddc15382a317994ee69dc83a4a9db01bca6a83d8a9cf00cca7354eb8f9e0872a74c031043a539e02987cd0f2a01e2a72c37506f2538e2f880a104d1535e686837706f2535c2ae8232a9c34f442e254dfa9a63432a6ec5e707d5536e0099204a9b3003c90254d7a9ae3432927d24f0439535e1bb8379240a003c11854d586ee0de42da806b0471534e1bb837925d953462ec86c2a99f006406554cd8f8e1f343e592070f3e488c1f580ad088217eaa65d3fb033953262c8936ca98f02243e6879f016153162cc83b4a987137493754c181de01daa5fc08d0bce0fb2a5ec35906ce304aa5dc193161d52e631485faa96f164c90e54b587a6057aa59c6430cd152c61ba8377295f047c32782bca953012490245f9a44617e29fbc7e510f94b7632282b69bb74f840584dd5810e02c26e7c5e125b936f63ce87ca9b6f06c48da4d738c76042c22e4d0d86ea0ddc6db8d0d059a376a686cdd506ee0dcc16582bf1ae636f419781590d321afc6868dcf006252a410e837906e64fda6eac5871ba94fde3e687c90f2a1e0403d85cb01d64fdaa56c643261552ae39c87470d8552a612482cd1b9e1afc6ed4db79b6e0adca2886451ae60b8c6ed54a786ee0de4a52c05f0461528e1b2889ca9430db436b8874a8af07640f09456a93f0d6c09c868305420c4c17b889d0fde2012a4ec03f07424ee69dc821ca937119425e53d78c9a4f5aa4cc67b05420c5c17a54978286057aa4ac09b01221062a49c051006601e494b83a2a923061c37884eea62f1d5c98b548f8ee21b1aa46c0d901b600aa9aec77126b950163b59404a6eb4dd41c2548b82de1b5c1a1489f8422227aa44c693061d0be6341813905f1521e283819ea90b141c5c45265812a085493254838a0213fc66b528583f205c427d92850a8d5206a40912f0d4646aaa40c69f0d4e44ca7b2c195032e3d92a3fc14d097951f633c86aca8f705dc0d95479823a04640f854778daa13f4969547586ea05ec0f8540b81ca184ca05547382f60d4a65ec17d07ee13c2554cca1087e2a4a543ca8719ee2aa421f8cbc950f2a1c221844119712a1e552843d150d51c630f80e70871511609c9444a8df51448de546d8ff6201aa35d28904f54dce0ff9372a7571b7c9d55467a8ce29f2a34c17b25fd519e647844319255196322866ea8c705c427f92c0a8c305ec9f7545da8ba060415a422b80a208aaa2ed25928ba0ada384c6d50e11517ea19819ca8bb1934277545b828a0c1aa2cc0c925cd515e06481b2a8ab0a84930545385420d0aa25c1392895514608982b4a89f053425d544d828612ea98bc547262e1c1aa25c53506da1a0c15082f728931fdc43e5447873a0e6c27654458d060bdaa21c3f9030a13c2a1dc3f12875510609c868325b550fe15d830aa87b06040f8543b8e621cd4a1cc4f1286f07849045435a75a067aa19c7bb0ffd50c60a192b2a85f0784278542d8f021f0aa15c7a1103950a63c0881480fb06ec8e481b900fa03f29e2c207278901f6021807d27d9509e377826106a54f661ba93d8a84b010c02e802aa8470ef42195421a2ca3fbc24c9138a83f4c5c2a3541d9e7608f483153898dca4e22a0dc7750a91506640181710daa074c25184d8a82f3cfca0ac23d20cd504e97691d907b950460a08160a81f1dac989540d8abe15bc33753f384be4fcaa05c3c1087150261de83d4a80f163c33754058a36153aa01c85d10d950062af926ea7ff0e0c9fec19f27f71eec40653878ed64e1a9fcc25904d94fde311829c8a3f1dac28f53f5845a4fce156802aa7e3192434b53ef84b24ba29e3c16f278d4fb60bb817900554f1e1b093c6a7d7190c97e53e982f64ba29f3c5930cdd4f96399873b0e2d4f8e2ff93e18f4222529efc0c925ce06e438b81790dc64f76134826ca7b71a343a753d98dd60d449ebc6490e9d4f56306827aa7a7171c9e8c7810f914f3e2f78268a79b1bbc1a953cb82de0d640cf539b86ce4e6a9e4c743051d4f1e36b8344a78b1dd42a748458a7a21129e1c75927830e0c38493bf9102201a9d4c12d27514ef60be9388a7771e0444753b98f9e20729dbc25d0be54ed68ef830c81771bc427940b5817602d401553b38a5a13c2258c683027212c29d8c14106154ebe02380caa75b1ef445e53ab82ea136a9d4c12b00554e9e1568306a74b07640f3815ea74716ac9d0c05f24f54e7e30a8632a73b16ac93d539b8eb20e0a9ccc77526254e5e0be84f0a72b14749c9c2070a954e460f080fca71f08342a5538d82e214049c5c6d509b54e261f884f0a543020c95053878a3615229c2d2450bfd4e0e1f88436a7030fc40c386f109e14dfe1de843926fb1d0c25d420f841e482a9bdc1f726f31d8c1c153778c7e19ba9bac7a91019147e28f935ca6e71d941c15285a50a067a9b8c16302820cba9b1c0c1083d4d76103854ea6af05c436a844d09b14cf6306827ca67316ac98347878f0e2062995c6d509b14c860f38164a62f22044365313841a482a987c20724154c261d2881b0f654bbe20f841907e2) (q (ReplayFast.packedGroup 6 0x1efc75195591d6a1134aad8e8f03de07747658423087a10fc73c8a912aa70f3c07e4ecb83de077429f8c9f0886554c5404eb58f7e3a8c3c98ed51d8211dc75a4ec18a7e14ec64d853919961d2439b86332afd35a63df8ea30f263b54767955b1d1e1cfc39b853b1d821c4423e84d30df633423dfc53b0a7a1e4c76a95451b4e0e5c94d82cf1c091e4eab08eb50b2655640f5853d03ba14fc2508e7926a2374c1e78d3b02be0594028804b26d21efc955801b025e08f43c9802d019235a23c9c0790f261e740c580c92a2235a23dfc0512ab63a3c76785df072615a42cb866f065647447028587006208f431d8ecb0f7d55fe21e8ccc88e315bc238555b8a7a14ecaad8ea30a7e55fc205802108d555feaad8ea30ade4c12aadd5590a7614fcabc8d69251a025c207840b0ace14f429f8eb529fa556aabec5390a762c5466884fb19ad55ee193838aaaf355d4abbc0a504d955d629d853f2ae702842f8840aaae3044cab7c645057510162068404aadb1bd429344058a7614fc20284030022157c90255638a7a14ec6ad5493847a524aaafc6450ce1556e2508e78aaaf035c9ea55558a7a14fcaaa95571952556caaf555daaba558c6d3555daa8a557475a52c3a58604a2aacd5592ad71d2439b8632aad3132442ac855102951ae29e853f193210fc54552678eca499c06b860d28d5559629e8a770a7a14fcab29567887e319aab2c5390a7a31faaaec4751d455566aac85390a7a31fcaac955d0a7a14fc21e8c66aac712642418ed52ac3550c751555d8a7a3202aacd5590a7a14fc654853919ce5574aafc43f15315576060955b83de0774aa955598a7a14fcaac843d08862a0c0609556aab314e429e853f194e110454b80c12aa9555e0f7853d03ba14fc21e84432aa62a0aaaac1ef0a7214f40ee853f194e339c2208a972aa7020c07e55518a7214f429d853f19be338421e8ca4aa9f1d8c1bf554d83fe1d9436a84f906ca528caa5d3bf0e0d5526927807aaa8f045423855458a7a14eca9f55438c864c12aa0c1b30a4954fe08a846a9ab70e7494d4d4f9ab64d446a7553d8eae1c2aa9dcb152a7313e458655378de2061c1a953c18eb21b549e055358bbe34de2c28d36aa670d5c1679260aa631dbc365552fa85217129c8c1d5272146fe17d91bf057154b602c8228aa5716aca82524581124912a94c87b2a4f1fec1a154cd8112177ca6655258ede1b0ca91c7430c65548691c94b8aa37112c27a951aaa3f1a7c263551d8dca13aaa8dc4eb09a631d2a8cc569046d545e2f88408aa2b15ec70d93d1a7a20872a89c27f24f5544607780b2aa1f0224056550d8a4614b4a85c17d09e554260049240aa0f02242ef83ea9a1b1664686550585f608daa81c6e70e2508ae2cd822aaa030bec15c54ff828612daa3fc69528fd53f61e5806107bd47be04485df23de0faa771c03700623b8a6aac25f03060d326a8cd51058a3552a7dc58d007e0872a61c4dd261552c601f83a2a7ff1d7c1c08de70d593aa69cd879910093a660fb93fe9b03042c31d845e9af71b346bd8def059636026bdc6cd05ba0b146bd4e5f8bc217fa6f3c80f1159361e20894c29adb22b440783849a931d7c1c24d0786c22fda366c6cd0b1a161c72f46cd9aee361c3668d071ada361c6bb86cd1a0e0b8c6a44d079a0e0b8c01f94b106f20dcc74c83a7102e488ca7d829d04d63b5c31192311bcd3a6624784831d3136560098021019534de1d392270bf5341ea7d8db105be3602366cd770d9a352407582a301f2341c465c05111951b3616b8d871aee1b3469b8d9529fa35226b6d4fb1ad936566ca808305c653ec07594b105463aa46a1848329fd3656a588d9529f636c424080eb054603e468394ff80a23b4269bc2a3047a34dc6a480f91a0d34de69b94fda9f60b8c6b654fb86ea0ddc96e4d37854608f417180f906ee0dcc68a8d431a6e36a635f832e9aef0dd41bb94508d9b0dd41bb94511b0e53ec1ba83770d9a4b746d846cda962365401f838f0546166c11f837506ee0de431b82b5056e00842b782691aee1b343e085e11b5153ee6c3803f0546166c11f837506ee0de417182b5056e008431a856f0c8a09a46f3821d071e1f1c3e085e11dad361e14f837506ee347ea288d1f05c6361aa6fc37906e60a72922c4d307d937de92285fa9a1b014c6fb42a3854634343a5873929be18cc1bc837329e953e60588501241953de03b92f30b8953d6060829ca9e71e7c92051f98846001c8ff91f8a9e316642e253bb8af6166431485c5277617eaa77d1ff07d5343668694df294e1d2c39c94ed86f20dcc94386330539539e1bc8373250e0a72a6bc64325ed380e2ef8e02a9ab1bec91442a39a1a534c15153098ade09a2768c033074e4a5c03b4ecb8f2e01e272cc7d70749380e31185fa8547535c15185810b1a3962151d4d7054634326fbc4230771344626e8468854f0ddc1b9832e85470a8c73182a71a220b347014d119cc653541bb8379059a3442153c2cd1be90a8e1ba837706f20a8c1538df71d96006c15e856904653b2e1bb8379046137dea6a837706f237d4688cdf7046200fc02f8d110492539c10e4e6386ea0ddc1bc8de3856e0ad42b48d25803608e268fc37506ee398c96e8df4854f0dd41bb8ed125ba380a151c37506ee0de41538e591d960e3ca538d371136204c15182310466) (ReplayFast.packedGroup 6 0x17fa686c82f07ca15ec01b821d047e091c64486550bbe02241c99545014a1d2439b804b1cf2164c3198d0d1a52062c29080b10e2a19c43cd88950c6a17ec2de87c09a531cfc0f581e50e8a04bc0ac81131b7e0d44185925c8cab00dc1f2882f0af635046948655043934a61f295451d0602943a487370f9a206c6c78d291ba6392c1e78e6b1d0e18cc25095549ba715ec1d24d8f8f921e0470e857b04921e2a6a0ce9705be38c2696d223016217fc0c5956c8453166c0288243045134362bd85390a7a34a469680890bbe18a491a888d1126481c3cf950707da543c21f8cd3089a339a417c037105d32262c09242905f32246a083e50492160410e87cd0f2a20bc03c4c8987ca056471187370e8a1b2c75c86a70e921cdc29c853f0c66020c543482f8a7a14fc02980511cfa4d446ec4715806e16043d087cf016208740448655848e08fc70b445783fe1d941c2926b269102ae1f28d930156115c6c5857f00720e9440992070846541c6d6445787260f946ba87490e6e14f429d853f0846115c6d686330af6177c3149507196232a44159207105e0eac3c0888d0f66327c2e185f70c6a114c32a86990dea4c14334901a88af14e429e853f18ce31ac6cf84bf18c902ae0f581dd1b1e02ac6c583cf02bd11463be84570f8102ae6c9871507260f946ba857f00720e9440d8dad0bbe32243d986f50c6a4c146cc84510155322640b92230afe177c92540ab8766364c1f280390afe0e9c409920701120fac40e87a1073e02943a487370a7214ec31984190c5214a40558c8c8e2b363c38a8d8b079e342c05283e50e9207bc39b81dd0a7603f46d6863301de18a454f471587ca02242bf8039074a204c9038c8907d90ece05281dd03ca0ecc38a8da3036a34326bac53d0a7e166c2cc8d7526a2363a686cdb507ca1cdc29c87451b3e1b0c34f84891a1a335427d8b129913177c6d647158766322438a8e711d02551439b87450a761b0c6e98ecf09a611cc6674ecf8a723ab4760c4890a8633526e9c53b1d7a3a7423e8dd29d0332241d987151ce2551429c853d0a763a0475e8ead08e63b3a740c0a507ca1a7c74e847d29f139c6aa292449c3b14f429f859b0b32371c9a88e6a8157062c21f80aa9a6314f429f859b0b3234866e193511c911c5664483b307ca1cdc3a286c30e2a392c7338e530d3e122468684d32a8a393a686c53b199d1c563a283b30e6e1b0c64483e50afe00e476083a71026207c69087150d421a7c70e8d0d02b234c4121805101de3b42686c3e51b963a1c0ac8d0d1a61372e29e853f1b964d447384d2187ca3af401c857f1d820e9c74b881d0f2e1d1439b86c30e2a1a9c7138ed51a4215a474081591a8e09249264e818a7a14fca7e8e809dab3af429c853d0a763ab4767c4d31996130c6604ec18926121c75e4e5d8a7a14fc6ef93511d011c5638a8e971d7a121caa2853b1d5a374e2698cce9a4314f429d95468e2b1cfc39b85390a76124c6678cd509f21c5466e4c8987663484aa28e9f07ca1d2439b853d0a763b143198629191232042268c789a433b241f295451d3e3a2c6908e571d6211dc6e94d21814a0e7c20b44559b9a4d4473a43b3814a0f9476a8e5d28d63b0472b841700720f942bf95431d3e02241c9853d0a7614fc6908c7318ea31941d3845308aa0f8c409877d0f82013c1d98ece9a4300e41f295431d3e02243a487370a7a3b14690844d0c5218cc6404d218bbe15fc1f692071a413b06a3580890e7e5504aa9857f0072546c76083a5103a1e8405885390a7613fc2828c869d83550c7608ea6aa3711eca8d5553aa86029439f853903ba079429d8e4f09a6546c643850503722bd2aa0c0a5082d51aeaa18e831d16392c23d80a50e7e1cdc29c853b083a31d463b84f90e2e31f272ed369014a106a6e9c089072614f429f8e5d28d6374c73a546b814a07bc29e81dd0a7614fc9a883cf1b9a03f469a8051048651ac01680ef00ee2a343c784550ef9397605281ef0a7214f40ee8cc3094239d41e780fd1cba34d2a7cc4d303de14e40ee853b0a7e326c6658543084610fc73895531519491605281ef0a7214f40ee8e831d0e3a2c23985431986128473583cf01fa39746944ed5aa86368c6c98d991b5a15ec2ef9245240e223490687011b0936062698d809d8300e41d38813103a205c90387a124463b02767c597255639d2765c11305753b0604485df07da0224a7c4e179c620b146e38e171bf63a8e17d91d09d1f229c43b4e79a96e14e40ee81e50a764da4aa04e5d81de2a3a702c5431985374e25084231931369e02c85a1077135a63c18d3b905a541a3dfc7010bfd1e4e03092aa87cb1d2439b853d0a7618cc3df8ec107ca1e4c751839d2536550caa28e051daa0b3c6d347939d9e1e4c72e85852ab211542298d691a76374c40983a09ba73b3c3c98e5d0b0a556c74785df0726481c1f584231cf2018495585970f8135a676787931cba1614aad8e8f0bbe0e4c29e853f0066226c409920707d6108c73c93511ba601443be43e58f7e3b3c3c98e5d0b0a556c74785390a7e00241f28c9d193e110c54091b1010634ea3dfc7932aba39723c9c7931ad21efc75ac73f0e6e14e429d84130e26148a3dfc7490e6e18cc3df8ea32ab23ad4226955b1d1e07bc29c81dd0a7e3b2c64e8cd30846110473c9553151d3b2e3a487370c66)))) (q (q (ReplayFast.packedGroup 6 0x363e29d943c9abf08141c54d4f82e2350254cca83087a2a626a0c1f9033d34860fb93ca99631d74a3e47938ac2536a227c44f03ba07942dc8d8f196234846b180ab02461e4c6a081b50b7202ac75881930e921cdc29c853f161e2bfc319843d162135063a487370a7e16e42028e871a9e3ae2690ccb11b1e550c22787490e6e14fc2dc8d211a82357c74f80ab080a1e4c7418ea71a9f18cc2118629193d35062278cb10b721284ab595549a43113c6908473094214e429e8e049a4313d465895430a7207740f285b91abe02ac0c981230f2606d46904cb19b1e550c658844f296e3a4c3a487370a7a14fc2dc86331a823a7c7458ec50c52108c2508ca89a831d2439b85b90c6614e429f8e131c3a35046a78e829a8314f425084731a81384e70987490e6e16e431985390a763a9c314854319dd384e29e853b094211cc6604cb19b1e52dc7499543089e14ec29f85b91d0e3ac474e84d32ad63ae43148423196137662508d729b9713ec5464dc7864e05825c0cb8109862e0a6e2c6450cd5370ea9d8b0e9b7f1d749424dad85960b746f94d9f993e334c21f8a909b1f113c1d885b907a9362ea5b8eb49a9f150c3148423196d35063148cc49a43150c5874d0f84fe0d4a3c9cd0f2a861e4c24784831d391e4e68795430f26393c23c8e529a1f1e4c68782e31ccd343e3c981230a7a14ec24c931f073a4a6c686c2cb1c1522c600d95188f27113c3c98561260a164c4588eb5080a343c2428d0c8f27113c3c9921d080a348424884791a1e550c6864d218b023a1c6b18d411d71343e2c08d5f1d0635047534d0d9d2e35c46c78eda916322c476484851d3d22c624b847f1d591e4e3c9954311623b242488eb09163125c2458ebc8f271e4c245847f1d391e4e74f84791d61113e2dc8d8b0ab6113caa28dac889f113c6cf8e5c889f0e546c5844f0b7202ac6a785390a7a14ec29f88b11a42164c749921d2ad61e4c9a88dc71b9a372c269854319951e4e3c98d0f006209242c0853b1cfa343473584d30c523332458cd8b089e1e4c68782490b02348c29e853f116220543c08dbf26a21e2c73e4dbf8f26343c12485811a461e2c6ec4d218a7a14fc690444f8b72156c29e853f2a8a36b46df9351089e3714724444f8b7202ac6a7855b2a8a36b429f853d0b0236fc9a88dc3072a1e4c68780310492348c1cf8e931a1a39f4735956b09a6177caa8878b089e50b26e1ce5d08fa120473a8eb51c9136fe2dc855b2a8a36b46df8e5d08ee372a6dfc5b90ab655146d680ab1a9e36fc6e18dc588ea372a6dfc593243a37342398dca9a1b392473a94b7080a353c7358e7d043a02242ef8d0c991300c46444d9385f60cba6c5c793024607740f5815e8f27364c71787931a9e16e46df47939b8a364c3c985671a46386473585811cfa48d444787810b8a0b746c54dc59b2618a473e4dbf85ba02aa6c9c5b91b26156c29f853d26a20b746e04d938a7e14f49a883cf1b86372c3c985670b72048caa280ab1b5a353c6ec84751c3200fc31495351b8d362e2dc855b048e39e23c9cd931b7e384c6c587931ce1364e3c98dc500be07ac3a2829f1b260c2c11b4d93859616e46e44d238b72165c2cd85991a46343c3c98d930ab639b46df82bf1cf305646c54e6d8b2e166c2cc8d231a1e1e4c7098e791b15384e3c98e6c9b27166c2cc8d231a1e165c6e282cb05ae36fc7098d8a9a4709242cd85991da237146918dbf058a364a768c06f0a7a14fc2dc935107b9348e03781eb03ba059403781eb03ba348c091815e9d9f0bec15c801b2a09348e2cc859b0aa616e42ad80311d9e39748e882fb1b8a348c3e6821c9a47165c3ca8d229d9f166c2cc8d9f85be367a6dfc53d0a7e36fa73cc5991ce30b447174e6d9b8a384e02f95049b9305642ad4dbf9bf24d446dd4dad8a7a14fc6e493511cd9348e955804f00f1343e29e853f1a464d446874d9f9c5e364e29e853f26a237026c5c53d0a7e384c9a88dbe9a9f14f429f8d4e9af300c40288d75a49e01e26a6c7d10f1d1f0e3e182bf05a237ca3e1ce0f058a37b22adcdad07ca16040558d4d0a7614fc6bc8d9f1b6a156c6c9928d1d2610446c58da3007e53522adcd9f07ca16040558d4d1af235d46da8e710726156c91187c30f0218a42e185f71cf21bec6c58eb51b45367e6bc8d9e9c3314ec29f8097081535e62ef85e11b2655d46bc4d9f9c3202ac6a683e50e921cdc29c853b1d02362ca5b8da31d26364c26986330c5233bc2a18d9e9d2714ec29f840f25193a062c0803f0e2939e62ad87b32446206c2fb865b074139c629e853b0c6e18e46cc8d5b1af9392e44185c29c470ae41aa4e1d9d26134c7534e19aa86366270bc5011ba7141c6654d2da8520e92694c65f19b522463e68795298120be17d82308e2b22441d240abaaf202aa32ad4e1043916f62118da6876750ac05840ab8e2a0ecc055882f0caa177c0448393006e0f942bd95451a1a0874123823f1a5216f46c78d2d02b238626c7c57b1cba350691a8d318846223490395069a5b18dc69645bd8bbe15ec2cc85bd0bf6224c40d83a51a620f3c0ac8e129a5b15eca904d299912351c16f8d1c8e2b0ecc055882f0caa177c044803707ca15ec38a8d0d8a7214ec3e687cb0f3e34b238ac3e5105e19542ef8715014a343420c47158af614e429d85250a46062c37a8715112a) (q (ReplayFast.packedGroup 6 0x1634ab05645909e12b2b21c1d703ce03f2255c679095559061cc839707ad58feb1f835b06ce2b52b1fcc1b06b22ca2b1ec0c1083158ee12c9472ac731b540b8850109b1518ea31835b06ce2b62a31cb2d06b2307aa19c35d24c250cca31559f82d2567ab1bd52714e11fc63f88ed48e931d2c3a485eb04d2582404c81f0ac6b0db433d8317054221f43fb88012c673b54b18c1c706854c5e32d84c50a064c5ab17c35f17e558b66f39520ac570da4538561f8e7a1cd42908716aa4f587c50d836114ad1fc6a9387f0ac534c8c2bb562786ba0d7c5764a1986c60d5c50c56258f5e222ab11c7e10fe9588602080caa75b0da49d6561f86b60d9c50c561d9bce51f2b0dc4f915c958667e982cb2159585e0bd8350ab0356040155615823e11bab09c443185158461b283631455583e39e87350e25005600a8023019558361e0806ca99f003ca67559b8e7a1d0cacd560b8542517aac0c74b0e92045cac05609813a57e2b03c75f070158165738bfb06c23172606c3591819580e2d683caa89314d4a2456018c8a0ae2af6c0dd08692ff6af68bfd06ba2ba2affc75d0ebe3162afec2cd1f9d49460189250abf70da463155f98bd609a2163c2c7217957de6308ae906c22ff2afad0f11fa60b3c85655b595da13ec62b55b1ab6a56c256dc35706c60d9456d55f386a209a2af8cc29184e10f461055d18a02321a9fdc1f706c657449fd8198abdf0d8c1b28b2ca7fb07dc1b193fd2ba157b61b1835715ad08e63a5873d0e921cd411c55eb8bd2101aaf4c093012207c298fd31f1469579e007801101d15796007812eabc70a84a2255e188ce13ba11cd303047149ae282926aabbf26b44c88999132a242c4ba87530cb614dc33c95bea433130c09c9218abbb0534ad9830eabb71a848cf53ad8daa14040b893aca43313ec0b89218abb30d8ca3155d7a9fa0f52aeac22105f1574e0898db6aba307dc1b18380ab9f54dc292557f864255faae6c1f706ce22746f395b6ab9715a42b78620a75b06749d692e4ab93075c25c55c786160c240a4927aab8b1ffc1a155978a12565a960c16f06ba4b02ae1c213042e0c22ae0cef50d5d56fea5086d706c256f64598706ab7714d49ab86d510bb217443d55b98b4a176aa2fd42906c205bca2f4e498c363922adbc7530cb61ab280cd01908ea4002adac39d073212d2ad9c217073a193c2bb40b3863602ca978c14106564bc2ad8d1e109751c7614f86508d67190c33746af8d661c7435755af82fa11baad6c35b0dae56ae32d8706ab5303a40f855a783f2286aad2c51509e1568e33081270935568632f865d1711567e22584f2ab0f12ecac384b4ab3b4bdc2794c978cbe325aacdc4f303be12f2accc6d502e2565e38393ad0339512636b9448a72f14649cb4baf976610fc5d755958042006c0745593829a0c3a108c21128094c7e2a0931eaa7b4e8494b83d8a83f507ca9e5591827212baac7c7350e861b0aac6c75d173d51261b7868328920be2ac5c7570a06151aac4c50706ce49aaac3c14708dd56160ef830eab0713c4275818125ed53c698592d0a5e7014c97994f0aa9300c4aa45581823607c2abfc36324d555e60c3817f08dd55b60a6830caad700dc7c35561807e4ee28fec88d112a480c3e791fd043954b62d0952c9b7b217440341a3806e02bc6de821c834306840df81a2aabb00ec10e555b89e6149aaaccb5f06362d1aaaaca41146e554e21e8a3eaaa3019c11b5541a54a0c3aa9dc5150e214a5e035927a80f74a5c03d54e180a2538261bcc37087e3162a97cde70d6134a632e8d28aa431d4c32e86acaa3719748f75519a44e0ea2a88c67b0d5949ae9a4926b10c14bce9798076a9f31a848d240b38cf61ac2057c0b3000602baa70c03300ee4a5c44d54db882249e2a6ace8f0d61530608b82b8a0ff1a7c83f54b9aa5e0e92a53c5610aba0beca82801b05794fd60bb81208e37084c38d5305842e4fd2934d30524d1494e2b99252a453161491452858d1a4a12741c1fb1d0535463668d50a93700dca8a478b8af61e2aa45c0390749521e0169510a90715eca5c546b83f2521a426c4c3109947cea5391f2a35b0de48d64589891a162273cc11b1cf139ae0fc8e6a9a9f13ec6a7544f806e087270dc57b1c3550f62c2920ca46b15ec91a542d89f6520a9abc4ff26ad230e27f88c2918314c4460527186e249c29e5c58d279508ae121822a9dc700fc771542b8d1a526aa14c361291532f628b8cbca73707dc9cd53898a2a4e229dec51727794b3e1c792ce90c31d9443051db8a76476a9e5c03f07494f169e293cb13120d6449353cb86b60d9c48353c592e626ac1b08908a63f2d9421f8b6aa557021c8fd45898b120e9a94dc4dd08114a162ba857323c200ac1e284baa4bb043c097407d840601f2927c3f501c210d2925c695289d49162d285a70e9d490e2d595129dab19ec17b4ed184b254da75cc51327893ad60be84ee9d4f077c0eb81b49d3b17a42054e9780ca07c2214c0d70c1a10a2743c2dd058a3f2a741c37d2512228273ece7d059a0b2c8044e7d9f8e0b8c8694e7983ca078c738d3d7057539b610983990b6a49fa735c4fb0a8d32c62618cb09cbb14c429a8ce89ca70a841724e4f8be2028429085190811392630b85769c3b143c1f8943b0a9e07540ec84f10e7a4822709c09f09ca1022702c7670d85) (ReplayFast.packedGroup 6 0x544a755c45b1cca012c1cb85331d8e3b64b9092050ac215942c88ed30c523aecb928c75261611cc75557259d8e14dc2988ebb271e31dc6358c8d08e6502c1fe8eab2e47045401557219d8e116c732804b072e14dc29a85312e420fe41fb83f1271e274464e8ca723c23aec2398eab08c258a61cb83ab2c515c869c78ec708b6399429b85330a6a14c466f8caf19960fd40258ebb08e63aac08a928526155c7e3ba92b8ae3b116c73285370a6a14c44108837088a18a476996f987a60f346a284e19cfe014c1db445b8a6e14d42c684e11a8a116c73f8053076e207c409889a9c4b14dc29896f888b73aec2708d452e3237740358399042614dc29985312796204c40a9207108220dc22380ef1ade011c22d802b010a025c1f48e9488b714cc29a80ff022a3aac23a845a89c3010c68185370a5e14d429893cb1026206440f885902b2053c0aa8e251d76133426486a708ea121c7698eab1d8e0e7408a83d11cfe138492b83b503e237742cb88c8ae3714dc29a804f00c20edc73f56f9a7965be422356fd8a6e14c4b7e5719847a591a6bcc23d1af1022e901808b04ae05cc3be57178a421c62270c4e108de11acb8ac68d28995c4e3e78c88ae230f3420695ecae1f19943338e48aa2f0ddc345874e8ba70284a8b45cd8ba617342bb570d8e6a10e2b85c2e3059a3f12b84c69109755c1e9eb82b6ae0b5c144f7865f14295c16330865d13d15c0e32586470e9d5c06346874f0c9612f2b7fcc7d0cba31eab7ed3cb2df21112b7dc5ab046d50ce150943297b31d4c36b93c717b21c1ab7cc839102d5bde320863f0e9d58760fd875f2c3a0e12381c6d509fa1c0ab7ac5d90c655bce1a881210de21bac234533d81ae4cf2b78c60d04422282b77c7b7100e0df2b76c6870d0a15dab75c7672dd3082c196838aadcf445c893848121ed5b960a0820d0d164d2c19581612ae2523ab71c32b24255b861de92b32dbf079c21c56dd8bb254c290bd50f242e541ab6cc5d12db15b6e37286e10e7638143339587078649fa6b6c75d064235b465856d98bae49fab6bc7670e215b561de9470815f15549f080ae8047008c20456d3814a1d046bd81b10e2d5b463328e04ad9f1a2425d56cd86ce3a62b65c46709e55b263b88548ad8716c43a755a1ab425b0ab63d2cd03695b16096812b06f24d3c0f8817927515b0e5c3866117455b06109828ea7934f24187563188ee4462aa0c1fb070554beaa58382a93313f42269198a7ef14dc1b8860d27ee09f2550c14102b92a7e32184688fe354bc1c244038bda100a0dfc1c1037e1fc2479c809100a1fcc3fc963105ed1fd637288f314d21cc43fa8a5984160e2a3fac6e511e629a43fa832d1541294e39e87310c651fd63fa86e511e60a6453447f58dca23cc53487f5153d292e0a6924b24364a5caa047f58eb61b9452586070dce29641b686cf11ea0c9c51e8a53044219eca4c87f50fe61f8443b81d124e123d610592f891e723cc1bd829c91e71b9447988f50e7a1cc431996bfad7e173c93f56bf8e7a1cc42ea8632ad7b174c2e6927ead770504187444f889e0f92b5cc20d2d6f1dc490556b5865a19bab52c3992d495ace56f8bf506c230eab1fcab116c60d845a54b2b86b62caab02d63f2c095ac61469686ad5f1d843ab8c60963f141427b8b1ead5b2e4c5ce850115752ae62828ab8ad571614a45484d89ee2132affc75b2bfd16260198588aadb161ca27542b8ee2083a9cbc6e5272d506634a956ca52f16d494b53df828e50aa65ec6ed197911461ca845097c714cca0c4bcf8a424f7a59fcb3f17c62f3c6154be386320c945f14bcf863a2f3ab54d123047e413ab53c247047641f2b52c5ad0aed5a8e3ae8546ad43489c1d0569f847e415ab4ed051047e44a2b4dc21504d95a6612587d510115a5e833823f22d95776aee921aad2b02741a3811b03115a4e0a981f08b4b169431056918fba49c2b47c3bd24955a364629343091e11d480d568ba2c208fc83056898b823352b43c05f2ccd5a168b7823f20d15a0e82c823f22795a068c3823f20e159fe7d3823f1ffd59f68d4823f21092fc628284ff17252f565ea8319064a2fc2782cf05049208f484145af8b5e08cab3dd045047a3c72b2ed65d16bd59e62ef85e1212d59de8369080967f2dbc5a9831b167d3c26b3b824504763c22b3bcf2d047a41527a7cf4f047e3c0a96bd2af25ae4aaa7abd677210e08f47ab5677849208fc7844bd598b60c745ea567596ba2d1418d8b9aace707fc0fc8ab0a9bb0234a6e567188f2122c8cc50158922122423b9014acdf12447774f059e0a08fc7a94ab989ee2ae2b36c245047a415ab35cc7918ee10f463256698e2652dc38b56658b0246aa783d6692cca091c11d8f06accb59947955669848a092411e9052a30b16042c3858d2309599e2d7927aaccb08fc77f56638a2a06221f6c813240e0fb2b30d6611e7a08fc7805661847a0924832565f90520faab2ecb4f06b22af2b2dcf27047a413ab27c3592c9d5566aac8b9eacb310ac93e5657a3ba05927a6c475091a3d3203dc89b006601eab2ad65522fe462423b9176acab595423a848d233559568d284812329560610b9580ac2b193cb0a565380763bba9f1c5e1010e4f8c05656518bd61882b27c16f1d31450e8a1916122c6526c7c6564d801e580ab25d47908d559263b18384ac8f))) (q (ReplayFast.packedGroup 6 0xef45f74ddd8a6e14cc3998743241607646ee92091935377611c87332416075c25b83990a924c3c34886890d1a503c0068ddd005d008e01185769bbb14cc5f7852b13be377211cc5330a6a08e47128e39281e339271cc2390a6a14cc712802f26261dc46718e2b8cb63302712c239005e37a41de8e252d722fba712d40f047137a610696b724161ccc39a876b09765b7c5f74de5877e186c21c4bef8a6e14cc1f48c9a978f123472d42398a6214cc66585310a6600340178c870a6214cc29b8caf102251c45e3853519be492c5f789fd073a493c6f281e723c2052c21c83ad04720f5c0218b93044241b26f2d70925661d0c34684331bbb0fcc2bb4d459a8a393424c8d969a8b12046a24dab886610d43a18da183ce12f26c4c433086a1cf40f084f29adf14d429888571ad7145463f4d45890a362242bc433086a1cf4a17485389d613b439e94368177061c05d483b8a6614c466548278a6a14c466147c59906321432d8c7287d314dc29983e88dff566c219457d8dd21bb42bb44c98c264822263d6b919c5116e3a1842b0979111e2d3868d0aed0fbe638865b18dd0fa6659865b19690e8613f9296811f00bc04783e90c5216e400685370a620fbc1d084c708b613249328447104513267238e69075e01141ee44c78c5214dc2988445106a20ec40f886524ca37a42448e6e88b715f475784c71ce5111e41c844487df00bc04786290afa14dc29883ef0d3e111441b883d111e222492385c287df023c1f48e5107de0f3c69743ef805e023c2be87c487d318a4b7e408f805e15f41f4808f1cc10fa675b8827005e14dc29883e909123b0c209840d1ad63a44042882b104220dc22d43e9904e00bc29b85310992214c42b881f240e20e493284471cf60fa46b5840f1d220fbc37f4d3f808a4812693cd2f09223422680cda109223aba43fc489092e3672413c827001a00bc9b68d00904f3984017857d011f023c75b43ef8a6e14cc04685e707dd204629b85330a6a14c466f83bd195d083e3b5820e8f8b092431485370a62111441b883d111e22242e585c50cba13862ab85f6874314dc29884e1088a043641b882a801b003401783a102191cb629b85350a62329c72e86130cc71dbc31945f58d121b0a285d4eb104d132629a85312a3d0e861d0862909910e862bc85370a62111441a883d103e222493283a11cf60f3c69f8eb704921a7c2e544c985be38fa263c59924ca1a7c40f8e4a88b749942238e7b07d303bc1e78d3e874314dc2988629088a20dc41e888f111217ec2aa85570cba170a0e8c88d241904360068591005e0b7c71e400d801a00bc16f8e2a811f14d4298848d0d3e0e8442a84c6801b48ec00640858a6e14cc22d400d805e1584042850b10261324903800d1a7e138401f88111a4e34ac26e930b05c63422006c4f5102a20dc40992070af214dc29880331ade0fa4223844501de15e400680712ac1003617188130066206442c887f103a1e5c33182d900f208f416687df03a21cb413e87fd0a6a207c29b83b705be481c27085791ade480c1c787270396073c1a185f5021a003404785e104a517d6396872b11561f142fa4663914e14d440f8537076e00cc3cb872d0e560b6403c823d0b4617d616f920709c215e46b7838f0ac236ac6a287c10bea399439587210a6a14c43314d458ab2195c91443e98abe14dc2998e2501de35ac6a283e9011a1bfe1358de48a1715e444d8d3f007e4ac2264c4c9091a124c75744c9903221942648de905be38e2264c5330a623b0c28586ff1c7d0216017808510264f2a042c841010a120422c4085810a481c27085610af2377473283a109922062732c48d09263992264c86510b214d429884c91bd239967578e9b29863a126f4c5330a6220926eec2df1b570b8c6c140858af200fc6b793cb1026481c40f8ea51bd20214680c2e31b55021668085650ac614dc299852f00860454015808507d237747484de98a6e14d40278061076e39ea6eec09f013648826b7c481074e1e1c22c4d459d8635ac7488d871d49116629985350c6e1162681c05f248522fe04b802a907f025401548118a6614d4240863710220ea2412c6fb0a1520463c38458899b210442940f78122025c904402f9022399407b8db30a6e14cc6818d45005e3b4c2668835107e207c90387a124ca39fc6ee8d6f01de209445f845b1d2922fe20688bf1d8d37769328e7f1db2138474a840f104b092429b853516ca0ef45b444e18a6e14cc2ef83e6899b00bc6f48ed2805f2044732859101ee36cc6818d45005e14dc29884e1104e2094411879710b220e426684450c464cbc1e68ddd1cfe08f492644e19a0635144088e650a6e14d427044cd8a6a14c434c84cd1d75340e4088e651a063aac41a881f1022399493283cf1cfd499629b853529893aae4088e651bd2340e1e98ed2902303dc6d985350a623aec24795691021116e04483e881ef3b6422d8e651a063b4c07b8e950a6e14cc29a85df07ce20ac41096f889c30f342704d0381ee3a5468188351bd314dc2988ed90c521112681c5370a66481c1f385df1db103de22d8e6500960e5c68185370a5e14c4755840d1db20ebca64855d0af2157cb8e8ed30f92223c3148445106a207ca898d6f012e49e40d880cb01ba32249188d451bd25c6c07b9264aa2755b46449231047e35146f48ddd2e36) (q (ReplayFast.packedGroup 6 0x27d44f98e5d04021cb4675817d178a19c41f7836518920cb46af4bc58a6a14c4322864126960d445f68c1706be0a846f848438de20d42396c17d0dca5c3c333939723b614641fd93eb037a06d43a791af2da50fbe00685350a62163c3968ce71c7e18a471e408587de07640f380851086482c299853119e221fe34492b290870fbc0f3800d0d320ef443f9377256512f61ea8d3f07b908e62c78632810b0fbc042871d097a210c3e2843307f61a440068531047221fe2c9858f07a9214e1c28de70d55210e04283ef097a131c3e2c73b09660fa225ec1ed03ce14bc3a783bd097a139c219471d810a0fc4a114467911a48c222cc5650aea19a2200c64325a10fbe04283bd08710f1eb7b86430c7e07a425c42398736190c26e85770a9226fa042c743286100be23084b8801b02149898085271e08e4042800d0a6e143c6328239010a143c006876b0ee200bc29b83ee801b0034194c7350e665b82047c5690ada0f1c408400d810a08e429b8535001a023c3b88cab1c3a320a047d313010900360428239001a00bc29b8535011e0ca432d84590a92482c28881d9195a10049044459805e0ca432d8085047214dc29a876b195a3874642440190fe38aa194c5370a6a326411c80851c3a14d4639408f8d32021411c802f0a6a1cd42a4850f0a221f12042c239011e003401785350a6202142008459178e38ac38e839d10860ef44f9846d10a6482472484670652197c6744329877a14d429886130e6a1d0c7158437178a27cc1e883c10d8e2e3494b8d2720da08845f6830f0652075c14e80b5253d349e30985350a6219846759397236a4a845f7c32d0539214e29a8531010a210c1de89f3077e1c741ce8459001a00bc29781ed0862214c97e86470cbe198472e92ad19d5214e0f381d908b2210c017808f08022f1c1e8815e9087021401782390802116471585350a6210cc21a874303ce4acc6b7866119d51c7601782390802116471580851b1200bc11c840108b238ac042885309ea3514091800d0a6a14c41cc83bd077e27cc2be83e92a162c6438e8d6b19d5116604285350a62210c22c471d8a6a14c44f981c50176482460b87431c921c74a2f445988b2021429a85311a4d11660428239001a14d4298839d17de021429a8531108510060428239001a14d4298840108b2210c1cb85350a622fbe661846113c2204222cc5350a6202140478401005e11645f783cd1a4f131c6614bef8a6a14c41ee8843877a330a22cc5370a6a0f3c1e994711cee3a8422c884310420ed492b859727423742200c08f005e10045f783d31c991006017800d0472021443f8401011e349c69583cd086610d43a181e701c203949598085072e08e400685350a6227cc724846700560eb463f4d2b9d6612446d24d2790fe0e5c29a8531009604549028d2710ae0ef41e089f3005615f4a214d27822a012c28b812e9a031cd42194cb9877a50c43a1843297df00bc0068239010a21fc04785350a6232e4429921d26da2fbc69384771d4234046954d27810a023c29a85311d6634bc680c3cd2e2203bc2638a9690ff0fc4902804b10fe340426e8cb9997212442428e9a9973367423b8d9697df357423b8d6088030e5c0428239001a14d429885690ada0efc30d881108660fc463f40859c9632e469c83cd0a6e14c4006808f047214d465389d113a62fbc2008c9d005e14cc2be8e5108c215dc2ee80851cde34bc6a58e84810b14dc298800d047200bc65c8bef193a12240428d271ace34ca042c5370a62003404782390a6a329c4e889d31972100464e802f092212242be8e5108c215dc2ee8d39079a14cc0428e891ce6352e02983b7104620b41f340858a6e003429a8239005e32e42008d39079a48746b38d4b1b1a3644042805323fe0eda6b3c5310a6e4db428a8e25197534e629b8531001a023c5f78cb9080232740178eb31a723a342448ebf243a359c76680ef005a485a728c4f303be12dc1e68e4d9d6611dc75044018a6e14c42008c9c9c730604015440199722fbc29b853113a6274429a8ca70472023c006802f1c723acc1ee8477078a0f0c2008ea09c73003465c85370a62274c4e88535194e08e40178e3908c2392c2bb840107ee5362725c5350a6214dc99d8ca69c7332e41e685370a6214d4a7f8ca68803118c23084dd0aee1004015804b10fe340265cc5310a6e08e40178c9d197238ae715848d091211dc72a84dd1c9938ae728848109263a6c26e8eae9c4b14dc2988661193932e629b8531005e327465c8661197532e629a85310a6e329c11c8cb913a2274c5f783d707be16a400684610aee37a66ee8c6a997314dc298802f001a08e45f783df07ae16a429a8ca7193a27444e9857d09e6077c25c868919712fbe017800d011e08e45f785370a6232745e383d11bd12f1e5e38eb29bd314dc2988c9d0a6a329c0a1802f0a6a14c429b8ca72d9e32e632f8cb89bbb0fdc28a841497df14dc2988535194e0f3c1e980451d66327490284891d7e145465d81432d9e196c65c48119c9210cc21c83fb03ce5c242bb43e983c210b427942398a6e14cc29a853104720fa466f8caf1022131e25b84b503ce1d0c21c43e98a6614d41f484c70a6a14cca0783e919ca38ac01743e9a81e08e40178bef1bd237741de83e89bbb5adc34495c897df503c11c802f1bba12e425a81d72d6e) (ReplayFast.packedGroup 6 0x14dc29981cb038a1c8429a842f194a30cc3e284f5106a32d410696b71966326c429851d16020d9cacb8cad10cb048c18881432639214e04285370a6631a241ac08f010a14dc299851b18d11f169c7808e885f023c062842f001914362899392885f5ae433640c58ed62fb2047c085001a14dc29a8531194e10bc0a1808f097218fc3449406811f14d42988537010a329c006808f0a1a0f0c21789d313a2190c2bb94070a6a14c429b8085194e003404780c50a1a0f0c21783cd16060f442998caf13a627442be852f03961c8435f9283250230d40ed921518d617a46ee8415083232ec27a80a52d9910be29a85310a6e021465387c50d12003420085370a62021429a8ca70f8a1a242998caf018a4b44231842f10220f7c025812e9023010c097442f8a6214dc042850d193a10bc1e785310a6e02144e88535194e14341e1808f13a615dc2998caf001a37a4338442f8a6a14c429b8085194e050c0628b0302be058c1058209024e30d42178a848f8b14d42988537010a329c047800d0f8a077c33786430c7e12e23e2c08f001a1acc28685350a6214dc0428ca7011e14cc65789d313a20f0c2be800d09de4b4431f86690a2a31aa0c2c1851c711cae02088be8a1b14c404285370a6a329c006850d0c7e5132286c531010a14dc0478535194e00340a196cf0cdd031629a85310a6e021465380c50ad20f0c28640c5818a14dc2988085011e274c4e88535194e00342bb86430c7e4b42062c531010a14dc2998caf018a1464047800d0dff15bc338450d8a6e14c4042800d0a6632bc0628519011e19a429a8ca707df1a24a2643b7828608e6100815e818b003404285370a6614c46578535194e023c06289d114b2274c65e933b0aed0316062808f2952003406293690a6e14c40428533195e05f411c40c5810a14dc2988c6b018a107a11cc2010369031606485370a620214635408f8a6e14c404289d313a214d46538533195e00342c9858f011e0fbc635841f07f208e47668ec31cc24f2c4098819103e21949328e7b078a0edc0c580c50a1a00ac23d84631d490ede29b8531160614dc2998531195e09aca9b86ff1c7d08e604285370a6614c4657800d0b260fbc635841f0b1e08e431483b7160609aca9b8e3d0dff0d7460443b7819231aa11cc08f010a14dc2998531195e00342c983ef18d60fe420f89d313a214d46538cb7088a20d441b881f111e1bfc06282391d6a118c015804f078a0edcb7e8e4684731cc439e82388dff14dc2988cb70dfe0a6461a46ff8a6214dc581859318d6107c05285550a6214dc0e5872106ce3a642848c9c87df003404285370a6614c465786530e4e071439084f518d6145c28a8b0307de32ec61a83672a5d0fbe04285370a6200342c78593011e0a6465b8533195e13742ae829116f254f464e83ef0c523a8472d84751d650fbe766823f1bad023e0068593010a14dc2998531195e194c39381cb038a1c8463584150832145c27a8515014a2c0c65d83c706c2023c60443c7a86a1c1a042c08506521bfc1e380850e6a1cc400683ef0e5650ec1f8870f241220ec33481d903ce4fac35e81608e5714d4642881087df321429a8531010a00342c98721038a072c39386ff18fe1cc4329943b07e24ef427a870f08322c6467580a507de339c3bb96cd18911bfe04288530ef21cac37f83c70a6614d45e383110f89214e04285330a6214d4429472b810a14cc29a85310e56214e1948cde8e571bfc29a80850eea14cc4298ce10ef2311c395800d162e163c76685c11715214e19480848e570034329872b038a1c843148852962f02143b586ff0d320f1c334800c8f8b1ccc0a1820d29e2058237fc085065214cc29a853119be1dc467143c7810a0f1c3bc876b0ee21f1400686450e66194c3938533038a1c8429a86ff19ca311c671938f09ea2c5c656831106364ec45f54b178a6614d41b3835b162e470460a4cad8e0e4efcb0343c78a621f1429980850e661cd400686430a6a337c1de83c68f8b321404287310e6a0034321883b07e21f1427781e1087214d429883bd18fd3216042800d104f1dc43b5866c8f8b021400687310e6a190c41d83f10dfe1f14413483b88660fa490448278a6a20462988c7e8f8b0214006870f0ee219b237fc085001a190c22dc73325a10f1e6d08438810b003441380850c860f1c1de8daa878f00340428643104e0f1c0a1845a878f14bc1e3408f84d654da042c827001a02142c9858f28110216413883b0dfe4c4c042852f0a62278404746ff873a0e6c1cc86fe811f392404788110afa15dc1fd920903da1f143a7483ba626021441d4827a62602144134c17877a131a5f6c5110a912f1e623832517150216989808494b319043218eb487df13d41f8851708322c6405283ef06c2305c421c187017611b442143efa86a4b4a042c3ef0d32003433685330a6214d40428cdf1ad614cc298853519be1b9438b442f83961c84188815b27f603bc68443efa62614d4042853107de2c640938e5d0a66337c006852f14b233f46c193eb178e4d2c2178113041205548da8a971a3603bc6ab4bc78a6614c429a8cdf17da47446f882a1182e2f160c38842885f1a2c9a581410c8a3b2c0c380bb24b610bc0f84a5986d20d8c6758c490cca199cb5a8a588e5b22f4407838287df4c4c04285350a6214bc006853319be))))) (q (q (q (ReplayFast.packedGroup 6 0x1552697cfff0922461a232c3990786051c25c84650aed34ae519831b145d0ffe1ff92089a4f184cb014d1f8286346e34484b89a130504aa84cff8d2a564a67ec4dd2c292a861058aa099d3098437783548483014412045e38bc64d42120c24100f133962f684e30811338e1a894e299c35c0c2374cdf8b2619c265bc4dd08dd32d616682df05c63f0a659ccb305960b748654cb39fee0b147e84ca98d165b8a652c4c10d611c2e1b4865d0e15325e1ac937a990b17fc8f592ca98d305bc1b0819e982b1dccb7446ff8abe1bfa5e3cbc71c692fb60db94b703652f1e5e382dd1b352b2e56d962715952fae06481b8978f0dd41bb9451058a37f25c5c41326d92de62b7846e962f14f49ed4b01a7ae0af254cc28524f52a1602197229507076c0f4815e91e71d640b885011d3122fe3918342913b1d7490c485d8dce4ada13cc6070442217413c48918aba15a4338417386be05ca441c65d2d092176b1182f490a70c949b548358d161b2a3fec4df08d11fa62b3856f0576571a3e2d6ff0cc2325a3d6c98d131600aa3c2c7432d0e0c323bed70b21a20b2c80147278b1a160487d4721a40a0f3c2b095868e0b159c2af85da8df315ac2b185da8c4b15b42b285da8bcb0854b6045e3a43647622ced24b252e50622a2d3ed036514be29782c51c5114be1ba83771a3e37d2253c035032202c2217c5871bee55b220bc59b0b890d06021925d034e4882103c207204245fc2419194840f4064247847922ed073e0a083770e9e0c3c1a58e7883972bc463e850718ed03c69f08dd48117021c3be400181160f942c08207000218a4762408b81e2395c1e68e7501e2395c0458e931d16072c29c853d0a7e108c0e78ca718ce32a422180c11531073e04580f11cae3a4c7458423039614e429f81cf196e3ac425f8c9e839f022c0788e571d263a2c2118ec519fe1cfc39b85390a7614fc3158627039e0d0465780c91d62327438b8b03094a56ec65d4341839e03c472b808b1d263a2c211853f08863ac425f80c11501073e0788e5701163a4c74584230e7e1cdc29c81e50a7e31ac945826b052e02f471d871706a62b6c61041cb8396161c76241cb8c46022c0788e571d263a2c0e581cf1a6a00c410e87cb244648cc76241cf81e2395c31181cb0682000604580f11cae3a4c7458d230b8a220c445881f0f9e087464480011a6a0f3c73a842310e5072e10380f11cae022c3118e931d163b142ef85fb111a481c0e583d31a69072e0788e5701163a4c745853d0a7e08f46e693511cea108ca6e81ce81e3022c2c680f11a6a072c311889b102e488c7629231039f09ac6f041cb81e234d42c69561040e08f41228dcd1c3e16ac93b8ec905be38ea078c58d007e03c410393b881e3022c07c853f07a239d42c6803f011633fc29c853d0a5e14ec0788e8b2aea38649468de10bba159c2af8ec524520e944098817103e488c91886230c56189c2ed8eb10396073c21e8a97153a128425286d510ba13520e7c53f07a239d429e8da71506373425093391d3e558c9a541cb811614e429f84430882032471d8369160503c61e886251ce9022e67f85390a5e14ec29f8d65006e022c69a81cb040e0f4473a859d1cae16340e783a71d6220743d086f901d603c407687051d16105c04484232aca02c42178c6918d6129425385e30bca05c42a292da8e0b359401b859d1cae16340e783a7103a1e8437c8817244655d46f080eb0a7214fc762841f24624a2c2208c6a8df302b45e680891bc255d4745459d811634d40e583d3040d072e0458d351aca072c72b83cf1cea3b14ab687c90f020f4c70d83e4872b110c5bc434187a60f920e5cd65006e163410e87cd1036072c0e7c1cf1d92550c74f84751d61073e24c84810682368a0e5d2cf1d89022e6b281cb1d92162c3828e8b011600dc10e87cd0f3e55d49578de0811755d46f08087039e162c1ca803719fe14f4297853f047a37349a88e75072203bc39080ad1d8a1e6c2f093e325b24b5c04587c10dfa1be437b82a50c161674a94470583963b242c58d650a7a14fc382823d1b9a4d4473a806f1aca07bc29c853d03ba14fc07780fd1d62108c5428a83097e2a02382c39508ab00dc448821c8397072c1cac53d0a7e014402984548397359439f81e50e0a3a2caba8de1010e550c74f83950e42072c08587271b451c166b28393011218e472b872103961c12393ce0106a655c2390c0370f061e7491f470587c2368c20d93688c7300dc2c6889b103a1e8491f462588464f2c409881f240e369c6e685ab00be49eca6e827f1bc1187623c8c98885f597c9e54341aa8a3a7a0e5c1050206072a103c3e5048e092411f8e1f1a6a113c76482e302b2368a0e7c6390c6e072e70095631d3d07163ab941e837f103c02480ca82e70c5c150867b0dae1d4c32e81c50fd2228c4598e532a421aac38387050076122c2bd81bf0ffa50a41a18341039605cc2f096350c4a04a43c287ac837f197436b875305420c5c0e288b30e0a1c1c27a867b11461aac2bd85b90fd2394ca90803b024623cc0df889d05ce1a643f982f51daa08fc2cd8131039e04ccb1a86030c4a10bc103889f065e4c72217c48b0a0e04a4b1285c4840f2e645ae87770c6506fe18b82a1037d07163f787f92c65023e0be82070a2606da042c3790c3a1d3a006c08f2546021400686530e4e) (q (ReplayFast.packedGroup 6 0x38fa3d9ce77097e1ecc48a4e77923e14844e04e6f9cc239bc25f84c1141539be73089b113d127be50784bf13dd398660a83650a6d26c626189e293230e5c1cc894a924b249426089150a3a26d2492d6b912490f8e60a85370a3a26d43308e5707c60d948e14925924a14744e346f99362264434c839707324e6437c4e4d864e19ca4d8c9911362130c714c4c113c526c64c88e55136227d426289dc936326c4a0789fa9363062c4ee89b106ce37de9518536932339546fb89912d7227e24d8c029072e005c4d88e29025e3f9a4c8cdf71c9a264410696b90a6e0d9c50a876b2415397640296489323062c2b98029002e4aec0978991064e0ae24c8c2dd132139366fb818b135238a4b5c89e89c5300a400b839d1c9937de0c58e550052005c1ce8df71c5226a471f8e4d936211d40978fec9c7f0e5c1cc89e913c60f541eb85d90106279c22188ee9c5338fc71489e89c7f12fc5058e29982a0d8c29b4df793f227d45f1c397073226f64d289cf087a0f542ec89f693630e5c1ce89ad88f2123c89b49a9872e0e641ce9137094244d24d2c39907362694af688f0934b110c73c89f69343532caa0499d86d62f8c406939a933307dc0b8819c932b1b543ac870693230e641ce8fc909423f1a4c6d46d285125d60f2874e86131a2c18448298846522c414950692bf05ec1a64467a406119a3d9c5211369114e16f82dd20450f8e2b985630ce10e361cb838d22724f2c40b922307c659048b282d905c643a40ac8fee87c715cc2b186710736452c1cb91390dea50f48b1438d871a0b7416f82d10ae600a42b183e31d0e3f74811866f06560ae21f1c029002e04ba1c6d64107360f8c1c682d105ba44340ac900a87c759041ce82d105ba445c0ac9012871b257c2b98029071a0e5c1cc839b073a0b4416f82dd12ea26347fd8e871fba40142c693cb05760ae4409881b017651fc17d881f137a26e47d684530b42369c1f187b2931b25d4b2085730ac60e6c0ac8e55136a449c4dc8671089a4e5c4de4975ac8215cc2b185210ce2408c0ac912692bf0e5c1cd8e3d12be134c71f89bc92bf590416882dd2242056480e494b8bb20f524a3c0310b0e37dc10e490b847a41f2471c6070c0a21ee4a58e4b136121e639d87310d8d0fb604685e707d91fee8118483232d1eb639d8712817f02fc20f45378a6e1eae04196408a6f238c29b89ad003e005c01480250f5a1fec28d87aa8ff7007c00b8029004a39743d647ab9342110c21f89a51cf2264229bc98d0ff626943d589a10a6e242c1cb839b1cf2264421f88e3017e10623fdc7ab13421fec1cc839b087a39da3fdc44311c51eae29b890b272a263229bc3970736263429b81f52c7a238a29bc9751cf626a43a98e4d131a3a34729894706e2398443c89a10a6e21ec3fd9429053e21f40b78e8507360e743d581311cde266409c895f132a267428784eb0e764d3418749959ca6251c1b88e7b135239843a98e4d131a3a3443c89a10a6e21f44ba816f1d0a1eac4ca8e6f0662062c37a85012bbd265643c89a11cde26644ba83611cf626a44c68e1d133a140471489948a6f14cc29b899d1c3a26424bace891cf626a43a98e8d1ca6251c1b88e61073a0e6c4ba80bb133a56ec4ca4e6f826239ba726c39b073a1b5c72648799d1a39ec4d487531cc2394c4a3837107360e7429881f90a0e3a2c2a3886b10e221e4a508e4c9d1b394c4a383990736180c306843313213a2e2618e899caa2662742ce53128e0e641cd80cf01ae39dc4714e7bad7226840fc875707360e744ca8e7b017625d473fc16f06c21b5c72d4e7b932a5ae44d0839d133a39ec68f89989cf7141c0fc8757097e4d5ca0185469cf30e641cd8e3a9cef57b44c84e538526394a73accb5196539ce18182369cdf0e641ce84b69cd7081497c4e538522394a4ebc43f0886275a734c39b073a5472732ce650a12141c4f14e65922a140c48f4e6187320e7433d867912be51fc4cc4e53852a394a72ec3970736105272dc1270cc2565a72bc5131c7939561cc839d29fd394e7258991134a11044714e51872e0e6437cc6f907a9392e30f8e4a9c9b25d436a80bb1339392e1cc839b01ce10ea723d19322f612048cf4e3f8192107271ec17d288d38d671a8397073610744da4e3b8c2610ca71cc0e7237138d606489b49c5705bc0fc875d098639ac437886b10da229c3fc87b724c2067416082cf28f938a636a93570ea6196c42d95bc9c4b192c2344e1f865650426f4cde916d5386610094749c03142457b4dfd9fea0b8c8b84df585be32ca55ccab92d5937c63a784e719c137a6559958916e13786193932c9bbb027c2054dd7abd256a26e8c58d2939373634a95dc9b57190c3384da5a0460b347e54da38886288a6d0c2d905a245926cec7310ca1366e3b386ca9b2f13742934c1d886e178a595d5f716562b5c1b38c1c96570d645954d9183624e4a6c6cb7b087e2e626c4ccff023e486a6c1d2a5030648826b7c771261d35ae0a38d1a9acf190c2374d658e861cd436543ff81c20ffa6b0c6650cce15da6afd4f923413576a108d5d1fce12347fb4d5d891e12448a04c0186d230025c8c4c5097e2e426abc76d2a05352e87a847721fd351680184891ff934fe69f9021091a40aa69fc48f0932469269cc5b10d120f2a69ad2351f5120fe10a80610732010441f4d33ad42) (ReplayFast.packedGroup 6 0x240c14a85e508ce284c22089da88cf15b42b28903128a0a542ed85e50a12119c4ac8441131d2566284937b100e22044ac844113b1256610995ad0cb624acb3e89950a1e25fa475c8fb11c2236447f88eb11fa237c9bd8509277e56b245ac4ff1169119e9e28903052a268c4908a1308ce26124aac50f081525467b5823d1dbd253e187832e92930d6caa0494592060a4c47289452732270a4a2c9030bca11044d745e581ce187c2f24943847e3e42494c2cb0331240e481895127322552481c949120625544948945042a1d944ee895913961da44a1826d014a593c27a84fb0e2e1b944a749dd925225143b2894912060d9c28389dd128623e44a788f3014a5a6a4eec929128a2524481969b014a593a233c6d702de1d640fb939b2c9e4f0c40288070ff222041a2929508ce4aaa4a4d69b019225224e9d16b059a43124e5c217042a4cda4e2c5011329255610a8955138a09b24abc0c92d352556494829c929b08544a0c0bd04d924a610b8213125237844a04929982a24a414c89549253272c4a18957054224a44a682170c46170431290c6929b25344e589430aea085c2b289d3053225544948c15064e255c31289410b820a8433790dc93a7272c4a1835d06be240c7358958929b30544a6865f12ad22fe0ac966085ef22fc17b49cb842e08544af85750aca4cdc1a6834f12b20754398838b1396274c33889d7842e32ca4e9c9591396240c1b485750aca084c0ac8c150cd624a44e7d069047a3d024e5c65d065a255a47cc18711f1271e1f89438938b0304149894893830cb43364721808a1c824dec61f2bd526e66478c6f087a324a4daca431476130c51f49a9802e1dbc2ec9346934b06c44c8c097275d260e9998b8092d7166c2c0823f0b8d231601e88c492cb07640f083af235e06d24b1c6870b6d254e01e8105118b4b0c1d347fba6862314b4687fa92971d64aa5837e9273032c9d78041292d24c61b28afc8b9b005c37586ef0b99247e246847722e92466244848708e645e248ac4ff0a121414679490f83f207dc0fa8a6a91f3085c10a86f106a923c60fb81f511c123be30988e78ede5bd2471c0152d3521ee27984ed0dca14b23d9c01703ce03840728165150a05823d5c32925711e8e1b2836316291be65c18ab716ae56245c4438da72206ca00bc017071915ce3b794d08ad71414960456386d605c4754454d8eae151a29bc20b064e4be2257c67b062e56da1cec44d072f12bc0e3932a817f1b9c992402984d651ca012c35d09f638aa00fcfb5059a3efa00bce55004a0e74b648397002e14dc5074017872e00941ce96c913c6007c48f8029002e39a44ff84ff017d14de012839d2d920e5c4f1801f0052005c73280bf825e02fa1cec025271e0e5c47387b287370c54aea43978f6612fc2a08914817f00941cb839d07c5007e0128397073a38f41cd935d003e27c44ee89f509ee02fc1f1d1b31ffa11e48ba40bf873600949ae801f13ea38f44f889dd09ee02fc4b28931062a0f8c0ac964087c700941cb839d223211d487c40bf86561a2c65491cd2dba4d340418e4b13ae23c200fc02526ba38f41f180bf004a0e5c1ce84bf13fe113449c801f065632a49a68e53063e474c88c401f9272009400f856b073a25ac11b83150a6e446483b8159047a3d2a29bc397073a121c8e9906b02b208f47a143e3804a4d7471e8397073a02fc25f91b313fe11347fc848b22e902fe012935d13c60e5c4c889e7136a110c05f88ee87370e6c4b180251c7a15cc2b1839d0cde38d42608a0b1402153450a970529310e6e48789f5272a26e21ccc4731ff100964d28e55004a0f8c4a586f9140e239c052839707320e6c49c87ab11f214dc48f81f507ae01bc22089d31c9610d44a9934d019a32a4079896b2d221e8a29bc87b11c614d41cd839d0352246460a896b0a6e1a0c3b181fb06320e1440488050fe621d4a2286cf053e542c1a889ff0dbe260a37cc94b1caa009425f89e71caa1be4012494b872e0e644a589a51caa00944738e5512c600924d2d3992d723942492c36711e5009601289f5124a23c422189f71cf210fc4e7492587c60e5c1cc80f907ad00960128df6923306c40d78e1e804b24941f18025002e26943d589190a3e146c065491987c602940128017137a27ec48c80cb06ce143c47989f0934b5ae4492c92513e925e66a5848d08ea447a31dc201036613360ef816082174b7c250810b0c76133422e4963897e130c4f4490f93ba13144fc43a390aa0e8a473ce291415238e1b583711ca6254a1f1c9a507c521ee302860713a6392c4a946f98f56110c25f88ee87c70f8c4d489c1097e26d21f1c9a5136a503c4d489a52732272c37c829f0f56239c4e288e30eaa21ec24f84c10a560f8c4e3487b90f614d41cd839d0176395c4bc89b5121e0db40b786d7098207d44e3934b2882258a43dc0d1019e21ea4d4ce550f671ecc4fa839907364e644fb87ab11e211044e78d01262526961cb839b083124964d289cf2c82020c21f88f08f6727742628be313f11be672a86f90f66246449289a9137a39844fd49bd93ba27e426289f50a3a26e24d4c9dd124a27ec2b98563072e0e744d489f90cd2196c4d8d15d08ea45024d4c397073226e428e89bd13e9249629089b88f671be449285730ac60e743d989ef1cde26a448a848d08ea19c48ae49159362))) (q (ReplayFast.packedGroup 6 0x267c6df843f0986263c65c89968f13119c47080cf12e623c410a826d014a03cc3d287b713b631a232cc623042601bc4e888d32cc252fc31885d9240e4c4c4d3888d133e1d4c91885070cb20f1a34dc2f111e20744233826f053a05b44ab8459042a09b405293c502d64e6c479880d0f521a6c46f80cf01e627442f3808d297e47c412b469ba73620143fc880d0f521eec47982f111e20e4c23388f902de257ca1493c70a0e066404694bf11ee040c41680cf01e601cc038878288b30bc49e2892d127e24ac48088f912be141c49a416d925e05b40b581d10f120a6c22c869a8f132724178878913c6262a3c4c46704de0a741f08977131623944dd81750f124e644df478988ce033c00681fb06e21d64aa0880d03a6200c21f84f9135e4c64309843326560ef425189b682db05b434dc2f1131505b60e8816d125e1166178846704de0a7410a826d017a4f1447182f1278a27244bb89bf121a141c47c416d9392074414d82150eb209b400a818b1d721f6c1ad8789100e22044df86d706b61d644a287ff0e0d05ae0e8816b02da116417893c5129a1a6a22cc45905e2119c1378927129a25c222cc9cd042a25044e58901042650ac491845913ae244a4e5c29b0aca15b44ee469b9396119a0b6c1d102da1a6a4f1c9c906b625da0b6c9e305e24f1410a895704da27241ad816c93c70bc44f093c48d3705ac178869b12120bc44f0c21504da03244c5469b82d61a6c493969b0192272234dc16b0eb21e2440388810d365a6c43180c9137e251628189b291a7084ca0a4863923a140c4894789842e084c1bf93730622251449a469b8eb205ac0e882f108ce09bc10982150f121c1c13680a50d3624d44c0891d017a0a7447b80cf03f6550440687a901e601bcb3085d9141256b44f0469b842a09b43ac853103fe4c649b9880d100a1ea43ff869b0182243234dc901014a119c137821311b20a7400a80cf01e61a6c208823d20b91ffe10a826d019219844d9469b88ce0dc4109821520c6428c1398271047a08fc43a80f322ce1a6c2ec88fc8fb705b44834789842a1b5c167c90704da05b6064897682d70744178846703164f1443189e3059e07240b7816d02d625cc49588d313024e6c283880d100a201c3dd87dd11021ffc39286d304fa09ec11182570fb608643c447ff8eb2085c10a870704da02940d0812319690b3e17881d103164f1443189e30426279c3ff880d11764e6c4b9899f0dae50a43ab81f90a0e1c1c167960b0cba257465489a693cf1eec17881d103164f1443189e3042a279c4f4899e93cf1eec10a89e7130227a6abb946a93cf23e4283850913c1279633c887493c70bc40e8818b278a4e644f189df125d278e47189df88ce09bc10a94f504d9238e2b282130ada0854471826d01f259844eed42b0bb5276e284899293af196cb42495f8eea23e427a854891f31d640b7821511f1218e17881d103164f144c4886302de0bc44d5821512be28343b288f892bf218c4e6829b02de0bc44d5821512bd273623382f1139709bc4b8d3990539257e509876311f355dc74c486389ea4e3c50684fb1406272443189db117f10fc21e88ff0536284a431c3f10a86452a2a8c4ff13d507461788217042a23e41a7834d12be1b3c398816903aa05ec45f89ab127e25c45018927063207dc0e885511396136a2a8c863101e4dacb248a0d0aa2284a0e8c467117e24fc4af897104420bc44d58217042a0d340bd892706620d8c0e849cb89ea13ec2a78a0c83a3084c10a903120ce4b2c2c3920303a122fe45f89cb042e08541a6817b05e20d9448449cb86d222fe1788467139622fc11089cc9397085c10a834d02f6257c47c895d12ce272c48248bf8426085c81c895f05e2273418a82cd059641148348fa5065e1afc45f49cd842e08541a6817b11f224b44998901139755dc47942f1852e0bc24e1c2a12071257e10b8213042a0d3c1a6873b2b090bc695189cb05320bc447f844314250bc64ee89d7053227342b2856d1386085c10a82f106be0da44c2895f124127364ee89d72546272c22189df139a0bc24efc2990aca15b44e149dd85324a8c4e589d991b6110c49d49d7853215d410b8565182a189433589d9127e24f432e91bd02b2275a4ecc5650aea19ac10b8213237a05646fa8cb52d09275610b82131bc127461098215047a40c24e6c217042a0d7c1b488df12be23624e5ca0d1396085c10a835f06d226044af891c939724d41098299140a256460a8a090c4a170483249c3982a176a4acc93508ce085c10982211bc225a24a2c319265a25a2481d6a72d510bc6109966085df0cf417782f125b5119e481829508cd23ee3b4863291d324741ac89808bcb238446f835911b1119e4a284671206179447d88e913a2110447b48e9888610f447448fb88ce240c2f288fb13aa10fc50249458526240a475d055047e44ba3bcc8eb13fa1de448e48eb91d6246c27b891291d713ec28289de8ef313fc4f0446792060a4c233451d83f65922233c9450a3a032410b93130e62085410989030e6a0a3c0f083550ef21dac233451d842e4c4c39882150426240c39a828f03c20d543bc876b128a1474233d3c508cd147628e91c888cf085c9898731042a084c4818735051e07841aa87710ef21dac3a882950bca1164475895908ce279422089cc92b32444220892088cf) (q (ReplayFast.packedGroup 6 0x3044bb40d5842e08540b5933701a623a400a81031241005606a80d30552085c10a816b266e119c14c829b04da179400a819911d2089c48389010666088418c8869101220143f987dd05ea1ca4450422788ce0d644958221063221a4404880d100a1fcc40187dd05f210fc450897d12f622a43928cb908b20bba0ccc21502d60a640698217266e089a06ac0d3042e08540b5933701aa066414c822792120d744b941d193020d7448e419981aa0cd40698217042a05ac99b89d50706256a081c443121a03042f240d5842a05ac0698217266e03541ab890681ab0d8c069c217042a05ac99b819904ea034c4ad890501aa25743b281030ed209b4052964f09ea13ec38b86e512cd040e4ef896081ab0a5c14c88dd088625b2069c275067a0aa410b821502d64cdc113890703a2034c4b9829705321542069c217042a05ac99b846701a6088449540d3842e08540b5933708ce4dcc138880d12ee072406780d501a61eec08141d1842e08540b59337120e09d4154846704261c7c303860d04e626144bd8299053625cc13681d1014a005440687bb1152353c82e82ef87e225fa113c2170426089c4e14271a6e64a2413e42278552119c1288275067a14c40b586f506e2085c139822704e20bbc178876526e62014184816f067e233c43a90c90cfa161c91b4309a6e620143fc8467044e08841a186db042e05ac37a90c90b0e234491b42ef88ce088414b829913b109c6233822104e209cc298837106760bbc3b28309053224b219ec1ff03fa07e4484829711b10c263b2875d0ec2268c60a8a1084eb06644b48467042e08540b593371302084c49a81c38442270a0ccc9d50332267c48e89bf042e084c67f89f30a6a07dc10a816b266e26040b7846704da029406088f7019e070c406954106fa1d7c18883091411070e0b5846706e2085c10987bb03a6067c09886088333085c10a816b266e06640b481c304da030413a890711b205d421f891b2712244213ac169042e08540b5933702de05c446f897f087e4e244bd41c3842e08540b5933712ee05bc486419993aa119c30580cf0332238414d83348333119c30580cf13aa066446c829b0cb1066623382a90c164dcc40687bb100a1d9413880d301aa033c0e185310206084c154846704e2085c81c8275042a05ac99b837112ee0cf443a86752d75040e1098217207205ac37a821504da419c05280c10bc2161c0cc88cd0bfe040c01d8625a4461e0a305c9d5042e08540b593370c16241c4b9876512ee09b405289df1d321da43bc460b8a62275410b821319fe05ac233837104de0854305869b053a1da413680a5002a1de431287a503f2067c3cc87b70262201c187937327ca1a2c4cb8515134e266c42689928f4b085c1098cff1212245c98c84c31952248a312c7b5100a3504312477982d613d438b86e50ef11a6e14d8565042615b410a826d01f2598465485da8c4b4dcc484460b925a1d94b3989010a6205ac2338371042e084c10a9373101a09b40e980a50262593c304c30f09ea4f9222cc4fb11090aa615482990552116449a893b052e110c46d44598552085c10a816b266e11644c0891d06ba084c10a8959206111661548217042a05ac99b829708b215464c2844311bd116623382170426085460a89d50c4a116411082a12059116610a896f070625b42e090a487070d7448242a9870615444cf82a9066b277c4c542a982d61da414d88e1087e263c30982a92dea269a154c29b042a05ac23388e1019e188c29888d5125a1bd41b8821704261d7422c895d044219ec818902d206a09dc19a82a90aaa161c3f0872f111a182430587c088b31d740b5829b11c210fc4c786130ed218cc2dc890903f2085c1098cff132e130c33c932d06221ac4455835d0f7611622a8c38306ae154232cc9df121915461c18213042a40c42a8891d126a07dc11d837d101a1eec22c89df137d154610a8217211a084c818856d03fe4dcc40687bb08b2277c497823b047e42448529277059a42a222cc215042e42340b586f50c4609b485380a50aaa224c40d8459120205bc4944459842a084c81889d1047e3c3c85283d32796427a1c1c217042a05ac99b8981042e08540b59337070625cc233826f053a085c10a816b266e24ac23388df019e241c0fc876904da029421f897b0c26116413b822112b6154440687a901e60d8c4e84551842e084c9b5885306220c244c3445992561f7440288532dea261a1c1c217042a05ac99b829b13be25da178c467044224b20e8d3732a8223da0b6c82d29b905ae0b6816b05e20a6c4ef416b82da05ac1f081d105e2119c1378213042a0a744ab93c504da029422c85511212249c46c8759019e07ec1c1880d10e21ea4079806f2cc217649cc8923123a218cb51843f0986244465c89168aa30744233826f05e20a740b6895708b2085413680a5278a188c0b588f10cb223fc06785510d3603cc4e888d3297e1e268f685548d370bc44d587a710160c7c1be455188ce196447f80cf03a2262417889ab11e2085413680a50d3603cc3d287b70aa2348234dc1d10cb2119c13782f1053a05b44ab8459278a188c0b589d111a615544469399240e283445f94dc8cb30bc447881d108ce09bc14e816d12ae116410a826d014a4f140b583e104261a6c4b988e10dae05bc3c4806f0cb259842ec9399134e) (ReplayFast.packedGroup 6 0x2334130801692130b14165829f121224d66c282671c1e24d46c28e3712360004aa28e330156113c6ac94b71c5a11d40ac94931a3924d61338e0f1c6e246c000853d0a7e1afc2c7866d0dea05647208587125a24d49a88e2f07ae5324206921d1c62356421191ee925b14e429e892d13061f0e5c88b9a84cf251418881eb03ba1d14133821f061a2522133c945062207ac0ee844f0b1e05844a283110e9a1cfc0f5873703ca1d143e195c306160c3432294652ae2233429a890504ce0d4a4a6cc43189a12fc62d49498f8605824a2c2d905a239123e1c31123a21f0a4a0d353046d24fe49f8d7f05a2361249fc2d705ba383a49dc5a9079524264848e45058a382a238c471081524d66e0823d1a392436250925692130b3416f8df28a7714ec29e89091ab624346cc49339456288c27c8a24925f23dc64e492d8a7214f44c18b8692572c3c58584c31625246e48d84f50e7e1cdc38b49299bf6108c6fc491b923624ac494957c925714e429d8915125613dc27e8b28925714ec29c89151646140c58e4929923614e429d89292a722c3a494c5390a76385a493c43f185d248e37d8cd6905307fc2618679105124862618cdc9237246c27a81dd03ca2faa48fc4d31995246e39f873709ea1c5c48d491d98d61104646491b8a7214ec489c913190e324427e8c769227244c28184f71915245e4888afd09f22bd2489cc7d09f231d2488c4fb0a0e322a486c2e31d5924264848db5059a35f2484c2e31a19241e2628ee4920b0cac3458ca90d9616ac9d0927b02c6473494c490181a24f5245dc0c903750e7645d88031172213c1ce48ff8d06564247ec2e32bf923e604e815b2d2523de21f844119a523ce6e688f1a52e492a1f6c3ed279521a64348147096d23a692c80ba91cb05a4367835491c71b94a9d48e18d7e501a46fd4bf240e47d246ec56502bd236e2c7867091b301a474b48d78bae174429a48d5830e1bc4a48846d06a1234e398873d0b9a18ca468c201036d233e10093110365233610f93030b56113a464c3030d2d22fe072802a910b1104aa94869896a492c34682b890c70a54a7146c58dca1c4a2e5c7430e6a1b122e4c5ab0426163c35d92152dee17bc29a45538b96154c2e4484d8b5a5b0a414c3212c5a528a00bc0171ac11ffe00b8a848e57005c395457d802e15f2223c017088d061600b81848a8b005c2a247fd802e4fb23fbc0172db11f9600b96da8fb7005cb5e47a7802e5bb23d2c0172d891e0e00b93b48ef3005cb874729802e5afa38fc0172cad1c6e00b95808e0f005c9f9469b802e392203ec01700f91a0600b948c8cfb005c9d44659802e4b82312c0172609185e00b9424816b005c05a460b802e2322304c0172661179600b871a8aef005c95641bd802e06f22b8c01724fd15ae00b91de8acb005c8ee4551802e4782015c017005514d600b85768a630ca498942f7901220143f987f905ed1166344943087ff16e447d43839aca239a1a2c73326250cfe33085030e0d0cf62c291b080e301c420c433b8bb21a24a9843399ed608fc7c2433783c625d219ac1fb07090c263ac894885e70d9c4e242f183f215aa177c489123d0b3e2c2882882d715d40b542a98c961ff213cc6e52b4909d61938aa0837f025c0df427383025b2a138c6852da109463b296ae849f185c1ff4227802e09bc233934e83a31404acc41c38eb256b20ccc58723f905ae3479252820f1244b38410386ae589a06ac0e52c1902ce0fb95d880e71d7c0594071883e145c20540238bb2501a00ac1d10332040c01181d102d603543b4801524ea0a6c14c821504da02944dd86df02ea14c431186f508ce0dc4472898b11ae24bc06781fd26e6203440287a903a61fe40799261068a01cc03888d3020e093c312855481ab089c12881030046119c10b8213127603540e1896c81ab275406a425181aa27540e8896104a2040c011801502d6119c10b8213054240e4110844304e1094608180d50046119c10b821311b627540e188dc8047008c113c21512820052011c023002a27841ab810283a3255c00a4199833226fa081c0150316085c10a816b266e0b3a011c29901aa008c2338217042a05ac99b8015040a1db41378bcf12ed008e0b5801501aa39ac011893b020627544b6410388ce085c109856d0542088416f82dd20863e8493b903f0492056477e402381aa05ac00a8e6b08ce085c109856d0046236c4ea88dd0542088416f904324ee040c81f402388ce0054137816b01aa08143b69275179e008c4ea89608047005c23380cf0aea15b42b28571004605ac00a8e6b06220a840e8822704a224ba138c51f12690946150846706e2085c1098215044249c46dc902d207a1f7c3f18251049e0cdc10d821907261fcc0e982f5026a04cc340867d25d5089e23380cf02d6005473583110382089c11092712c460bca113cc151279074633d8227001a0742113c4670dbe0ce413c893283a319ec3ad84670c0e0dc443e87f70fca07344974199a81e05aa00ac16b281e005206ac46704de0a72069c2c51f41005610b821502d64cdc06981d101aa0a5c0698217042a05ac99b80150886237c1ae88d8802b00540698217042a05ac99b898506ba2482081c5c1182a23f206ac015066a08541368217042a05ac99b80d311d2005406a8359130a040c22185e48207085c10a816b266e)))) (q (q (ReplayFast.packedGroup 6 0x1cd436347c386ea1d343e18d5a9b771d1c0f484ba9b7317cc22343558dd60d526d6c73b1b5936d6283961a9b5b17cc6854dab8ee623626d2c17f03e2045c1aa4d9980020f2a6cbc95f25ed362e1fa92088d433e643508f9a9b0b00840744d8392ba19bc2ae86968e8b260c3a24d7f931608c2692cd25057135f6ac184689ae3342c3a64d6380c608da659ccb31fc5358609f806c9abf242411b4869a4b221a26adc6eb0a69356658b86910a69354e1e185b69a9b10fc61040799a9a01e22e5c0170b95353e1bc884d2525352e540843d151d351ea408d5e9a831374ab94d3b925a4bda691cf810d3e3e12690c52d1b2e106268eccd519ba141c5894d13965a140c5934d0f8932125c8bd4d0d891e124424591829a171a4c34785349a0b15940f84cf38afa33860c284f0810b1d9c13784670d6e021400b4cb58bda1d32659c2cb2175322e69f917e990b1adc35e874c98d325ec0904c4d8e9a0d5449f869697d702640744b8197022fac8b786a322c12fae35086a722c92f8e10081b2972346cc8af84951fdd17e62fc8886970343c4876869f21d12c0600a87690e521c4a57ac5b31ce527ee4fd8f90954344947f1848b225521ee43d8524950b1d9c3894a238ece1c5a50ac1e103b206da509c1af035207c2508c4630a4d283e2c78645262928361008844941743c41718fd29413044c4ed4a07856614d2502c7a70aed280e2bf94b89403056c0a9896093ff056c0a981f093fb01442cd94f693f71a847c9454d8ffa07c2256c1130055071e36a854d10de21ac427885b095a071c26c43c782e21b541e349f98b2636aa4fbd2e3179927d63b385710e2127ce2be89d893e3159491649ef813e07c24f5c18509dd27a62b3826893cf5334ab645598b0e162c815445f8ab2177422f84d10815278e2a884b693c300dca8749df813e026c4ab479b979a022c3cd49dd85c645924edc93f057127662f6840a93af178464249d5ad320e124e8c57d09e127362ef83930b0618dc91c923293971b940c449c986ea17343a649c58846485a4e1cda505c60b2c86c49bf830626ee0bf802a936f1b1c34282b8935f1e042a94997808e053c0aa8961132e032c0d2805c9357027c20449a7a5264a5a4d1c377028207c2482c32b0d161d9c6cd86c70ba2175c00b85770c3224124cfc0ef1e81266e22395b0932f00544b080470cfa032a4c9c76b0a22153a39fc5090e7d263e113828e9317019c03181f09313047c3279500930f108c222498592b206940f8498189765b3c9bb497f9c860b346f74861862621824bec09d03e1236634486ca8003000446c45c980021722426c001109923e600088f892f70004b8349778002360a4bac0011bad25ce0008df092e30004670496f800238624b6c001160102160008084839f00040e7434180020d024b5c0012c9525a6000970092cf000473847a580021e924b0c0012bd1257e000970292bb0004b7b495b8002545a4acc00124b9255e000922092930004922494580024b1249fc00127ad24d60009474925b0004a3c46178002185a494c00127b10176000805c9237000494748af800222ba484c0012605238600091f28bcb00042f248cd80024aa22bbc0010aed222e00092148f87000492f474f8002483a087c001021d1d36000874e83e300040f847458f862e1a39fc7532b5502ce0fb83632dde02ca2fac2011d4e05822e3c325098a115a056c7a70d8d001600580050159156e3b885f48a7f155c1f5453d8c5248c229dc3b107a914e66378a7d087e323a227c5a10f8110162de84231a76208a1f2c3d70b52176a133c27f04d907ae2b085da83cb0c94a3141dda73a0a5499741a38ad219ba055c23d043900060f580ab03ba000416e8dc88003068c0ee844f07ca08fc2c080ab04ce14e429e8e33126a38dc720803b08f2000471683a7102a1e044c1896a8003246c00094b7079e3564a4d8e2e83bb068c2c781eb01561afc48494651b5a05646be40ab834607ac484891b0002077468e8d1305ba191468581131b6e341447080aa83bb07740f289091236000420280ab0ab637fcae98d62880b0b7471b41e583ba0f940d1844f0486348c2c081e50b8e5c4c44541e5848614e429e898283bb068c0ee821b047a163c0f586bf1212246c000853d0a7e19b4a3286f51b76381c9a883d7080a52dc6fd892923de354a0eec1a30b1e07ac35f890903ba51946ff41dd834607ac35f892c834707ac484891b000214ec0ee8e0b1c8a0b746da81131d7a36dc6b881591a8e079439f812f03163b6c2c380ef03451cfe0258e670e6f11d46e841e583ba39143a282dd1b6a242470581eb0e7e079411e87371bbd1d1616e89091c1636d4089891b000202ac6db8d7083bb0b7c71b82df05c636140f5815903b907be02f952a83bb14ec23b82df0e8a246c00081ef0a7a077468e874d1c5a0f346c58e2f1ab203f425080ef15151d3616f82e31b0a1d1468e8589103a1e5c4848df303d61cfc0f2874d0e6e37023a6c03100a208f403c4745921237cc1718d850226246c00080ab1b6e356239bc2fb25da343ca28453b84ce3ab416f8e3284cf112caa195450a7507ae13381eb1c4e0b7c70741eb84ce24246f681eb0e8a1cdc227821f061a474449f473783d607740b0858f04ce24246f68645042e1d3439f81eb0e6e07943a291d12ae20c341a994650ce2) (q (ReplayFast.packedGroup 6 0x15f42774c1d983a4a5a65fc7431b592aae5558cf9087e32fa08bc1171da920d63b88834a36316049e9821c996f4a6c2b78cb6a34758043228e2d8236045c71682b68bdb32d420445e98bd217b44668704a343005c2935195a0d64f2a74cc76d1d3145fe338917dab96257265ac5e919692de65888a2108862c3a53dcb790815247653d891c88c7118c68d517b97062e142218a38a2f31b9c3384c6d881a47a253dd28b14f610fc636517796ca2db42208a34a2eb044c8de51718b024f428a5c70d20f9357e4ad8d5ea26b10d4219947103b2079c3a451179dca110c21e961114c5354e9be8d529ec700fc7b14d7186ee35c27cbcf970322407228cc519037543d61a3930905791a4e34993a0815f1c040cb80aea14f1a4c34a8d0b07e60f2a84fd17d203e12648d14f63806e00ec7b1491d923a29e2846c17b1d7141f639d87310d85419e83394e2a0f7174c5e294e2a0ef1d0c39e86510d3541b6690841ea0d748f46d35067978a55ca6a0c4191a82107a4aac955083d07ae2b481eaa0bb11ec8cb503d98ee29d42218c78a06b085408f94af04be00aa6c6cad1162a0d6c5704c0983b606ca582c44308823022513cb05144e10fc5924395aaaa3634aaa8885072940c634d8438a05b2db451a844316d5409639d873d0b6d406657c85c115f523c690d961511e1402e2e08ad89f9b402c16e82c51f99402e86382cb1fe5075e0eb81b293931dbc4e4490586ee241229ec57b0a79254e28495a2873b13f41ce44838906254a19fc757067d1ece0ec87b28a6707dc2994545802a15123d2c2010f49238639988e09a1f124468749a78b6a269a802c5871cbd1f963fb87e49c9707e495349a5828a4e9a483c75d120d268620889a48dd3193472542738dd209ca237c4dd081a157c20480210ac211ba484c21f121126760fa89a08ac714044ce45338a66158a72dc3691cb53ff60bf96f2913b0dbc44e470b8ea61c2a525c69514952f661b08bd89adb07fc6b64ffb84025b1a383c2170e0d01f600a807c9ff310dc94b4fcb94c235346134fc9a63e2daa7e3cc2b185a196c6114fb585ba0b7c7f24f9981d207c2503c17f140d37062438dc09a8b31dc632843f14e934367cc8d0d1a893e6e100932713e13e668bd9181092e3fea4aac95508313c0e83690709bc300546f048f9813223e26e0c48d1b813abe3228eae9dcb3b941b28f029ed70c2cae1856a9e9f005433e8be29bef37dc10983069e973d2c190831f16dd3d2e5a9832318553d0eafd8aea9e070da45734ee596520d8c62e4edb988a0da45704ed98c9e55e49524cad8ea632b276bd2fd09e51e0eae18782940f005450383529dab046c0f84ed3a1ee440c7c09125059e4432766d50f27c248ca711c4c318ed1a0600a8680830700840c18e229d93050ca2687471aa52b5656a836306ba2fea56acae706ae2b52763cb45173a2e6c0b98b4c9d8b3a1c7f782cb21853b0e66b8c0f06b630fa600cb9d06d22aea503c261140e0d42081c103180137e62b785ef1bf21d3275fc551097137863048de09d7b15f49d94ebb802a1f6c35f93249d7302741344ca58cf2329257ec54115f93ade56d963e9a7b34f42c48ed695fb072c281850515f93ace1f7814307a205926accd590e993ac63b487169d5f190c0904ead8c2a16ba470c2130e76342c4704eab931649ea754c5d50a693a9e26f85229d4b1d7432f95c1120d3a864ae94069d3f4a5c4854e9ba52e3c1a74cc6e50e993a563b48e949d2f1cf438b4e9594a61c5a485cf4f0492242a6f3c6790ebe0dfc6f38ca49d27091411d8f009d233a4412382451e793a4687682491e39395e72b824704764192746ceed047a3e926dcc73b1b713a2e151823d1a313a2611f90549cf30a8c11d8e789d0b1614b5085fa9cf7224c40d93ca9cf30a8c11e8d149cef4a7478f4e738aba4812738c24504763c0a737c21f0466242615189089353549433389a892971b544a548f191e233fa734c3dd1ccf01a40af4e6584425122730d07b233a280c8bd4e57a08a08fc87643c387860f146794e55830a13b2729d485156d394623687fa9c970d2c08d82bc9c930d4c0bf89db069d39161bb856b005607c408d830e935706144d54e4181ae4fda71fcf29049244a2696c57f1a5a170a6ccd391250e4a7c6cc4e3d84424cf271bc5050a062b0271acb5d17362d3455d875f2c9d38ce4ae86689aa725a4b8485348d231a446a94e31a08e08fc87d4e2f848e08ec8444b418c2a5a1a18dcb4106362d526f4cde916a538b61ba81f09c571da4319873d2cd138a602389589c4f1ce43a58632964713dc591406980d2050c1e542438b02090a70bc7332a45280e01f859b047e280a4fec5810062385a121c24313f9250e4a18f6c9c3315749af4e1784924bca707c09f030a102a705c58d047a5382703d0552212444c2f3c5e7011a108ca7785bc9bff1594015810f02c137ee1bb85351a1624fcae348f396a62dac5b29267165d11261bb869511e617bc3a6410d8846541c08684488d8b1494362852c9bf3169c34b41c789f2071a6fbcd0b061537d668593b09be7079c0ec81609be317f40af4def883e143cab94bdb97be2f6c21f8a4e9bdb12cc3a64de18be614d2232d28508ca4f7a377c6ef0dd6235a6efcb4d0dae2e726ebc75b0d6137264ae866e9b8334348124dbfa85a24546654d5b8e86) (ReplayFast.packedGroup 6 0x541eb9297167a0504996830d214e044caf24a9b92a21e22306c5d90046183414c8f4a8c1b0a642ec80230c1a28368e68b3c8c1b18340b182950096008c2ec829912d32cf409781410036044c9ce8306929b0c8c4a64951887e399426284bf19551e2626284bf1535183601185d90baa18bc14c8295002a0f5c20c8415252e36b459e402382c617642ea82990b72008c306936d05360f5c5b58b6f16a628d43af936b1012229c21f8b65077a2da433c84c30d6118363068023253a058c2ec85d50c5e18c400a862312a20f343c489690e8925464a8860d00464a740b192c70bb218bc318829507ae107c13580b9259e1d142e785d90baa00541de859d13e62c5c1a9940728dd254630680230bb2103496787450046175494e929b258e17643178631052a00543118a0d0b3a48ec58b8d59280e177491e460d80464a6c31792090c1a0a6c7e4460d80464a7494d81630bb217543178631052a00543118951189a0f34025860c989b173c2ea862f0c62005420c826b258a1ca4992895d1bc118363c4874523664b82011c1630b9e17642ea862f0c620a5431180231bf2183493f936d07ae4a5c719460d9bf2008c94e929b02c64b1c2e785d90baa18bc3188299052a00543118e77079a4af43c48dc912d23af4010801b022604544f9939d28b6338c62687110c193af60b1804b253a04bc6cb91cd04025c5c11989db28b218324b4c1431d9253fc4b483f7261539e62398cc29ccb2aa421f84c319311836828932d1cf2330c61f8c9d177a335c6078be70eb218347324e79a09a49147974e7787ae107c94b826b1c6537e631182950c5e17542ec85cf00464b1c00a89d112a24a3c94d920902c6048c1eb929700d205940f98201205e39c48288c8f15ee4eb464349518baa4a740b185d90c5e18c420d80c91b9245d48da402382c6173c2ea862f0c620a6c01189a112a249fc136495182c60a6c01189a1258e173c2ea862f0c620a5400a8623081a0f5c94b8e7712a23c2401c85852562205c91185fb2462177473c85351252218a011d29b02c64b1c2e785d50c5e0a54904802329920f5c034929702ca0804a6480150c4640bc37a8ebd0a51008e3178163258e173c2ec85d50c620a5400a862324720f345c587891bf216746fd91cd0ade4bf491d928b00464c9291dc5cf0baa0054394857d0a4d37e60b1804b079a4a7494d85cf0bb217543178631052a0a6c00a823325c237244a88df90a6a257c91d904d01de47526fcc62f0c6237e413652e182863b24a2694ff00da36e408a8263005548e61eb8419252e48e437a902ea4ff4c5443185d329ca24fc5e247899e4e4494881927f22421e248d78f8101de02be05790e88f134484892841b221a09ac21190e921321c043c494dca4ff104c2068f8124fe4432969c587246138ce7848e711cf239dc81785e11d0a1bd4243848d1c6644b26d6c0c704d602e42088dad0f054b3eb2390f6a47b48f44a3923aa58b0a6413580c908224b1475b964721c14b1600a83750f861cec6f0893f069d40be7848e771cf6155273cd02f047a3c325ffd46317fd38ce73c8e32a47309ac2088f091cf239c473b96791d0a123471992388997006c26552c3a2221a7c88a46f38bde1bca755c9091d554b0608b82b8a57737448704401828635646a9874308025a92912c04b12b136866d0922496872d0c1898b569b07360c3a652ad80961c7a954c59329654a9e0a1924b2e1208da950c21523c14a760ed81e902c94a6e0ec93209a5734ac5215295878a01b2947d36d02c54136b368477047a4132945d55b08354a1e4a485349ce339c4b2d52858b224cba941c61f01ce0a3a940d3cd0a6949fe077810ca4f31d344268696899700640c4898a87470e8c2655271ab8e4bb2933c57f0b0a44ba019c033007a3baa932d29707b9497e2c785daa4bb235c2f585ef1115494e60e83dc857b045c15e524da52e0f5a828c54320a1491e1e1930aa48b1224b184ff99ff24d42691cd231f1148fe1f98414a47b44cc17182cd1fc619cc85d523b9e5e0b341718f1114123baa91cd66d1e5d48b64c5939ca4434e7400d87e8a3c31aec35a91e0953b140454e5219a436476425a84b70b665542828cf29047a41428f0c57712ba236a8d9c59d04624a5c119814b2e1144de08b82baa1af54dc9374d6b857249646b54c1f86ba0da460f4edb8d3610ca6e0cb9b0886290a6c6cb0f187e0d646074b23922a140c5914d07ac5e30b2603c35706ca301a5ffd1e117fe0d8463147a38f463b6a1f1c2cb217d007e00f82cb05c6423a1ccd1b307c6122c1cc4b91972244e24eccdc11a19138e20f841909c6276265dccbb1b1a341c6224429993a10a45de506d97f60d7c62e504180e241b26f7cdef08313ec611f8fb105964102810d0210596435a854c47f226d3e568a490a922a6179c8344cbba97a3632610ca61088230825d7cbaf148d249e5328927187d2aae5558a8995122a9c2208cba951310f42218a889ee73dcc1668f94a19f462416690cea42b1b0c4af88d6a41f207c6d34c0d86ce30328ffc23f22cd47f66938632a3eb0b7c8f9c2c521a147b62468477226d24c64988c2d06d22b72498c363126147ae24784751fd94786a318aeaa3bf187cb0151dd82e2135a8e1c3bf07e614d20ebc1df03ad240653c8bb3120231aa8dcc23b2c8d3b560c284f299f3))) (q (ReplayFast.packedGroup 6 0x5086b098a60866f187c0738336a83f0ae415b811b25d150667658673028225baa0ac5690d1e571aa08c07f0a8950260a7807f0f4a0a722f2c21f054617927dac2d922d5282e9f68fb51415500e04093fb80fe00aa945c73325150ece01c83b29d373a6c1ed53f784b23b2a1f2c3e507bd4fce12c864aa7e307f4ad351c7a38e43aa9f6c2d705a20b647fb42c1858257d29f1c2b9140e0ada961d2c322194f8689691210d3e44a29efc22705394f6e192831d1499277608b82b488a7114c4ee5153aba2324252fd6372a4e297c1ac8a2aa18343041669152a7b311f42449154a7af32542208c70984330846144c6f888231ba8a2cff105c645aa851d145229a428c2f39062a7ab0efc30d8432a7a713142608c7ea7a351ccae7499f933e3e4a4eec9dd1fdd4f36a38891c81cb10dc94b80e4a78b1a6c90453bf88f212448ae53b9a38a00aa9dac20d02bd464e80e919f090a464a984d309239201b29d7c68d25a1416e82d84a120bd342e685832ea04b409429a53ad83c210e470753a9917e10e29d3cfe705c645029c9c37505694df60c292449b1700ac45f8d8aa6ef16c49f8443d887a29b278ac34103651cae00a8d950e552ae655c8e528997132c93d4ee786924132721cf47059a3c52223c447289915462978ee7178e390c2a853738a863b92474c8e9056d3d0e1578f42a26b538c89a443d887a29aa9afc09900cb019407453478dde0d427a4cf5109023d2291cd3470aca035271bd2390055302e221843f1815307e71b8e5295b3307c596835f15b12c1e5838cfa9a3b2e8c5cd8507157d344e68e8d130a0a142467d5309802a4c247fd51ed88d21fea4d8d1ed1361361694c89591b0a04ba6f6c95f1bd94b9e0dc92e71d714d760ec96b69c4731ec7118c72a6a702dc9a7c0c300554d3605b80c3268d378e17d8de2a68f080433e88dca4330924b235181a2fa19ba8abd1572275422617d8e74a10b0d5c5574f9997ee0d745704d0b9a164cc2072c43508660394b334f5993160c047cc4f439aaa460256dc1e103b206ca25cd2d10e8e12e21a5c2fd05fe0cde1a5833703e12b2e5658ada9dcf0dcc1ba81029d1757bc7a14adb85be3d6411e908895970b7c124823f1e1515467458550919348644644a63847e3b9a081cacb15b6040a21ec43d0886298a61ac44118693d567aa823d21094d0e555865d150d22fe07088bea67f2b741ae8bf282ff4cdc974817f2c014cf61b18af6a6671cd42db4b9187322e4250fc43d143d4cc6b5d832ea0bb4174b3050799e9a11d4246907884e709cc15a5321982a0a7283cc23d20f106b60d681a703e14c0e67f92e32435460e16e82df200537b698584df1bda246286cca65152a0d9c51045519ba214ba051c0a30aa1390e2468e42963b2c7486c89d2963b460c58e51f3a17e0b348a0464d8c9a51ca1a5c1f1069644da8c0c56b061d38963728e24a2e7110461d505d858a0b7c78d824921b924664af92fc85df24641774e399c720a7248cc91920ba124c8b9505d923241748c050d9a1b2121c24491f2a0db0a3c14e4c1ba0da0d941ab8c1a9ca7394c5c1519998fa308c1ad8c02a307460c24384892281460e8b284932271398e10093029c8f347c90d832e8973050c25c8d598e663562325d5372c2a192a177ce4705de460c23a9198963b457c8b5848d2275192e1a7834d0c9655e227ecb2909fa2c72374ce630dd14c7e7a3823d20e1356639d87431ab14c260dc81790cf94c1633982b9027a057a971d2e32c294c0e0dd92e71d954b8ea9b92a493a74b8c4e946e9846635fc3748908a603585476892a4a5eb451c11f905aa5e7110c57b52e385be0b1486d52e1a5c2436616f82c521b14b868b282cd21854b165138a2508822c0a945c73b0e861d1c6ac4e2d9c5a0ae2940c66f28ca1a3c1874e39a506476471c517388fa45ca490ccc91242335a88bcaab222e0da45134975835e06a44ba4df99bf217ea4e5c23312121b9c4e5527f8aba159c2b48ecb1be9272e10f82a3046608c46bf89090032006c4e550a7a14e233a922c57d09e51716028859b0b8942862848aba96e32d4c5b58b7115662d9c1b3933e86370c6c5be4f9d8d461a9c7ce4e0195fa380464849298bc2177c85042db9c2e484c59e42c185820b6c1618fc285833fdc16090ca8c1b24a43069050a47b15c4389523b800207c404c802aa473159403651d59a16484a87fd5190aa9429e06180b70aca4c02706c50508ad37ae6f58e0c83cb07943eb497d813225f2828c929250141360898966a05f023c9464deb858a37aa2e5c0150c1e18442e54f098ede005433286670c1218ca379c3490de53bce5e2852293931dbc00a89c912cd126677984991ea13b2616f90fe9d7b06c49d74e77ac2258ac50d4e659466285c1b38a449c67184c07b4df9a44e0e923ebc43f2d65100e3eb948a85c351cca9b840285930b241708fc09b931cec2db4cf191461aa2583c50119e128a6514843f160d36b60f0806c989b0a5494b45c5a5ea1712011c02307bd2ffe4b080ca962f026c0744aa5852a49ea011d399004525e64bc96e692e348140098970952f257c2344789a3aa1e2454b84c1154928368b29139090245524b4ccbb2c0a13145ff460d84c214d2011c2990bb2008c7a582990bb2008c5068163052a183402589688c1b183414c85d9004628340b185d5052a) (q (ReplayFast.packedGroup 6 0x31a647d85d511f61da414c80150b9e15c47678d7118d13b3e3b4801511f6173c91e85d9281931a63b48015247a005c29a8ea1167a19146f54a97952e31a2370d4ad26161b843884ea7806e531ca27419f839203b40cf4e97a0d20b3481c4e53ad3a091c841434b869638b26cec5610aba3b3a6ccd25929225172385c65d0e160c8431486aa9aeb05440eb4851ad72020c02f8d0924f60584a38820b072a0c7c21e43978d5222ac4288803072d349e40783089a4b34943b0958c9a4b2e643ad8b9a983f4ee41ef4a8389c6106493e874c9497191429a49e98fee2a124dcd1a10d6a1aec65a42578bc2095a4c6c98d273525ce8e990f9223211d489048b98e6a3a5a3f6cc1f1ca51fae0b1820d25591d0632d95c12b151c8e3a682ff12f5046697b92fd02320582379c0311ae91a5629081ba866b4a2419a405b80b603a2090c1e102411a4e18182328d030a2c0f8462196be115c5cc45b18e6636722d6ccbf061d15462a88f651f2d15467f78f8d0326457a1c6c4130e310dfe2ae85611a49080e101838c85cb1c8cadb42a78b5a5962107cc6b2aae2eca104d37d0a4503f649f86f30e9903d625985b10c8e1a5a05ad60f1a4d020e0418027017a02d206ec1eb280d036ea348ef281b31a040d640b5804e082407e939101b2036c7a74027810602d4104802703d207b414d80fd297a030439c87410e262a0c94e82a70bae4db42a840b58106009c0f6820901fa4a7454180b52956030496240b5804e0a9c94e40278526366410783d3041202d40b28d990536083c2c883d3052e082405a815f0096479c94c939d025e009c172922501ea037406c8111268e09b49e794a285cb1c14685420f81060824a4c8297041202d40af949d041236641eb820f016a057c36086b90b520a6ca318e47022a0b94b1e965912e50b9614d8d9907ae083c10480fd253e50ac06c85d70b521b04b3594631c8e4bc492c939124ee09b4a5189e91d4e2c72107c2091b320f5c05a815f23ea083c71480fc841f082405a815f25320cbc091829b0e0a16a493b83110b72078406c80dd01ea24ec31094891c8e1a54525829f2c2a496c3a88693041e4e3c4aa84f512621f1417287ed0fd6202445c88a506fe30ac61692e50e461aaa349c29b06221dec9749363049a1c6447984f52cd61a4c4dc95f10b8e4cf2349c9cf0cbe26e2183c3070d264ec26ccc0831b3152ce295938ea93b03d47144d9984123664a4cc0b502c9366610483df016a057c025949d07ba0a4c94b80b5041203f406d929f07be057c02580d9095a52249c88297025e0cbc08a8e471b32580c2ae85670ad24814a598c850ce21c34a4c54b3a0fa52ca05ac13d027e02d4b2154bd82ca1afc0d192768ed71b9c3b587129b371b246cd8670a973236c386888aa96757cc136548999fe52241e554a38ba2594446649e9802a4bfc4f4923ca93b03d44ac549984da106cab988d529c54d8e28a9362a18b0c7c18a8bd291fb23f486f82cb2055059e2c68166858743ac86282c322d542a624a90a8a91b084c035802aa90b1c6499b96629ea70cc4ab84e3f9ea638fa0d1c55d034551e6322941ea583045c9605475864e484ca37c733071551b61a389dca8d70b1416f8f1aa5834b04ae589daa0df08ec83754638b523662238c11d08e113a60f181e1022e5802238c09f09d211c2841d0832d3902d600a80b48d4f1a9caed50258e821c4a04ec1f1022e0272674c01506a233a481250838476420aa2fc25f0ac9516e0a0815e8243079c09088bea72714042838b929b5b13cc6d68ed4a49b1f0c82651f5a7464932733ce6707ad47ce3948a529a0f496c17f8bc48ad700542b58f59061d301e6038d069b9318c465a4a6b94d229ac27c8a709b6b36d4ada4d278e26372491e46918c221a42434d24b10d130de970867308a530d68fa91f2887b10f461b84431869276e9c989da82931d0c67f830f0292349a515cb09165210fc5155459812203a2a24c95f24f1511e555865b125d42869d0927f2949307e60f90a11739510e03f88dca88329e42618a76a66743ac16290b6983300845038268960b2c1460c49178e664cca488c911122e2bda9bac1fb26ea03ca4ddc34d1aaa26eaa1cc20111b950de9668be2a86b04ac2f2428b85162faa9dcc93b07ad47fe77682491fe536fe27e85431b7d418e8ff9062a58b4da49ac4fa99f5208f47785165a2ca45542428fee87670ecca454c67887e130c6334f53848a091c7a952bba48a149a8e3ce5725753ed68e382d11f69454e1df9030a1eb43d47f84b19898a130458c4bf995c60d745fc50f58596431276bc2ad27713b266508a9308823362752c2bf21c13a661688ec89b87282c76591bc9b7351bc505472ba99e1caa488c91122a50b8630082e0813b027487a446386e63a620a3c14708c512b610b84ac9b4715f476b44658ac211926cfc7431b710f1e28083c6930b011c4c2456383ee158a6a5c4c51d49351e5ea967496470c446a344fd9b862c8c27e4b2d85b24382497cd9f125e352a590c3c11b152c1e5838b27165a13e45904a27941619cc8de43c187824ea2051c1df03ce028a50fca27258a110c50f4197a84a065c0ca8f5e943f289c50f92c4963f2c7c28284f71b4524be221892ea85f3c1c1ca4cf58ffa06e2583cb070a0e13ec67a54259fa643ac0c98f76a847044c339864d0569) (ReplayFast.packedGroup 6 0xc947e4410d8b0e35e203bc07721ba0434821823f0b36115478d8c8921be1f243c0878a88ab437c22a807721ba00dc7ba803b1fa200fc86880831c12265c20790d523f20f3c869445580ee43740869043047e166c2c0865500ee437431490de80ef01dc3ce90d2871b03bc7054077821a410c22a8f1b00a208f4018838d21a216442ff80770f1e1e4440f87c90b7a43548d790df2ada3dd22ffc38d21a2164473a84551e3603bc7ba8b8b21b60434821823d0062437c2c3826b043a423c86587cb0bc21c0491185fe871b11541c68f1a8f3b043482184551e3608f41e6964721a111563ce8e75021a410cb23823b02b242f21c6c10d2e32410a086cdf9071a437422a82950526437c6998f1b021a3dd48658587113643442c89285079a51c43fb921d21b65b243808aaa9bf3115486f90cb04fe423c2f0826f1026205c901922304a7094c1af90049a67115413f908f071a437486f85e104de0f4c868803f279648a4409920304a60d7c865440388064aaa086c38d021a43721c6d0df071a3c6c22a827f211e09bc64487c7240609242c085e104aa0024379438da1be46f422a82910526017c13f828504de084c704815902a6056c0f88fd10076423c2f085811c1202043fe87291eea2ffc86589bb0e2a040c1c690d08e534aac901888d0a79115622a90dd252e434c3e18f1b274252942d987291ce91f0e2c0824929d11ca60ac93b088ab16ac1198455237a020c67f4455a7463c6c31786310c46084c2d5939d009e11547ba90df0b0e00c414c826b2196423c2f087d921a2164491e86f3048a42f434987c30e52040a22ad3a31e36043686f85871a664e74086804f217a091422a4d33a1be09bc13f92d7211d0436052826d252e434c9ce801b001e020c86f82131a660a743118a5920ce03bc08690d49a6716ac193823299ff0c9c14e4a598c5e4ea23ecc5851bf11e761e990d08163021c3ec879d2446373c05883611cbd27a61b48365156125d6197947f254a33fa34ac98b2df50b2613f829c858f16143148d32840b0b241638fe484071b8c9db40bd817a25d20f1c0230539036606c81e30b261ca20f1c20501b2164c00a869503762b6c0eb920504da00440228e4f13d225bc10181e303761c3c1368a590d2a013400a851f181223ec48e4c098cb257e252cc64512ba51a414195f893d3164c90484370d3657e43229468840b03642c9804d002a4da402580c90a42587c9f291c9239e06b4a34841b04da17c405094e304fe08141e789e9247255ca4f4d3690a42476c52c962927d5081621c85b72ae6296498a41ad8c8a506206cc7192e2e30249b6855f00960814136960f009a23ec0d681e703da2d24a34811301b227a20d6c7192e2e30249b6855d040a09b4727960f009a48240d6814f00d20f720d6c719035a472c8124c09ac1e0814b8b826d15b61c64727804d0a3e482447d85a781062472102c71903625c5c05e804d1c56147cb07926d0e52157c937891d039f10cc90483cf274901f609593f4809b013403e81ab039e02f406185a729be02dc0648015132e1594a5e407d809a030c2d380b7002a01f435f89f080fb073c03e804d017a169ca6f858f002a1c14adc932f12020f940618015040a06dc03f87fc840b02f40ec8205168709ac83645a7839e013405e80c30e3206c400a80b70aca1fdc064926d0e0a49bcb07851f04720f442d347ad8e661eb22d3c43312390136041804d0b4e163c38c826d0abe073c00a94df13d206b45a1825b025a15925a1c04d0b4e163c38c81cf29be157c13689e9035a0a740a88e6a93d30a044f4404d809a266e1008081282101362d3855f03ae09b42ae807d009a2f8c0bd801503aa1ff475c827f01aa399a2d3c5a7133605640e7899b0b4e020c00a8e6b2811266e0e7899b0bb616a403e83d693d32d246ab829c9337073c04194df002a27a413680150cca4972467d0c51685169e2d387f70d7e18ea3fbc01513d1169e0eb8adb0a321a5403e81cf002a147c2ed932f01ba169c2d4804d00da1ff45f145a787a2020c2ed81eb0b4e3bcc81e4335888631da0f1c1e3181101f62c8872907a60cd473581cf079a09b403e829d04ba096ca3887f7119d2406387870d12ba4a1a3fbc5910e5200549b6804b0a425c5c20d899b2ae64fac8ed407d80fa080c29094c8866b005419a87670d7e1fdc38943358b221ca419a826c8e5303240619204866b073c1e9826b01ba5c5ca649436839f00543b487290e2e4c940e78335296e0f4ca1b4335802a1ca499285d50bb2503414c8769002a0cd44808d71065d073e3b480151e9e1ca438b93250baa176493a829926da06c4136862f052a174c7ac81cf07a210ca7accea106ee0cbc0114f4f8a423aea779d58723d93b3e8c193a69d7700543b487290e2d34160f18d7b014a2f8a0e7c3d327460a643b4829b066a3aec197890106ee08040a08159264e016c0f881cf0e761a3ca03932498d33d646bf4901866a0a6414d80150e861d2c30a88b92c1e184c3078611002e0cbc0a08201120206a406180b712ea15ac00d956f04d64ba2480c201028218543a5873d0e860cd41368749128a4d649ad433585320a6c00a851f18d21d2cb0f86151172583c309860f0c2213d400b8d0504da09347a588f30a7235147e5875f0b8e29e419a89009a0b0a6c0d781a9018602dc011805b1a09)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1084817891c9a8318a421192351042223a340d029060a3bec81586290b0201141e790090d02408a182c305205531a60779548860b40a41828f690c7b092464484278f921e0421343058c7a0c1481446d180de058a31ed02904d640ac7df85e10492251a29dc63d205614ec77d829b0c461b447b4802d0ab208743e687cb0f3e488ca4380ef0316155437a82991cca3fda368c6d12056178431e853b1df6188c4a3463d8a763bec31e896d848a3f9231ec63d205214ec41bcefb0bb608f47d9463d8a76092477d453b80fe0c0481485810c4618f4804853b008a40ac811896d1ed21a06a4d8d590d02091c7d98821106e3f924b6c63d20120c0414a902b205209ac7df85e12776091c11f8fe51f661b6e84482308c7b0f3c8019647060240a411f8c4d1f6514ee180853a8bb718f414a85da8c7b16ac84482328bb736c414386db0c7a16ac10985db0dde233236dc2871b6239d417d952b294e006c4b686c10c624cba34ecdc90bd11a0601b8423202210841c883b11b6216e42cc95150c5235641ee8247002a3ecc04180451fca017c41b878102b6054c2e186a50d3a1a04a41888d24061f046348fbf2556373c36d8e4098d3017c0ad88f92d6209fc2f893ad18d11a066d885dd0bc2383c3408fbe906f017c00a8db1111e48c42fd8fbf0bba23e413f8269005652941568e74904316644108781106e0ed42e184c3088921de2c8921c8c7b367473a44278b0218a48fb842e86030f44180842107a6400c2c6803f201251c49d183a520d63eca180c3d32006163401f83d120120c048088423074a204c40f92070b7a53747d98d031f7d0c061e9900307a240242c6803f074a204c40e8817103e1e8491183012046381c7d98da7121a406c213902b200616347b484a51f7e48c42208d5e894b3504300442787a6400c1e890090602408c01f858d074a204c40f902b1c0e3ecc92b84a51b4e109c48685a1102e488c1c7863d0da309ac7df463d9b6636bc2f0900524621f043aa86d110ee18f414f8e749c0f07bc73a4301a0560f4c80183d1007e16341d288172446020c7f28e071f664ce402f85ab24863efc91896470c460c8c180931d10a22a1a703d1b91fc937ae2c08d78860b18a4815430186020c147f28d3d857e01da5e3c52d0a4e1034139d25911d202ec1394a9d843e0a8ca67806300ce284a29fd207103e014c211853f077125fe2838a9c8c33381c84e42038c32080a366c6cd0e8f0de41b98f4e8d9b389c2ec8e270d9a0f4c94e8d771eb11b363a38bc706ea0ddc052852f0d9a36e401f82a31a7a20743e794fb047a25fc0ac946a9a7b05649588d3c8e8f020c3a382a3043e1d2c0f6873906e618cc5a1474781060de41b98deb0d7e0a743a396dc9bd737ac1bb91d11eb30a8c10f874706e64cc27a7c08305391efe2f087be9bd70dcc1bc829d06ee47441bb874706e65b7459e8dea9e3716143df4f1590d211b2744c0152699399e0418bee9a0b020c10086c3002a4c9c6ed8d6f1c9e52dc06480c30aca3414509891d0307020c19681829c9f080400a8be328f6500c9664ddb840200540db81bb259a024c0bb804127f53556448930692df0c7c1898b448d870054100816102c6020499385648b9b145c48e42b3a50609ac0eb418381ce0a7206dc201002a0dd40bd80db1c3e1734159815f12de058402e85d90bae1bbc2e88081119a281c113802b117e23e4ae581828567036c15945cd8402036c01481610567080400a935b264e030c2b241b3885a0f52014c0290106080406d85cd02a625bc361817b28ae06dc8e08bc52626148a014c20101b617340bd837500ba005401482b326b64c9c9a740298402036c0bd81b31aaa41f40144d55840205ec06d8bed0b9a020c70f82b9036e00840a9896f0d86515c6aa95371ade148a6aac37506920964642805b11a710c41ea46c386ea00543b386e727d202643899461190a1de402d45cd81b608e409f8201002a4d349ad40db8b9a036c0a8812d01060054095817b12de089c19686c306a2234c14e471fa46602246ed46c386560cb40ac820101064c148e886490d861dbc14e45cd81b605444b7812d0256089c19683750106005435c829d0b9a251206dc12d025605ec1ba820101b6099438f89570122472238fc2e1239a0d32170c20106ea05ec095812d04be099600a86170e3d036e096812b02f6005417080db069a35541a891d11ab609945908e4e84cb06c4096812b02f60dd41008015044e099478a871e9c9f0d340968201002a3854a2f89349c2b020c94d809900b535561ba873d25aa21e437594b8869b05eca11834c85c304b4095817b06ea08040418015195247344d1898b044e22fc5f593a325aa51ca06dc12d0256080400a80db117e24d42b28d5506ea474415c94231ab615a42b086490142385206dc01506ea0b8406d91d10572508c6ad85690ac2192470ac5771c2926de8e889b681b735bc06d4e15a4b2474415c83490c92523ca864e09848e38c26fcc29f269527be14185a48e370d2c17e89ef0e350d2e49f834a9abf00dc5e64d59847e526a699d4e51c292b363148e888fe308dc2b482bc84ab0024027825504de49ea349c73b0e662424349479d8e660bfc4ed47918ebe0c943f8478f8106287232ac083088628722ffd33f06c60d5c566459ba5aa35946af44b59ab212d222ac5391f96) (q (ReplayFast.packedGroup 6 0xdac006880510ea189c3d193c28203035c02a80152d7208349c393950202311466d8cdd13da1d8c2208ca3271e4c4cb6a94711c3a10dc073861f09ea10343988cc9076233441f0867902e20414404880d1016200c44b84db27561c9436e86d9182609646d292831642087c5c480810b820f9431685a30af248da082c73918890406080810527363102082c10101ae11049cd8c2f02024e6c08296b91886140436a8055270e4e5421b83e1271a216c45987a325c9041608080d7020a110409b8e1d273630f2080c0d700aa5ae44048807114e220408081050eaa110409b8e1d187a333c9c796d509ea1c2a09bc109193504160848ccc8203201c440880d10061eec40296b9010600340b886d50a024e2cb1c83e1086e3b243a981011882327c1b5836705e6109438488750cee2732080c44b0a0207d42208c2f26260d9c4cc8733124a4f040cf8035020a4b4429981e9026e326206bd6b9270e4e540418a2115262a540848a8d2546436406b8083152a040451041098a1e4e3a080c0830a5d035e28086d50d9901569c39395010604245108a95152223b4524854f0c0e035c951938f14ca436427a850f27362a3440688050a6624943dd87dd133209ec13e8035020201543cd4109ad724e1c9ca800d25464e3c98984f50a1e1d4426c810916262c445708ac3162a2c3422081fb0c0e1b5457f8531161619e455b8875064a3972084c4d926261d44b5c800d0212311466d8bc319ba334422084a30e731e8c9bd44a3994614c4664867902e2181c06781f5101a201440181d30fba21d495a86df115247745c484a30b821e42084d3130ea25ae40848ccd187a333c220939b193620244038531114e2204385ccc10cf21c2a084c4d92d721b540848cd918820d9c9cd86cd900e220497244d986d60dc45d6410988821b540fa93130ea25ae4006810917822edc5d6853106ce4e6c9e08bb9100a189c4f241098f46033c0b881f502123284621853126f624949e0899d0a66331c40680a9020204dc40181e92715042636a817103ea042445992e48213181c06786d50fba216c3cc8875256a22849c584d90cf219eca6e8055021220b43c6454fa70e020c5408a951c3a2a3436a854f0a622a2a2a7c083152229243038371270e2a54b5c8a930ea64e54510800d0cf221d440292a30a5f4e6c532446f85322eb21c9c8270a9d0dd6b23913881830304081837504d9030649880c102060dd439e835303aa1cd49059116871b01241bcc08301950dd612c82610b490dce86b826c83db005413580c7137507a61c980891ad1076e1b986cd03da07a40ed94b506e90dde0418b4286e707b43a5873906e60f341e794ec86e70de41bb837307ba539c2ec832f25390de60f683d306eb389c3a342cf881a11ba152c9f7054a1e6a0f6c08303da1d2c39c863329bd0a8e2bf948a83db35ec6a8837706e607b46d4838d054634641688d14854735ec29782a304da0f448dc8e211a660b3c70841ed86ea0ddc6dc838d1a860c446bd82a306ea1d2c0f6873906ee0de41b9808315ae09b412694e3083248244798baf04422f6a6a1cd1905be350a1c6c52f071a0a8a7f2c5e10fb135ee05286cd1af53f46a69922c92131c3438789089f7f16ac9384fb38426182430a94151d593e5e3b7939e9f1b1db41c3827f1395302e45f843496130dbc33d94d4960b1bec64a4acf89865a8a3c5d60f11f51386270878a892f459c8d486fd234d11fe6058b0486b72c241ad8ace860b149c20d4107860a041c24b847f232d343e6868d0f13b212548cf4d418af6350256bc15b24152abe557900b15ad1e5e077802d0f2e1e8403ad50900e93dd619989d6889f0e442274f69881a41ea7acd297273a0f620e6c7dd0fde07327a6d3291c093d262b88716996f1cf4a6d95e11d3911be23792050022004c65b4d778106265a013c14312c2009a232c56f08c926163668984941335dc50449ef8bd627ba604c215181136961ba8da48783082ca3a401d803a0f024cbc6cd132d1e763a1879c80fb04f403e4a9980c62a62274c1d509d11a462e786908517018c14541ff83fe020c9f84f4384024c224aac95520813bee2c791e09d1f48849764e65802a3d0a464c5b31191392610a923a92a303ac4a84dbb802a4142306c0150c19354e1ba8e48927336ec6a944658aea1192013c02712710f0600783c09c033d347a4456d8ada49fa6e4c58f254136ce65c943107e64a2c2ea8e169b6314d41fb8de09b5f0dbc3a9867b0e5d33d600a820119e92b0674786aa93d3012c8f1496d9d2659ea41bc9e916c60d8c5604197832e50947c181911fbd1ebe365877305391b6e3b791fc839738040e546818d021d8c3ac8c948d0330a43aa8c2c8bb70a6459f4559a5460a72182c107232504a696a8d650be5002e1d2881d0f5e0ecc005812886030c0477d8305200615642ed9028860340ac18290030b0a0c048148629007e591c38a8a03048e17847d98fe51f7e017c13f86da8bb7591c11e82451f66176c7f24559860a486480143058d020c141808efb079a402402985590de51a0618283011df625b41828301106d14ee018821d11961f1c220920e860b1a047b49029060a3bec2c083cf01064024811902b1a82404420781bf04d614ec7df450d881e1434a0092049abf2474286928c8a7716046a090110c5214ec918888f1042) (ReplayFast.packedGroup 6 0x2be20edcf5d047e3d9a013c1db004d27fe0ed89fe857b076c15e47f183b61fc2132c1db04c91a760ed869c8e37076c38d4a0183b628024efc1db13bd02f60ed80bc92fb076c4be4a8183b62a5a4dcc1db137124060ed890094c3076c54144b583b612d22cdc1db0b351a560ed869492e3076c4b8472383b61c8a1a5c1db0695288e0ed91809427076c6c14a0983b651b2502c1db2449280e0ed92c093ef076c71440fd83b603f24eec1db13b927b60ed924c93cb076ca24456b83b615aa04ec1db01390cde0ed8336939b076c5ff44cb83b6132a48cc1db123127260ed8dec938b076c6c249bb83b6284a4c5c1db1c91261e0ed8eaa8803076c200497b83b649e24bbc1db1df525ae0ed8d9692cf076c89b496183b637222f6c1db0bd9045e0ed81168bd3076c2f4495f83b634ea4aec1db196925660ed917c92af076c90a494983b637fa4a2c1db190924fe0ed8d7e925b076c502491583b6262a000c1db000121360ed884c91f3076c47c48f383b625ea476c1db12ed0d060ed8340919b076c4b548af83b6259a44bc1db12c1222e0ed895e9113076c4ae485183b6363a422c1db12b120f60ed8844906b076c4ab480b83b625223f3c1db12891e360ed893e8ea7076c496461783b6185a02ec1db00b91d3e0ed88ae8e9b076c466457783b615da3a5c1db11151d1e0ed874e821f076c087473983b61d320f8c1db03e11c9614095e68e170a1cb4345c9852a4e8a146c1db051a1722384d6b90a4d1b360ed821524b913f629384111da9125627e942d122a374c668427d892a09f2363c1db12fa09a2345d41f266d19de00892008cd7010c8f342afa6960cac34587712dca1b1c41a82af11b518b60ed8a012c41168e0ab85a30c5a076c36088cd209a1b9c0ed81130f3a28248268d0701f918b62d186c10c5a056413581130f3a19ac4f7929f2641168e089879d0b46020c33b862d19fe076c3178ee7128919de0418631071207ac9fb829c8b47168c1c4832e8cd7076c31789c88c5b076c12c82832099168e3398a090c5e07aa0fbc1f503ee16860418a608a9b076c100854c8af3076c8bf454f885a24ba297ca9319b2110c66a43bba3864f12155c0151f3500a61568029065d0a96246848f060106163fe8bec820b08042a241019cc6479a002c1011fe607a47f38005030a3fac08285ab0b220f4c1e68fef1fd2108c07282a508263fc42a182ab28365b2499742ab802a32749668ddb13a22c0c27f8cae854b04047f981e91fce00140c281051fea3fac1e98eed01ca0f347f484230b0e020c5b2826b048a3ee47e994dd0bfa4ed4903891d111a380a0c2c1011fe607a47f380050b2246ba082c1011fe607a47f380051fea161c7d283d31dda3a341e68fe904d63ee42f0853b128d00160808ff303d23f9c7b0800507a63bb2002c1011fe607a47f38005079a3fa2002c0ef1fea0014ab682451fa601bc746803703d23f9c0808ff30b2206147dc8105138a3faa082c5ab020a4c520c2c053072203bc7fa80052ada09147e9806f1d1a00dc2f092d925ae0a94198826f1bc63f0a082c1db0b5609fc97694e30d260bec3758e75128a49da002c06f1fea00dc0f48fe702023fcc2c885870f8e1f343f3879f01de533492092af000a3fac0048fb924a23a3436885ab04fe4c5497694e30c6a0b9c17d833105563f0a080c1051dda32242dc810523fe3fd431485870f961f2491187812462386c20b8100820b07a47f38ff50776061420684131fd63d8491a888d240e0f3c0829506830b06147f881e91fce3fbc2a183cf1fd23fd431483bb2936386c7b08889081e20f44c38fea830b076c7f881e91fce3fbc2a183cf1fea18a402285b901060054123823f1fa63e9402f92a7271e376c29783010a9e27046df818513fe0a1454c9687053a239c70c454f83b622e447d8b2519a6339c27f84c119de33dc3728c848a5f194c37d84890e32335a1ddc1e91fce0f3c7f78ff50c5207a47f380450b0e3fa42cc83bb0b861a7c273d1e906010eee7fa86290b0e221c91183bb24623ee21ddc1e91fce01141dd823f1f4a09fc251ce7327410eee7fa949b04d63d820f4cff509463fcc2738f610546205c911853d1f7220543c0862903d23bb41dd805f0b0a591c2fd8555048e09fc2ab86f51fa649eca5285c30aba15a417d86990cd639d2273c4a31fe63fd431485852796205c911923104d63ee226dc5851cb22262251c1e91dda128c1e88fe889470ec47fa81e91dda0eec02f92431f72178401f87d92452188c37a84a326c2381c50544a383d23bb41dd85ab26720cac4288fd28807161420143bb9f4a3fd426d8fa509463fa42d080590a5e204c40f83bb093e16f47f58fef121a3fb42368e750c862a7c46d94071a22139c511452f807e4ac47fa44a39f4a3fd425184db9fe613663148a02894707a41e88eec884b005429a82690dd630620f4c1e900de47fcb2343e583b63a8213ec493060107a60379647048a3a347e9839f0b5607a493b8c4d07ad07a62d58e7505f654ac119801b1b3a0a5414389db0d824cba09bc591240904162118fe882033e947f483a11f71035e143939c81534e6402a40a78152029c975405581ae0a4402a40d781ae0154b5c9387272a04045898b1115c22c543a9844103f62bfc9c796d51c3a13d45858b0d0cf204141c28325156d041658a86d515c2))) (q (ReplayFast.packedGroup 6 0x282a0b6c16d10451ac626287408cab25fc29645c78d6a25745d6451d81de161ca2792510f9a0024a79433b8e1a1c3c39c40eb8a3a0cec32a8ab301d62bcc33c829b143a330456e86b115ee171c21f8aef0c26115c0fe87910b7223ec57e46b1a732147232ac51d01d62bcc19d84c3196914760758af30676195419d86991566406457c85c701d62bcc33c8dd7115a203c28e8add0d622be42e3833b01d62bcc33c8699156640646eb88ad101e147414b8adc8a3b171c28e878e8cab130457845c78b8e2be432a8a8315b9171e2e38655998e0cea2e3c29915b903ae66080ea86770cec2e3865515f1171e2e38aef11de2bea2e3c29b143a10fc19dcafb2d722bda075cadd010628740a1833b156603ac577853110fe2bdc57d85c715e1330614c8af91507020c358ca1d25464bca1c2c20b065a3acc6d5433b95660e14188832515f60cec6604385810628740fd814301d62bbc298887f28622a0c57b8afb0cea0e1440488a70886150c57c86b10b72385a663c3251565330657c96b901064bcc50e4a838ec61d9465a8af881d710840758a83087e32d69cc8af6899b07542664caf9c464f4c64184bf191d326e7178c9a994734c491a4c9bad3e44c264cd037047e42e2642c285022d31d644b826c9887082c0a08dc6981322648f894dc97b713bc90888910af926169b4804b0c8a479c2908cde92bf257c3fd41ab835626125a5c2331d1e37ea553c17103a52a8e00a8d8a8197011c06549978062594a4bfd1d70a4d24ce499897f154613ec55347a59b46551a31fc6410c7e1f9a371c76700da4d02304c5ed15620d745a545ed86c6421228fc69b00b50bf6913900483c70084156826882ef106c90241458c8a078c15b82bb028a05dc00d80212ae208044d181b70e1e1c34abd820102c21c8c144829d0c2603a20f1c17b27d2147c2c98645042e17b408982fd1cd60804a0c80990502185c0f142fd8bda044c8e8817b27d2147c2c9858f02ae056417e812d13160f6a2f6c17b27d209ac5f1451f80da5192233c0150c110f268f4801329ad080e13784670cb101b606d806d04060f2431d441d981209b21e4c20300da0054333826d040204ac09683c90f4e4f9413181a704c90f26036804d0cca199c6cd420380da1994333820303624f940268d9a840701b4101822f802a429a101c06d010b03e4064899680db1afc35b876724ea0054041806d018602dc0648f0904d615942f68bef0406021400b870d257e1e945ed406d8402020c35b8d7500da2fbc3a786c704d901b66ba80d90402020c35b876724ea005433286670a3e196414a87390aee1c3437181bb239206e40ac87a502f208bc036936f0792107448e47a582a21e92006c00d1b5d2c260068b08958300345604c13801a4b6a603c00d2b7d2ffe00694a08f6300343d841d3801a074a3ccc00d0f311cbe006872e90fb003443e4875801a21d25f6c04523d12f863a583e497b728542a64bc3895a3daa5e0c12d0a992efe99c8df0977b245411b4bbb828215324ecd12d059a42da13ec9d91a1a343c13e901c977317046a548ff801a04e41b7886f10d6213c3cc959f11fd2ede0a8815713092ec617d8e6e975f0d2c73a4bad8b1e222429a4b898416525a055c03101552c4e01492988203191408041ad835a479a54bc57b23dd032e065815102ae225a524c0f90e5502f60d781a900ba02f24cbc9970557030c15549bb949e2f7c2218be09297364c143874c913f1d2c3c9ca970cd9156e00293bf22c9156615a8793056d144e5299248855f4dc411c408f801e0064a21407d8402005499388dc80534e6410080151492030c05b8565005204ac0d88985044e227c7a7402981064e642ac851f2732376c58993951712292405b80c3002a080446e82ab062213d4047829100520f441e98d6f261e07ac39987311de651cc28940299492005406180b70aca376c4dd851f0512080446e807f005606a404780290ee2036c157855b150100a603e93950a3e16540478a49002a030c05b85651bb626ec073928d17120a14148820111ba01fc01582ab062213d41978d890b5a00a472885138f8a252a03ec08f14924e5400a80c3016e15946ed89bb01ce4a3428f8b89050a0a4410088dd00fe00ac0d482ab17da144c90f83cf08d235bc03e8029180e1f147ca4b8984d629261008a49264e393a524c20101064e64136812b025a4e3c0d385590e430054113825b1491144e2899395076e1c84399930e96672f8c0bc8e4e962734143364b0b891e11d480b494b98ea31f4611919912952bfe00a812d029e1532524c56503e111be23796b9177a2bfc5df80830886292257fd399177a11bc0418a4911de10fc5db49a98bb209c44d4446f961611bc5858aff27322ef257fcbb115fe020c9b5880d10e22ccc52481fb16162f04233843f176e184c6d98bb90cf2130c567879109ea16e431988fb28762f0c27c8bba95ff2c2c57f846e96172c2c7a74aff95fe2f02585d2a3177e020c524844317792c0e4ef87fe95ff0c945994ae19a523362561ca2115fe10fc5874aa99552335254bc0dd0ed20f922dbc587270a087223ed3e50b6e3d22083c47d020e405418049db9ae2276a23ec10723260c0423e9012938f184c4e34339952e0ce255bce311c1241ba54fc23b048e421a54bc23b048e3dba34bc6970e712a0e50e8aef0882) (q (ReplayFast.packedGroup 6 0x385ca2687450f3e450c7158dc48f63020c50f92fb125d1e7e001879b857e430a3c9c3f31db51e3e7bb83d31f1609b48dc8d031ed91e1e03a86c88eff001416b96188d8f058c00a863b008227c232cc06b2a5516de6ce932e8a7f1ec43f0827a89c73a4c12283111d2214fc15f84e31e2514fe12282d91e81147e0dd8edd01d5138e2d5858f002a191429a878f0ce219bc2f58905283d100e6ec878729610f9e0a094c08723082c6218df323450cce14893dc85ab01fc04089be85a7524c834425383fe243c57342158cda198418041e38e661cec3a19473115d06b616a82d3060102be00a86590a3d00b668493548007000c0f19120800702bc874826b213244943809005111a480c01680030076095c0048331066642d4ab88da0805b02bc1359099224a00b479381ad07a6178487485b72d520b741628009216a50d433541e3835a02bc3bf921c835b02bc1359099224a178487490f7007e06b2057c08321d20e441298623015e44942c38f81006e0f9c129829504da08540168f270efe017c9d094a50ace15a46fa81e30e0e0aea1f3d123209e5aa48b8841684a702bc13690e91f0200dc0168f270efe0e441f396a904a60f3c96743e7842a017c13f829d274252942b3820b028237d41c58ed70d8d0e460168f2700860a3616e800884a7448c8929515220502be0168f27015e0f4c87b40afa24a02bc311825304d6426401f8fe484a73e04892858521d209b4a4582df058a205c89390b524460f9c2aa40af805a3c9c3bf83d1220644941cf8083002a4f2c4098817103e488c057829125464e8c82785bd1b4e4434210891d04a6107c1368da120ce27bc2f8890126c2191436642538b0a09ac208909921d21efc89040afa796205c911881324064494041829d04de02bc135909921d2178412940af805a3c9c1e88083053a51c4137839f224a3e047698403213227bc050860109c6227c6d0402d805a449413590990bc202bc87b90e9006200b40d6d229058a0b7438090b50012574c89040af835a448c03780ae805b06b4891806f015e44947c0802d21ee4ac43cb881c835b44942dc806f07be1dfc31e8c891f021f2c91192350f2502be874922b015e449413590990bc243a40248f27006252dc89087010b6e39c42d58a99058a0b7485a81ad001102be79380af079a440c02983911f0236848928f2700621dfc28e8e71265e1ad429f9099051a1b343228fbe8a7f03bc96b92d90f3609bc19880ff2ade3efa057c0af1f0244942c383cd2206188c793877f04d6426429f8793a35e443229fd233011a14fc44640afa24a02bc8868f27005a188c07785871d9902be14d8f270efe03bc2ec80af146a39c40ee800f026d02be8928f2701de188c20680af22411e3e2d5821312ee1e4a0d5c1ab04d91dee2758eb5037d047608e95ae8c9b0ad432682b88e832ebc50546399f9238ec816463587121dea2fbcc950886324229ec2dd05be0c02227c7352411109e213956c888b0b6469e41979a564f6c0cb43eba8e244d2151c2cb0601090e12e829c832f290c537831914a903c620c80ea81572bfc082407b81e248c2019c5871d4d00260198fd5001201d61e98162801300cc7ea80090b26282a004c0751ebe00cc7ea94a900663f547f080751ebe103c209800880eb01ec7f080751dd63f8c0198fd5079e3f5c0cb87411fba10346a08fd880f701d4775803307a63f5203acfe301563f640198fd500f63f842c880ef005a029400a8fd304da17c412187cd0f2a1e7c03a42438f1e0b7c1628fa306023f042d58a4a81573f8c03d8fe101de00b40198fd5242e108c1e68fd680f701ec077802d049227f41218fd71f464a5c6268293148101ee3148fe280673f8c03d8623073e18a42c28fe105463bac019889b103a1f3c05580151fa6282c1628fa30b1e3f0499786450d9a1ad435d88d71f6e47d44ae826f09b63f62151c07b0c523f84311839f2796204c40f82a31f460fac7db826b14160f447eb85bd1b4e3f6421080a10c0227bc271889e87d74f2c40b92231026207c03d86291fc200542c286230bc2282c80286f507a24d847eb86b50d7616f42278fd90c6a257446b42a3807e005402f870b0b564e8c921826f1f6e136c5058fd924be1aec2e3407b85463edc03d826b1ebd0a8e01f8fe51fc501ee1518eeb00f63edc043863880f70a8c77580ef00f63f8470593cb1f4620747e985ab0f420b1416f89e11f820c045078fd885473f8c2c2807b1fc200e4052839f05463e8ca4587d91026155c2ef85e1103e3f647db83d11fba3f5c02c83b9121a10842528fda87cf19142c786f50d9a3712151cfe300be4e8c921826f08063eda03dc039073e15fc1518815102e1e04911807b1fc614f41f38fb71fa648bc3ec85550602155c37a85c30d3209fc70c93a080f73bac124857f01de01ea1f3cfd509b23e8a0cbcfe31fbe065c775863d1ebe09ac7db8fd3006209242f087010b6d065e7f18fdf0b7218a43a083cf00123f747eb840f0a860f9c385938f0bea3f7c7f18fd3032e1c0459288fb16510f9e7af8d591f4500267ef8fe31fb210542ef80091fae0f3c1f38eeb006209242db43e78e023f4a004c6290bbe15ec21183e7104621cc00483eb1fba208441543e78bbe20e44169223088a0f9c27c85f68f2356cc6fb4741808a139e3a084e68f1f161c05547418ca6) (ReplayFast.packedGroup 6 0x84c2b482370ade19146fa4297890a2e8c14b8b9b05e6020c014829914862afc5cf81f50eaa0da45c3866d2b42049c73f830103a22d445cb9537178a09ac335899e890b0bcc14b8b9b04222dba179c297173600a424282971736503c1794485852e4e645cd42978a0615042f98d1d17462afc5b7829716c20bcc4cc8485172d0a5e14b8a4308860a645cf45f38be62bbc5cf45f38a062afc5c3850505322d842a085f316dd202e30682d5258d140e4ce8ba30a82020c6e08b9f16de0a645b08b870a06202c49e499d933a150414a8b9f052637024cec08304022bc414e876913392bc63b6899d979e2dba49ed399170e2e6c281899c901717cc1b28ba28be72e6c57887690536290c49e843f16fa47cc30992b90e2e4c944058521175a2afc1f983590be609845a84af19736267698c829b14862e6c21f8b7d127a36cc3a2499982e21d9414d8a4303fa0d9c3969319133a12445c3448597360a6c521848517460d9c98c843f16fa184c1f88433077a1d12242c29b1486145437289c7087e2df2179caf1173e2e8c5b08abf06ce020c521939b101a201c5b787bb100622049c78af309ea2e1c5cb9639133212141794af39c3a11045be4af1973e2e6c577c4430106290a56ed4690536051405f4ab3a732287414c8f4b0006287455983cd079e313414d8caf1e0e0ef47e44ab3853610e42c883d3251d176e94d92bc88730f741e78015143a10e45b7902d16d63f243d592bd2572502c5b481d903ce03843bb87690986058433e8b7088730f3c50e84391c2e513465785da950b441c34f910a8bb7287470b80030bb61c2c31987771e95176e0018a1d2426176a21cc91d079e51c414e804500fe2a1438593a101ca08c421c85b301362f0c6214a85879e005450e8a8503ce1ecc25b8caf12052a16a38829d041610e439a838a8253090c0944a83a6d2058a50eca8515064da42c98a1d02c52a16541936900e92a0e3c3804b026e1b2252ac32f041a516a2a8c55101d5292ea208a7c943b0f3c25e472b8e762f843d644e7941e3742049c39101260b7402a409381f258841c880410c5a024c048883509cd0e4607c96210122024c41a862d07221caa507c003091e0022395c3c705ae07a480043c780120b74877439181f258840488093106a0254316872b014a283cb3c800900760b7417180eb21ca4244878877f21c20fb41c89229078e1f62507c0f92c420244049883513fb0b5c1688004878f07dc3aa83c683d30b5c16881e893c34cb43478eca8ba7174c13645eb8bd617bc3a649d99aae474497f49afabce27124cac5cf1d51192632487e6931b4fe40814981991634fc8008491231125fe3178bac92c710c400a88890aee19c2490c63708ee128422e4901802a302a3d7c3f30f4e1eba04fc8bf0056027c90448d78aba15a43438d9a915b190c6be489f8106080c5f748838b2619142334873888a276241cd39d2cce18ca04fc09f03e120b601494b29057185430995948e5b1d64396899490474e5490248218dae0a841af8342902b05bca2945afa52e16bc21c416b85f605aa3f8c4331816044c83b47bf83b25c323cfc9af111d15664c28100816f3b6c21a86430c8a048202ac0b700aa0cac022801502b2056c03f87bf0f3e036c6ed81850826156473a479f80fe011400a80830f7e2804015815b02a60154b5c83cf07a627340df826b0756104c3cf8e2b0ede18cc5298b4119c21ec624a90a28f3f05640028c1502b65ae41958083053a38e43cf82850f611e7e00a90a30f3e1fb43b388b908f91e7e3cf968a8f7f015460a807f02b6054c0ac96b9079e020c1e98045002a04143f8829d0f7e0c2c136802b04fe0a04121828310a2258c29391a122962a123f8c15b02a60cac1e9876f11de3e5c03f8083002a09b43198a530fe22fac04e83510e911fc616a96088f7f01fc0228159020a001402a8c1502b65ae41e78083002a0a74185826d28e200ac14087b18ea61ec23cfc48b125d128e2208ce6861723e4500826c82d701fc0ad8231050a27fc16a87f080ab01540ac816b0b26519400a866d034615c4a0681bd008a056c03f8185079e054c4c086b323d2001418583cf07a6103c2098e2b117210cc3d8430b802a09b44be802b1ffa3064199827f266105ae03f8159079e020c1e9830b094605aa297c299065d128e3c58e751e2a156c4979471053a0e241938d572c1e23ca185ce7508a63c542ad8cd50a5e2aa42a18e3b18f610348a2416b82d639d470b944d1e2a156c22982990e8a24846c9888282d739d422988691e2a1d142ad892f124251c432e829d2d0a0c9c118405580fe05641e78083008a503c9899399254619b414e832f28e239d40148015053e3c5476b855b00aa2bc463e8c21131a300a05bc045016e503cb5c80290cda282c8ba812e816f01fc1e783d3008a05ac70b96dd016e164c337866d0c8a23ec7d9879e816f00545058155029e45d4015812f016e25f4136416b80fe0f3c04183d3008a00540b587bf094624741d58815281a068c33781bd260e3424322830a902b2e0454344a380fe0f3c041804528e2205425147bf9cae1efc8168815802a493ca38802b0aca0a7447a820b0cda45d40b0416b80fe0f3c04183d3008a1b2460a859323d20a74a3887bf0d92166c13f87330ece09b46cd8891017205ac98347bf9cae0e523cfce570b26)))) (q (q (ReplayFast.packedGroup 6 0x1fc00a85650ffe05821ddd3390b350a8e0008d0482d70c1ca52408b82de1b5c609405982d644cc02c808b211505ae9f6831102d646ac40a86c9048e0a5a0b5d1a500fe0f441e9918d231205ac2228f152ca905ae9e5881910b2010c8dc964721160c8c22293a325be12b414288ed2335016600a815302b2056c03f8081234a0c040b5918913020a8ca5880771026207c1dd91ab07a201648c68897121a00ac08f919a877708fc6e8416ba34a020c1e783d3231a46ac170823f02d61f1caae416b903e1f446d392570b7a2434a968421093e46448cd826f08e22c5c0f8408b82b200540b588fc80b30f4c1e8918d234a0164845815903de23f202cd189279620743d08813103e0e3c7cf803700b2369c2de890d084246448cd84a52156022c6ea812502b20c021b9c815069b1b2414b42e18b0e5992164c3ad08ca58a2160c6310eda020c155c26705390a2e5478dcb144109960898001025d090e1dd9030835b06b41604239a57203a2113c00111a1085e9cd8dbd2719082600090a683af096c63a41b9a5a253fc1e68e168357000411c41a5805206940648c26834f000415541a5800206ec01481a5005230fc0008be302fa0804a3d935b1836001496680551aba359cab789ad1d8906962908c2682f3044c3ce821682cb258c1e5415f850a4a5a0a5d13d20b237ac798411d898651f477a8ace811f005404740c3a6ce18fc9b040bd8522000410093271c9e030c03e80d502a6376c0d481f10532305405e814b000239d40af800104024c9c72780d500fa054c6ed80bd0186005403f802b035207c40648327053230540149259023a1c1402681eb02ca148a08ec1a90192030c1ea8595077a10b421883bf023a08220afc0d5064e000410093271c9e03246ed802901b2487490f85230abe057c0b2c2b711d209ac1b9415f800239d20a5c3270002020c00a94b7138203743b681450e1a0f5409083bd08622792096c083205904aeb3f82dd2d0504763b6811d04d64fa4540410d926a277206ac0010d8501f6000820102be01f406181d6800304340418015025604b406a88bf00020a6401480c9123904763b69274821b020c00a812b025a035445f8001053200a48e485cd021a0354000826d169215bc1008083002a04ac0f08099182a17bc2b3812d044e079c3a488bf26be4c2c1328015064e0e244f1869681ab0004148811d03be06ac00a812d023a1ff40bc81a7021a000406a83c128a2305413596091d724f3c2b7940d237a05641c48715029625ea08ec10d000203541e09451182a1d1c735866d23790356000810d025604b4100943504da0a4406a908d05c209a206ac56704660c9ca3787e880030434100801505160004a1a80d5023a09fc49e91cf02c90476100812d0256043400080d5023a06ac0ef814f0282476434a83dc823b0784113860b0ada24fa06ac0d502a20004095812d01064f7c16481aa81ab0564000812b025a080406a81e1044e3f4493240d582a205640868201002a07c45e081ab02f201ac13f8693279e1f9c1ee400181aa04ac0968201002a09b40d29353019235dc000811d026e0f5a08ec0d504da03246bb81a504020054095935300020f7206ac28b025604b401482010106005408e872104ba077c0d2817d0ffa0a5403f80d51bba106c48e41778e8a000a08ec26b04020a2c08694e3025a00a404192e70372473c2af856f048617bc08e8eb10dfe0d340ac80d502ee107c1778d44869b080414581b9025a33d403f92c685c31c844be8141127d0a2e0d3812b1b6e04b4100801504da1c841458915127e19f40a0897c8517020c0958db70402069c096826d0e420a740868029002a0a2c30782630bde19f42b28617000207c445f82e1069a2514a06434d8ade3b2c13685ef01060a7430794e3264a4b841a6905d0bd625d43c4895118363dc4a0b8e97218203bc2028f32869b239c4ba874485c30054095812d034e08046db826d0516098c2b281f1117e1c8470a428b810604ac6db8201034e04b41368721053a04345a483410e8e268c01180d91b7219b466f86852db905ee59e8002821b020c00a812b025a05ec1708747117e0434a1a828b04d9043606d8083069a1bac14e8add05c20cbc095812d02f605440ac94270052080428189db0cda00544ca810d0e8a2b2cb30410d8cda242cad0810c93b7492c4c59302869b0b84193834d040204b4095817b284e1bac14c89db069200a406d86e70cda05444c5873b0976020c00a8747117e24fc0ac934300ee04343a282c5139d04367a891a5021a42024edc327002a1d1c45f815906a24c142b095cb0712276a375c17b025604b410082272c7622dc4d186eb1c590b8609582e104da0d342f289ee93c327841864a0995260c8453249ef82564cb40f1921281ab04ac0968015117e03542a64815a9022c8c001462d86ba2052201c475080508163098aa28297052c94a40f981f218b20d6c1ad040917ce2ae85f288cb1a342324997807e265a359c5930d6527b631789ee89d70784275401d80360072415c29b1055267e02a90a922ad2676b8b94848ad715ac7b54999802a36c205ac0150169085e10b89ec927b05648504715a39e3d0a286c0490a1915fe2bf871491d72a7c475419f83ea067a183c141060d17ce2b491528a071a3c73244eb83aa2822242c3f101c90bce27584948427) (q (ReplayFast.packedGroup 6 0x17d4588802509f60ca2012ccd901064e1c49780ed19a617d4588802518822a440fa8211101a21c49a48acf059232e4662421199b217d4588802518824e1c1088cd281db17d4588802518824e1c6698083152207d427a8515199a05c449780ed19b2131c4068210898f21c44018acf198a0ef465c94ff07c2112c26b40ed81064e1c49785f516222a440128c4119a61d9427a8515199a05c41b581f5002a241422c836317d2331443083130272201407693fc8423214c06240258422334c3b68083125e305466c84c70e2e21749f286e5182250c466680251989131e0418a91052211bc06788f5064e2fa460a8cd90422334c497876d0a2a333444e8cc5077a50c42638cb90e860b3c39583d48beb14842fa43298652333230bc0830e3a24ba2fac00111750ca62fa807285930fcc1fa8015098633140a183bd05924acc194893907aa1cec2c787108c1700046ed45f58a82020c2fa83f1125d17d628a951d0dca020c548843f193e1c74a1d85f3915a238a2d7c139198903b607687988b2b1cb46664537853a4e74b3388fa89ef09f4039410580020412251c4c10945126e00089e88877040c02a442f937e0d4a1a5c34b1f990ffe50b8a3f0a0e291210ac6f504290dee318897e866b5ae449742f984b24a0a0fbc143035501ce0fb80731846020c14c903c83ef01cc9518c2280e7020c53a89b306f607ec17c8c7b0b2a352440287f900e64e64014820d18f20a74075844118ca187c073940f271e20b421b85f318fa13941fd81f7235a093412c93c7180501ce17c80830b2a0dec4d98c771a8a01cc22b8caf02865a3c1ff407380e606de27a81cb12260004100817d036d01ce041903d066a2f7417c8c7b010629d40fd85951a9220143ee8809114e2d9c4d9807318ca5bc414a846e80e70dec0398caf02860ffe1de937f29fe0cbc3d940738c260ffc039433585f2020c53a8595066a31e40418d450ed231dc63d8a7503f6352440488a713665a3c6578c7308ae32c427a865323e61c42202c0831a890be6b5c82f8870300047fd42f981063514477903c815701fc04080aa8557189c37b887c844f0834a4b40998132028421d41f7850a268c5de41cd847e3bf2031c23100c616ba0e2c0b9083502b63b980ac81f300544ca40f1838a03c40e692a3010600a49898d7701f21cd46f98b42839b010404185ab0052083468489cc81e307149518083053a03c412d80df26261cd4155828e81e303c40e292a301060a7400a81cd00be0a14040820d129107360e281f7039a00a407541f787a207149518083053a51c44de84070c020a3c9ae8704839b062c07881c52546020c14e83d1039a07dc3c790e321ca43bc202904483ef4a8cb5c8f4a839b4fe42ff40f187a207149518083053a51c400a83d300de16e41888ad72d7200a4040807f281e4e3c3a887050056101c07881f722ee30844ea821f038a4a8c56b87310e665ae400a9331023e3b5429541c5810624741e894712746020481681c5010640b411389bb123a0f44a3883810442005403785b904961f4c3f782f9039a10bca7f81430f664dfa217cc8114ee110c63f41cd810624741e894711cce020c0ac902d044e26ec48e83d128e20e0411093a328ce10bc0e68c8d098a40f2217cfad05ba41821c0cbb3176a110c5234227810624741e89471044e33fca3893a31952492c6578002844f020c113902c862f0e1c1a542f180022042113c08307a624741e8947123ea02040e2c91d28e20c4400a829d062a26ec0a0932d18861e1408993a88387103c21940c5844e2e840e28b5f03862e540628abd00522e645c280d506221984aa642278106031455e8029044e0a5c03697172059089e0628abd038a08040009327170a00a45cc81c3172a13dc262862106221b1a0e2c0c5017a2af20e1c083018a2af4014817d044e145c81640c5970a020c52081f5085e0a5c18b8b4f018a2e6428288c110da1edc17840c5862e2d3c0e28b8f085e0a5c33c8b850982062c951965d07020c44aac8141018a2e5493981232639031621792a3052e2d7c18b8b4f010629045c280c5174214240e18d2711790e06217829725462d7c3af818b062e59745a781c5171e19e45c284c1010629040fa83812b9a20345d08803018a22d45ca4317838a2e3c21782970cf22e142608083148207d432f831725462d7c1b1832127fd0c5e2178297170a197c09381c5171e13040418a4103ea062c5cc8d250a0a2304abf811d10de2d7c18b8847168e126c29b844b089a2e540c386f109de02ec29683f1087e2dea217cb85038a2e3cb5c8b99097e141460a85f4838b0714b5c8297010629040fa81c525462d7c2178ba1170a142432d860b172a04245b6460b86ce1d6436a81d110ca32b2217d40f038b020c52081f5170a2e6428281c5174210bc30582971a4a230432f957f10de2d7c453876d041614dc1c58b4706225442305cb99085e0e145c285050beb2d7c1b19318885f2e645c281430106131421741c59732050c04181c5085f0a5c43f8394838b2e14330812706d214140418a4103ea230498b84c510da1b4c0e287b7085e06822e6c0010be9166e66a8325170516565b3832518f515b65b98325194108b60078019045a1e0a1a2c3452899140e3578ef51181128e041878912a2128c65344a596322c9c25f8b1a88e326c450643c18102) (ReplayFast.packedGroup 6 0x4da41eb96b90002020c00a80d70a5a15dc47a829e81af4da496396b9010600544e894ad183a32a4816807313760c544b94069a6d20f5cb5c8001010600540238c151322533c14e8437042e307c034852d1a360f0ca5640c18bb217441498083032a0a2496382a10172305414e858f002a1ad410b800104d6011cb5c929912ee04bc37f88db0e7a035c30f81150972580c65b80c109fa4df43d842a18106005414985d10d760654144929b2d7217640008977053e082c47a8291140a236c9778958853f0a74141826c85135ae435a86bb0bb21744000801500fe0f4c0218155053e106420f85c71372277c1a0828907e2298214fc083002a065405c8c1512920a741448976852700540ca858f02c601fc1e980dd0ba2176435d86b501aa03c414983bb01ae256c2e38577082a15f43844293832a058c06e80d507a213346f98083182a1ad42ec85d1002a163c14e9471042e0a4c4b0828e852706542c789ed040619141aa81030efd085e33282030aed0726252892a836b4e64296412182424af20cac6bf01bb163c06e81a30cde50342ba837a82eb020c5434169924e10fc2cd40b18ada30ba044c08915063c7c79693cb102e488c0588edf04d63c7478682dd058a17840048f111e36574c79440b1807e022479693cb103a1e844099203102e16142c780b11e1a3c741628f110c8a1b3433740b1a4462f346ea92311cbe373c0fa87551cfe01ca044c58f1e5a02242d483cd1e3e05a420c8f1d1dbe5aac40b80390b0a02c478693150c8a0722044cf2d036a3c7c1d6800301123ca42a18f1d0e0205d400488bb091606545879387162905d67948f2d0b0e085c20781751e45085e78e810182020722044c1b51e3e3c84796840d296e3c8c76f80890846541c41887a11e3a52dc76f84a7001208464c281c9858a3c420dac39f07ad05f601b89e682eb09ac78e8f0d05ba1c047ba89d7001205ce7a98f1082d305cc208816882e73c8c78f93cb102e488c40992031e5a1634135920d1e3a3c341af92ca82d33ca478f8f2d02d2121c00141699e3e161479494b1102e488c78e87011cbe03ee1358f0c817f107c0394067817e03ec03340bf8ac202fc6e140fb81f636740ab8e7481f736742fe827f04da0a4c2d58a9901f6043c73a40fb912e07c438c899d1d7a39d2033c561017e1c642af939d0032006c13482bb04da019c7e8899d01062a72033c7ad0ac202fc9ce855f003209a4136960f00ce03ec2ea829c80cf16ac026829108c64e7497684cb0036019c1c3943e817f1584a8182c104d6020c37387192a0647146ab876b017e0a749e886e7069e031c312868a827300543ed874a82634a949984027841a009a079c139181e03cc66581750dbe009460a8c3f151e07ec1ab9379100a1fe41a1945502e503ce07986e3026103ce60a8c3f151e04e46078cd7061220143fc8ec30262080400080f302fa2f9c410945502d2332c0da851700e503ce0988139181e30545478c3f014a03cc5f3817d86560352079c001061220143fc880d0f5207ec410949f0392330c079806f076d04c65878025182a04e46078d8d187e325c40487f302de2a3c00a8441193a05f45f383130542578c17b8cc3026221fa0becc97100a1fe40be890519ad05f60b79429104205ce14f934b17cd04e65478c15187e005401280db161e0cd422c8073198604e42379471086e187c9c183bf07c20fcc665821719ae241449683ab0bae250417c413983f6036c587836326f220143ee88090fe620343b1836b0c0e033c45092b5043e09346548be7062604e4341944503a621d414f88e481db1bbc96a402586fa3364076802519b62b84336829106522c441b480ed041603141918173064e43c20b9c46f06522c441b4817d018a2fa40b982211822061c49f906882fb05f4012817d2dd603b20becccd065205f4293821106fb3054076421186522c4466d850106d22b84336916a82fb4a8c076c08315220ca458881f518820d8c062831f06fa20343dd880506d600541cd8cd3125e05f466d80ed199a13ec0b88025033e241422c87990b5e2fa2076c39b02fa336c0418329162231041b1892f19a601cc1b5871d090a4e249c18cc502d203b4108417d99a6020c5488329162207d46208363018a0c7c1be880d0dea05f466c8829098e33142618ccc8737020c5488329162207d46208363041a0e6c66d84d709f103b627a80ed004913e60399313271e1dc42878ae10b2913b6054807289af0ca458884f50a0e4e3c6694025804a01ca0bec32902fa2c42263ccd301062a441948b1103ea13ec0b884c7125d130e30b807287375014039432980e60324164c001166508463b28083152207f423780cf2a824c6440684c303a6336409c821082fb336c1b3850703161d5c0418a9100e615044978459198a05f4293938308de550440487f3018a12141cd821199522fa20bec3670eae020c54880730a8224bc0be8be926960a7c164880d100a08443fc8ccd28524e0460842c981065504548421186ce21c43dd9349033e158a0bec36706d6020c54880730a8224bc0fe8861293e04e44068c110f764e040cf8aa7199903b604180730a8224bc00a80ed19b613e42838ccd162205f465e93bd28760fc415184ed0e761cf44ab40ed810601cc2a0892f0c161d9c58884fb199a1b9430b83f10be65472012d38719a6))) (q (ReplayFast.packedGroup 6 0x235c1e59209048606fc332849502063cec8b491670c7a3e3a05dc0af02ae007c36496c903aa080443c8591002a17444fa804b093613bc24a91e710e502be0c480bb012a126c68f81590002012c19680af2696007cb64808307ba47640e285930d6e1af4422929902ca0efc50f8395087a087e1b19660838b02ec057934b031202540ac83dd23b20004196801f2d9241f4b6b81c52cc23c149b9890a838b1fb44e94189817602540ac804b015e4d2c00f8015032a16442e889f5031202ec1e6822683130004b648083143e0cd41ca8aab108a19842848d631ea906163a3810f0311025605d832d015e007cb648083002a023c04a83cf008a376c02a8e6728e2060c4df88b683072ff456a843d0886286204ac08f01760cb4057934b003e5b2404180150306061402481bf11ba071404a8e391239061600f808f292e4e9405d80af26965b240418015030a164c0ca86bd07ba476410f8e6723be2514444828f0bde14d41df891c843f007c00a83ad083604a446e4185815e39d20c1ce89070102ee0c180bb02c60114047801f07a600543648df3129207148f441838176058c022808f010600546f9894901aa06fc094c0a104d902ee06a804b0176020c09486c926d2060c00a807f11ae02bc9a589df1292358c00f92d5160627ac1e785932d920614a3887ae830b26bc1ca8a1f125e0a447298903163e10f423984ff12de446c5668cee83074a6c422412981aa0f4c94d8a0481770354025884525360f3c1e98d650866035400f96c90106305410f40af86f6020c70f80bb0b261914094960123464b749828021015e45e44a24129817619141f3816081771e1c70f801f065a496408380bb003e5b240418183125d02ee00f96c9010603cc012876124b2347c6cc80151c5a27742b4856101b627d40ff84950f462de42218a8d152a29945288a8b27821cb49cd836b0d06203c155401f817604a4195801f01b60adc2b0820113ba0dec90e8ada803f061405d801f02520cac1528271056e0ae408d93ef1ccd0a96b5c812901760cac5e341858176007c19440bb803e04a400a80bb054a198c0c242a58d6e1af42c9833b11121bfc4488534846b162c17041859cea5ae400f81290656020c0ac83dd23b2061482e8394830b04a4025800102ae060c4224063a8e2018a05dc01f2b1e061439e801f02520cb400a8593046a1034b5c82a505460aa44fc88910a4e02ec76a924508760aee94c92cc855309c444f42a5875a08d62c994b7030a1cd400f936d17da47a415192cd002208d4989852c846b09c497f841c830b005439a87430ae61cf4307859308024e6430a86110c26007c0c284bd2c9a47a20c2c015002e164c09489f9003e10341d68287046a01fc0ad937d030a4682143c0830002055c4e24235802a39a496682012575007e09486c10b221ae41e9832b002a17642e88235003e1d342bb857d050e006411b8e67051300840088288850f4c4c00a8523075a50e4293401f82520f342ec86c12626020c00f83ad279a0d3c094401f82520f4c11a93a5079a0fbc2ec86c1262616440ca86b90656020c00f820101b62774733873d28e2080c328891d0a2e233200fc591075e007a113d4711ccd007e09483d3046a4e941e683ef0bb21b049898195065a0c440418435044e11b41ca892f143e10f4059812711fa0c0473389ed050e160c330801f11be3ea2113c12907a608d496680150b22174492286c12626065411342358ba204a436093130b22065400a804b0002126c94c83af26fa089a094c12900d2356c09483d302c6164402583af258e1744b5c80d5002a126c4bb9245044f1fdc29341298d9204a42c98c15296e0e6c9a58d6511ce012c1d796b9044e020c94d83dd24124764a1742279aca04a4364859311ce012c1d780012d72020c1e78433043f287c21e836300a904a6364859325aa13340b1804517da0ebc094851513f213ca094cd650d92164c0b1866301aa01141d796b9010600542938c1504e2235c094853480d707bc10f936507ae313415d8249054a01ac360932f07122954033863480d708d40358af523b20aec12482a50ff609f439c82a909be089c1db832b0a4e019c99742bb88f23d1c77784911e8907be10f936503de4a4415d41ef843e07bc1ea42a5a13e0a9469744858ff63c5415d41ef890a0a940f79676890b3c0c0f7c1ef0575087e10f823d090a1fec24584a709325a02253c21f047a122c11f82e31ffe1fec24cc77d07a23c52245cf452cde4c7a242c2a508a511e61528498847708ec78544638cb651da227c10300090f0e32f8072877714b40e58f048737012c2ac4091822a491c97b402788262e2c0d8855d0a5a020c0d889a11d7a533c0489313004e113c1e54033831600ca1bec05f00d60f721bdc04b04c90d5697691b3282a4bda1a7c5d91ccd0d0e17d838707121ba2194c6631106549218cc35108750c2617d94a485f315243df854a85cb0b9439f42f785ae0afc7e742c18006002423c8491223d0aee3be82a513850a862d1826c853f19bca06864309690a4e4de82a68513096c4c742178c5e56e20b4cbe5063230e2058ca0902d202c206bd06120b211d482f406980d20372060c00321ce42b4870840321c501a635a86bb0bb217441498001002a06542c780c101e24da41eb806912ba171c39e842b2532100460f406980d2) (q (ReplayFast.packedGroup 6 0x92e2468f388473177c2c6803f071e54d41d482fd1ba218ac409865704960aac2cf87c0845f06547a08f3f045e17742f486230fb108be6c38f37090201ca0d8c08705b208ba019cf3f010e01a47a084870362021c0198f1d05420e0a0d8cf3f0092021c2c880691e8248142c38413081e3cec79a86fb241a224c43382e3000a126c79c93d91e6e150c2698824810f014c0d8808704d607a477040879e7e3cc402984d91e0206c413580871dc106c60298f0f03623cc401f8f3f0c523f920d8cf3f1e1e014c31485e1057e0a6c0d88e9107ba014c94882391e263b8404882cb000906c602985810c5217ec44a87cf03625574048800485370a6c7a042bf80a616042f085fb111e1e04b3084171e0107a62dc805503d2109c31e966104720f7214dc05505c60b34002837b1e2508e694b83a104de1ca478741e98b02015479f824918d106c62c08c89289e3b82048c04b0b26014c00a94b7235e0f7404885810002479c94c938f1caa07a411c8f35229a092464484950dea06c211cd235111a225442087cf19123ce479d8f371e2611cc6c041e9a2d2458c8a8915b0a8607a20d8c6290f961f24911878109c100ce79c84e300663cec2a181b100d23d0438c938f124500ce0258591006506c6025859104723cec019c877075e06c477080331e6908e679c8489045f01a47a041b1857e479c78941af848e08720d4c0691c2d051600a91f2809b0514034804c828b2c04026ce2b07be1da495c82950766013428a80b911f61844b0783b914a6385c020801507aa575c03088f108ca3afc1a7852f25ba4c2c0b2404d87be01341c8405d863e0c8414b404d876606a40d7876905360514042805d1402013414a823913fd05163b483b3035206c40d7829b009a0a6414a822f07720f643868145130e0fb670b933087b301343c543b99e121e2a1d9c71900d23a521cdc4950a4e3c1212ac6290aa615ec2fc42238106519a0f4c473123d02463218090810f0e7c052826d07420f62029c05300aa44f4092808721da00040f44087824a00041118f91024a062c0298055227a16341d98087214a121c56d8fcd22de191419e412584aa04940758005068f049c039433d82b627fc1a38966853b0a0412c896684ab088c0298043080205640a7815521da395c15f805f04da431c4be84ac824b014c02a913d0446106413680a12c8e0494021815921da395c15f805f095a431a092c05300aa44f4111803f0b1a107c20c83a5102621048b6826d0142020c00281e91f9a43b48b0848f07aa09546f78ac3125e188c67e81251d0a117c8ac4255885a0fc4b4a89fe8447014c02a913d007e0954111862322da1f642f0847884ab014c12a90c7057e0564876425580a60154020913d083a459c0d891e6844709ac0298055214a0f5414e90ed22da178412a805300aa44f40029161091e020c7e68073007e4ac44098a010082163400a8061252200ac832815b0152047c08b91590a9e453c26d83ed011a088c1128450853b014c02a81e922790956029805507dd014e8b68f3d04aa014cb30848b018a10048328587010614ec8a3829d081e0cf4216842b205a4a8c5a1429d8b0e014cb308f3d006208743e39207091603142009065229e232c22094dd08f1014e12a858709163cf40188083053a03141cd826b214a178410e87c72406481c0299251088253748a7840f037e1434816439b8a3a3e4214ec48b1d220e6c1dc826d010609fc14e83431f990ee61cd8e9104d600147e682e305f636748b794792abd0cf62078d5f037d09562c38f3d227a226cb238813102e5984901881f244610bc85285e125a6014c12a844106790956b308e9104aa451c1dc859707363f3424382fb2a0a45bc00d960084ab598474892910931014e02982550b6a451a217d13d1e7a161c44d842f1039122e79e862322da161c245913d1136207440b922324624294217c26b085d122e8b6858714a63cf4018848b094e0a548b68623010609ac7c880ef1d9a453c4318f6920ce585c5e291671d625c7c49944a7891645b43118f3d214a17844a3849987363f32245d16d14a63cf414a829909163e4413590a50bc2188c4a38e912cc2364c3b78bb089170a5424590ed093259841be882e89330294200448b814a138c200448785c6001223cc26b2149107620e916f02b20b64876441d883a010c0ac814f02aa43b472b805f057e431c8e89571095a1c1c63a441d9ba2121c8b0434d97020d32200d16d1f220fbc02a851d1e790fbeb23913c85fb0bf41d4439b9e7a5984748916d08020e6c1f79297074245bc13790a526d24b5c24d9253081e3e42200cf3d22da44f42009147000245b401892b1103a1074217c7971f21107602391b523ce458408a90c708064562200d297074209bc14290a525ae2edc7c843efacc23a441cd9291059a431a1cdc05507b90e0e1668f12869f0054020826b085d0216000808513350ca62ec8382864b3244638843f14fd0c7661d8a71087e317218dc31b02d305a418e832517a10b861cc8072857317647cb42a992124e82152c6d70e7d09c61b8853e844f4a6c26441c597062dcc21f8a38831328a459341658efe03ce168828c81db020c07940bb815e05540ab804b0402082c0ec81d5003e5b2404180150176164c8f3849b1a3e2f6c0b280ed06a10596034929926d2164c00a8d6507ba) (ReplayFast.packedGroup 6 0x23ec62682af035e0eac1d68aa3081a0fc4328813d092a3abc7828745052e1be432f919e835f23bc04f82990c264e9495e83cd055e313447d83bd02c60c449cc83bb0e8a37a207bcc4d0619027e04f87770ed21dd4477861300020fa40e180f70c26007404f87750ed2070c22481af11de1ddc1f480010e62072c09b82050bfe1bdc1328350840b3e3c0f48052838706bc477809f0eea1da43bb83e900021cc43998613003a08141d58111022a044c33685b106a2090c21d810301ce00cc0e1877d00a607a412495a11f25070e3368613243a070c39f9297092a4cc416141af91de027c3ba87690eee0fa400087310c2600740d78205022a044c977866d0b6213f491f89c701f212549ac8872835f23bc04f87750ed21ddc1f480010c2611240d780f781ee0de2224c0010a5906be04f87750ed21ddc000844912623e3c89d91690c6200e4b55858526b2014c40e90eb0f9e06ba224c00103950fa6000804700964bbc0e5852d0cda1f14498916a81832acc011409f8c2618cc03485d50b9e23bc00e8b010532077404f80010bb61d340118043029e0f4495e86ef0a9e044c08189e1167a030204fc6130c6617542e78179003a056447781dd052a0a640348b01262600040a8809f008e012c13692ef0a5e1a5c2f882610bde17fc36284490ade48246be83e8813f055c0a880012626184c31985d50b9e05e400e815911de077414c80691602027c3bf8111022a183429781030d2e4cc42b7873b07d20f343ab936c87d30f5c238842d07d216b4293826b017d176e1e983cd0bb51dfe087809e8efb175407c875707e60f3420c46478c8e1f9a0f2d6050c2a079475b477b98ba33ec6f38cea8ef31da49cf8838875307ec1d4447d917211f23b9c2c51f890c968df8de2802b0054a01408381060c9218ec0830639060e04181828313020c0c441c5810607123b5c01519f10a7e00a829e8243005409040b1810602c2032c08300c902b600a80ac866b020c19a43ff81060ffa29bc0830a6d0a2e041828a8ecb005471b4763802a1fc205bc015016d1d660418a4a8873020c21c4757802a1e4a04fc015013d1d3600a880a84a7020c12947498106565216ac01505a91cfe041877a8c73020c31c4737802a2c0a065c08301951cae00a87a48e53020ca2c4725802a4d4a390c01516951c7600a89a888fb005423e4209802a082238ac01517751c460418aa88dff020c392454d802a1532121c015048513f600a84fc88ab020c22a46f7802a26fa33ec0150cf91bbe00a8a58896b005425a46eb802a1faa02dc08300b516b600a85ac8dd3005483b46e3802a27d236fc083288d1b4e0418a6a8d9b020ca2046cb802a36b2363c083145515ae041856a887b020c21e40a3802a028a361c01516411b0600a8ed48d7f00544f546bb802a24f235cc08328411ad60418c208d37020c4e64447802a111a34bc0151a151a5600a93a88d0b020cb104683802a22fa25cc015097119fe04189c48caf020c5f54651802a470a0cbc083032d190e0418a9a8c7f00548ea463d802a491231ac0831ced18ae00a8e0e8a73020c29c462781063f22310c0831511185e04191768c2b020c52f460b8106249a2fec083155517e6041917a8be700546b845e98106287a2efc0151b3d171e00a8da28b5f020c49745a9802a3afa2cfc0831f95166e00a8cbe8b2b0054722458f802a27ca2c6c0151355162e00a89488b0700544e8457d802a33ca2bbc0150ddd15d600a8df4872b020c1ca4571802a27c22b6c0151209159604188848ac7020c4d045598106243a2a9c0831369153e00a87b2802f005400b41bf810606fa2a5c0152c51152600a857c8a7f020c3fa453b802a1f9229ac0150fb5145e00a87a68a1b00543bc45078106533a27fc0150d3513e60418d94837b00540de44f3802a15c2271c0150ac903a604180e88057005401544e1810628ea26dc0831459135e0418a3489a7020c51744cb8106285a263c0831465130e0418a5c894f020c52d44998106295a249c0831461123600a85348917020c5234481810628da23cc0831471117e0418a6488a3020c3c4442f810629b2215c08314e510760418a4e8803020c53c43ef810629f21ecc083147d0ee60418a448767020c52643af8106286a1d4c08314490e8e0418a668723020c537438f810629c21c1c08314fd0c860418a3c85ef020c53442d9aa6e125215fc0330492014a150cb77156a2dfc4928b5485370924898424ba22218a4889423b80d21b2a11cce0d00e5019e0348066845f3c1c034966d04763cba112c2f7196506c608a82f0810f00cc0d88005010e014c02a8581227e00fc24783a7103a1f3c112969729f508964c4822483630014019915b0362015489f822f2d2e1cda117c05507aa4a44112c2cb219106c6002808785ae43ba019c08700663cc401f8f3f03623c740ca8f41044a3cec24986fb05fa3c3c1668f130b46121a112c08703623c740ca8f41044a0e0c04381b11e3a06547a082e305420012112c08700663cc479f81b11e3a06547a0822f08223cd42ef858d007e0e3c1259535075237443158813102e480c9039223241a09ac79c86570dee197478787c1113253741d1867f044a3902117c0a509ea021c0198f311e7e06c478e81951e8200fc2dc8d17045e3cd41718005000203ac13581a11e1e1ee43de87d50472))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2a189c31304750d06a07823a86274e6435a42b7ad7208ea12ac23b273214c435a423b8b4208ec6134253813627fa11dcd4d013e1ae210fc5d92a49023e1068b13011d0776989844b08b5057600081ba827b0004100815d027e04f43924185875e2b9c21f844315be027c57441778e8a01744a641398cda1da409c815505e2043c41583e511f504e69cc8299281a194c09c80230b261acc0de863f167a08bc968817682734a640d18aa4821710f42f4845706b2094a036c0170fee1eb4702401780d2005c1968138802f005cb64818507f6042c00b866700da1d9c38b81dd1cda0f720eec3950bd2087c21e41858a1a061408581dd128a058a0eec10b0cce13cc1df83dc830b0fec00b806d0ece04e40ab832b11721c5c0ee86e70dca399c144823b01ce061211dc06d07f6005c05d810b0ece1c5c37286e11a3e4a6460f41dda53208c4133828513ed042e08581dd021619943338467113d060e0ad80ae8217005c333806d0ece01a409c894506561b9c0858055079e01148f4938708fa05140318c150305042e3b3806902720cac4a286e711e6056400b810b0a7638945c883991d0d04e63338665002e4f946cd40178cca199c09c8016840f5a2c247968283bb01a46b240178e1a1d9c11d806903ba00143b3810b0ada007c38686990dea0f5442691d9002e1774103925904aa123c1f1425580a609548b1420780a600144d6820704ab5a2c12a423b803e305403483d507be4d640aa88d90682353c7a741dd982a07720efc2b705ed0776332866703be119c0ee41df982a199c38687670e721a244a2895b021601b411d835706c610945698ac90626077a11dc70d128a01b408587670cce109439c868917f20b440efc003097e2b5428d85fe83ab07540ef81e102c20d04963410b8cce01b43b38c150476111c0858449084a3e62085c66704761d9c2238739182a1a1c3a5894512b61994036810b27c60592085c689119e000c34c838125fa4a6485690e70216438c69c92b923760092224c4250891111e332866708ce13fc19a442592b61ce46a982610a2d0fee33286670273119c09c88fa84771b9c60a806d04760a2e2248f9884773054036828b03fe08ec3fc880507f6009407693790886117a145c70d2d9108ee60a86e50dce1b3c0368425051608ea212cf9917ee30f422392611bf22f4a145c06d0e1a5b2437286e7032a109401280ed051611261ab836315a10a2e029828b0c5245a2145c4430515111e3169455161910960ca8a5287f714d4529423b8e761d9c11d411d8eba0472152c36105490fa6000863a878300042b84089832a02220ecc55f03b1032e00080ca877700045f1405980b23d6a1dbc5ab0e410ea627e852c8703044c4db4379804210921a8c5491331084e2b0821285675294a0942af8bee0e0a0ecc56f0ead037e1c0807100020abc00f83de80e307640ca802900020cbc159807f01020f441e9871506a21c147a780f1019251c406f807086a3027c1a79495052a016a1a7c40503de189a159c001055e07661008001065617640578e67011e2efc0ec83b703560acc60f41d98bb208040578195005200041e881d928e201ac19a430d80020aba161c0e71e9d07fe2ac81fe84a711fc25341ff83fe0ea412942b7889a0e8a13ec3bd12f5093e6918f9d0d41090e9f086a723521a8c8ce42058c7a149a101c45f088630fa031d1d900c507761018f4e80570f142d48a1100550766a38839481470ad445882b6805f028c0178de0839f1a4413581bf039e189c04983ba839f01241d580b908ca37820d7c09f0c4e255496841a98baa06a40d78023093606e20d7c07f07a20554a7f944d088e0f0439b82630bbd06a614a859d0baa058c26683d129fe513422381a9284e52bc0d6409f813e073c090c5d50b9e13cc3f380e180d21eb204fc1cf01c204840118195035e0a649cc809f11de01cc13e82af0a59073e070812107bd06be070812107be038404f81630baa23bc309801d03ba03840d7856f0baa0a6447786130d2e18c43c641af8baa027c9d2824281c30a6404f88ef0c2602040d785d50b920f4495e8e3b0d2a37cc07083f301f2070e19782b10d2d038604f81af07a24af46f981951602048404f81af07a24af46f981952732038429684f681c3027c0d783d1257a37cc71d85c927320f4495e80e10baa0a644778a1519ca148c1fd80f90c921a5a0d7ce172862184c47d808102420a649cc809f11de00740d780150d061b0c12784c90b1a0ff44ff852308d60b847a58002835f184c70b943111f6020409082992732027c477801d027a06bc0e1920903b205840e7813d03b205845298e17142a1514a2b826b2a1a51cc09841cf8c26294c70b88fb039e14b497784fd069e04c20e7c61311f6188c20a8204838706bc09e80211c2e50c430988fb0102048414c9399013e23bc00e81c3085a153432a81ce840b072c6578e60839f294c30988fb0c46073c342834f07e21254730874512d2418a0e7d2ef195e15420e1c12107a906be14a8121252e0f52090c09f0c26073c0d7808107a60f3c34a88fb1c2e0a5495e8df303860fc41028a99061215a49348120840b0f3c95e83ab12ca0a64477832f26620ab421d41c3813e06bc1e980810f564e6447791e9195e114a0d7c613003a027c0e78299273223bc0b192cd274a0c4495e83bd079a) (q (ReplayFast.packedGroup 6 0x1254278873f0936133207dd1291a824412044c6992586443c95482f280c72acc1e9801100c60f3c21c92a31e9e51c430b8101008a0f4c96185931046024a031c04502e500460088ab3079e1a6404483d30022385ca26808514a64e640018045081a01fc04f89830392018c3bc866d049e090c0c9849500121cdc35f4063810a4e640e4804507a60ce4729819300120a540aa867e802302241e7800307a600440318143096e0b3c21c85cd02860f3c25b82cf09761a343a1924b118e0f4c03f854b0e6e0fcc1fb85f11be60e5414780f280c70f3c34c83d3015e260c21c83cf28e201fc02283d3081a0fc41f983f5075617340798063274223845e18df31bc903ce7298f4f11ea1252008c3cf008a4e3c1a2840d059e31b4a078029271e4a8c039852b00220b02044c003079e02240798827262503ce0798593079e1a6414f8bed0b260f3c34c8045015e10dc9ea89010866493c0ec8f4f0e7a281c19940f38d32021409c80f300a902be25185ae8113000c1e98587150a093c96184232a3603ea003c039006a0f4c00383cf02da02bc125911122023df42c384270b3202242e18887244648c42aa90970dea09fc02a93a105be15a466f9114815f02bc04f83d31c2e54c414b808527320f3c00180450a721034388944d00fe190c09f87790cda344c67d8661225904fe388818914a6394c689931b0a261acc35f40af82da02bc0b5840d003e04fa0b5c5cd271e05d42f480bb066a049c00440af879e51c402283d31e9e4a8c05e820b11ea02bc14b8223081a0fc41fa8b0709c6394c0b0805f095a05aa0b6c04502da103c0b9ca49012e0f020b6c3cf000e0f4c8888587049644042cc85c3110e488c13592d3212d04fe5598c9318de0fba003c3d3000e01541e783e100060fa409f93991c2e38ec14c9531289a0624388864306c6316a09fc3e907c204fc60a820b25460e2c6808174827f0f847a7826d28e209642ff841b003e05d49c38ad8800f001c080c055079e000c13582dd001204fc6a09235047e42544469049011a480c8fd810104ad04fe13583cf07a6441c84d84230bce30244549053020309bc19886ba800f000c1e9810102323e1400391310d9204fc55980730126088c2488d91001104fe20991290a861bec2448cd5270e3372003c3d3020204647c28587000e4834a5b91290e02015208cc58702f9001e2c383d3111a225490387cf043a001c1e78423220d0406314879f246903ee1e9913119460f3c8854089a09608fc8884039806a0f4c1e79109000600e4889807f01120164364881506e623ac95380fb081a0b3c88e84a1190503ee001912b271e3b02044c07f079e4424001804507a631b4895938f0112150c47592a723d2103c7c38cf5014244749f58009154252ea050c4a11cf1022603f800322564e3c2a18b83154211cc39b911c807300d41e9800307c20f3c8848423007223ac02f92a701ca022400480a101f64474250861c81f7017c10984cd079e4a9c1e4846904f227e2050c003006a0f4c02c86c9102a12446504089879e017c953910900060f4c04486c9102a32ac250849b2239022600083d3225e0f3c884859927d619ac88e816b094209fc1da816d213900e61e7910908460f4c89783e10112028482a8619007209acab540a187a60dcc1e791090006017c95380e527d62dd4250911c81130f4c1b98593079e4424211912f00060f840228009016e00ec01c905500be4a9c5ba84a1223a11b411240398b02142c2de4035827e00cc14680391e3e00d405080fb1e5a0224795857b1e463ca4019870104d63c347ba817313ad03ee20d93690a3d0286019803500723c7c10680090096028420782df02023cba050c0351e5200e478f8f2d00661c0455993691e5e1c641c18b05055e4f5c3148f2b079a0be201ac0391e3e3cb409f94b701123b7c795857b0c5203ec00480350066064403d871f1e1a3c8c05085f1081a102450e80eb0a3219b207dc03300723c7c108813e80733cb41cf803903ce3ca401f80330e02046417e80fa8233095402381e71e520e7c23d8f25023204542f2812e83cf0e7c15b81e7027d0ade1cf803883cf3c7c0f3856304ab0024106c2dd0065079e0448f2b04d659e4740411983ce3bfc79584d91e3d00e601c811903cf01a409fcf2f05be00ca08cc6291e5500e676f8f1f0072161401981190aaa17ec91786f50aae3cbc0448f2b1a5a1a6433641199cf63c7a008c01127320464272813f299212f41ee855f13be20d4161840682334c4c3988011041a04fca6484bd00960f742b0807f02b20464360413fa7320f5407883d680234c4c39987310e6a1dc4008938f027e095441d920908da079c2a780e5129d0956039820d1326139421683fd09ba1d1c41a86eb0cda3d2c4bc413f80e64c4c3b8802901d608344c988270f8a049c180408f87be06543fd4011a6261dc43ba87350e6608344c98073027e00440478c1f0796056470c81ef0c2d00469898731079e004404783ca802315742b38569240a4db40088013259a101cace413fa6a20834909813f04aa0f3c7a782890dd504fe078893b027e4d5212ac07329fa15a470c8b3f023225e211dc23b005203ac1068b5304aa30949cc8c29068230b434082b7185619e42e080731f8e130441686a9114a22041528bf3030e0c4c1ac8003065e0b0c4d14359856e) (ReplayFast.packedGroup 6 0x4641e1830082330a54042815916d6004c74f83dc8183021414c823b00260c4422b958909ea027c2898082812f021414a8013018205649b483db252e242c26b8b6b087e025a060c00501d60a641b1823a812f004c04f83dd1d3e2d92009d3990bb2004c0428151000205642978097299218c4317809f0baa173c1eb81b509e605e494c87e715ea522204bc0132992025c00986310c5e02140ca809f080a0bbc44580f926161bb43f384b302b20f5a04bc0130c6218bc0428195013e101448c82ee8027025c318862f010a03ec06081370026046409e896b05324b34038887a827b02142ec80c1079a492c29741198182027c2028591012e18c43178085032a03ec083888b12e203e437692cd09e103060428195013e189c0358404812f02140ca83d3013e0d3a042c299012e385c0609399010a027c1948455080a000c040806f009a32bc8f192d0812f03049cc808503fe027c11d85b90bb2025c29c80030ebe352440488a703521d646338c7f0cf21aac16f8de7013e4e6420240fb813e03ea086c243052d04062d993a081fb094c00a40fb8036180413640f3a8d600ca04bc5d908a9024631180370012013469b82e32265013650780368037006c020804d013e02443b782b90bb218cc70b860f00fe15ccb6e8729140227044ff815b02a6153400a82d5030218ac34d843b0e121052048c091012e01343368a0a812f006c03f809f008205540a78897052a016c2c54091809a19b400d8159053200ea047c2ff01f9006e14c801a804f0c7493586c680374e6408080fb004e024407985cf0baa027c02683d7021a4b3400d808f0bc6071408c84150ed6025c74e84950c62183465d941c82331044102401b81e64e640808091013e013408c852709be04f460f801b0c8e4bda09ec101009a4e6404880f30232149c26f813d07ad046607d80f307ae009c04885d90b9e175404f8415012e163c08c813d89661f9a08cc097183e4d44236801b14f60fdc34b410d81e60f5c0808027012217642e7809f0a5e011c5db91b5050e4a4c08a921a8203032407dc027012203cc04f804d00e24e640db85070a5a189c49882951eb25072079c0910bb2173c2ea80270a5e01c40df80f3019609ac27c8507259a18bc31882950b3620e46dd88af266103ce048802700e206fc9cc80490b9e1754026841301e612542be82bb0b0503ce01380910bb201c49cc81ff079a14bc925809f0b720c4402680f31dca1e8c31a8e8b12a2197c28140f38826009c04885d927320f34297924b013e16e4188804d22be11444a880fb01e61dec66b40fb8122009c0ca916a81e71974330871081cb4e6404f862681230244a9280e5004e0a6452a804d061a03cc29681cb012224c48a240f381ca009c14c8a55061a4b34048804d14a60f7c1d591af243a09ac278849506a6040c8a240e5804e0a640238bb703c20994072832f019602e40ab8e17052a027c2b54091804e0134048866d01cb011c3b7829525720a1a048c04d0cda009c14c804d0ede0cac3198a532d723ab4966826b06a601f496e81032cc21fb41ef94b721e9009e194804d04d60a6401380e500464e645298209037e03ec209822702c64b1c1a980f303ca02441a640fb88aa38cc1c640f39d2238fc16c81e481cb008c318862f004e0a6414a826b0b222cf409e81bf0b36484c2d5874d076d009e011804902c6009c03480d184ca46f2013c3dd052a4a5c783802314a6058c0268003004e506c3a281f7013e073a04dc09b01d102ce0d28ae6815f02bc0ba403b9cea282c0a9815b00763c5432792a52c2a047c9718ed9079e1bc4044883f067a262c992935b0dfe10b49cc92ef276500ee73a8a0b00760c2c00a403b8a7a282c05982b12436056c2ad803b00524e647a7829d04da02a427c40b39416114c92c832f1c8e1a6429e800500aa156c01d8167274e150401e83a710aa133a044ced11e9d00ee73a8a0b007602cc01d855b14160224195914500da03940028e75003e059c06893a681cb39d4296852704e60fc42d740d18316036c46280ff056902ce03684f501664c3450a832b04020432059c4f5092a0cac6cc4089843e00ee2ad803b08a6114403dc9510886027c012403b88a6156c6618dfd000a39d49f68a0b05c64574250914900760f341e88659274e0b4c019403b8076161c66a845100a618a43528025013e0a6464e93510c160344b429069084e17149ba4065a36e02cc99a8c5b097e1314228844319d9017e1fb96148073026c0324037800e00440348e9921c1004601a8007002200dc01c805f04d900e60d38092806f43ec87e86290e4e411c55b8417084e221c7bc922304d64b4c8494011a1fa004455b80391ef200dc849805f87420f5201bc03721f618a439392d300f622349018dcf06ba438201cc05f008200e40aa80b907aa057c2c5403980120b748704011a1f643f439384271ef218a4135909325a617840cc888f277609bc3c090f3082e4a5c8234007806a00e4008800680c7093c08c92c28023000c0088063081e104c04480f3271e104c20783cf07a6040407d80c901c903ee064813e81e70f3c00183d301f6443a072c699015e260c21b80e501e504fe20983cf289a1ccc39d87170929040634c804510ae0eac05781432e1201fc2be40898022018c209840f079e000c1e9939914a60214026808901f6))) (q (ReplayFast.packedGroup 6 0x9e00983ad0756017c20680c10a4e00ac01795370106027c0e28eb70e8a009c02a803301de132c1ec8493268a131a042c019010900ae04d80c10026017c293840d0056210a04dc09b00320304058812503d20214013c0b100363e4c041805f09ea0064060809f038a0a5c4fd80271c6902c6041805f09ea030404f81e52c0a185422b87d68137004c00c80830182017c293840d00561d144218969010b015415f402b8182004c02f852707560eb400c8e17267606e4a2684610056098c246402f8032294c70b801b267600ba013c65b004d001e36880068107007c02fc013013e006c20d805f010a239c4418082810b19b402fc29500be004c1d682650032021470b93b1010a017c10f80190182026c0aa82b31e0e1fb4086409b8026017c1d680c1013e19fa04bc09f17aa065c21f8168810b017c0428012812316d448d948c80bf006470b85730032294c70b80c1013e017c18880b101220f3c2668107289a11b418c409180be0c440b1405f8036004c20d8091012e017c04f801907ba4d445298e1701820504966830f08da041c277839b0389025e1cf80190182027c037801100fe10ec14a82d5013627fa02fc09100be0f3c925405f8122053400c8e1707ba03dc048814d2646486c00c80130036106c1d58e17012e4cc402f8dcc812f006404b4091873e0064048806f0a5e0042050c29500b5024629781628033024406080a100264e6409085270036106c00c85d9013e14bc17f80828033028400c80f9002602449cc80c100361a743a78304810b0eb404f80848143006407c80910bb2173c2ea8013003615241fb87e708320eb41e683d30142054407088c90d95038600c80a10026006c07c83f709361062050c0130036006407c83f708320f4c1e683ad0baa173c2a487e706a202440ca93a5259a028412e826301c21a4c3b240e1823e39d200cc56f012217642e785d500321524318862f0be614ba050c54909de103431e40198ade024414c85d90baa027c050840b00320a549ce86310c5e1e3434b40a18122004c9cc85d90182006c20d8527028a14bc34787e68123030404f809107a6058c07080eb014215bc33b840a814317542338013012203840759399018203ec24a840d01420a642ec85cf0baa027c318874d03ca457c04880e101d64e64060849507c20f3414c80a101ca492c2ec809f016207fc1e981630246129432191b702e206743da885b11864e3467540fb80260244070840d1d75038604883cd05320284072924b02820a541e992c702c6004c1d693990b9e1754060801b083603ec293810501f203843a7410584ca505207dc63d0b8e15bc3c840a181220f4c9638163079a173c2ea80a1020a03ec2a481a90c8e1caa082c0a101220f4c01a8003079a4e642ec809f003606e4228895101de01a47bd8f891efa3dfc211847719390286009809107a600d40018163079a4e642ec809f0036103407580fb037211444a880ef1ef63dfc0508f8281f754fcb8a930a81d7004c048840d052a0f4c963929b02c60f341d685cf0baa1dac1fc83f7022a56cc1aa876481230a54009802300fe01a400d841f0832027c04d81d5106a06b400d8013004601a49cc8299013e106403f809b083e075441a8f6307a201bc31786310bb221a4728878d016203e42ee809081cb4e642ec809f1a8e065c21f831a8183006c164405b80b627fa041c01b0105021614a828681070a54833826c80e7005c7a64013810601cc04280c1002e2fb4359852f002603ec1ee88fb24a6220c0a440c180e60a6400d80c100aa0b2449840c18532004c03e80e512620afa039c0e5010a0a6403980130036188c060806f02b2056c0a9808100fe027c9cc8f63052a03ac13688f90cae00544ff88510ea60b5492a82e10bfe4e8429480872d0647ac37a90fe81d7030403f808100360412060c01307bd025e62683dc81074e64041829900265494186809f01d6025c060807300260f7c04295250a5e126c90d8cae81830d1c1804097802654941e185388107021414c807300260c4407d815902a6027c9cc8083079e385ca9286390b3e12ec29785390ebe1b340fd8c671a9231ac63f8809114e025c34f82e3201a108c80340978cf20c4418086ab012e108c73e823f05f641ca04bd18b047e0b2c250907500ee26248c74083813e0d3c042407380e65ae403981370106021414c823b06562f7c5b58013010a0c443318f970e3a180c5d98c9104420d947414083810a01cc195829904760c4426b8401083a4dac402809f05721f742158e3d091501ce042829904760c4400d939900e610040608085053208ec188939900e6025c2004073810a0c4414c823b013e4e6429c81fb1a92201c4408809114e006c0398083059204640754073810a0c4414c823b013e4e6429c813700e6004c70b944d078a4b440fd8d49100a1f743b48779273e04c4107824d0c9504de0428311053208ec00d845709ea057404bc23901d501ce9cc809f00e6559c63f4073810a0a6411d81fb062235249cc809f012e58740398083026e0d1c0754137a732025c042829904760c4407d801b272e2b7406088050ff2321ca998c0480e7021414c823b0622587432d807282330d9c1728072812f4e64042829904760c4400d8097040200049ad80c1180a0d5c00240c18002115c27a81ba812f025c07580c1191e) (q (ReplayFast.packedGroup 6 0x39c30f810f0d8506661c4831680cb4e3c032419394160e241c387408323277c00a41898aea08da0c1cfbd29ba403a0c0c679098256da0bed64510bd05be437884f09620ec421a8433019a1cf447f40958002080406a815d0192025406280df03de009206dc06d1dca036c60d408b8dae05bc1b6808b05da0bac0e995c481171b5c1b6887d01162004174942882ef013401a408b83ea022a088c02301a901e61ce885f0e06229c31486a880a308a4028807881bb143c46a40bf888230e203bcb0b203d01360268077078d0136026807700120b7402980691415013602686290049002e01e8585001501de03b806f006e01340aa81b1223a52c440988411ba2000402180030cd6211485d8dd91ae6442424f83d1134e23aa03bc06f006e01340aa8001008609941788845022201dc06e80bf02fa01a40bb417da962205c911866d0dea00e497f92f9287a0a2c8724177809a005c9a58c150022235c3d18d631cad02fe026806f006e0e7c05f40dd808600040aa806f006e013403f884500ee09940d8839f1aee05dc1c98415009a01bc01b839f00064ccc2a1811901da10b406e83d482ef000442280a9023205dc073802e80ef0bc407f804304ca06c4026806f006e52c440988410006591c0be911f00ee100c6b9910b093e0f444d38c9a82fb013403780372962204c4208003059a42cc31b892108ba42c424f83d1134e3262026c06f009a010c01b800308ea09940d890b3058a439a0afc36102bd05ee276811882071a640368103182a2b620bbc8f507161cc41d44175886e00ba032c0650231050e2f580fc8253050c072412580e2082203dc05f22e60e3a032c1210a1204c2008c0112d7201940368b9c80cb0314221806d0771004606a80c52d7204540088b5d0886131a008c1ff018a043422c801100c20d9c9bd880d00ca01ec044d383005d01ee1ec8367018a4dec40688030f76203c1b5875527262e4c0cf872d278214ccb1c84a90555019643880c51c96110c25f847880c3031455d8443099500e60348129081a0f7c0bd80610252005c20885150e1a1c3c01c8139111209b4ab994e3077a25ec0ba94e301021c1a01cc129002e1484208840d0a2a0224386870f04da099c148957305060964b6a8a1300f61c8c01c81c902ee019414591c680f74cb4188935900f62b540928ec5039201943a29689004901ee76281c908a2019403d417b825210341ea417585aa338a094c0690e1e05ec93a8129296e29241ef4129802e05ec272817d25fe1914337859327de1c3c38680690252060415483d50c8a50342038175077a25ec68389a500290606322866f0b260f7a0bec0170e1e1c34044817b24ea01a4094826d281a101c27283eb04d22d240ba827f05220cec44481bd0b260ef44bd89a307be056c657803882f7005ca068e1324de02241dd85248113146c28880170112503493740898a3614442e94007800e0222032c00700c905e600381828217001c08540bb800e02ea04ac007012905d60038292804b001c01240ed800e03b2078c00701e1031600380c4815f001c0574173800e0aba0b6c0070af105ae0038aae82bf001c23f415d800e0a8a0a8c00706ed053600385a48293001c6924147800e288a0a2c0071405050e00386de827f001c21e413d800e1ae209cc007054d04de00386168263001c2fe412d800e17e2091c0070b4d048600385e8823f001c0f54119800e16ba08ac007025904360038394820b001c47b40fd800e1c1207dc00704a103e60038b2a81ef001caff40eb800e088a072c00702e90386003932e8183001c26140b1800e10ba051c00715d102860038bd6813f001c62f409b800e316204bc00718a502160038ba88107001c6254063800e2ed202fc00718c100e6481860906e900be0038f4e80571db423e4027800e16da011c0071ccd006e17d80a28033240408a876280270b1403b4011800e031427084431719001e013871d0026009c14c8007003223ec008801b07da220c1ef401b804e0a6400c8769273e00aa009c02700321e2a003c0110032004c01382990ed223ec308939f1c2e1d3c2e58023075a0eac2468007167a04140b140078032009c47d80110046172c060801b0272001a00dc019004e0a643b4939f003600ae1be85368037006400980270022008c289840d11f6172c00d8f07052e018c40a4011803200bc015802700de004493388fb16821bd4311803f074a207440b87cf244653ec2aa88ea805f006401388fb0056172c5a0829905b500ae00c802711f62d0414c815b010201fc38e83ed0056009c00c80130ed21c74297939f013e006c20c83d500721c6a015c02700320a6447d8b410e3a0fb4441878a804f0a649cc80c10026006c013841f1a42006470b92d10832149c27283f90056027c1ef83d52bae01fc2f1855d0ad21b6c334802f0142004c00c83d50762006c20c83e1018207fc04f89790006182c38884511a9225444068833052a10a2017c0191c2e0c449098096805700ac10f80130036009c20f84190032385c060809f1a42149c0e2802f07f20f7c3fd808100fe4d645e1817a805f004c00d84190182107c29383f907ee006470b81af0e8900ae009801b004e107c20c80190182027c29384e50cda239c308832907be575c0a380fc804f020c33680830182017c293802b2a6e009c04289690161) (ReplayFast.packedGroup 6 0x2a611f8fa08147081c00240a188de00bc02683270142496473a40a18a7a156a04dce7524b21fea035c0690032013403a809b02b201ac237409b809a008c08f8069003200bc105809b274a2e244af846e81370134011811f005e082c193930525da01a400c838900ea30dc04d873d07ae11bc61a8b1d139241e204dc04d0046047c017820b064e4c140348019186a30dc03192a325da03f41c480bd00ea1c4c04d873907ae03d483c846e813700640a683d708622edc977404d805e0264026801d00d2047c513404d805e082c04d804d294a4b1c49f404d80ea02840518075009a3c1a051c323062a2e92050cc15005d026e01780998282082c0b09263060e022605e866a80f72ee45d540638916018c03d8443176501ee951802e80eb01d459c807b00522ab203dc07b00be01d49518b3880f701d459c940f16764e6c406880309b603145978441166214c470e8b35166e4d5c2374075833e136a021cc0d06b5007603a8c1500860074034802f00da01ec133898d12da004203ac01d0411010e0b1801d80d2175c00c83d101e20074021848502f5010e026804300fe05540a780890832225c03a40898086277c2568444803b0764a3880ad005d00661e98019003a012605d8162803b1644070806900320f341e9801d00964a6c6b0804900eb12b48de404987a600642c880e1042e4a6c07e863f023e01a4044820b0716471415e91bc803b01d400cc1950b220f4c00c801d182a085c9d28192803b012401793f9003901967b2810a803b0f340179471003206542c883d3003a038404b8975015e114a00ec3d3024a16442e896b9003e0484371817b024e113a00cc59100324a8c1bd80bb01c203f434b4019809209b42d1849b009601241e681950b2209b4970806528e2006437483eb003a0264017907b081a2f146ab867d092a274a032c49b079a1644024826d028612d405d80ae80930f340ca85910092026c0008b8b037e1c6400c826500ca274a04dc3cd032a09ac2c88e7525c6026c01194712d72046490e8106813706541e98e750b22038410b93a50332054204bd2a314a90256054845081130a24017408384d61c9432681e3045901ee02380d080f314fc95b405f8136017c03c807b012a009425f80890105025604d844300be026c04a83a3097e117a04ac07900f6022622c813e80bf01e4036809b01f601ec04a81ff011236d42a3886b10b604fc0c2805f08860e3c0ba82f680bf01ec09f8095030a026c07d81ff011236d42a3886b10b6017c0ba8096812b022404d807900f6062c09f8095071e1b4c22f811105ee1b5421b94712daa0f841d883a303be071c26a81c102f9027e06f80d4812b110c09e80950309022603d809b027e022409e409b80f604fc03d8079013601b462e409b80f201ec06d809f01361d5422c855901da39fc330812717f60744628823b07e2210a04fc07b0165019e03380e080f301ec03c813f017e02c404d809f03fa03dc05080a30646009426289070a0a197c437811d114e020c35683bd0cea5132050c0bf013e01ec04d813d004a02c40fe84c50bea017cac5886f114e04fc03c8323095e0604050968f010502fe03c80bf088604f41c885c101ba117c2628d4b0cbe0ebc35780c9114a22042fa838f0d6207cc000935b09321b5c1af833e81bb02fc2218391064601e205fc07b00f2316c191807b0166316c07b80790b8204fc01796d5189202fc6528202817f01ec09f823b2daa31249c18c510c3e228c0d3820280f7503c03d80b100be02fc04b86d5004a00a498980a30ea2065a05fc109047501ee11d940f00f201ec3aa80bf0a62387406e8029271e4c4cb5c84f50e6a05a40d28c55188e2b942e0865b0cf2130435488ab0f7621244a9844b0cda0c8c09383690006085424e81a102b203bc70041a5a71e13d4b5c802901ba02fc298807b0eaa01e40d28ae315d619e4260844d0b82196c1cb41a580f61b5403c823b017e14c470e80dd00525ae4989873502d21d540cbc1f502e2396a0bad38d07c205d20b4c75507460bdc1c883af0cf213040d385c10cb633c206ec0a9047502fe05f807b047601e406e8c31185e4e5456f87552d7230e42e086790982196c354938f1156143c40193571865037605f823b272a01ec03c860508820ebc22f80dd2d720e4206ec50907461d542e086790982196c3548c0711561264401935701ba0bda05fc1692d7202fc1c8416982d208ec0cb823b271e143c22082f6832f0424619416984764e5403d819715be06a40b481dd2c7105a65e8867b0d3201e40b485c100f61d5442f88a7034a1aaa0d4c19700f608ec9ca8adf0a0205c490d844b2656216c45984d1185e23c415293f317e9065e302807b04764e54220819710b622cca07845f0c6a118a0cbc23b272a0ebc03d86d500f2170434c87552c72112c90d83b3032e0dbc33d8b09158211dc22f407ba81e06a4627853100f506a6a07807b281e08ec03c8c452d72318c26086790b824e3c2878c5726261cd43a8802915da069c451865f0d51069e22684c11096216c25588c307620f8421941a58cb630ba035c06b141501e60d28b5d00522ac45a981a7034a2d74a078b6316ae196c0d48b5b018a1d6c263844116aa14c45ac867926ae130403c41a9834a04245ae41a7852e0694b5c8b5c834b131c0cfc44301890676133802e821f)))) (q (q (ReplayFast.packedGroup 6 0xe2401c800b007a0084029800501e201a41e882e3254639d422993a71e2a53fc8a4809520d204148ca4021806e082c193832d071200e4005803d02b2086410d802505ba14f40348fcd02563ebc0ed901f204e580427492590c8a4b748d183a70042405c19888132592207c7dd890d05020d24803805b086209f201ec32702b200dc0f780691f9a014c095925905ba01da005c03704160c9c19683890072056403f8081004a16e411f812b04da002c05182dd058a3eb40148475206a3eaa005c025006e05641058327065a0e2401c85b9052209b447c8015007a054c03f808100160b741628029013a40d496e874911a60d2460b873926ee0f52005c219006e16e40ac820b064e0cb41c480390256086c1d3881d004a0a4413688f9002a03fc01e824d009a0dc411f8153062201fc040969712865a2c002800b0596063c0c69039013a40d496e80cd0e92234c1a48277182e1ce43ef87e326ee19d43f981d325ea416c17a8057027500f629e84872d0900e60ac870b294a4c1c14281a30e8100de0128037033a099c08082b3064e4ec40448c42806f00dc105802500aa01141e7829104da00f416a825f09c600540f88749008223d46ab885d02b200e42c980b6808300641e78025006e4a8c148826d00aa00f412f801505aa082c02284e303e21d241648c1500820eac2c98173039603ac29684972cfa08fc37e907e8083098402a8379097a15a448b861b1c324f541f88ce90716023c339853c807b0064136824d25460b2460a94e307d6048c07281210756106c27a803d025201d4020813117b20302020c3690c4100f660a876d028e02d201bc055079e0094017826d04b2096c1408037062205640ad817928e202ac00a875329fe00f4a0780af00ca048201ec05f0c2a03e42208042806f017c037839f063e00da015c02b05ba0f8a015c773000900a60548fcc804b021c0378177008201fc0a980290192021c0378177140200540ac815b011601a4015805f005e00f402c8285010a1d4c7e68ec51c8e01ac9c7807b03920d8c3148005133e009203dc15902b6387c00b8d54807b00ac043806f02ee280400a815302b2056c03f808b007a00bc135928300d205dc03d855d0ac2024c1978d892bad024e017826b250601a470f8017012635acaeb40938192024a03dc0c900d201ec00b955f01273f340f6823f0206113c046c2cb207101ee940832e807b05e41d593e7281a070a015c08700de05dc0ac808b00d201041c48291064e529401e812b08260f3c20783ab005602dc0b6403d8522021c0378177064e529410c821b140200540ac815b011601a4135839f074a01ec3a98749084206cc01e407b843608641d2881724460a44043806f02ee0c9ca528389140200540a9815902b601fc045806904d601ec074814510a23f3411f8fb10afe48d42ee85e1081640ca03dc21b04320e941cf842107aa00f4208842d0272045c1a589c11d8a3ec437a8399058d00f640b92231026481c1cf803d05ba060c03d823f1a6901ee7dd807b2019022e043806f02ee28040ad8159002a00ec29e8e7505220154002811b010a016c9d382e308425a14834919507a24522014c093017a00a42a6802f01ce048a035c06b08223fe2043c087048e0b440294087862201a400e811f010e0a4404c8a26810f0c7c02f405980b228040ad8159002a0214810808705ba0b147e74085990a0c2202cc03305ba0b1416f8ef91e323a8c02c407b811a204c40b92032446095c1af943c80f30a44006407582be04c2028c03100a10186017800d817a4a8c03092a300f201ec006804d182a07e406287610c0e02f41058371052e067c1dc83ff09a619ec26b807510d61f745ff887509261b541909537030e093413d9557019a120441e83f109c2154c0b7400d809a003403dc327013100365a283d9018a2e7405e8abb16d6033c3038c0100f6305414b800d0daa2e4c5e2827307e20432006c67b018a2e743aa83d90c0e0dc400688750fc222cc95a92e5049a54dc55c407b968a03145ce875507b207d45a68ddf1d8e022ca258385171901e605e92a3009a23d4188832700f22aec03d8b930dca4adc28a8b6a80f75bac14b8149170605c426883d903ea033c5a2867b126e031430383710cbe2fc40939433169a355c0bf824d256a09c43ef87e30fc204cc09a88a70f761cbc355819b0db21b742df85bb014d01e647a832706224a8cb758149052e1db402680c50c0e02f41b8819f0996134c0fc867b00f201d4437886b114e21d4367871308f2194c26291e480f313d427d807880eb2304096406b88260f52031cfaf047a3bda026c02f00ea02f4026832700d6018c0ac929900f608c4485407b805e01d405e804d004601ac951806302b20c9c237929904620214b30836900f62f242628bca810b2b142628ac680f711bc9518159064e0c44105835d00f627640f08a0507bd00f602980052d2e5a0c494803d0afd01ee5d3807b0109018e017804d01422704193802300c602b496e946528f221742c9826b00721062056c02f017a082c0268389064e02844e089cb281e1bd4011940d034611bc035806300ea02b435985931f9a3b140a384b909e610840e48451256e0eb40938413081a02dc0ed83cf01de3d5c54b8ef0815b00bc05e820b009a0e2419380a11382272c237806b00ea3f3405182dd058a) (q (ReplayFast.packedGroup 6 0x18414884e3000a001c1978c35005606540ab83db021e00c418180908017008400c8413081e009c01e83ab00320014003800900164f9ca06866d24a6190495b8696804f4e3c0308437021900860028027237a01a400e8027000e01240028027237a01a4003802100363c1a010c005237a01a4136806104de0a441338259000a4cb40b280010c122cf4010805300a24112013c005000e009c01f802904ce00540ca8009007603ca014c023005100fe014802700320eac136806d007a002435e867111120a0c0114029804e00140038029032a0024079823d1d2e16ac133823324c60672014c029005b4d640164031a792038ca444029804e001c00c83ad075609b401e82dd0012002c9f3866d0346503432080d900520a4495b8c19081a04bc92980308053001401782670d2d009e0039647004e008c1968029004a0f7a014c007013e001400c801f01765b24039898d0fda43d2013d647000a0184148805f0052009413682670056096401f80010bd900960028007032a390c012851d004d00a60308291000a0eac136826704ba1a5a00ec005000e008400e8028806b08f473a8e97050a2eda00ed6471d2200d4122801c806b001c1238249006900ee11e8e96806f00dc01c81cd1e2d00e60028d79049240fa01bc02f1f1a3864119402d800a00ac7e69219001900a601482c51d4900a600290bf05a242ba013c005219d00960028f728043001c01982d10069007616290b8803700140b280bb000a46f42c98165000e068ca06820925320622001c00500060b443cd4013800a004c02982c52c8e4332009cdeb2c8e001401f82c52075003e0028fcd001a37ac002800f05ba034a007c00500410036002800700660b741628ee88013001416f8012800b003c004800d00120dec0048019046a001c29e803300a600141718d790f8641a49489148801f19140048cdf002e4f9a006c37b141500260048069001a001c012801b023e003c13f80270b56282c0008dc3144e54dc033826d008e189401680b90a5224447da400f8012003c012401b8012003460a80290036007400440298012003e0348029001e001c29e8057000900a6003896d05be08ba012c00900d2009401480272c8e00da014c009004a047c1f38069000e00ec0d580290226168c02040258012003460a8011004a006e00d857712950096004801106564964034806d182a01c441b8471000e00cc0b3803880130024003802525220f6a01ec007057d0096004800d004a001cb3082dd159600c432281130002010a018c00700a90096006829100124614003807d004a0cbc92c869900da20dc0198053006235e437991b1009e165c11b80d700890096003807d001a0a44004918505ce0bec1958297004a191401e81130087055c14e8041a36a09b201ec00700fa0034966803d260219b402193ef0c1100f60038997043a1f1c3e88dd1007a0112012d18500b2197cb23804080130034148800902260094ab8825904da020c8da402580be001c364805d006a009474882df053500961a680d5258e18249f78836801b0094026802f001a01a402d800f8b460994023826c801b009401780630c8a3934012804d001e001c00682dd00aa0182006c02f000e59840064063804a00bc026800f000e018c565800c80c70134003847124c6496202dc3270135016602c8044809b0094003802f009a016c011811f24c619ca02dc025009a00bc1a19185008a01643228e4c80b30b7c0038acb1ba23d1c6bc9070809b00940178343000e0134034853d1d9e00146e8805785c6273a026c025005e0d0c0039185008a0b740268dd100ab018c1248a62809b001c7d38d791ddd011600380332cc200e66e88038801f262417d837f008a1fec0898265001e0c92022d46500da557a021c005135a049c89c848322a9010600391871e8e37ac838403d85ba00f47ff403f800e052a01ecfa704563bba012c025005e00f460a811f013219ca01ec0071d36003201dc037007e059c6d08007043a1f3401d82d105be00d46bc90568077206c3ca80330b1241a412090f0807335e482c40379d322cb48a04025804a001c505802f0ca64c44105893f045e0032004c00713fa002416e90e11d22139a012c00704ea00ba00ac00707bd002e359801713f1001e0058025018a0564003801900aa0b74162853d002a3f343148fce802b164c0bc9464800f009400581590072001cb23802a800f194c0ac8645000e018400a8c43006e4b74345866c802b031414b875b00c201fc040815302b60c44037805f065e364c0eb829d05fe4a0c00a859504da0ab46c480cd014a4dd424984e109020d5c33c8d6d0c0a553c1ec8805281e2ffc1dc40078c8a054c0ad80c50656008c196801702ba1af435b803725ba0cdc1368007014a4c4c2b282a0807300940058159005314f47678d5d1ba10096037817700160094005801180f20042012c06100ba0a4402f400b8016009402f806f063e05da012c00b005e056c0128029010201fc01c832f1b260bfc01d828111f2165201dc02504d900e6017832b04da00de14084eb13fd00a601b8069001600bc0ac802504ce3f3411f802905ba0232014c005058a00a201bc159001600ea010c08d0009002e0128037001601bc0bb824705a20b5c60a88f500a6001406180f122ea064420c400b841600dc0ac8327065a) (ReplayFast.packedGroup 3 0x3600383df0006003400f96c90229003600380970229002e0028e75001a06541248fcc80070014003800b237a01a40018f07000a46f4034801b0039000e0028021001646f403480c70172001c00884e326aa0a5c00291bd02ca00749f3800309364ebc4c1400b804202e406480c70016003c0098005000e009c0ca8023001200d407940278016003c00a401380da0014003964700460cb441b8c35005600cc0ca86b702ae004c04883da801f001c00c83dd003200149a580bb23b2003a005c0270042032400280070016065400480f31cea08f40ab8e970b562a644fb400b801600b2013c00b0042031c05c826b2c8e))) (q (ReplayFast.packedGroup 2 0xf400482c5019609b410d8005000e00040078291182a0c9c01b400f807a0b14004826d04360014003805f005e26341ab836304ce096400b816b00723c5a006c00f032a001c001800d019600647718167043a1f3440d83a50049003e00a8003001a055c030804b000204dc0738844801b00340ca80051ce9) (q (ReplayFast.packedGroup 1 0x1a48de40038002001c0b18003000a46f49b4801c800300340018005000e002c065826d0002065400480f3047a3a5c13f819d24c64bb2000c0030016) (ReplayFast.packedGroup 0 0x80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38625 : (runProg 6 (evenMask 217) (s38625,get4 s38625 0) p38625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h40 h76 h82 h84 h86 h88 h90 h94 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7135 u118 118),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4704,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1917,Z5662,Z1917,Z1917⟩,⟨(R (R Z2779 u22 22) u38 38),Z6436,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3791,(R Z7391 u108 108),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 Z1158 88),(R Z4876 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2144,(R Z5804 u38 38),Z2144,Z2144⟩,⟨(R u63 Z3036 63),Z6600,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4122 u84 84),Z7652,(R u1 Z408 1)⟩,⟨Z1375,Z5167,Z1375,Z1375⟩,⟨Z2358,(R Z5947 u118 118),Z2358,Z2358⟩,⟨Z3197,(R Z6768 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),Z4498,(R Z7762 u108 108),(R u79 Z657 79)⟩,⟨Z1629,(R (R Z5292 u84 84) u106 106),Z1629,Z1629⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6126 u94 94),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3320,(R Z6977 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R (R Z7165 u108 108) u118 118),(R u65 Z28 65)⟩,⟨Z922,(R Z4761 u106 106),Z922,Z922⟩,⟨Z1977,(R Z5717 u38 38),Z1977,Z1977⟩,⟨Z2855,(R Z6486 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R Z7436 u94 94),(R u65 Z239 65)⟩,⟨(R u26 Z1236 26),Z4896,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2191,(R Z5821 u106 106),Z2191,Z2191⟩,⟨Z3086,Z6663,Z3086,Z3086⟩⟩,⟨⟨Z455,Z4178,(R Z7678 u108 108),Z455⟩,⟨(R u26 Z1407 26),Z5185,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2394,Z5994,Z2394,Z2394⟩,⟨(R u63 Z3235 63),Z6820,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z696,Z4540,(R (R Z7846 u108 108) u118 118),Z696⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5311 u84 84),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),Z6155,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,Z7055,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R Z7330 u118 118),(R u65 Z62 65)⟩,⟨Z978,(R Z4781 u84 84),Z978,Z978⟩,⟨(R u40 Z2040 40),(R Z5735 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2943 113),(R (R Z6528 u94 94) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3881,(R Z7580 u94 94),(R u86 Z289 86)⟩,⟨(R u26 Z1291 26),(R Z5072 u84 84),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2245,(R Z5838 u106 106),Z2245,Z2245⟩,⟨Z3115,Z6692,Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4318,(R Z7696 u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1469,(R Z5239 u84 84),Z1469,Z1469⟩,⟨Z2454,(R Z6024 u118 118),Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R Z6838 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4608 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1798 100),(R Z5492 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2665,(R Z6252 u94 94),Z2665,Z2665⟩,⟨Z3464,Z7095,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R (R Z7348 u94 94) u108 108),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),(R Z4850 u38 38),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2121,Z5751,Z2121,Z2121⟩,⟨(R u26 Z2984 26),(R Z6563 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R Z7633 u94 94),(R u79 Z341 79)⟩,⟨(R u26 Z1307 26),(R Z5141 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2328,Z5854,Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z6720 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4434 u38 38),(R (R Z7724 u94 94) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1510,(R Z5266 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z6083 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z6890 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4658 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z5622 u38 38),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6336,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,Z7115,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,Z7144,(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4714,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1922,Z5683,Z1922,Z1922⟩,⟨(R u63 Z2821 63),Z6446,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3799,Z7396,(R u1 Z201 1)⟩,⟨(R u88 Z1165 88),Z4882,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2148,(R Z5808 u38 38),Z2148,Z2148⟩,⟨(R u127 Z3050 127),Z6615,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4146,(R Z7658 u118 118),(R u1 Z421 1)⟩,⟨Z1389,Z5171,Z1389,Z1389⟩,⟨Z2367,Z5959,Z2367,Z2367⟩,⟨Z3201,(R Z6777 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z669,Z4510,(R Z7768 u118 118),Z669⟩,⟨(R u88 Z1650 88),(R (R Z5297 u84 84) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2549 49),Z6131,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z6981,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,Z7171,(R u65 Z32 65)⟩,⟨(R Z940 u17 17),Z4766,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2003,(R Z5722 u38 38),Z2003,Z2003⟩,⟨(R u40 Z2871 40),(R Z6494 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z258,Z3861,(R Z7443 u94 94),Z258⟩,⟨Z1248,Z4901,Z1248,Z1248⟩,⟨Z2205,Z5825,Z2205,Z2205⟩,⟨Z3092,Z6670,Z3092,Z3092⟩⟩,⟨⟨(R Z481 u12 12),(R Z4194 u84 84),Z7682,(R Z481 u12 12)⟩,⟨Z1427,Z5189,Z1427,Z1427⟩,⟨Z2398,Z6000,Z2398,Z2398⟩,⟨(R u63 Z3241 63),Z6825,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z706,Z4548,Z7850,Z706⟩,⟨(R Z1737 u38 38),Z5451,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2623 113),(R Z6162 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,Z7060,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,Z7334,(R u65 Z68 65)⟩,⟨(R u18 Z986 18),(R Z4806 u106 106),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5739,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u113 Z2953 113),Z6536,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3885,(R (R Z7586 u94 94) u118 118),(R u86 Z293 86)⟩,⟨(R u26 Z1295 26),Z5115,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5842 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3121 u108 108),Z6700,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4334 u38 38),(R Z7704 u94 94),(R u79 Z555 79)⟩,⟨Z1491,(R Z5245 u84 84),Z1491,Z1491⟩,⟨(R (R Z2501 u104 104) u108 108),Z6030,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),(R Z6869 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4618 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1810,Z5505,Z1810,Z1810⟩,⟨(R Z2672 u36 36),Z6272,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3489,Z7101,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7352 u94 94),(R u65 Z129 65)⟩,⟨Z1075,Z4854,Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R Z5791 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),Z6571,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z349,Z4018,(R (R Z7638 u94 94) u108 108),Z349⟩,⟨Z1344,Z5145,Z1344,Z1344⟩,⟨Z2339,Z5858,Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6735,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4454,(R (R Z7728 u94 94) u118 118),Z618⟩,⟨(R u26 Z1519 26),(R (R Z5279 u38 38) u84 84),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2531 113),Z6092,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z6900,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4668 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),(R Z5635 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),Z6347,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3563,(R Z7119 u94 94),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7151,(R u65 Z20 65)⟩,⟨(R u79 Z794 79),Z4722,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1959,(R Z5690 u106 106),Z1959,Z1959⟩,⟨(R u127 Z2837 127),Z6458,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7423 u94 94),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4886 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2152,(R Z5813 u38 38),Z2152,Z2152⟩,⟨(R u127 Z3061 127),(R Z6623 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4158,Z7664,(R u65 Z437 65)⟩,⟨Z1394,(R Z5175 u106 106),Z1394,Z1394⟩,⟨Z2377,Z5978,Z2377,Z2377⟩,⟨(R Z3224 u118 118),Z6806,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z688,Z4524,(R Z7817 u118 118),Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5301 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6139,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R Z6989 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3670,(R Z7296 u94 94),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z964 u84 84),(R Z4772 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2022,Z5726,Z2022,Z2022⟩,⟨(R u88 Z2903 88),(R Z6504 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3868,Z7569,(R (R Z272 u22 22) u38 38)⟩,⟨Z1277,(R Z5062 u84 84),Z1277,Z1277⟩,⟨Z2214,Z5829,Z2214,Z2214⟩,⟨Z3096,(R Z6676 u108 108),Z3096,Z3096⟩⟩,⟨⟨Z512,(R Z4232 u84 84),Z7686,Z512⟩,⟨Z1447,(R Z5214 u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6012 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6829 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z715,(R Z4592 u38 38),Z715,Z715⟩,⟨Z1765,(R (R Z5474 u38 38) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6166,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3425,(R Z7066 u118 118),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,Z7339,(R u1 Z91 1)⟩,⟨Z1038,(R Z4831 u106 106),Z1038,Z1038⟩,⟨Z2089,Z5743,Z2089,Z2089⟩,⟨Z2961,(R Z6551 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R Z3907 u84 84),Z7596,(R u15 Z309 15)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5131 u106 106),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2295,(R Z5846 u106 106),Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6706,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4354,(R (R Z7710 u94 94) u118 118),(R u76 Z594 76)⟩,⟨(R Z1496 u94 94),(R Z5256 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6050,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3264,(R Z6877 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z739 15),Z4634,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1854 100),Z5600,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2681 100),Z6283,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3498,Z7106,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z147,Z3762,Z7361,Z147⟩,⟨Z1141,Z4858,Z1141,Z1141⟩,⟨Z2135,(R Z5795 u38 38),Z2135,Z2135⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6584 u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u40 Z368 40),Z4028,(R Z7642 u94 94),(R u40 Z368 40)⟩,⟨Z1356,(R (R Z5158 u38 38) u106 106),Z1356,Z1356⟩,⟨Z2345,Z5864,Z2345,Z2345⟩,⟨(R u127 Z3166 127),Z6740,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4466,(R (R Z7732 u94 94) u118 118),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5284 u38 38) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z6100,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3296 127),(R Z6960 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4676,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,Z5648,Z1899,Z1899⟩,⟨(R u113 Z2745 113),(R Z6407 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3574,(R Z7124 u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7161 u118 118),(R u65 Z24 65)⟩,⟨(R u26 (R u18 Z878 18) 26),Z4756,(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5702,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z6472,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R Z7429 u108 108),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4891,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2156,(R Z5817 u106 106),Z2156,Z2156⟩,⟨Z3071,(R Z6654 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4168,Z7674,(R u65 Z447 65)⟩,⟨Z1399,Z5179,Z1399,Z1399⟩,⟨Z2384,(R Z5986 u94 94),Z2384,Z2384⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6816 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z692,Z4532,Z7839,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5307 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6148,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3365,(R Z7028 u108 108),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R Z7321 u94 94),(R u1 Z42 1)⟩,⟨Z969,(R (R Z4777 u84 84) u106 106),Z969,Z969⟩,⟨(R Z2028 u104 104),Z5730,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6519 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z283 86),Z3876,Z7575,(R u86 Z283 86)⟩,⟨(R Z1285 u90 90),(R Z5068 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2238 u108 108),Z5833,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3106,(R (R Z6684 u108 108) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z531 15),(R Z4240 u84 84),(R (R Z7692 u94 94) u108 108),(R u15 Z531 15)⟩,⟨Z1456,(R Z5218 u84 84),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6019,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z6834 u94 94) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4600 u38 38),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1788 u36 36),(R Z5488 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,Z6243,Z2647,Z2647⟩,⟨Z3454,(R Z7071 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R Z7343 u94 94),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),Z4844,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2104,Z5747,Z2104,Z2104⟩,⟨Z2976,Z6558,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z328 79),Z3978,(R Z7626 u108 108),(R u79 Z328 79)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5136,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2318,(R Z5850 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3136 63),(R Z6711 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4366,(R Z7720 u94 94),(R u76 Z605 76)⟩,⟨Z1503,(R Z5262 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z6060 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),Z6882,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4642,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5606,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2690 100),(R Z6288 u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3521,Z7110,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3769,Z7387,(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1151 u24 24),(R Z4872 u38 38),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2140,(R (R Z5799 u38 38) u106 106),Z2140,Z2140⟩,⟨(R u63 Z3024 63),Z6592,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4036,Z7648,(R u88 Z391 88)⟩,⟨Z1366,(R Z5162 u38 38),Z1366,Z1366⟩,⟨Z2351,Z5870,Z2351,Z2351⟩,⟨Z3188,(R Z6746 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z646 79),(R Z4480 u38 38),Z7758,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5288 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6112,Z2541,Z2541⟩,⟨(R u127 Z3300 127),Z6972,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4688,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1906,Z5657,Z1906,Z1906⟩,⟨(R Z2775 u22 22),Z6416,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,Z7131,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7136,(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4706,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1918,(R (R Z5673 u38 38) u106 106),Z1918,Z1918⟩,⟨Z2806,Z6438,Z2806,Z2806⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3793,Z7392,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 Z1159 88),Z4877,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2145,(R Z5805 u38 38),Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6608,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4130,(R Z7655 u108 108),(R u1 Z414 1)⟩,⟨Z1376,Z5168,Z1376,Z1376⟩,⟨Z2360,Z5951,Z2360,Z2360⟩,⟨Z3198,(R Z6774 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),Z4500,Z7765,(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R (R Z5294 u84 84) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2546 49),(R Z6127 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z6978,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R Z7166 u108 108),(R u65 Z29 65)⟩,⟨Z923,Z4763,Z923,Z923⟩,⟨(R u40 Z1978 40),(R (R Z5718 u38 38) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2859,(R Z6488 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z244,Z3858,(R Z7440 u94 94),Z244⟩,⟨(R u26 Z1239 26),Z4897,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2193,(R Z5822 u106 106),Z2193,Z2193⟩,⟨Z3087,Z6664,Z3087,Z3087⟩⟩,⟨⟨Z459,Z4182,(R Z7679 u108 108),Z459⟩,⟨(R u26 Z1409 26),Z5186,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2395 u106 106),Z5996,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3237 63),Z6821,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,Z4542,(R Z7847 u108 108),Z697⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5312 u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2619,Z6156,Z2619,Z2619⟩,⟨Z3392,Z7056,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,Z7331,(R u65 Z63 65)⟩,⟨Z980,(R Z4782 u84 84),Z980,Z980⟩,⟨(R u40 Z2050 40),(R Z5736 u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2946 113),(R Z6530 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3882,(R (R Z7583 u94 94) u108 108),(R u86 Z290 86)⟩,⟨(R u26 Z1292 26),(R Z5095 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2248,(R Z5839 u106 106),Z2248,Z2248⟩,⟨(R Z3118 u108 108),(R Z6695 u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4322,(R (R Z7700 u94 94) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R (R Z5240 u84 84) u106 106),Z1470,Z1470⟩,⟨(R u40 Z2465 40),Z6026,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3257 127),Z6842,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4610 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1799 100),(R Z5493 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2668 u36 36),Z6256,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3465,(R Z7096 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R Z7349 u94 94),(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),Z4851,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2122,Z5752,Z2122,Z2122⟩,⟨Z2986,Z6566,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),Z4008,(R Z7634 u94 94),(R u79 Z343 79)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5142,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2329,Z5855,Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6721,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4436 u38 38),(R (R (R Z7725 u94 94) u108 108) u118 118),(R (R u76 Z615 76) u108 108)⟩,⟨(R u26 Z1512 26),(R Z5267 u84 84),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2528 113),(R Z6084 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z6891,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4660 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R Z5623 u38 38),Z1885,Z1885⟩,⟨(R u49 Z2712 49),Z6338,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3542,(R Z7116 u118 118),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7147 u108 108),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4716,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1923,Z5684,Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z6448,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3800,(R Z7397 u118 118),(R u1 Z211 1)⟩,⟨Z1167,(R Z4883 u106 106),Z1167,Z1167⟩,⟨Z2149,(R Z5810 u38 38),Z2149,Z2149⟩,⟨(R u127 Z3051 127),Z6616,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4148,Z7659,(R u1 Z426 1)⟩,⟨Z1390,(R Z5172 u106 106),Z1390,Z1390⟩,⟨(R Z2369 u38 38),Z5960,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3203,Z6778,Z3203,Z3203⟩⟩,⟨⟨Z671,(R Z4518 u38 38),Z7775,Z671⟩,⟨(R Z1655 u94 94),(R Z5298 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6132,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3326,(R Z6982 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R Z7172 u118 118),(R u65 Z34 65)⟩,⟨(R Z941 u17 17),Z4767,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2015,(R Z5723 u38 38),Z2015,Z2015⟩,⟨(R u40 Z2873 40),(R Z6495 u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3863,(R Z7488 u118 118),(R Z269 u38 38)⟩,⟨(R Z1261 u17 17),Z4902,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2210,Z5826,Z2210,Z2210⟩,⟨Z3093,Z6671,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z486 76),(R Z4206 u84 84),(R Z7683 u118 118),(R u76 Z486 76)⟩,⟨(R u76 Z1430 76),Z5191,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2399 u106 106),Z6007,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3242 63),Z6826,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z708,Z4550,(R Z7852 u118 118),Z708⟩,⟨(R u100 Z1750 100),Z5452,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2624 113),(R Z6163 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3408,Z7062,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7335,(R u65 Z70 65)⟩,⟨(R Z995 u24 24),Z4808,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2083,Z5740,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6540,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z295,Z3886,(R Z7587 u94 94),Z295⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5127,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5843 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z3122 u108 108),(R Z6702 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4336 u38 38),(R (R Z7707 u94 94) u108 108),(R u79 Z556 79)⟩,⟨Z1492,(R Z5247 u84 84),Z1492,Z1492⟩,⟨(R (R Z2502 u104 104) u108 108),Z6031,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3261 127),Z6870,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4620 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1817,Z5508,Z1817,Z1817⟩,⟨(R Z2673 u36 36),(R Z6276 u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3491,(R Z7102 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7356,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4855,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2131 u106 106),(R Z5792 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3013 u90 90),Z6572,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z353,(R Z4022 u106 106),(R Z7639 u94 94),Z353⟩,⟨Z1345,Z5146,Z1345,Z1345⟩,⟨Z2342,Z5859,Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z6736,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4456,(R Z7729 u94 94),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5281 u38 38) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6095 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z6920,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4670 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),Z5638,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),Z6402,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3564,(R Z7120 u94 94),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7158 u108 108),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4726,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1968,(R Z5692 u106 106),Z1968,Z1968⟩,⟨(R u127 Z2840 127),Z6460,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3816,Z7424,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4887 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2153,(R Z5814 u38 38),Z2153,Z2153⟩,⟨(R u127 Z3062 127),(R Z6624 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4162 u106 106),(R Z7665 u118 118),(R u65 Z440 65)⟩,⟨(R u26 Z1395 26),(R Z5176 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2378,Z5980,Z2378,Z2378⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6807 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z689,(R Z4526 u106 106),(R Z7833 u108 108),Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5303 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6140,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3353,(R Z6991 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,Z7299,(R u1 Z39 1)⟩,⟨(R Z965 u84 84),(R Z4773 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2024 u104 104),Z5727,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6512 u94 94),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3873,Z7572,(R (R Z273 u22 22) u38 38)⟩,⟨Z1280,(R (R Z5064 u38 38) u84 84),Z1280,Z1280⟩,⟨Z2229,Z5830,Z2229,Z2229⟩,⟨Z3097,(R Z6679 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z524 15),(R Z4234 u84 84),(R Z7687 u118 118),(R u15 Z524 15)⟩,⟨Z1452,(R (R Z5215 u84 84) u106 106),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6015,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6830 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4594 u38 38) u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1783,(R Z5477 u38 38),Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z6167,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3430,Z7067,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,Z7340,(R u1 Z92 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4833,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2095,Z5744,Z2095,Z2095⟩,⟨Z2965,(R Z6552 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z314 15),Z3927,Z7604,(R u15 Z314 15)⟩,⟨(R u26 Z1300 26),Z5132,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2300,(R Z5847 u106 106),Z2300,Z2300⟩,⟨(R u63 Z3126 63),Z6707,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4356,(R Z7711 u94 94),(R u76 Z599 76)⟩,⟨(R Z1497 u94 94),(R (R Z5259 u38 38) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2509 49),Z6052,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),Z6878,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4636,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1860 100),(R Z5601 u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2684,Z6284,Z2684,Z2684⟩,⟨Z3508,(R Z7107 u94 94),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z153,Z3763,Z7369,Z153⟩,⟨Z1142,(R Z4868 u38 38),Z1142,Z1142⟩,⟨Z2137,(R (R Z5796 u38 38) u106 106),Z2137,Z2137⟩,⟨(R (R Z3017 u90 90) u106 106),Z6587,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R Z374 u24 24),Z4030,Z7643,(R Z374 u24 24)⟩,⟨Z1362,(R Z5159 u38 38),Z1362,Z1362⟩,⟨Z2347,Z5865,Z2347,Z2347⟩,⟨Z3175,(R Z6743 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),Z4470,(R Z7754 u108 108),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5285 u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6106,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),Z6961,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z758,Z4678,Z758,Z758⟩,⟨Z1900,(R Z5654 u38 38),Z1900,Z1900⟩,⟨(R Z2750 u118 118),(R Z6408 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3575,(R Z7125 u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z7162,(R u65 Z25 65)⟩,⟨(R u26 (R u18 Z879 18) 26),Z4757,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5704,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2849 127),(R Z6474 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,Z7431,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4892,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2159,(R Z5818 u106 106),Z2159,Z2159⟩,⟨Z3074,(R Z6655 u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z449 65),Z4170,Z7675,(R u65 Z449 65)⟩,⟨Z1401,Z5181,Z1401,Z1401⟩,⟨Z2388,(R Z5987 u94 94),Z2388,Z2388⟩,⟨(R (R Z3229 u94 94) u118 118),Z6817,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z693,Z4534,(R Z7842 u118 118),Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5308 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6150 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R Z7030 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3692,Z7322,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z972 18),(R Z4778 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2029,Z5731,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6520 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3878,(R Z7576 u118 118),(R u86 Z285 86)⟩,⟨(R Z1286 u90 90),(R Z5069 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2240 u108 108),Z5834,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3108,(R Z6687 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R Z536 u12 12),(R Z4242 u84 84),(R Z7693 u94 94),(R Z536 u12 12)⟩,⟨Z1464,(R Z5221 u84 84),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6020,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6835 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4602 u38 38),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1789 u36 36),(R Z5489 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,Z6244,Z2652,Z2652⟩,⟨Z3456,Z7079,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7344 u94 94),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),Z4845,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2105,Z5748,Z2105,Z2105⟩,⟨Z2977,Z6559,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z331 79),(R Z3982 u84 84),Z7629,(R u79 Z331 79)⟩,⟨(R u26 Z1304 26),Z5137,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2319,(R Z5851 u106 106),Z2319,Z2319⟩,⟨(R u63 Z3137 63),(R Z6712 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4422,(R (R Z7721 u94 94) u118 118),(R u76 Z608 76)⟩,⟨Z1504,(R Z5263 u84 84),Z1504,Z1504⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6068,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3269 63),(R Z6883 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4646,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5617 u38 38),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2695 u84 84),Z6290,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3524,Z7112,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3773,(R Z7388 u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),(R Z4873 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2141,(R (R Z5800 u38 38) u106 106),Z2141,Z2141⟩,⟨(R u63 Z3025 63),(R Z6595 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4038,Z7649,(R u88 Z393 88)⟩,⟨Z1369,(R Z5163 u38 38),Z1369,Z1369⟩,⟨Z2352,Z5871,Z2352,Z2352⟩,⟨Z3194,Z6747,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),Z4482,(R Z7759 u108 108),(R u79 Z647 79)⟩,⟨Z1606,(R Z5289 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z6118,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3316,Z6973,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z766 15),Z4692,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,Z5659,Z1911,Z1911⟩,⟨(R (R Z2776 u22 22) u38 38),Z6420,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3591,(R Z7132 u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7140 u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4710,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1919,(R Z5676 u38 38),Z1919,Z1919⟩,⟨(R u63 Z2814 63),Z6440,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3794,Z7394,Z194⟩,⟨(R u88 Z1161 88),Z4879,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2146,(R Z5806 u38 38),Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R Z6611 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4138,Z7656,(R u1 Z415 1)⟩,⟨Z1381,Z5169,Z1381,Z1381⟩,⟨Z2361,Z5956,Z2361,Z2361⟩,⟨Z3199,Z6775,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4502,(R Z7766 u118 118),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R (R Z5295 u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6128 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,Z6979,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,Z7169,(R u65 Z30 65)⟩,⟨Z924,Z4764,Z924,Z924⟩,⟨(R u40 Z1980 40),(R Z5719 u38 38),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2860,Z6491,Z2860,Z2860⟩⟩,⟨⟨Z247,Z3859,(R Z7441 u94 94),Z247⟩,⟨(R u26 Z1241 26),Z4899,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2197,Z5823,Z2197,Z2197⟩,⟨Z3088,(R Z6667 u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u26 Z465 26),Z4184,(R (R Z7680 u108 108) u118 118),(R u26 Z465 26)⟩,⟨Z1412,Z5187,Z1412,Z1412⟩,⟨(R Z2396 u106 106),Z5998,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3238 63),Z6823,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,Z4544,(R (R Z7848 u108 108) u118 118),Z702⟩,⟨(R (R Z1735 u36 36) u38 38),Z5441,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),Z6159,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3393,(R Z7057 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R Z7332 u94 94),(R u65 Z65 65)⟩,⟨(R u18 Z984 18),(R Z4783 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5737 u106 106),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u113 Z2947 113),(R Z6532 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z291,Z3883,(R Z7584 u94 94),Z291⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5098,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2254,(R Z5840 u106 106),Z2254,Z2254⟩,⟨Z3119,(R Z6696 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z550 79),Z4326,(R Z7701 u94 94),(R u79 Z550 79)⟩,⟨Z1471,(R Z5243 u84 84),Z1471,Z1471⟩,⟨(R u40 Z2471 40),Z6027,(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨(R u127 Z3258 127),(R Z6843 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4612 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1800 100),Z5495,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2670 u36 36),Z6260,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3467,Z7097,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,(R Z7350 u94 94),(R u65 Z127 65)⟩,⟨Z1063,(R Z4852 u106 106),Z1063,Z1063⟩,⟨Z2125,(R (R Z5789 u38 38) u106 106),Z2125,Z2125⟩,⟨Z2992,Z6567,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),(R Z4014 u38 38),(R Z7635 u94 94),(R u79 Z344 79)⟩,⟨(R u26 Z1311 26),Z5143,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2330,Z5856,Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6727,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4448,(R (R Z7726 u94 94) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u26 Z1513 26),(R (R Z5277 u38 38) u84 84),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2529 113),Z6088,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),(R Z6896 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4662 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z5630,Z1886,Z1886⟩,⟨(R u49 Z2717 49),(R Z6343 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3543,Z7117,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3618,Z7149,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4718,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1955,Z5686,Z1955,Z1955⟩,⟨(R u63 Z2826 63),(R Z6450 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R Z7412 u94 94),(R u1 Z213 1)⟩,⟨Z1168,(R Z4884 u106 106),Z1168,Z1168⟩,⟨Z2150,(R Z5811 u38 38),Z2150,Z2150⟩,⟨(R u127 Z3056 127),Z6619,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z429,(R Z4154 u38 38),(R Z7662 u108 108),Z429⟩,⟨Z1392,(R Z5173 u106 106),Z1392,Z1392⟩,⟨(R Z2370 u38 38),Z5966,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3209,Z6781,Z3209,Z3209⟩⟩,⟨⟨Z676,(R Z4520 u38 38),(R Z7796 u118 118),Z676⟩,⟨Z1659,(R Z5299 u84 84),Z1659,Z1659⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6135,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3327,(R (R Z6987 u94 94) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z7294,(R u1 Z36 1)⟩,⟨Z960,(R Z4769 u84 84),Z960,Z960⟩,⟨Z2016,(R Z5724 u38 38),Z2016,Z2016⟩,⟨(R Z2881 u24 24),(R Z6496 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3864,(R Z7567 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨Z1273,(R Z5058 u84 84),Z1273,Z1273⟩,⟨Z2211,Z5827,Z2211,Z2211⟩,⟨Z3094,Z6672,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z496 76),(R Z4210 u84 84),Z7684,(R u76 Z496 76)⟩,⟨(R u76 Z1439 76),Z5192,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2400 u106 106),Z6008,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3244 63),(R Z6827 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,Z4552,Z710,Z710⟩,⟨(R u100 Z1751 100),(R Z5457 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2632 113),(R Z6164 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,(R Z7063 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3718,Z7337,(R Z87 u82 82)⟩,⟨Z1023,Z4827,Z1023,Z1023⟩,⟨Z2084,Z5741,Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z6547,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z3895,Z7594,Z300⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5129 u38 38),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5844 u106 106),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3123 u108 108),(R Z6703 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4342 u106 106),(R Z7708 u94 94),(R u79 Z557 79)⟩,⟨(R Z1494 u94 94),(R Z5254 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2503 u108 108),Z6032,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3262 127),Z6873,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4622 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1847 100),(R Z5589 u38 38),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2678,Z6280,Z2678,Z2678⟩,⟨Z3495,Z7104,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R Z7357 u108 108),Z139⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),Z4856,(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨(R Z2133 u106 106),(R Z5793 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6580,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4023 u106 106),(R Z7640 u94 94),(R u40 Z357 40)⟩,⟨Z1351,Z5147,Z1351,Z1351⟩,⟨Z2343,Z5860,Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R Z6737 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4458,(R (R Z7730 u94 94) u118 118),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5282 u38 38) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6098,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R Z6921 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4671 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),Z5639,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),Z6404,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,(R Z7122 u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7159,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4732,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5693,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2841 127),Z6462,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,Z7425,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4888 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2154,(R Z5815 u38 38),Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z6627,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4164 u106 106),Z7666,(R u65 Z441 65)⟩,⟨(R u26 Z1396 26),(R Z5177 u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2382,Z5982,Z2382,Z2382⟩,⟨(R Z3226 u94 94),Z6808,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z690,(R Z4528 u106 106),(R (R Z7835 u108 108) u118 118),Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5304 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6146,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3357,Z7000,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R Z7305 u118 118),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z4775 u38 38) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2025 u104 104),Z5728,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,(R (R Z6514 u94 94) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z276 86),Z3874,(R Z7573 u108 108),(R u86 Z276 86)⟩,⟨(R Z1282 u90 90),(R Z5065 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2236 u108 108),Z5831,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3099,(R Z6680 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z529 15),(R Z4238 u84 84),(R Z7688 u94 94),(R u15 Z529 15)⟩,⟨Z1454,(R Z5216 u84 84),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6016,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6831 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,(R (R Z4596 u38 38) u106 106),Z719,Z719⟩,⟨(R Z1786 u36 36),(R Z5478 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),Z6168,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7069,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R Z7341 u118 118),(R u1 Z102 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4836,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2096,Z5745,Z2096,Z2096⟩,⟨Z2968,Z6555,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z317 15),Z3931,Z7611,(R u15 Z317 15)⟩,⟨(R u26 Z1301 26),Z5134,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2316,(R Z5848 u106 106),Z2316,Z2316⟩,⟨(R u63 Z3127 63),Z6708,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4358,(R (R Z7718 u94 94) u108 108),(R u76 Z602 76)⟩,⟨Z1499,(R Z5260 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2510 49),(R Z6058 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z6880,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4638,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5604,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u100 Z2685 100),(R Z6286 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3510,Z7108,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3765,Z7376,(R (R Z163 u12 12) u36 36)⟩,⟨Z1145,(R (R Z4869 u38 38) u106 106),Z1145,Z1145⟩,⟨Z2138,(R (R Z5797 u38 38) u106 106),Z2138,Z2138⟩,⟨Z3018,Z6588,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z382 88),Z4032,Z7646,(R u88 Z382 88)⟩,⟨Z1363,(R Z5160 u38 38),Z1363,Z1363⟩,⟨Z2348,Z5868,Z2348,Z2348⟩,⟨Z3177,Z6744,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),Z4472,Z7755,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5286 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6108,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3298 127),Z6970,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4680,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,Z5655,Z1901,Z1901⟩,⟨Z2755,Z6410,Z2755,Z2755⟩,⟨Z3577,(R (R Z7126 u94 94) u118 118),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7163 u108 108),(R u65 Z26 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4759 u38 38),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1975 u118 118),Z5706,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z2850 127),(R Z6476 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3837,(R Z7432 u118 118),(R u65 Z237 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4894,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2162,(R Z5819 u106 106),Z2162,Z2162⟩,⟨Z3079,(R Z6656 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z450 65),Z4174,(R Z7676 u118 118),(R u65 Z450 65)⟩,⟨Z1403,Z5183,Z1403,Z1403⟩,⟨Z2389,(R Z5988 u94 94),Z2389,Z2389⟩,⟨(R u63 Z3233 63),(R Z6818 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,Z4536,(R Z7843 u108 108),Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),(R Z6151 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3375,Z7035,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,Z7324,(R u1 Z44 1)⟩,⟨(R u18 Z973 18),(R Z4779 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u40 Z2038 40),(R Z5733 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2935,(R Z6523 u94 94),Z2935,Z2935⟩⟩,⟨⟨(R u86 Z287 86),Z3879,Z7577,(R u86 Z287 86)⟩,⟨Z1287,(R Z5070 u84 84),Z1287,Z1287⟩,⟨Z2241,Z5835,Z2241,Z2241⟩,⟨Z3110,(R Z6688 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4246 u84 84),(R Z7694 u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1465,(R Z5236 u84 84),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6022 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6836 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4604 u38 38),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1796 100),(R Z5490 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2654,Z6246,Z2654,Z2654⟩,⟨Z3458,(R Z7080 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7345 u94 94),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),Z4846,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2107,Z5749,Z2107,Z2107⟩,⟨(R u26 Z2978 26),Z6560,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z335 79),Z3998,Z7631,(R u79 Z335 79)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5139 u38 38),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2326,(R Z5852 u106 106),Z2326,Z2326⟩,⟨(R u63 Z3138 63),Z6713,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4426,(R Z7722 u94 94),(R u76 Z612 76)⟩,⟨(R u26 Z1506 26),(R Z5264 u84 84),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2525 113),Z6079,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z6885,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4652 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z5618 u38 38) u106 106),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2700,Z6291,Z2700,Z2700⟩,⟨Z3536,(R Z7113 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3774,(R Z7389 u108 108),(R u100 Z174 100)⟩,⟨(R Z1154 u24 24),(R Z4874 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2142,(R (R Z5801 u38 38) u106 106),Z2142,Z2142⟩,⟨(R u63 Z3031 63),(R Z6596 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4042,(R Z7650 u118 118),(R Z401 u104 104)⟩,⟨Z1370,(R Z5164 u38 38),Z1370,Z1370⟩,⟨Z2354,(R Z5911 u94 94),Z2354,Z2354⟩,⟨Z3195,Z6766,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),Z4490,(R Z7760 u108 108),(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),(R Z5290 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),Z6120,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z6974,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),Z4694,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,Z5660,Z1912,Z1912⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6430 u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3593,Z7133,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z7142,(R u1 Z7 1)⟩,⟨(R u79 Z788 79),Z4712,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1920,(R Z5679 u38 38),Z1920,Z1920⟩,⟨(R u63 Z2815 63),(R Z6444 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3795,(R Z7395 u118 118),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),Z4881,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2147,(R Z5807 u38 38),Z2147,Z2147⟩,⟨(R u127 Z3049 127),(R Z6612 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4142,Z7657,(R u1 Z420 1)⟩,⟨Z1388,Z5170,Z1388,Z1388⟩,⟨Z2364,Z5958,Z2364,Z2364⟩,⟨Z3200,Z6776,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4506,Z7767,(R u79 Z660 79)⟩,⟨(R u88 Z1649 88),(R (R Z5296 u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6130,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3324,(R Z6980 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7170 u118 118),(R u65 Z31 65)⟩,⟨Z935,Z4765,Z935,Z935⟩,⟨(R u40 Z1983 40),(R Z5721 u38 38),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u40 Z2862 40),Z6492,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z249,Z3860,(R (R Z7442 u94 94) u118 118),Z249⟩,⟨(R u26 Z1242 26),Z4900,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2198,Z5824,Z2198,Z2198⟩,⟨Z3091,(R Z6668 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u26 Z478 26),Z4186,(R Z7681 u108 108),(R u26 Z478 26)⟩,⟨(R u76 Z1426 76),Z5188,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2397 u106 106),Z5999,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3239 63),(R Z6824 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z704,Z4546,(R Z7849 u118 118),Z704⟩,⟨(R Z1736 u36 36),Z5450,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2622 113),Z6160,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,Z7058,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z7333,(R u65 Z66 65)⟩,⟨(R u18 Z985 18),(R Z4804 u38 38),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5738,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u113 Z2952 113),Z6535,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3884,(R Z7585 u94 94),(R u86 Z292 86)⟩,⟨(R u26 Z1294 26),Z5100,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2263 u36 36),(R Z5841 u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3120 u108 108),Z6699,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4328,(R Z7702 u94 94),(R u79 Z551 79)⟩,⟨Z1490,(R Z5244 u84 84),Z1490,Z1490⟩,⟨Z2477,Z6028,Z2477,Z2477⟩,⟨(R u127 Z3259 127),Z6847,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4616 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,Z5499,Z1808,Z1808⟩,⟨(R Z2671 u36 36),Z6264,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3488,Z7098,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3747,(R (R Z7351 u94 94) u118 118),(R u65 Z128 65)⟩,⟨Z1064,Z4853,Z1064,Z1064⟩,⟨Z2128,(R Z5790 u38 38),Z2128,Z2128⟩,⟨Z3002,Z6568,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),(R Z4016 u38 38),(R Z7637 u94 94),(R u79 Z346 79)⟩,⟨Z1341,Z5144,Z1341,Z1341⟩,⟨Z2338,Z5857,Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6732,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4450,(R Z7727 u94 94),(R (R u76 Z617 76) u108 108)⟩,⟨Z1516,(R (R (R Z5278 u38 38) u84 84) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6091,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z6898,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4664 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R Z5634 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z6346,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7118 u94 94),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7150 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),Z4720,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1957,(R Z5689 u106 106),Z1957,Z1957⟩,⟨(R u127 Z2834 127),(R Z6452 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z218,Z3811,Z7422,Z218⟩,⟨Z1181,(R Z4885 u106 106),Z1181,Z1181⟩,⟨Z2151,(R Z5812 u38 38),Z2151,Z2151⟩,⟨(R u127 Z3057 127),Z6620,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4156 u38 38),Z7663,(R u65 Z434 65)⟩,⟨Z1393,(R Z5174 u106 106),Z1393,Z1393⟩,⟨Z2376,Z5968,Z2376,Z2376⟩,⟨Z3215,(R Z6782 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z682,Z4522,Z7807,Z682⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5300 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6136,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R Z6988 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,Z7295,(R u1 Z37 1)⟩,⟨Z962,(R Z4771 u84 84),Z962,Z962⟩,⟨Z2019,(R Z5725 u106 106),Z2019,Z2019⟩,⟨(R u88 Z2892 88),(R Z6500 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3866,Z7568,(R (R Z271 u22 22) u38 38)⟩,⟨Z1274,(R Z5061 u84 84),Z1274,Z1274⟩,⟨Z2212,Z5828,Z2212,Z2212⟩,⟨Z3095,(R Z6675 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4218 u38 38) u84 84),(R Z7685 u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5213 u38 38) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,(R Z6011 u108 108),Z2401,Z2401⟩,⟨(R u63 Z3247 63),Z6828,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z712,(R Z4590 u38 38),Z712,Z712⟩,⟨(R Z1763 u106 106),(R Z5473 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2633 113),Z6165,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,Z7065,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7338 u108 108),Z88⟩,⟨Z1037,(R Z4829 u38 38),Z1037,Z1037⟩,⟨Z2086,Z5742,Z2086,Z2086⟩,⟨(R u113 Z2958 113),Z6548,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3903,(R Z7595 u118 118),(R u15 Z308 15)⟩,⟨(R u26 Z1298 26),Z5130,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5845 u106 106),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3124,(R Z6704 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z593 76),Z4350,(R Z7709 u94 94),(R u76 Z593 76)⟩,⟨(R Z1495 u94 94),(R Z5255 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2504 u104 104),Z6040,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3263 127),(R Z6875 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4628,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1848 100),(R Z5599 u38 38),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2679 100),Z6282,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3496,(R Z7105 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7359,Z141⟩,⟨Z1129,Z4857,Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R Z5794 u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6583 u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4024 u106 106),(R (R Z7641 u94 94) u118 118),(R u40 Z366 40)⟩,⟨Z1355,(R Z5157 u38 38),Z1355,Z1355⟩,⟨Z2344,Z5863,Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z6738,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4462,(R Z7731 u94 94),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5283 u38 38) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6099,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z6929,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4672 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,Z5643,Z1897,Z1897⟩,⟨(R u113 Z2744 113),(R Z6406 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R (R Z7123 u94 94) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7160,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4751 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1972 u104 104),Z5694,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2846 127),Z6464,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,Z7426,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4890,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2155,(R Z5816 u38 38),Z2155,Z2155⟩,⟨Z3068,Z6628,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),Z4166,(R Z7673 u108 108),(R u65 Z446 65)⟩,⟨(R u26 Z1398 26),Z5178,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2383,(R Z5985 u94 94),Z2383,Z2383⟩,⟨(R (R Z3227 u94 94) u118 118),Z6815,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z691,Z4530,(R Z7836 u108 108),Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5305 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z6147,Z2594,Z2594⟩,⟨Z3359,(R Z7027 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3690,Z7320,(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z967 u84 84),(R Z4776 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2027 u104 104),Z5729,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6516 u94 94) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3875,Z7574,(R u86 Z281 86)⟩,⟨(R Z1283 u90 90),(R (R Z5066 u84 84) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2237 u108 108),Z5832,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3101,(R (R Z6683 u108 108) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z530 15),(R Z4239 u84 84),(R Z7691 u94 94),(R u15 Z530 15)⟩,⟨Z1455,(R Z5217 u84 84),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6018,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6833 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4598 u38 38),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1787 u36 36),(R Z5481 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,Z6242,Z2645,Z2645⟩,⟨Z3452,Z7070,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3727,Z7342,(R u1 Z103 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4838,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2102,Z5746,Z2102,Z2102⟩,⟨(R u26 Z2972 26),Z6556,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3939 u38 38),(R (R Z7625 u108 108) u118 118),(R u15 Z320 15)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5135,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2317,(R Z5849 u106 106),Z2317,Z2317⟩,⟨(R u63 Z3128 63),(R Z6710 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4362,(R Z7719 u94 94),(R u76 Z603 76)⟩,⟨(R u26 Z1501 26),(R (R Z5261 u84 84) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2514 49),(R Z6059 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),(R Z6881 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4640,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5605,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u100 Z2687 100),(R Z6287 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3517,Z7109,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3767,Z7384,(R Z164 u36 36)⟩,⟨(R Z1150 u24 24),(R Z4870 u38 38),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2139,(R (R Z5798 u38 38) u106 106),Z2139,Z2139⟩,⟨(R u63 Z3023 63),Z6591,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z390,Z4034,(R Z7647 u108 108),Z390⟩,⟨Z1364,(R Z5161 u38 38),Z1364,Z1364⟩,⟨Z2349,Z5869,Z2349,Z2349⟩,⟨Z3182,Z6745,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z645 79),(R Z4478 u38 38),(R Z7757 u118 118),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5287 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6110,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R Z6971 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4684,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1905,(R Z5656 u106 106),Z1905,Z1905⟩,⟨(R Z2774 u38 38),Z6414,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3579,(R Z7127 u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7164 u108 108),(R u65 Z27 65)⟩,⟨Z917,Z4760,Z917,Z917⟩,⟨(R (R Z1976 u104 104) u118 118),Z5707,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),Z6480,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R Z7434 u94 94),(R u65 Z238 65)⟩,⟨Z1235,Z4895,Z1235,Z1235⟩,⟨Z2189,(R Z5820 u106 106),Z2189,Z2189⟩,⟨Z3085,Z6660,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),Z4176,Z7677,(R u65 Z452 65)⟩,⟨(R u26 Z1405 26),Z5184,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2390,Z5990,Z2390,Z2390⟩,⟨(R u63 Z3234 63),Z6819,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,Z4538,(R Z7845 u108 108),Z695⟩,⟨Z1712,(R Z5310 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2609 49),(R Z6152 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3378,(R Z7036 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3696,Z7329,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z974 18),(R Z4780 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u40 Z2039 40),(R Z5734 u106 106),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2940 113),(R (R Z6527 u94 94) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z288,Z3880,(R Z7578 u94 94),Z288⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5071 u84 84),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2243,Z5836,Z2243,Z2243⟩,⟨Z3112,Z6691,Z3112,Z3112⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4250 u84 84),(R (R Z7695 u94 94) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1467,(R (R Z5238 u38 38) u84 84),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6837 u94 94) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4606 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1797 100),(R Z5491 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2658,Z6248,Z2658,Z2658⟩,⟨Z3460,Z7081,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R Z7347 u94 94),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),Z4848,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2108,Z5750,Z2108,Z2108⟩,⟨(R u26 Z2981 26),(R Z6562 u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R Z7632 u118 118),(R u79 Z340 79)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5140,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2327,Z5853,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6719,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4428,(R (R Z7723 u94 94) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u26 Z1507 26),(R Z5265 u84 84),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2526 113),Z6080,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z6889,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4654 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5621 u38 38),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u49 Z2706 49),Z6292,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,Z7114,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3787,(R (R Z7390 u108 108) u118 118),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 Z1156 88),(R Z4875 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2143,(R Z5803 u38 38),Z2143,Z2143⟩,⟨(R u63 Z3035 63),Z6599,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z406,Z4046,Z7651,Z406⟩,⟨Z1371,(R Z5165 u106 106),Z1371,Z1371⟩,⟨Z2355,Z5938,Z2355,Z2355⟩,⟨Z3196,Z6767,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),Z4494,(R (R Z7761 u108 108) u118 118),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R Z5291 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),Z6124,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z6976,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z768 15),Z4696,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1913,Z5661,Z1913,Z1913⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6432 u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3595,Z7134,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38625 ok38625)
