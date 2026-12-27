import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s21597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 860285394489851912) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 134150351650836) (lf 59926403915789) (lf 59926403915789)) (lf 876645) (lf 3547567)) (node (node (lf 9887652997286160605194) (lf 12819333180) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 68723570745373) (lf 1044942872669356068) (lf 68723570745373) (lf 68723570745373)) (lf 16040943787) (lf 7600815242275805528080)) (node (node (lf 1946378259) (lf 118753631895640) (lf 1946378259) (lf 1946378259)) (node (lf 13960298692) (lf 108864805060676) (lf 13960298692) (lf 13960298692)) (lf 16443662547) (lf 9297942731852075089960)) (node (node (lf 1315075283132653572) (lf 81370034634764) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 7852302357) (lf 9002956971651933814852) (lf 7852302357) (lf 7852302357)) (lf 139104597409980) (lf 7600878309163263246382))) (node (node (node (lf 1409392645) (lf 115455096930316) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 9002893894868871446548) (lf 855780147877691534) (lf 855780147877691534)) (lf 7315693637) (lf 3359067)) (node (node (lf 1187857) (lf 15570821224) (lf 1187857) (lf 1187857)) (node (lf 532543) (lf 1099008059235991588) (lf 532543) (lf 532543)) (lf 16980484331) (lf 8265006115321614434320)) (node (node (lf 51129237020685) (lf 7748299118475156291592) (lf 51129237020685) (lf 51129237020685)) (node (lf 8781650092566125297806) (lf 118761215164496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023667) (lf 7600923341861002149928)) (node (node (lf 1035927981531660455) (lf 93464662720524) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 729175) (lf 8657969217) (lf 1687630))) (node (node (node (lf 11208302727) (lf 936830092729516052) (lf 11208302727) (lf 11208302727)) (node (lf 135801968418983) (lf 1062940778772611108) (lf 135801968418983) (lf 135801968418983)) (lf 16577798375) (lf 3178857)) (node (node (lf 12013707411) (lf 107758515617860) (lf 12013707411) (lf 12013707411)) (node (lf 15369543813) (lf 115460130095146) (lf 15369543813) (lf 15369543813)) (lf 16175194347) (lf 94568469331996)) (node (node (lf 778255) (lf 9127264264) (lf 778255) (lf 778255)) (node (lf 16175079633) (lf 16375513180) (lf 16175079633) (lf 16175079633)) (lf 16510681304) (lf 95669054717996)) (node (node (lf 11342758024) (lf 129749620293644) (lf 11342758024) (lf 11342758024)) (lf 9224371956382669815962) (lf 3490065) (lf 131953610063926))) (node (node (node (lf 92368171745412) (lf 115455096930340) (lf 92368171745412) (lf 92368171745412)) (node (lf 138001394393259) (lf 753700) (lf 138001394393259) (lf 138001394393259)) (lf 15638257833) (lf 3252619)) (node (node (lf 3691175955) (lf 945870283775557712) (lf 3691175955) (lf 3691175955)) (node (lf 1486237360290619402) (lf 13959299128) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 13577380161132323209296) (lf 8043708243428550230044)) (node (node (lf 270365) (lf 1062924286098341896) (lf 270365) (lf 270365)) (node (lf 5973368853) (lf 115454895603768) (lf 5973368853) (lf 5973368853)) (lf 9298289549712696230074) (lf 113261241024556)) (node (node (lf 129205167055019) (lf 1044916484390027284) (lf 129205167055019) (lf 129205167055019)) (lf 778319) (lf 3244331) (lf 131956428636256)))) (node (node (node (node (lf 1106053) (lf 936823495659749384) (lf 1106053) (lf 1106053)) (node (lf 129754989961386) (lf 936830091722686484) (lf 129754989961386) (lf 129754989961386)) (lf 1925349) (lf 3293509)) (node (node (lf 5301739535) (lf 13288333382) (lf 5301739535) (lf 5301739535)) (node (lf 139100906021037) (lf 115454895603748) (lf 139100906021037) (lf 139100906021037)) (lf 9224444023324234301610) (lf 94567664025616)) (node (node (lf 10537361555) (lf 127550328922204) (lf 10537361555) (lf 10537361555)) (node (lf 1695823) (lf 13154091076) (lf 1695823) (lf 1695823)) (lf 16846315731) (lf 1376296)) (node (node (lf 1315106069726666756) (lf 103358119837708) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 135804250415315) (lf 9003056050843736145988) (lf 135804250415315) (lf 135804250415315)) (lf 2056439) (lf 1490998))) (node (node (node (lf 4630683653) (lf 127550328922124) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 936830092528189460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6778560549) (lf 3342685)) (node (node (lf 114908697059465) (lf 16376127604) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564859) (lf 127554489745446) (lf 1564859) (lf 1564859)) (lf 132507057823917) (lf 123154966773776)) (node (node (lf 85837127663781805736280076) (lf 9127100424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 62128917192783) (lf 134154378182736) (lf 62128917192783) (lf 62128917192783)) (lf 16577880279) (lf 119858042454056)) (node (node (lf 1384489) (lf 13556596748) (lf 1384489) (lf 1384489)) (lf 15034163414) (lf 3219847) (lf 1966192))) (node (node (node (lf 11208417415) (lf 81370236551188) (lf 11208417415) (lf 11208417415)) (node (lf 1107989974220062870) (lf 909820588183601188) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16040911015) (lf 3178861)) (node (node (lf 12013756563) (lf 1099000917779185732) (lf 12013756563) (lf 12013756563)) (node (lf 1468229558850871302) (lf 129753781469226) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16040943823) (lf 105563585773596)) (node (node (lf 1319055) (lf 114358336749576) (lf 1319055) (lf 1319055)) (node (lf 6107619411) (lf 8707908135768241799218) (lf 6107619411) (lf 6107619411)) (lf 8389615707) (lf 105564659515436)) (node (node (lf 127554691580040) (lf 1062958370958917644) (lf 127554691580040) (lf 127554691580040)) (lf 8389369947) (lf 3522845) (lf 131954281152576))) (node (node (node (lf 2885787659) (lf 6376095780) (lf 2885787659) (lf 2885787659)) (node (lf 9224227824150619963546) (lf 103358120001572) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16175145129) (lf 3391869)) (node (node (lf 14429642887) (lf 114362027835472) (lf 14429642887) (lf 14429642887)) (node (lf 15772278987) (lf 15570108472) (lf 15772278987) (lf 15772278987)) (lf 132507192074449) (lf 9298140883638609985564)) (node (node (lf 270353) (lf 8560226073697495678984) (lf 270353) (lf 270353)) (node (lf 7852417093) (lf 127550328897592) (lf 7852417093) (lf 7852417093)) (lf 68727329235005) (lf 131952938975276)) (node (node (lf 1053937981860438154) (lf 93468420816916) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1827023) (lf 3506479) (lf 9298167932724164952142)))) (node (node (node (node (lf 1204359) (lf 1062924286098661384) (lf 1204359) (lf 1204359)) (node (lf 15839232173) (lf 1062930883168108564) (lf 15839232173) (lf 15839232173)) (lf 1990891) (lf 3342663)) (node (node (lf 11745239183) (lf 13959422032) (lf 11745239183) (lf 11745239183)) (node (lf 139101174472861) (lf 118753430536228) (lf 139101174472861) (lf 139101174472861)) (lf 68727060930605) (lf 95667175669776)) (node (node (lf 12550627475) (lf 765686706262343688) (lf 12550627475) (lf 12550627475)) (node (lf 114912858300615) (lf 111063962566726) (lf 114912858300615) (lf 114912858300615)) (lf 2007157) (lf 131952670539816)) (node (node (lf 10847144912192706764806) (lf 118753161674764) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 135804250415255) (lf 1098992666073071696) (lf 135804250415255) (lf 135804250415255)) (lf 2023647) (lf 105565599039546))) (node (node (node (lf 13221666949) (lf 9932890132) (lf 13221666949) (lf 13221666949)) (node (lf 133603213598867) (lf 9002956945263654748180) (lf 133603213598867) (lf 133603213598867)) (lf 16443613413) (lf 3440993)) (node (node (lf 114359947894926) (lf 909834889686761540) (lf 114359947894926) (lf 114359947894926)) (node (lf 96718788228421268288241696) (lf 1044926379994841126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15906676909) (lf 9298167898639304491024)) (node (node (lf 87971467575444) (lf 972852292208590856) (lf 87971467575444) (lf 87971467575444)) (node (lf 1513271053890756686) (lf 129756465823826) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16577650871) (lf 8265069178910537269288)) (node (node (lf 31338833174537) (lf 753676) (lf 31338833174537) (lf 31338833174537)) (lf 104576584825608357357895706) (lf 3293449) (lf 131956025983066))) (node (node (node (lf 1122313) (lf 1099000914557960212) (lf 1122313) (lf 1122313)) (node (lf 4362543145) (lf 458788) (lf 4362543145) (lf 4362543145)) (lf 9076870068535266164902) (lf 3342701)) (node (node (lf 1220629) (lf 108858027245638) (lf 1220629) (lf 1220629)) (node (lf 127007486173319) (lf 8707773023381373927466) (lf 127007486173319) (lf 127007486173319)) (lf 16040714415) (lf 102265050841116)) (node (node (lf 1269903) (lf 127552476479496) (lf 1269903) (lf 1269903)) (node (lf 133055538446547) (lf 1098981670956531768) (lf 133055538446547) (lf 133055538446547)) (lf 16980599019) (lf 123156845821996)) (node (node (lf 10994736874783114616842) (lf 1062968266563715084) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 6510321693) (lf 3227941) (lf 123159127523406))) (node (node (node (lf 11476885643) (lf 12819152934) (lf 11476885643) (lf 11476885643)) (node (lf 35738222026781) (lf 6174474276) (lf 35738222026781) (lf 35738222026781)) (lf 7315742795) (lf 85771570872336)) (node (node (lf 5972860937) (lf 1099000918584492112) (lf 5972860937) (lf 5972860937)) (node (lf 15772246155) (lf 108864268189756) (lf 15772246155) (lf 15772246155)) (lf 132507124990160) (lf 6715389554328785485864)) (node (node (lf 6509830161) (lf 8560262102494514708488) (lf 6509830161) (lf 6509830161)) (node (lf 7852499033) (lf 7969876248729490063420) (lf 7852499033) (lf 7852499033)) (lf 114852675792889672121417788) (lf 8265105209906579554348)) (node (node (lf 33538124898341) (lf 108861583835156) (lf 33538124898341) (lf 33538124898341)) (lf 106390194929471084095471648) (lf 3522875) (lf 9298167939321234718810)))) (node (node (node (node (lf 872488965) (lf 1564684) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 9002857866071852417044) (lf 96218744414351) (lf 96218744414351)) (lf 7852597349) (lf 3490127)) (node (node (lf 11745222791) (lf 14967046232) (lf 11745222791) (lf 11745222791)) (node (lf 1135012671898730652) (lf 129749620588580) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 13429788193594314358828) (lf 1179664)) (node (node (lf 14698373275) (lf 1062924286097981448) (lf 14698373275) (lf 14698373275)) (node (lf 131405532717255) (lf 114362765934666) (lf 131405532717255) (lf 131405532717255)) (lf 138554908754148) (lf 8264961092519480180776)) (node (node (lf 100616656707719) (lf 11408850956) (lf 100616656707719) (lf 100616656707719)) (node (lf 9076798002144061472918) (lf 8707908153360427843666) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1126035162746568894) (lf 113262583201856))) (node (node (node (lf 4764803079) (lf 1004410478975811604) (lf 4764803079) (lf 4764803079)) (node (lf 133053390676114) (lf 11140382756) (lf 133053390676114) (lf 133053390676114)) (lf 1892455) (lf 3539297)) (node (node (lf 5570207763) (lf 1004418178778546244) (lf 5570207763) (lf 5570207763)) (node (lf 106115624304800) (lf 103365502009386) (lf 106115624304800) (lf 106115624304800)) (lf 7584211023) (lf 8043537106642709839900)) (node (node (lf 270359) (lf 7674593206973476683784) (lf 270359) (lf 270359)) (node (lf 16174948559) (lf 129756868477016) (lf 16174948559) (lf 16174948559)) (lf 16443580633) (lf 9298167911833444024360)) (node (node (lf 57728185999397) (lf 103358120001548) (lf 57728185999397) (lf 57728185999397)) (lf 1126021967331868874) (lf 3260685) (lf 138554572243056))) (node (node (node (lf 92918464454791) (lf 107758515421220) (lf 92918464454791) (lf 92918464454791)) (node (lf 103916399648939) (lf 13556596772) (lf 103916399648939) (lf 103916399648939)) (lf 1621357445551800360) (lf 3482023)) (node (node (lf 10000416900) (lf 945866978798223434) (lf 10000416900) (lf 10000416900)) (node (lf 126458200121478) (lf 12616958008) (lf 126458200121478) (lf 126458200121478)) (lf 111225898279995991999184976) (lf 119857237147676)) (node (node (lf 1564823) (lf 882780298319167496) (lf 1564823) (lf 1564823)) (node (lf 1089990970954113170) (lf 945864778902454328) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16846315707) (lf 7600878308063751618604)) (node (node (lf 129204361732267) (lf 81367618846740) (lf 129204361732267) (lf 129204361732267)) (lf 1826911) (lf 3162407) (lf 123159664394326))) (node (node (node (lf 15944059559941) (lf 891817740988891178) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723570860061) (lf 103360267517988) (lf 68723570860061) (lf 68723570860061)) (lf 16846266603) (lf 8855139796094808195088)) (node (node (lf 10330573028832359645192) (lf 1044950569250971730) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 15906513099) (lf 12617220156) (lf 15906513099) (lf 15906513099)) (lf 7852679219) (lf 8043555127638289121320)) (node (node (lf 15100813469) (lf 9932275724) (lf 15100813469) (lf 15100813469)) (node (lf 7852466197) (lf 9002983988851651575868) (lf 7852466197) (lf 7852466197)) (lf 139104664527037) (lf 1425454)) (node (node (lf 59927477723179) (lf 118757188632596) (lf 59927477723179) (lf 59927477723179)) (lf 123709958062240) (lf 3440961) (lf 105012487553032))))) (node (node (node (node (node (lf 90117) (lf 882810539452432392) (lf 90117) (lf 90117)) (node (lf 59927477723149) (lf 846758097833099284) (lf 59927477723149) (lf 59927477723149)) (lf 876647) (lf 3178821)) (node (node (lf 9887652997285959254020) (lf 13154902084) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106115557187757) (lf 1098986069003108388) (lf 106115557187757) (lf 106115557187757)) (lf 16846250187) (lf 8264898028930557345808)) (node (node (lf 3959660571) (lf 122610042765400) (lf 3959660571) (lf 3959660571)) (node (lf 15839396042) (lf 114362363281476) (lf 15839396042) (lf 15839396042)) (lf 16443662515) (lf 100066832859176)) (node (node (lf 1315106069726691365) (lf 93461307228172) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 1761367) (lf 972885277826285636) (lf 1761367) (lf 1761367)) (lf 1056879) (lf 105564793733166))) (node (node (node (lf 2483134469) (lf 122609640030220) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 8707754996888236507156) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7315693605) (lf 3391835)) (node (node (lf 44531361882121) (lf 15570108511) (lf 44531361882121) (lf 44531361882121)) (node (lf 516155) (lf 11140530214) (lf 516155) (lf 516155)) (lf 15906726061) (lf 113259361976336)) (node (node (lf 51131384569877) (lf 666607517815701512) (lf 51131384569877) (lf 51131384569877)) (node (lf 8781650092566125265038) (lf 13959397456) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023655) (lf 8265006128515753967656)) (node (node (lf 1035923583082487942) (lf 458764) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6510288983) (lf 8657838145) (lf 1753174))) (node (node (node (lf 13355786375) (lf 945837291984273428) (lf 13355786375) (lf 13355786375)) (node (lf 135801968320663) (lf 11408850980) (lf 135801968320663) (lf 135801968320663)) (lf 15638257863) (lf 3211625)) (node (node (lf 14161191059) (lf 122608700588100) (lf 14161191059) (lf 14161191059)) (node (lf 15302434948) (lf 118758665027626) (lf 15302434948) (lf 15302434948)) (lf 16175194343) (lf 95667980976156)) (node (node (lf 86441664369572614215221262) (lf 103363220307976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15101206673) (lf 129757942218856) (lf 15101206673) (lf 15101206673)) (lf 16376463576) (lf 8264925065921484406828)) (node (node (lf 15570641062) (lf 972880879511109644) (lf 15570641062) (lf 15570641062)) (lf 6510321755) (lf 3424537) (lf 105565599039546))) (node (node (node (lf 92368641532038) (lf 122609640030244) (lf 92368641532038) (lf 92368641532038)) (node (lf 7010609527555859234970) (lf 15570108452) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16175145189) (lf 3449251)) (node (node (lf 12282159251) (lf 945870277333106768) (lf 12282159251) (lf 12282159251)) (node (lf 1486246156383641610) (lf 14093533240) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 13577380161132188991568) (lf 8265069172313467502620)) (node (node (lf 2214830097) (lf 846751502910849032) (lf 2214830097) (lf 2214830097)) (node (lf 6241804357) (lf 1062964968028782648) (lf 6241804357) (lf 6241804357)) (lf 2072701) (lf 117659287601196)) (node (node (lf 129204361715851) (lf 1062930883167944724) (lf 129204361715851) (lf 129204361715851)) (lf 1843423) (lf 3309867) (lf 138553498501216)))) (node (node (node (node (lf 1138821) (lf 74773166784520) (lf 1138821) (lf 1138821)) (node (lf 15839109290) (lf 945837291111645204) (lf 15839109290) (lf 15839109290)) (lf 1990885) (lf 3342661)) (node (node (lf 5301985295) (lf 13557555274) (lf 5301985295) (lf 5301985295)) (node (lf 139100906021021) (lf 1044950569250865188) (lf 139100906021021) (lf 139100906021021)) (lf 1941613) (lf 7600833256674315042832)) (node (node (lf 10537361547) (lf 1062977062656868447) (lf 10537361547) (lf 10537361547)) (node (lf 44535523139655) (lf 127556503011396) (lf 44535523139655) (lf 44535523139655)) (lf 16846315699) (lf 117659019165736)) (node (node (lf 1368103) (lf 108856349065228) (lf 1368103) (lf 1368103)) (node (lf 119311441748119) (lf 1062958370959097926) (lf 119311441748119) (lf 119311441748119)) (lf 2056431) (lf 119858981978166))) (node (node (node (lf 4630814725) (lf 105013292859412) (lf 4630814725) (lf 4630814725)) (node (lf 1378164161762451474) (lf 9002947938064399990804) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 15906709733) (lf 3318163)) (node (node (lf 114909770817673) (lf 16375513183) (lf 114909770817673) (lf 114909770817673)) (node (lf 1564855) (lf 129753513033766) (lf 1564855) (lf 1564855)) (lf 16980517101) (lf 131951059927056)) (node (node (lf 103914386186389) (lf 74770549080072) (lf 103914386186389) (lf 103914386186389)) (node (lf 53331750412305) (lf 118761349382226) (lf 53331750412305) (lf 53331750412305)) (lf 16577880247) (lf 123156577386536)) (node (node (lf 31338833174565) (lf 13959299084) (lf 31338833174565) (lf 31338833174565)) (lf 1794139) (lf 3293443) (lf 2064508))) (node (node (node (lf 13355901063) (lf 1044916484390510612) (lf 13355901063) (lf 13355901063)) (node (lf 9076653868811560468630) (lf 972870983906312228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577781959) (lf 3195245)) (node (node (lf 14161240211) (lf 909835982755938374) (lf 14161240211) (lf 14161240211)) (node (lf 1468229559387742214) (lf 134151828045866) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16040943791) (lf 1277980)) (node (node (lf 1564833) (lf 115457848393736) (lf 1564833) (lf 1564833)) (node (lf 133605361377491) (lf 882808885621522488) (lf 133605361377491) (lf 133605361377491)) (lf 8389615675) (lf 1409068)) (node (node (lf 15570641032) (lf 115454895603724) (lf 15570641032) (lf 15570641032)) (lf 6241869853) (lf 3359007) (lf 138551351017536))) (node (node (node (lf 5033271307) (lf 14966030372) (lf 5033271307) (lf 5033271307)) (node (lf 9224227823600260169882) (lf 108856349229092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1080992019110461608) (lf 3416479)) (node (node (lf 14429905047) (lf 114355585384528) (lf 14429905047) (lf 14429905047)) (node (lf 13893197963) (lf 15838576696) (lf 13893197963) (lf 13893197963)) (lf 132507057856721) (lf 8855446047466539712540)) (node (node (lf 532513) (lf 945830694713180168) (lf 532513) (lf 532513)) (node (lf 5570600981) (lf 129749620588600) (lf 5570600981) (lf 5570600981)) (lf 68726792364093) (lf 138550008840236)) (node (node (lf 1053944578930204810) (lf 9932570644) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1843297) (lf 3162419) (lf 9298239990318203011150)))) (node (node (node (node (lf 1204363) (lf 1098983321566609416) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1098959680723943444) (lf 1433647) (lf 1433647)) (lf 133056612319460) (lf 3162443)) (node (node (lf 13892722831) (lf 14093639762) (lf 13892722831) (lf 13892722831)) (node (lf 139100905906333) (lf 1044953867785797668) (lf 139100905906333) (lf 139100905906333)) (lf 13429734148749317144620) (lf 100065222246416)) (node (node (lf 14698111123) (lf 9126903816) (lf 14698111123) (lf 14698111123)) (node (lf 131405666967755) (lf 114362497499206) (lf 131405666967755) (lf 131405666967755)) (lf 1675407238955417700) (lf 138549740404776)) (node (node (lf 100617059377319) (lf 6174310412) (lf 100617059377319) (lf 100617059377319)) (node (lf 9076798002144061571270) (lf 972892974407680082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023615) (lf 1523770))) (node (node (node (lf 107762072748165) (lf 14966489108) (lf 107762072748165) (lf 107762072748165)) (node (lf 102266796662930) (lf 972858889547218964) (lf 102266796662930) (lf 102266796662930)) (lf 15906676933) (lf 3473761)) (node (node (lf 114359947894920) (lf 909834883244310596) (lf 114359947894920) (lf 114359947894920)) (node (lf 11806492703664705601568) (lf 1062940778772758566) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16980484269) (lf 9298239956233342550032)) (node (node (lf 103364831715482) (lf 74772964999176) (lf 103364831715482) (lf 103364831715482)) (node (lf 1513262256791076880) (lf 134154512400466) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16577896681) (lf 8855364989270316662824)) (node (node (lf 57728185999399) (lf 15570108428) (lf 57728185999399) (lf 57728185999399)) (lf 138003407855819) (lf 3326217) (lf 138553095848026))) (node (node (node (lf 1140924423) (lf 1564708) (lf 1140924423) (lf 1140924423)) (node (lf 1531963) (lf 12616957988) (lf 1531963) (lf 1531963)) (lf 1908841) (lf 3285391)) (node (node (lf 237589) (lf 1044943972181205062) (lf 237589) (lf 237589)) (node (lf 126458200178887) (lf 8707836073776157229098) (lf 126458200178887) (lf 126458200178887)) (lf 8855513644349823500462) (lf 105563585773596)) (node (node (lf 1564827) (lf 129751499767816) (lf 1564827) (lf 1564827)) (node (lf 119861130453138) (lf 936856480001851448) (lf 119861130453138) (lf 119861130453138)) (lf 16980599003) (lf 131952938975276)) (node (node (lf 10994736881380184383498) (lf 134148203970572) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 68725987057693) (lf 3260709) (lf 131955220676686))) (node (node (node (lf 13624369291) (lf 909818390569893926) (lf 13624369291) (lf 13624369291)) (node (lf 68723839311931) (lf 127550328602660) (lf 68723839311931) (lf 68723839311931)) (lf 7315742763) (lf 85771570872336)) (node (node (lf 5973155861) (lf 1004421478253002834) (lf 5973155861) (lf 5973155861)) (node (lf 129207314800843) (lf 111063291478076) (lf 129207314800843) (lf 129207314800843)) (lf 132507124957392) (lf 6862963506918730334248)) (node (node (lf 6510092321) (lf 1062924286098636808) (lf 6510092321) (lf 6510092321)) (node (lf 6241853461) (lf 9002893916859104002108) (lf 6241853461) (lf 6241853461)) (lf 139105067245805) (lf 8855446056262632734764)) (node (node (lf 24741897609229) (lf 111060607123476) (lf 24741897609229) (lf 24741897609229)) (lf 106390194929471083827036192) (lf 3350935) (lf 9298240000213807661152)))) (node (node (node (node (lf 1409359877) (lf 778252) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 7748515297854340235284) (lf 131403384971431) (lf 131403384971431)) (lf 7047258181) (lf 3178833)) (node (node (lf 13892706439) (lf 1564764) (lf 13892706439) (lf 13892706439)) (node (lf 9298023808194401632412) (lf 134148203970596) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 139104396091627) (lf 123154966773776)) (node (node (lf 8043618171440365453450) (lf 666607514057605128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 131405532684431) (lf 118760812511306) (lf 131405532684431) (lf 131405532684431)) (lf 7986896983) (lf 9297978760649094119464)) (node (node (lf 127005875314855) (lf 846770192460890124) (lf 127005875314855) (lf 127005875314855)) (node (lf 9076798001593970114710) (lf 1098997064119582808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067553) (lf 119859653066816))) (node (node (node (lf 4765048839) (lf 891794096455729172) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376620322962) (lf 91263223513124) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 7047274567) (lf 3162467)) (node (node (lf 5570453523) (lf 972885278027612228) (lf 5570453523) (lf 5570453523)) (node (lf 12953567392) (lf 107763548586026) (lf 12953567392) (lf 12953567392)) (lf 7584210991) (lf 8264898035527627112476)) (node (node (lf 270351) (lf 7969741112153366380552) (lf 270351) (lf 270351)) (node (lf 14027448465) (lf 134154915053656) (lf 14027448465) (lf 14027448465)) (lf 135256306680024) (lf 9298239969427482083368)) (node (node (lf 57727112224777) (lf 107756703383564) (lf 57727112224777) (lf 57727112224777)) (lf 999919527894007962) (lf 3293453) (lf 105565330604086))) (node (node (node (lf 92918464454789) (lf 108858027065380) (lf 92918464454789) (lf 92918464454789)) (node (lf 103916399648923) (lf 13959299108) (lf 103916399648923) (lf 103916399648923)) (lf 1621357445551783976) (lf 3506545)) (node (node (lf 85771907383428) (lf 972888576562495562) (lf 85771907383428) (lf 85771907383428)) (node (lf 1035945575865442438) (lf 13153894456) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 13577380161132323242088) (lf 123155772080156)) (node (node (lf 1564815) (lf 936823494652919816) (lf 1564815) (lf 1564815)) (node (lf 6241853523) (lf 1098987168514752568) (lf 6241853523) (lf 6241853523)) (lf 16846250203) (lf 102266124582956)) (node (node (lf 102815948431499) (lf 909808493555646484) (lf 102815948431499) (lf 102815948431499)) (lf 794719) (lf 3227943) (lf 123159932829786))) (node (node (node (lf 24740957921293) (lf 936853737262678058) (lf 24740957921293) (lf 24740957921293)) (node (lf 35738221912093) (lf 1044938474622779428) (lf 35738221912093) (lf 35738221912093)) (lf 15906726091) (lf 6346436645261274316816)) (node (node (lf 10330573028833030750216) (lf 1062972121699680338) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 15906463941) (lf 127555966140476) (lf 15906463941) (lf 15906463941)) (lf 7718199347) (lf 8264916056523206393896)) (node (node (lf 12953329809) (lf 81367618715660) (lf 12953329809) (lf 12953329809)) (node (lf 7852499013) (lf 1044938474623041596) (lf 7852499013) (lf 7852499013)) (lf 139105000128748) (lf 119858445107246)) (node (node (lf 59926403964941) (lf 9932865556) (lf 59926403964941) (lf 59926403964941)) (lf 123709957996704) (lf 3473729) (lf 74773166325768))))) (node (node (node (node (node (lf 90119) (lf 909832137216704520) (lf 90119) (lf 90119)) (node (lf 130304812884139) (lf 882786895388934164) (lf 130304812884139) (lf 130304812884139)) (lf 1594336947366314084) (lf 3195205)) (node (node (lf 9887652997286160605188) (lf 13154115652) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 139101174472891) (lf 1062958370958917668) (lf 139101174472891) (lf 139101174472891)) (lf 16846250155) (lf 8855193839290336739344)) (node (node (lf 6107144219) (lf 1062972122102333528) (lf 6107144219) (lf 6107144219)) (node (lf 15839346884) (lf 115461874925636) (lf 15839346884) (lf 15839346884)) (lf 16577880275) (lf 102265856147496)) (node (node (lf 10773348923201055662084) (lf 294924) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 48934106587207) (lf 9002983993249698086980) (lf 48934106587207) (lf 48934106587207)) (lf 1056863) (lf 123156980039726))) (node (node (node (lf 4630618117) (lf 118753631862796) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 7748569341049868779540) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7852564549) (lf 3178845)) (node (node (lf 10035389081661512728588) (lf 15839256684) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 516143) (lf 103365233573926) (lf 516143) (lf 516143)) (lf 139104396091621) (lf 117657408552976)) (node (node (lf 51131384569869) (lf 8707529810309797806088) (lf 51131384569869) (lf 51131384569869)) (node (lf 8781650092016033906830) (lf 127557308317776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023639) (lf 9298023796645367906344)) (node (node (lf 1035927981128999046) (lf 12616957964) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 794713) (lf 3162371) (lf 1785946))) (node (node (node (lf 11208351879) (lf 1004418175557320724) (lf 11208351879) (lf 11208351879)) (node (lf 1107989974220161190) (lf 846770192460890148) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15638257831) (lf 3309929)) (node (node (lf 12013723795) (lf 1044942872669577284) (lf 12013723795) (lf 12013723795)) (node (lf 1468229559387799623) (lf 11409260586) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16175194319) (lf 100066027552796)) (node (node (lf 1319067) (lf 107761266884616) (lf 1319067) (lf 1319067)) (node (lf 16174948497) (lf 134155988795496) (lf 16174948497) (lf 16174948497)) (lf 2056315) (lf 100067101294636)) (node (node (lf 127554691580040) (lf 103360267517964) (lf 127554691580040) (lf 127554691580040)) (lf 68725987057755) (lf 3391773) (lf 123157785346106))) (node (node (node (lf 92368641532036) (lf 118753631862820) (lf 92368641532036) (lf 92368641532036)) (node (lf 9224227824150620029098) (lf 15838576676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 132506789388457) (lf 3187075)) (node (node (lf 14429642899) (lf 1004418179583852624) (lf 14429642899) (lf 14429642899)) (node (lf 1486246157188947978) (lf 14496235576) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 132507192107241) (lf 8855364982673246896156)) (node (node (lf 4362346525) (lf 8560136001704948105224) (lf 4362346525) (lf 4362346525)) (node (lf 7852499027) (lf 1098993765584617528) (lf 7852499027) (lf 7852499027)) (lf 68727329366109) (lf 119858310889516)) (node (node (lf 837765199746654346) (lf 1098959680723779604) (lf 837765199746654346) (lf 837765199746654346)) (lf 1827035) (lf 3359023) (lf 8043744299713359953998)))) (node (node (node (node (lf 1204357) (lf 1044909887320743944) (lf 1204357) (lf 1204357)) (node (lf 129754989961386) (lf 81370034929684) (lf 129754989961386) (lf 129754989961386)) (lf 1925351) (lf 3162439)) (node (node (lf 9731956875) (lf 13556768842) (lf 9731956875) (lf 9731956875)) (node (lf 106115557073053) (lf 1062964968028782628) (lf 106115557073053) (lf 106115557073053)) (lf 68727060930667) (lf 8264916043329066860560)) (node (node (lf 12550643867) (lf 666607512983797768) (lf 12550643867) (lf 12550643867)) (node (lf 100949364644900102929465358) (lf 129755526299716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16309182643) (lf 119858042454056)) (node (node (lf 30239724216359) (lf 111055640756236) (lf 30239724216359) (lf 30239724216359)) (node (lf 135804250415303) (lf 945870277131780176) (lf 135804250415303) (lf 135804250415303)) (lf 2056415) (lf 123157516910646))) (node (node (node (lf 10000343173) (lf 81370236092436) (lf 10000343173) (lf 10000343173)) (node (lf 133603213631667) (lf 7969939277134040809492) (lf 133603213631667) (lf 133603213631667)) (lf 16443580645) (lf 3375457)) (node (node (lf 87970662170760) (lf 891820491177246788) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564847) (lf 945847186716295206) (lf 1564847) (lf 1564847)) (lf 16175177901) (lf 138548129792016)) (node (node (lf 103914654638229) (lf 846751500763168776) (lf 103914654638229) (lf 103914654638229)) (node (lf 62127843434513) (lf 14093615186) (lf 62127843434513) (lf 62127843434513)) (lf 16577781975) (lf 131952670539816)) (node (node (lf 22542605918217) (lf 14093533196) (lf 22542605918217) (lf 22542605918217)) (lf 51133398278219) (lf 3318163) (lf 123159127523406))) (node (node (node (lf 13356032135) (lf 1062930883168428052) (lf 13356032135) (lf 13356032135)) (node (lf 4362543159) (lf 93464662720548) (lf 4362543159) (lf 4362543159)) (lf 16577781927) (lf 3244397)) (node (node (lf 14161436819) (lf 936857586962661446) (lf 14161436819) (lf 14161436819)) (node (lf 12027736550504854511622) (lf 846770194608521258) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16040911055) (lf 131951865233436)) (node (node (lf 1826977) (lf 118756383326216) (lf 1826977) (lf 1826977)) (node (lf 133605092909203) (lf 103360267518008) (lf 133605092909203) (lf 133605092909203)) (lf 8255135803) (lf 117659287601196)) (node (node (lf 1400875) (lf 1098993765584617484) (lf 1400875) (lf 1400875)) (lf 68725718605853) (lf 3178789) (lf 117661569302606))) (node (node (node (lf 5033517067) (lf 127550328922148) (lf 5033517067) (lf 5033517067)) (node (lf 1548349) (lf 114354578456612) (lf 1548349) (lf 1548349)) (lf 1925227) (lf 3359103)) (node (node (lf 963870385950048390) (lf 1044949469739343952) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15772377291) (lf 16375513144) (lf 15772377291) (lf 15772377291)) (lf 1085498367919587536) (lf 9298167905236374257692)) (node (node (lf 794657) (lf 9002956938666584981512) (lf 794657) (lf 794657)) (node (lf 7852417045) (lf 134148203970616) (lf 7852417045) (lf 7852417045)) (lf 114852675792889672658419804) (lf 8265069181109560524844)) (node (node (lf 1053944579064422538) (lf 103364025614356) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 106389051217826615441096736) (lf 3359035) (lf 9298140915524447191126)))) (node (node (node (node (lf 80273610948740) (lf 81370235961356) (lf 80273610948740) (lf 80273610948740)) (node (lf 11142328850567594852366) (lf 7231970434992514236436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1876069) (lf 3195211)) (node (node (lf 11745222795) (lf 14497079384) (lf 11745222795) (lf 11745222795)) (node (lf 864795044787617948) (lf 1062968266563715108) (lf 864795044787617948) (lf 864795044787617948)) (lf 13429788193594314407980) (lf 102264245534736)) (node (node (lf 12550627467) (lf 74770548883464) (lf 12550627467) (lf 12550627467)) (node (lf 131405666967751) (lf 13288308806) (lf 131405666967751) (lf 131405666967751)) (lf 16980549875) (lf 100066832859176)) (node (node (lf 96218610196615) (lf 127550328438796) (lf 96218610196615) (lf 96218610196615)) (node (lf 8191327264458147414166) (lf 9002984000946279481426) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1958111) (lf 138550948364346))) (node (node (node (lf 1105927) (lf 882810540257738772) (lf 1105927) (lf 1105927)) (node (lf 133053390700723) (lf 9002983966861419020308) (lf 133053390700723) (lf 133053390700723)) (lf 16443547845) (lf 3490145)) (node (node (lf 1204243) (lf 936856481008582724) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705568800) (lf 8560226090190170095654) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9298240007368016167084) (lf 92369446043676)) (node (node (lf 103364630364308) (lf 1062924286098178056) (lf 103364630364308) (lf 103364630364308)) (node (lf 1513271052884099088) (lf 14496268376) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16577896665) (lf 8265105207707556298792)) (node (node (lf 57727112241161) (lf 15838576652) (lf 57727112241161) (lf 57727112241161)) (lf 120410684874907) (lf 3178765) (lf 131956428636256))) (node (node (node (lf 2751602697) (lf 778276) (lf 2751602697) (lf 2751602697)) (node (lf 94905178124558541550665754) (lf 13153894436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13282160193960349040680) (lf 3375473)) (node (node (lf 85771907383428) (lf 936859785985917002) (lf 85771907383428) (lf 85771907383428)) (node (lf 117661570228358) (lf 8707908131370195288106) (lf 117661570228358) (lf 117661570228358)) (lf 1974385) (lf 8265006121918684200988)) (node (node (lf 1826971) (lf 134149546344456) (lf 1826971) (lf 1826971)) (node (lf 133055269986450) (lf 945863679390810168) (lf 133055269986450) (lf 133055269986450)) (lf 16980598971) (lf 138550008840236)) (node (node (lf 102816082665643) (lf 1062977062656868364) (lf 102816082665643) (lf 102816082665643)) (lf 8389369885) (lf 3309861) (lf 138552290541646))) (node (node (node (lf 13624500363) (lf 12819185706) (lf 13624500363) (lf 13624500363)) (node (lf 33539064438813) (lf 129749620293668) (lf 33539064438813) (lf 33539064438813)) (lf 7181262891) (lf 7600761199080276983824)) (node (node (lf 5973155849) (lf 115455097012306) (lf 5973155849) (lf 5973155849)) (node (lf 1053962173398212746) (lf 114361826410556) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 132506990739664) (lf 7084324435803647606824)) (node (node (lf 10805813393) (lf 1098953083654471688) (lf 10805813393) (lf 10805813393)) (node (lf 7852466245) (lf 891816086486958140) (lf 7852466245) (lf 7852466245)) (lf 139105067245757) (lf 100067235512366)) (node (node (lf 59926403964965) (lf 114359142055956) (lf 59926403964965) (lf 59926403964965)) (lf 123709622460577) (lf 3375425) (lf 105012487356424)))) (node (node (node (node (lf 2483101701) (lf 107764957872140) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 7969876226739257507860) (lf 131403384971407) (lf 131403384971407)) (lf 7047258149) (lf 3211601)) (node (node (lf 13892968591) (lf 778332) (lf 13892968591) (lf 13892968591)) (node (lf 1135011022429847708) (lf 1062977062656868388) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16175177963) (lf 138548129792016)) (node (node (lf 1286173) (lf 81372987424776) (lf 1286173) (lf 1286173)) (node (lf 8781650092566125297862) (lf 13556744266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7986896951) (lf 102265856147496)) (node (node (lf 127005875364007) (lf 891806189405683724) (lf 127005875364007) (lf 127005875364007)) (lf 1777753) (lf 8658067521) (lf 123158187999296))) (node (node (node (lf 9597689991) (lf 909808494965243924) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 936839987327189028) (lf 1499191) (lf 1499191)) (lf 7047274535) (lf 3195235)) (node (node (lf 10134659219) (lf 1004421477313478724) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 111062083518506) (lf 1613893) (lf 1613893)) (lf 7449927727) (lf 9297915703657241051164)) (node (node (lf 221199) (lf 8707610875103090622472) (lf 221199) (lf 221199)) (node (lf 132506252353743) (lf 15570108508) (lf 132506252353743) (lf 132506252353743)) (lf 16510779624) (lf 95669054717996)) (node (node (lf 57728185999369) (lf 6174474252) (lf 57728185999369) (lf 57728185999369)) (lf 1126021967331868826) (lf 3326221) (lf 9298023804341949300790))) (node (node (node (lf 79174032212100) (lf 111057050353700) (lf 79174032212100) (lf 79174032212100)) (node (lf 138001394393267) (lf 14093533220) (lf 138001394393267) (lf 138001394393267)) (lf 16175145191) (lf 3539313)) (node (node (lf 10470203524) (lf 111057050501194) (lf 10470203524) (lf 10470203524)) (node (lf 1663051) (lf 13288128568) (lf 1663051) (lf 1663051)) (lf 13577312605488510992464) (lf 131951865233436)) (node (node (lf 8191210140627507527822) (lf 945830694041878536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973368901) (lf 1062960569982206008) (lf 5973368901) (lf 5973368901)) (lf 16846250171) (lf 105564659515436)) (node (node (lf 129205167038635) (lf 945837291111481364) (lf 129205167038635) (lf 129205167038635)) (lf 778331) (lf 3162411) (lf 131956025983066))) (node (node (node (lf 80999653353768227677749252) (lf 93464864456746) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 68723839311917) (lf 945863679390810148) (lf 68723839311917) (lf 68723839311917)) (lf 15906726059) (lf 92368640737296)) (node (node (lf 10330573028833030733832) (lf 1098993770618060882) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 15906513093) (lf 129754989428796) (lf 15906513093) (lf 15906513093)) (lf 16577896691) (lf 95668786282536)) (node (node (lf 15100813457) (lf 945837291111350284) (lf 15100813457) (lf 15100813457)) (node (lf 6241689621) (lf 7969939303522319876164) (lf 6241689621) (lf 6241689621)) (lf 139105000128700) (lf 123156980039726)) (node (node (lf 33538124849165) (lf 127553281785876) (lf 33538124849165) (lf 33538124849165)) (lf 1013431976446263456) (lf 3506497) (lf 860280996443275272))))) (node (node (node (node (node (lf 1161938600137375748) (lf 909801897895477256) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12617883818) (lf 891794094777892884) (lf 12617883818) (lf 12617883818)) (lf 1892581) (lf 3227973)) (node (node (lf 3154255887) (lf 13289119814) (lf 3154255887) (lf 3154255887)) (node (lf 103916399599773) (lf 1044949469739221028) (lf 103916399599773) (lf 103916399599773)) (lf 15772246187) (lf 94567664025616)) (node (node (lf 6107389979) (lf 1099000919121363032) (lf 6107389979) (lf 6107389979)) (node (lf 15839396036) (lf 118760409858116) (lf 15839396036) (lf 15839396036)) (lf 16577880243) (lf 105564391079976)) (node (node (lf 1315106069458231300) (lf 3758391308) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 119311441748167) (lf 1098986069003305028) (lf 119311441748167) (lf 119311441748167)) (lf 115457138689183988937637950) (lf 8265069182209072152622))) (node (node (node (lf 2483200005) (lf 122610042732556) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664227982) (lf 7969930269934786052116) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7852564517) (lf 3277149)) (node (node (lf 10035389081661512728584) (lf 15838576735) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1581247) (lf 114360350015526) (lf 1581247) (lf 1581247)) (lf 16175177957) (lf 119856431841296)) (node (node (lf 85837127663781805736280084) (lf 765686706262540296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1712209) (lf 129756331606096) (lf 1712209) (lf 1712209)) (lf 2023607) (lf 113260972589096)) (node (node (lf 1035927981531652230) (lf 13153894412) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15101272279) (lf 3187075) (lf 1835104))) (node (node (node (lf 13355835527) (lf 972858889748545556) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974220161174) (lf 891806189405683748) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16040911047) (lf 3342697)) (node (node (lf 14161207443) (lf 1062957271447494724) (lf 14161207443) (lf 14161207443)) (node (lf 1468220762757849094) (lf 127554758180906) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16175194287) (lf 102265050841116)) (node (node (lf 1319063) (lf 111059801817096) (lf 1319063) (lf 1319063)) (node (lf 1080987069898670224) (lf 134156257230956) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8389615731) (lf 102266124582956)) (node (node (lf 127554691580040) (lf 1044942872669356044) (lf 127554691580040) (lf 127554691580040)) (lf 53332555816989) (lf 3490077) (lf 123158187999296))) (node (node (node (lf 1138699) (lf 122610042732580) (lf 1138699) (lf 1138699)) (node (lf 9224227824150620029082) (lf 16375513124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15638241449) (lf 3219847)) (node (node (lf 12282159239) (lf 972891875097378896) (lf 12282159239) (lf 12282159239)) (node (lf 14698537163) (lf 753720) (lf 14698537163) (lf 14698537163)) (lf 132507192107217) (lf 8265123215508996046876)) (node (node (lf 6509830173) (lf 7969930263337716285448) (lf 6509830173) (lf 6509830173)) (node (lf 6241804309) (lf 118753430536248) (lf 6241804309) (lf 6241804309)) (lf 68727329366077) (lf 123156845821996)) (node (node (lf 1053944579064430763) (lf 747678905762365460) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1827031) (lf 3408175) (lf 8265105228598277226574)))) (node (node (node (node (lf 1138823) (lf 1062954524547579912) (lf 1138823) (lf 1138823)) (node (lf 129754989961386) (lf 1044916484390191124) (lf 129754989961386) (lf 129754989961386)) (lf 1990887) (lf 3293511)) (node (node (lf 9731956871) (lf 13960208464) (lf 9731956871) (lf 9731956871)) (node (lf 139101174472877) (lf 1098993765584617508) (lf 139101174472877) (lf 139101174472877)) (lf 68727060930661) (lf 8855211853688846254096)) (node (node (lf 14698127515) (lf 74769206706184) (lf 14698127515) (lf 14698127515)) (node (lf 100949364644900102929432590) (lf 134153572876356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224480056519836713138) (lf 123156577386536)) (node (node (lf 10847144907794660253702) (lf 115454224138252) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 119311441649815) (lf 9002956978249003581520) (lf 119311441649815) (lf 119311441649815)) (lf 2023663) (lf 138550679928886))) (node (node (node (lf 13221568645) (lf 12819005460) (lf 13221568645) (lf 13221568645)) (node (lf 133602945163411) (lf 945837291782946836) (lf 133602945163411) (lf 133602945163411)) (lf 15638241477) (lf 3408225)) (node (node (lf 114358941237384) (lf 891820484734795844) (lf 114358941237384) (lf 114358941237384)) (node (lf 1581121) (lf 91265639579686) (lf 1581121) (lf 1581121)) (lf 16980484325) (lf 9298086833846011674640)) (node (node (lf 846764701413228692) (lf 936823494652755976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 62128917192721) (lf 127557442535506) (lf 62128917192721) (lf 62128917192721)) (lf 16577781943) (lf 138549740404776)) (node (node (lf 57727112241189) (lf 14496235532) (lf 57727112241189) (lf 57727112241189)) (lf 104576584825608357357961242) (lf 3211529) (lf 123159932829786))) (node (node (node (lf 7305658333200028598407) (lf 1098983322371915796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825655849) (lf 1044928579017981988) (lf 3825655849) (lf 3825655849)) (lf 15503777959) (lf 3309933)) (node (node (lf 7748434236364146507923) (lf 936857580520210502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127008023109831) (lf 8707755008982864412714) (lf 127008023109831) (lf 127008023109831)) (lf 16040911023) (lf 138548935098396)) (node (node (lf 1269911) (lf 9127559176) (lf 1269911) (lf 1269911)) (node (lf 133605361344659) (lf 1044938474622779448) (lf 133605361344659) (lf 133605361344659)) (lf 16980599027) (lf 119858310889516)) (node (node (lf 32438747504683) (lf 118753430536204) (lf 32438747504683) (lf 32438747504683)) (lf 8389402717) (lf 3195173) (lf 119860592590926))) (node (node (node (lf 11476787339) (lf 129749620613156) (lf 11476787339) (lf 11476787339)) (node (lf 35738222026797) (lf 115454224302116) (lf 35738222026797) (lf 35738222026797)) (lf 8255283307) (lf 3383707)) (node (node (lf 3825377289) (lf 1062963868517261392) (lf 3825377289) (lf 3825377289)) (node (lf 14698504331) (lf 107764756545596) (lf 14698504331) (lf 14698504331)) (lf 132507124990184) (lf 94569274638376)) (node (node (lf 4362346513) (lf 972852292477452296) (lf 4362346513) (lf 4362346513)) (node (lf 6241853509) (lf 1099008059235991608) (lf 6241853509) (lf 6241853509)) (lf 114852675792889672658288700) (lf 8855364991469339918380)) (node (node (lf 1417261) (lf 107762072190996) (lf 1417261) (lf 1417261)) (lf 106390194929471084095537184) (lf 3391803) (lf 8855446081551400173658)))) (node (node (node (node (lf 1089541) (lf 105014769303564) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594819598) (lf 7969840197942238478356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7315726437) (lf 3293515)) (node (node (lf 13892706443) (lf 14496292952) (lf 13892706443) (lf 13892706443)) (node (lf 1135012671898730668) (lf 127550328897572) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 13429788191944845590572) (lf 105562780467216)) (node (node (lf 14698111115) (lf 846751500762972168) (lf 14698111115) (lf 14698111115)) (node (lf 114912858267791) (lf 129755660517446) (lf 114912858267791) (lf 114912858267791)) (lf 16980549861) (lf 7600878305864728363048)) (node (node (lf 127005338443943) (lf 91263223513100) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076798002144061571222) (lf 1098993765584699474) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1958079) (lf 1572928))) (node (node (node (lf 2617319431) (lf 882786897200971796) (lf 2617319431) (lf 2617319431)) (node (lf 133053122240658) (lf 1062930883168403476) (lf 133053122240658) (lf 133053122240658)) (lf 1099008067021611204) (lf 3514795)) (node (node (lf 3422724115) (lf 945863680263340100) (lf 3422724115) (lf 3422724115)) (node (lf 12953567420) (lf 11408965674) (lf 12953567420) (lf 12953567420)) (lf 1957999) (lf 92369446043676)) (node (node (lf 103364831715476) (lf 91268592222216) (lf 103364831715476) (lf 103364831715476)) (node (lf 15101206735) (lf 127557845188696) (lf 15101206735) (lf 15101206735)) (lf 16577798361) (lf 8855446054063609479208)) (node (node (lf 31338833158153) (lf 16375513100) (lf 31338833158153) (lf 31338833158153)) (lf 138003407855771) (lf 3244301) (lf 138553498501216))) (node (node (node (lf 9740061023700435124228) (lf 12818251812) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 94905178124558541550600218) (lf 13288128548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1621353597059760168) (lf 3457393)) (node (node (lf 10470203538) (lf 936859779543466058) (lf 10470203538) (lf 10470203538)) (node (lf 126457663250566) (lf 11945836594) (lf 126457663250566) (lf 126457663250566)) (lf 62129722695761) (lf 113260167282716)) (node (node (lf 1237135) (lf 846751500763332616) (lf 1237135) (lf 1237135)) (node (lf 133055538421906) (lf 1098986069003108408) (lf 133055538421906) (lf 133055538421906)) (lf 16846315739) (lf 7084369473998944649260)) (node (node (lf 96218878664843) (lf 9932406804) (lf 96218878664843) (lf 96218878664843)) (lf 12839492374438441861148) (lf 3326245) (lf 119861129461846))) (node (node (node (lf 909820593553129611) (lf 882810541734133802) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 68723570860077) (lf 134148203675684) (lf 68723570860077) (lf 68723570860077)) (lf 16040960235) (lf 8264843985735028801552)) (node (node (lf 10330573015638220111880) (lf 122609640112210) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 14027415749) (lf 118759872987196) (lf 14027415749) (lf 14027415749)) (lf 1990771) (lf 94569274638376)) (node (node (lf 12953329821) (lf 81366276538380) (lf 12953329821) (lf 12953329821)) (node (lf 5973254165) (lf 972880879779774524) (lf 5973254165) (lf 5973254165)) (lf 139105067180221) (lf 102266258800686)) (node (node (lf 33538124898317) (lf 115458653700116) (lf 33538124898317) (lf 33538124898317)) (lf 123709958062288) (lf 3408193) (lf 860268901815189512)))) (node (node (node (node (lf 4630585349) (lf 108858027065356) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 882786896999645204) (lf 131403384938639) (lf 131403384938639)) (lf 7852630117) (lf 3244369)) (node (node (lf 7600842263877932630150) (lf 1826908) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1135012671898615964) (lf 1099005860212703268) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 132507057873069) (lf 105562780467216)) (node (node (lf 33537050976269) (lf 7674512142180183867400) (lf 33537050976269) (lf 33537050976269)) (node (lf 8191291231262545068174) (lf 115462680232016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7986798647) (lf 105564391079976)) (node (node (lf 819750800968704134) (lf 972870983906312204) (lf 819750800968704134) (lf 819750800968704134)) (lf 6510288983) (lf 8657969249) (lf 138551351017536))) (node (node (node (lf 10134560903) (lf 936853735786283028) (lf 10134560903) (lf 10134560903)) (node (lf 100617327796375) (lf 972868784883023908) (lf 100617327796375) (lf 100617327796375)) (lf 16040927463) (lf 3228003)) (node (node (lf 10403094675) (lf 107764958068804) (lf 10403094675) (lf 10403094675)) (node (lf 178127595151364) (lf 114360618450986) (lf 178127595151364) (lf 178127595151364)) (lf 7449731119) (lf 94568469331996)) (node (node (lf 188431) (lf 8707628889501600137224) (lf 188431) (lf 188431)) (node (lf 123709085573265) (lf 15838576732) (lf 123709085573265) (lf 123709085573265)) (lf 16510779608) (lf 6715398563727063498796)) (node (node (lf 128104447402121) (lf 127550328602636) (lf 128104447402121) (lf 128104447402121)) (lf 1126021967331803290) (lf 3457297) (lf 123157516910646))) (node (node (node (lf 756683911430455428) (lf 114355585286180) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103916399583387) (lf 14496235556) (lf 103916399583387) (lf 103916399583387)) (lf 132506789404841) (lf 3277173)) (node (node (lf 712727) (lf 1044946171204460618) (lf 712727) (lf 712727)) (node (lf 1486246157188972619) (lf 13556596792) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 13577380161132323242064) (lf 138548935098396)) (node (node (lf 1318945) (lf 74772965163016) (lf 1318945) (lf 1318945)) (node (lf 7852466259) (lf 972891874627551288) (lf 7852466259) (lf 7852466259)) (lf 16846119099) (lf 8265006130714777223212)) (node (node (lf 102816082649227) (lf 81370034765844) (lf 102816082649227) (lf 102816082649227)) (lf 778327) (lf 3195179) (lf 138553095848026))) (node (node (node (lf 9887652990688889487364) (lf 1564728) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 68723839311901) (lf 107758314094628) (lf 68723839311901) (lf 68723839311901)) (lf 16040943819) (lf 92368640737296)) (node (node (lf 1269787) (lf 1099000918718709842) (lf 1269787) (lf 1269787)) (node (lf 129756332376260) (lf 134153036005436) (lf 129756332376260) (lf 129756332376260)) (lf 16846332147) (lf 95668786282536)) (node (node (lf 15101075617) (lf 972858889278226444) (lf 15101075617) (lf 15101075617)) (node (lf 7852498965) (lf 945863680062013508) (lf 7852498965) (lf 7852498965)) (lf 139105000063164) (lf 138550143057966)) (node (node (lf 59927477723173) (lf 129752305074196) (lf 59927477723173) (lf 59927477723173)) (lf 843877) (lf 3522881) (lf 12818907144))))))
set_option maxRecDepth 524288 in
private def p21597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x892616c94d128a0dd44aa4c2786860ff2612c571180f18f43174bff984a2f5e5df80a6973b06d453142bb854e0aea510c177181d00f601e803f02b925d604480a68cdf26cc5a181fb158d19b62568bf08be317c431c466b819a143411c46698012004406d46678ade107c2b840e185520382332c2ad18ad08be155822e8cc30ab44ba465f943a288232cc2a1180d0ebe1ee83ae8caf15445ff45cb80da172a31bc1ff186d0a961528c2c8c570a8461345eb88ea17aa30cc02717ad0ad615082b4842b0a9410a43f187b60fc210bc2a5042d18061508b9c85630a8415843b187ba0ec2186c3e1061917fe30085fe8be318042f845c78c6e171a2f9c6370c31170631b85c08baf17cc2eb45bd8be616f22d9c5f30b65001e31580068b7718ac2dd46538cb2195a31ec66b0cd1188e33586228bdf19ac2f745878cde161a310c66f0c4117b633785ec8c77194c32f46278ca6189a30fc6610c3d16de33085b68c3b199c30e45ab8cca16aa2d2c6650b49161e3368586880b18f420245ab8c761012003c5ab000d16962d2800684ab0a8c12a42578546095a187c3e1061d0fbe1ed83ee87db0f6c1f6497786ee25da625c2a91895035e1f280d6857705fc15d4c33855230ca612c1711849300e2d18c02983b143460e4be588462f92632c17907f1318e21782c284470ab41114229855a08a2192c3e906490ee61f283b8863f0fa418f431d87d20c72191c3e906450916155824484930aac124424b8556092a135c2a904d50996154826484c70aa4131439b87ce0e6a1ccc3e707310e5e1f38396848f0aac123439387ce0e4a1cac3e707290ade15382b687830f941e043bd87ca0ef21ddc3e507750efe1f283be87ef0f8c1fb43fb87c60fea148c17705212f561f38bd497c30aac5f04663898e13ca318c6310b87198c2e14c61898e13ba62fc05512813176086812e98b71134222853c98b3126c252841298af166410f815c98ab026404a801498a727ec57c811f1361287650e835f06f20dd450d4a1d98a60db41b48a1c98a728b41c08b7c989f313c128824d0e2931462a9857c989f1eec127871e989b040c09345c982ce18e409386010b9131060b98c40875f041c2a68349075d312e2aa826487e70f6c1f94c49805e0b0a623c4c30982104a510ca21170a0d845c04c458b1215ea621c50d019a0d52620c3db0b460fbc60282b2987f121c20942678552099a435c0c306ad219e435886306b6219a61ec041034930ee1f283e706a130e622684490b3130de1018984986b030c1aa4c338aaa099a2d8c62b0b6130c60168060985f110c16b4655888a06822f2c6550bc930b6043821684d30aa41344c2b855215541344bc5821a04ca5d9c48700ea07aa113c2ad044d25d6111896d899e132c209496b80d2074a189c2f506260c1a31fc9410146268a304c9eb128203c457245e18b1215022edc2a909fe140c13545cb88ea2f1403681d28b7f18ac304451d8a3a0dfc1b3896c8a3b25ac1b689748323103420785608287113c5d940ff8856111460940e1865e05c42cf83db09760a9404382530c5a18cc33786590b96179433685bf0cae30a410b80a5014e137c27081cd087a00dc034801908e6105c0e985e30bc218ac33085ab0c7e176c00384050322038428e81430b0e03fc2a28268985312ec152808704290a4614882b8984f16741584c2587b6167c19783f0984705ec15c4c2188420afa60fcc130b3117ae03681d0816719942f540af816605240574c1d819a0d62601c2a11805306e00f82be845f00545dc822f048d30662fa8c178cde179260ac62f0b8b19ac2e24c138aa2153c2094c1188fe134a607c2a7057530362a9857e981712ec270432187d202741904c09812202ba603c3db02e6300c1f88c058bfa18d631b8634980705cc15a4c01855215745ffc4c10b310fe61f183f897fb0f94154855f0b312fee28680cd046d2fe60488bf782f602b209bc4fd0a46104a09ac135028a04da5fac41d030d2fce0c285af80ae173c33385ae97e3131c2784bef8aaa16625f6c64d0ba12fae2a9857a97d306ec0c24be78b4e180a5f2c023040206225f1c25f02b91936330864c97c314c407582468c27184c332860297bf003c005805c97bb184c33285cc97b710a40c24bd989ca16625ebc42703112f5629880eb072d2f4e299859889330ce406ec4c509e1035e2a983bc80cb037400680d680c70194004806287fb0f8c1fe44958a6e1662200c499080212525e8c0bf01a92f3e2388496979b104c26984ff0b312f2e2018454817f02fc05e815c864313441904225855a08925e4c3e909a20c925e3c3e90641183e315860e8cab19bc32a460d8cca184a2d3c5a70c19177633285dc8c87115c2d4c5a90c852f1617185ad8b5a178a5e1c4970c2f184c332864884430ab411045ad8b5a185a2ecc6650bb12f0606180da977f18cc5dec6590b7d2eee07280e900292ee607380e300290ae615382b8976f154c08783bc976b13c421584f2976701340d242b385420aca5d8c0c1046d2ebe02c805b00292eb64cc820115912eae4c28a6503f6290a5d4c201136d2e9e0608ba58a0608da5d1c14902a204ca5d0c40f045a069a5cfc045009205724bbc35d06de28ba486cb9f121a006400e8976921b2e7c48d802312192e7e00d8021004e243a0fcc1f903fe290a5cec1730561) (q (ReplayFast.packedGroup 6 0x21c415582ad088a069c0048655035206fc3fb88130852109c3fa8181017220d411d884e8feb21c40f78d5710ea07cc40c40b990e222c415582ad0caa204c213887f084610a40df87f7088a069c00880350b9a03bc05c8803101e169417d87f500d62012409c2ab10e20ab432a81bf11621fdc0d48813030d1fde01388e90fed204e47e88b110e20aac1568445034e002432a81bf0baa16fc6b587f71026009c15f823b100520062808354847710b416140b9816e02e411d88009ad722c443f80ef105d23f645882ab10e20ab432a81a911fa23a40c388fd0baa16fc60d887f1ad623f445880ef106935ae43882ab055a11140d38d4d8012318a47ec8b110e20aac1568445034e002432a81bf0fee0e04631880291630aac43882ad088a35ca11dc2a90556353411d850311f921de034806b10ee35ac4584d798422081c6bbc47d03d934d669a81849aaf0aa415582ad03ce355c0f24d1b81761692381cd1b0e0535d62808c349ae7069c6b8c009002203626b7c06900fd35b620681a69ad70aa41568d69890e01d40f64d67803a2fd2202c40508ad359665584549abb10740dc8d5c9ac711d417148e9803a006c41548e1861623a41d688e0907f23a4090883e9ac3028c4474d5f883a35766568bf49ab70aac1568d59889e01340d34d57881a003c0d34cf380d633cc0414d5580d6174a162c43b0589354e26b84929aa3010c16c4d4f80da11d4172463b80d6020a2e9c5d50b76020a289c5d30c76144a6a6c2a905560334286823a9a9700c46314d498b6e01fa6a3c2a9055a327a6a2c3450161350e28182349a8309c43ca4d3f996e020a69ec069010534ee00980d88b6f16dc2e84d39806231aa69bc1871a6b17542df82be9a671b2436382730d9d34c65e584929a5f10ec01c82ca9a5b0e1c61a4d2b870e110c16c4d29805a349e06180d89a4b1e2412687969a4700c41614d21886a312268fc42f18913476280886a9a37093c12687069a33164c29e419f85560ab4020819e9a2f12ec26f412f829205440974c9b8f2e09cc3c946ab8b4205bc64d46a38d561a8c3e8832d0d511a8e19783290d451aae35587d306561f8268ac34d0735344e23484ee9963142c65845718a9615c2666c01518aa3332688c225044e07640cb8412861b022c1864d0f8b1e13ba686c1750265342e08c855f07793426046808f0029320664082b4857312cc144857e851b0a3415c4d0782f6303a682c1b714c5340e4a08ae903762942680c9a3040229424bfc123024a25fa67fc0eb073503ee0b680fa9753299c5d48b4699fb04240974cfb8196031c0ae4cf9805e018267bc133178a042c0f54cf58016003c0304cf3879a0b92678c2a9021a05725dac5590aba2ed42094c7783d2132463b4cef89a202741914ced83e6214a675ca53134a07cc55c4ce985d60c02673c12d017d095e12b85ef8bde17da645cc8b057d339623e81e89833306410a4c2b851630aa63ec17318f9338e14984b3042133860868c328bcf05e45e2454d8a9a179a5dfcca3177e029266eccdd022608ca669c4d119a533765fd8cdd0469337e24281ea99bb142c1de4cdb805a017266cc2871789335e0758398984b166c6124cd58b16089a669c09d044d179e0e78c290bce095a177c2ef022e0efa668c3bf199f05445e345e78bde179a666c1d70449332e0a883be880b16a42024cc78326088c110858f198d33260c98227198f055c1244c99889e013416c4c37850632622f1c09d186d074e2de860a800f074c01b80070bc5322e22b8c078b5218125bcc02d007a00525b8cb79142e0e045b845f9980e0fba2e1c5c30bf20ad263bc487178d25a62a98c8a927305cc63b492f92d224bc0d78938998b05fc1fd45c78b8e17f2661c0890149330626284f29933075415c81450292326265fc10902162eba650c103194132f6084810b0029328613c8ca09977043c0994c2b821a30aa657c4bb010e18b43198c17177a194c6148caf014932e62c4857e996f16f43284cb583da083a659c5290b310c3625f830c9963141c2cc4caf83f6137a656c457195716a42e74ca98bfa18d41f94ca780860172652c27f0b3a0aca093c163194609e40934ca387a6166c1f84c0b8c66194c5de862d182e021c25d8c0b054a06d40534c999932162c1344ca18a96095a64fc47d03cd31ae21a82c28ccf0acc2b8863d0bed17b663584de81f70fcc31880fa8b57088411384cb03d515be2eb860a8a3f2efc1f944bd83b21222254c05b015d0a8e5dc824884ab12a420941d1895a13d2093c54b02060a8c1e9859b02ce0f6c316862f0bda171431e825704aa049c09485710ade199c034847309f202dc24986490bba02cc2d581d10456147c25e8586993b0cbc63b4c9b8566320405242318ab20444118826a993307541124c97820e153412b499f933e08045694c9583da082a649c0410345309661283f0992311140d14c8f82f20fea646c10f077d0ec608283cd0a920ec2645c2e7077d32265f6849698f731ec1864c878232157c1df458381a6049a271c58f07311376271858309b932160b28c838b420aca640c5c10bf931fe048822498fb168c1594c7b85ba0c1263cc12113f931de2d182b318eb30141f84c738ca61382638c553077d31be2ff865c98db05f41a183fa98d7319c1f94c6987e2319e31a865a98af131c1124c3789a2) (ReplayFast.packedGroup 6 0x37e60ab80b09bef0d140574df5895615ea6f9c17501260cec0584d8588ee12d2318c58b0af90fb62668d8481ef0f4406983ed0c6203da6f8c397072603a416b4def82321d726f6c50d082537ae2538de6982b30541f64ddb8732376c1c94de980de07a26f3c34509e917e606986c28ae317e42b84de583d201bc0564de384b2079a6f0c0d30d99377e06986be8b9317241f8468b865e1a2a6bbc19303851a2e194868a982b30546bb45b3807234bc2d980569b1705d46c54ddd865205b43a24ddb81ca0d5a6c9c0130216364a63ac3bf0772044c1aa46018b4631d43004dd98b3e0fca12fc25f02b9375e21d8d5e8e8b167c26c83f28c8703240ae4119849a1d12088c11902220d5a2efc6430bbd375607582489ba70e9c2a04dd1805e35aa0c7c18f0b9935be6d38d358022017263dc58b0c570a2c2bf4623805634d209dc6350be60fcc09d8c7a84b7032412d416582ca09fc31545f78c4617da5eec17d068602c209cc023027235ba3e4c023000604e62db818481fb2f7417240f981fa04e407c409985ae026411047c18f9209343e0468582222eba340c6850d021a0e19486829b9f01240d24dcd823209aa6e5c04d0345097e0a8825f04410e3e025838f05b1096e12d8238810b05cc0424c278b4e0b2a2d5c17d184d097e12f80710b55372612f81ea9953055c05640858b4632a4300408183260922001c085000602026e3c043185d1dbe195876e9b8b024411044d98c66194c26c4dc38b1e14f26e0c21b09a536fe0a28151015936f606282369b77010c16b445588aa0afa6dcc3151b2d36de0ba80ac89f302dc27c4db58436079a6d9c58b0afd322e20d8c8a9a2325b46884bb58b162ed2189c47f06251ff601187fc909f009415f40198032213a6a9c4171aa5366621f8d988927008c2494db1804e061a5f7c2a917dd1fb61e787ec993b05c464e4cf3885233ca0ccc0e703312fa600e8be89a2b14a468a42b98aaa0ae2652c165194932ee0bc8cba9947059c65146018b4618026c1c3371b052ede1f28bb69b5f05140a880b09b5b0a5c6d5c29f021a09aa6d4c41b1835369e01680d899af14c466b4da5887e11042cc428d82ee0a326d1c10f07793686017805c9b3f012c16a4d9d829e051c0984d9b88fe0bd26ccc4770856104a6cbc44705ad3656023815c833306641244d05837a34126c9c0d9026136460ba808f02b9363e03f81ad0ffd363665882389b170fa4049815c9b13113c6094d8781a61b221a4c349079628ba6c2c4c90825360e1738d8187f605140a483bf1aff162c5e346598b4619620bfc17f07f135f62c5857a9af705ec0584d7782ce04a26b9c6390bfe300a27cc4f9045535ae020805c9067348c41947fd84021ff26b3c82b0c1f183c2ea4d6186e60d9c4794d57851615f269bc009058518460dd8d668b6716cc3084cff805634da679c02b057d31ce00980da9877182c2de8d6e983332b40c241d383a6020a5f4c41d17d1301e20e818497e711f40f5496b87ce0f944b548c3801a0b0a2c8c8c30b21147e195808902e2147c0534903806223de21982c2918721ec4198d3917e623dc461835d11aa240a5f9cbf3117b0d8c1ad88d511792fce43d83e307ce22e41b783a911e52f0e23e84b490c7080443148358a0620d24b5c3531876003420582c2927f103c11b48fd88220d62474c075090e0bd2470c503047123561f183e70751233601880d88b23164429e47ed87ce0f941e187ec917f022c25f8c189163168425c816f065a22b644582b4911f319c270488b98e617ea443c04100c122061f383e510f121ee2808c3a90f3030c1a942698abe046413446678b3a152433348778682323a22acc0708a921c60f9893e90af154c1dc47fd882e1ff46558184866b0c2419a484f8146021241fc525075120d612c8238903b01ac40e482b887600e4164481d88e20b8a40bc47303f625aa407c53119fd2016035847117860b8a2f3c28b0bcd200e21384f9030e08ac3fcc0b30b991fde21885188feb11cc24b45d984e61d220c7c5d9031d124e100818488eb01ac1d682e481732fb4249407f90e2356c05c807f110d02e605c885310e206a40dd880e80ff02e403f87f50ff2214c20e81850b9a17542e885cf0c1a16ec32685a90ffa01fc3fa87f70ff2214c05c841d1032223c17b888b08ea226a3fec43b09ae115223acbcf08e233ca03fc8a51032056c3fb82fd05f61fd43fc8853017210744388d5b05560ab40a9807f033e010401781a9034e061420685cd0baa18342dd87fd00ee005443a80691a7a200c46688d5107e11d406182e511c20b8a401c06910e2356c443880511151ff63fa87f910e20aa41568d57040a07b4033808311360494440407f8fee0bf43fa87f910a602e420e82a9055a1ffc0dd8d61030a17542dd8d6f00fe1ff40338d768ffb1fd43fc8853017210744388d5b102e21e43fe887b007206ec0518bf28fef1fd43fc8853017210744388d5b100606ec0c285d50b9e16fc2d487f7115a204e21d845690071fe442980b9083a06243fc8853017210742ea85bf057e17542dd8871103a200c43b804100fe020c05088bf0242336c41a480f833e1ffa402c47506160b8a3fac7f510a51fe6429802310311fde429801d057d02e605c88a08477010466d40b990e20aac1568655037e22c405c87f910ae03bc41540b99162))) (q (ReplayFast.packedGroup 6 0x308400082c710b620b44308d2d10c9181e050841507c20f6c4378607057d21be0158eab085621ba755c02510513aa61bd88d085bf0f841ee847105bd0b161f083df05893a9e0dc8db09d4b01ac1704ea389ae0cc2697c5a71a5d3a861f083db0fa13a7e01c82c69d0b0f841ed8cf30c0f181c19944fb87c20f6c742422b89f608aa172c47105c93a761e9827f1939085e2cf83f08117022c10b460182e6180274dc5150a2e0fb224fc2ab0a4e166212ac49f04a93a662638dd49d1f01347474e9788c611742094e958a4a14f2749c4c507f605241914b9f973e069a748c0550d313a3e22782d69d1b14b41cc4cdf84c2337a11accb104693a2e02a86b68a0b142428285989d1314a42cc8509073529f61b28a7c9d0f0da45444e8599e6181c198461f888a0692303c61f0c0d3a0e1a084f29d0313fc27e85988253058c140807b025139fe2aa826a9cfb05bc13e82b29cf7148c290841298b3316429085150a7939e625c832d09bd029e0b780a6990305bc02a80a79902029a73bc32709e539d62cf8171065e0fca739c17502612cee28a853a955314941cc456f96762d041b78b0e836715bc55481b9036628e2738c47b05e939be22585989cdb102417a4e6b860623dc1804e6995d615945764e67866e33ba732c01518aa01041134e638f521a6425fc32d0f4111960b782b2842f12fc1868465042d3936023831c973b14041a84203840639345ce4e618e96397e3cb827d0f5539762078e12954f2a9c5848b41070227ea72dc37d16093966203840d09691aae19686aa8adf2ba42b78a50808f0b640238bc68bb31d1c2ec875480bf010c02f4e5796122cb41b589fa9cab0a4c25985809ca711e425a4dd98b1613ba2f4c46308ba304a232c5f30bd1117e22f84651825375623484f29b97110c2354dc1824204944f64c7998f226ca39cc71d0d6e09c438f46bb8e720f3435d4ac7936607cc563493d890224f26dac4811b69124e21184929ac7154c64645318a62375268ac44f1b9533860728d1498770a2c670475b8eb63762554caa90356298a55ac4e5156915be0d78aa288432bac56d89a314a2108461d856f17c930ee15f8cf3004a261a5d6c17d07f52eae0128c3b057d2b56006801100c1267e5d5899f175a07cc4da499b887e10bc2354203973a0dd41bb8a0083f307e41014989953a2b544ea4203840626240fa899a840708041014cff8086365a634c43f09a528c632f8a1d06ee0d745184ad3888e0c646dd4ab3885233fa4e8c9d115f52a9e5538a0106f627ba553c37f06fa2c3a54aca5b164a06bc55349d194a606bc552499193222742525c0910159291622481a09483167c63484de92c3358c15a473587421cd226cc59f09b20fc249ec4491b8106d60da89408b5f107401c85ae926b24f453a8a41126924f64b08a41035624f24b0c961035a2aca520c1b7036229024cfcbab03ea2eb2493c9271685080e0fd82031489249e4a981bb14c9243e493890e9323267c52581fb1321249e0fd8201124d274656989d103e62a52728c447062a134a721cc831ac731bc7214ab180da358a517c36106e62e5a509c37906e20d7c5174a0b9512277c1b68a9a884b109454f4a05940a284c1b48a0a926f06dc49b4a3b884e2d1a0dacab1147606d45394ab1837606b45584b658892068a5abc43d035e357a5aacb5507020dac5b24b5596ae0db45aa4e4d96760e044fc4b9d961e2c1c1bc89ee92a32e744a88e4d12512e767288b9d147139460dd81ad1551393e4a881b9125139360dd81af126d30565518941035a294259bc16718292ad621f8a87885611aa51ec94d14be06ec59b492f87421f62488c92f122206d40dd8a3c92232a1c0d68ab4921f24440fa890e95ab07cc56a4871923221c449a499f83ea267a2d7c01d0b5e061a715c31918212b261008c889573143471547c395922ae2368c6d10da61d7413a87c29c970e1c1d44ac983f22b240f88a648dab05ac36a4ab995722bf40fa8a528eb7167c44746d18da209ec138875a8da31b0413786d08bdb167c0b685ec8dab05b436a4e4999f60d4a15ac5a10569391e583862314bd391605b88029c87168426f4e418b3e17b2602c1730b460fcc6028c7c9c7f0b9c18f4e3d8b42136c6fdcc6f190504e60f981389897312c6fd8c329c77030c28745f1994617c46504e398526303271bc28f042138d61a083069c672f7c0e24e318cd6203a2c1c3d50b0538be1a086a88c7b05cc1f9456d8c7a15b2716c28f096615fa715c0cd06ad38a6709839a8c4710a43114e278d3a09fc3384b5f828a0fea513cc0f028e09224b3c967144e2d7a321ccab030515c61e985708b2b165c2ca80c50c8538960ed80768d0b0454342433f82fa024c19f80b0856316841584e2380ca033a710c44705b5013e047804e9c3f1eac3d383c50f49387624081ec944f03bc5134e1b888e0b4a654c147195138660cc822e9c2f082c108828703d91b560b086d49c17165c2c585951c153816189830484bf165c2ca821b043a097a5f1c5970b2a38146f48be29c2b0024005809e9c27011c16b4e11868602ba707c48103d13836038815c9c1730e40d34e09887e11240e44e0785021e7a6fcc1471bf1381624081e69c0715e428c4e01887e11aa6ffc58b09ce15ea6fec40f0822134a073c247048a039c0d14dfb822a07a26fac58b1be9) (q (ReplayFast.packedGroup 6 0x3cc4a648ad8b4222b2027c195009d243e2d18d72911711a40e5487d864a0d1a159c88b056521be43e886e90e3243c4384ec58a4e0922761c5890af9137e19784de9ae735cc31e4ec182ea292a55bcab714a207d457547f982e21fe275fcab714a207cc4d14c1b8122306a75ec279189915b62b6862e86c30d845bf490b8972242a50dc35b14353aee5288eb98c462b6a75bc5a109c1136619484b909b13ad6293853e9587297c56181f3135d3ace0aa85989a83149c1224d339a663502070c0e1065e302a697cd2f0c053ac62c4853e946b28d41b58b9494630e745184eaf875220fc1cd40fb874603ea756cb9317060da45cd4eab898a0c725e4c09d17911eb629387ad048d37fe27a8dff09dd3aa6203840f08ba1fea1a8c50906a134ce13f8d329a8335046994ea586723a3a0b2c5ef02c93a8e2cc83b31ce93a16102829e9ceb14141ab4e719ad20c1262ec28718b9389608a8e24984b0f4c0b38c249c970ea42a04e3f889614946a84e31890a09840f64e21808633e267fc4c519fd383623b84790b312dce218876f8a02146239bc4b10946104a347c68f0ede1dca399c73306561cda5b8c58f0a81286628a8517082528565b88b73142a0dd450c4b7386ee0de45b942db8896149416d4dc18a4a0e5a667c47d199d368e1028ce49b0300a415f4d7f804a106c21e84549a8b163c2794ccf97e6079c0378226999719ac5f04cb3898a3882657c091044d18de31b8a6503fa26d2653c6f700aa1a22642c4631cf531ce0d28655008a0892610c02d110d306e0c9822692c309344b04bdd9c622f8240fc81f03090f9e1f38cb296bf0244502c1751a8924de0328aa692170cb472148f981222f72469c0bf01b122ce61d82670ab21462355c0890d55095e1388c850206095a451c4c511270ce4279488f851e0ada446c407081e1462444c1e500de383243ec1ab035a2502437c937154521b6293854090bb12ec2cf8e75065e223a3fcc59f1cea0cbc65745c396aa2812115cab9101d03e607c816b0b8502ee05d87f9045520c620e81828b6f11842338412884b0c0473883068313106c212407d804606242db807c9023149c12347fb988e13ba05cc4230172124a3f2c2051a8d1f5e6e08979024626922d2c0690b491f4e20e81bb17d232ac409418f831e06123d6c147181d18562928392899f0ab426785988c27311c27943d9874e1f92001c7d30005045e22182d28227045c089405f904a017c1df400380063a8217fc17d07f90bce412841305e60efa002c4ff0a02368a001c0031126360c00242df88863542002c7d700070c9c0028149000616f41d383fc80070b7c19382e7063a0b3c002815b07b2000c74085250b32156c1a582ff0862104a27dcc0f05310b7e002815707b6163c18d8399074e1e9a002c2df064e222416f800509f60e1c18c887c89f70c9c71f434b886a104a16fc613000b001419383f70b79017e218805e800b0c9c44482df05ce001216fc003064e0d2c28083ec800b000c21a842d0f5a0b7c459800511890b7e30a82df11be217426b84fa8c2b183430186150c3a2044679886c8f5b000c21888a68697163c437839706322232001c3270f5a0fdc001411382260052001c3e107b61f443fd87ad00060c9c418889306960fb445182cf104a104c1798cd091470fb418e832305e6055c44bce8d0825224e1ef83db0fb120c63fd82e7064e20c43fd488d829e055c6bf83c091130b9c5e3486f872a0e4c0ab858f06451fee2de87d38f5a0c9c1fb47ad8ff60f741ed87db0f5a1f4c193886f0ff6392c3d687d310fb0c9c418486f863a0c7c2c58cca90630ee41dd858b199d1eb61f083db0f5a1fee1d387d70fa60c9c6c083a70ff520a65af8c70904b155c2ad8412901b13145e347d387be0f843e982e70f9a0e9c1f083db0fa60b9c3e847dd81260c8a3e9c7d70c270f741ed83a70fb516f61ee83db0fb50cc60058c72800b135c00242c7805e329a02fc47b082500d601283330c260afa002c3e107b60b7c198861d0c29000e01a800500050066292853a800b10bc2198019064e13d426b8004803310cc453400587c20f741ed87d30fc2360c3ee4003806a22ac217886d1052008c219890b04020f841ee83df07b60b04412811d121215941eb86250c52169c2de85d7010600640018493000a203405081a9058e017c4694825864e20a41f083dd12120c0c1b288f9104a1b5c17386d8904b04845e0884a904306e40c3481f88e6322201ac03511090b8630782c4806b22ac170803490230f841ed8ea285c3102c1f083dd06ea2084301860b0b4e18342eb82c5103e0b7419982e100ce01b41b4885510222094444481183de1864408482586d20dd4449889708120e1c3eb8c8703d60dec43e47d787ba0f7c3eb482199e60dec434481f91120dd44468897102a0da4449481587ba0f7c1c387fb05ce1f5a3fdc3e107be1f32199c3e107ba3a9201ac8ab006a228c21583330ff520464108815103e34b441247fb882a306c40887fb00563082199c33306f6202a199c6030b4e102c1f083df06d20dd41bd8381120223d44248d2d1d3e234201ac8ab0666010c01a83e107be0dec41886030b4e0b1c754483199e621a2199c33319b6181a30dc37506f62402303c38110610cce050840b07c20f7c1ed837507020da43038e850666186c30e85a70c0a) (ReplayFast.packedGroup 6 0x209470c4db19b621a22771c11307793b8652d89ab03fa2bd2769c14b02b602c2751cec5189d3a2641283b89d0300fc6fc805c9ceb163c2784e4f9d8a00fc02e4df18a0616da2e9c5d3030136c63b0832b0ecd34062138db097db34045754bd389262fb42004acf88fa2f4a3dbc2010f6d26762928df081fb11c407e498b99ca07a4707840d09e211aa2d2c5a50b6907d64c581f5139207cc56741f583ea08044ce4e1989060bd21dbc3b71c31392633f832b0e4d383635687d506561f8a6d5c825077d36961548b7f0b312a1609a8a718fae1b023dbc06b0f6d291e3358c87183927664c38a71024227624c5c98b150a07ec5234d918f521e8419487a69b1b0f4c1e286d89ae713147004d618b520ffa6afc26f180935262348c609a0b36ac1324097812e02341a34cfb82ea2322678c42b1b95339e024804502b932c6016885098ef1554142857c98732f846ac4c1f898a0ce45e383211bd130062228c3d176a104c295859897df01c40ae4bd98a4e14f25e9c2051bc524ae21580ff1ca5246e1a284ad060d05360a680f501e227620a6c92b01e6246a025c14d009511660a6845881f7053407d4bd1829a3b4a273c14d09cd2f360a68d72846b053411a4b9f829a38325bcc14d1d4525ae0a68e7491a705344694889829a2222267c14d099d24be0a68e48920f05347444905829a3632282c14d0a0923fe0a68e8091fb05345cf449f829a127a47dc14d1b2123ce0a68da491e305345f748e5829a32c246ac14d19cd23260a68cf0917b053467d48b9829a2de201ec14d007919960a686648caf053432b489f829a30e244cc14d183d22060a68bd290f705345ec4867829a300224ac14d0929218e0a68bcc90a305345e840bf829a02fa2ccc14d0b3105760a6815c908b34147274735874a1cd241cce7b0a7d20ce1908c76904f05342b984a11872104a411c3a700311fbe23e820503ce3adc643414d829a227a3f6c40305c501f608f81fd00f91cc619787308f6f2f940118d488f67103c205846a8f5f00746af46ed874a24ba374c0390b491b9e10086228dc310c41e146b983ea1fd22c8c2110416077414c458d805a03521f4c44508d50f9647e82f487c70f1435c43c388fa15e410284b4873f1d3c3a883c50ea905561c287d8829b05541cf8435029a0d9c419439f917a05360aa887b029a0e7c45c837d00ca21121cfc15510f610d41cf8d2310890e7e0aa887b11aa35820aac39f0b1a05542bd439f829a0f8c1f287f1073e0f0c1e486ec873f0f941f187f10dd20f3c3734155829a0f8c1f28155073e0fa43f883d109561fba1f4c3e50db10e7e1e183c907961bb425586ea82ab0f8c1f2815507960f443ed415582aa05341f1839f06521b6a1cfc3e307ca0fa437183c30dc105563d7815511020e7c1bf8590873f2144478837d073d1ebe1b2836311e20e7e17e88c882ab23fc472837b05fa22e20a6c14d02aa0e7c098459190a20d941bd884512d620e21cfcee10b221ecc3f6839f11aa22622c8c0d10f5e16443d9c8811dc61ecc3db835b06ca0d8c4118d4b0a722322411c827120e15e4482820110cd1ede4408ee30f66208c3db88f306e223fc2bc886311f51ede4408ee48f5f0f8c3d787b69dcb14e46a588ff06f622e23d7c3e307ca0f243d747b38f663b8c1f18ee505261d42772cee507921ecc1f187b69dcb1ecc1f183e50f5d1ece77183e5079e0f0c3d982930e9d3b8e0a6815502653b860a68155026203442c84e4382e6390a76fc3570a02153c2be4edd893a129c2094529894212bc73d43958a5203941ca4bbf80f62efa76dc5250a7d287e5198977143d02960b880a49db3167c27046178fea185c6a741298b8a04a276bc34107ed3b560a9814b0261380e2188e029b2b10b428c4771885612d21d0c3a507421dc2025c04b1b293b4e5bc81309da305d4764ccbd02613ade03a848703d13ace68a83211d1d2ffe197817117fd1a0e19686828a530e4c66b8529046d3a9e6e184ee9cdf0a4c09a445b8062349a22cc445085a2f4c740848508250ffe22d83ff08b103ee2238e6e81bf037c2d180fa880315942004e938b1613ca70cc1531d6505860b3816081ef0e9407b435f86e20d7a027c059009d377625d8eb697c70abc6994821883a208212fc25f17c52f6e0158bda8c7b168c31e4d8f9b1e214a0c4c42903112cee20e8ea6867b0cf474948ef8a422cea420c003108122460018890916b000c45a480980062022476c00311d923ae00188ea90bf000c42f48e7800623ba46bc00311ad238e00188e2919f000c46745c98006239a2b8c1670b9105862cd857081ef058407b458382c2160a5f1c48117c528e62958e18945f12e46ee422f8a5608ba2d7c1bb0b5d24a61bc8a2e90df21bc51c8a51036224a22a6cec9157d041e083854c9d9f024c5e345e5933207c44c244df8976167c61485e509bd0c362fe85f3061939fe0128d3c9cfb39fc14a459d8b3a39f2053c089014d3b360b9832914813b2e4cb8987035a2452485c16f121532061288c809d9326ac0f98a5a9d8f12cc1044c3d888a06fc61e4d738a6a1662273c4e71d0128d63f186db079a1f6a518c4290836298a50ec52308a1197e50e865f146228d2629c14902a204c25bfc5590aba3a5a1afc37506be2dfa5c0c37106de0d6c5c047f187960f541e887f08faf1f5c629494d81de)))) (q (q (ReplayFast.packedGroup 6 0x3bca35cc4230d7106ae0d5887e8cdb0d0433646638316198a459c10d1165258625d89609d9b12e476640b9840202e2777c9d713d207cc4bc4af797c206746f641ff83fe2bda774c9d713fe08044bc4e8397c63a0a51acaf1146a2bd2759cbb9048d3a0e64d87ca9cfb082c0f68df7841609641084d8d89ca3d8267fcc47093d33ee0ed826a8f7f1efc12687c699e7286429f40c981920572300c9a10e56180438f41ab80fe06ac4294ca18d6e1cbc13f871e98031fdc5b983a9081e36ec1cd41658fc61b6c3e3816518013166342891a98031b6c65087c496bf311c7ad47bb80b62ebc5dd88bd0735063638f8783031a1eea48dc07103d90d16365879704fe1eaa118c345046115b645e896a87e3166c2b683f0846302bc1188b5f1a3e246a5afc1d10461195e29285408b2f11a45af85971802070a2cbc5970cad2d7e2798b5f09e9195e6878ea91e0e195c50c4c01831601fc252849b1dde3c225afc4c318b12d3e05580a902b91656794859882c309e40b042338b2a08ca522c4c7148914ee73d853b0ae61662579cce7034529ee2618f2294d30a7c67d8296846308c43a54a4d853e2b62502c3a50ecd25963b5827f0d81255e772849e925b255c4968a7b036e2592496c1b9037a24b24abcb4f14d206ec4ab49d19cfa0a7a4c5c503188d1bc637a824d0de124ee0db81ab1275227e0c581a10cc701fc44f461d9dd20a5a19ac58b09d908c66fb8f5d0462198c6118e5e8463262c255898b0cc6179423e8ced03de129c11884e518023dac667423183de198c2f2898b08fa28141a28daf09aa2bec749823115e20cd457782fb18da2be41df87de866b10ec52989a5004611540dc8de68463198c0f785e5131611f45028345046213540508cff1d062bec57a8a53066a2bbc17d8eb315f227444d0433599e637ac3028aa50c3a0cd47474a3586162bca502cb5f1bd228123efca351b1a1b7c1e387de93431cbc39583d30d6d07f60998135005a32f2089c113077507de4c981f7149907c60fe81f1134135160a7807717712b3656689c503e629e2681c2ab177200540ae80c90495198e68386628f7b1c9412787bc8cc7262c253849d09563c840f786631e120a7c14b810d0bb61fda331c3450cc6262c24e84ab03de37a479347239a8a184c218853c8e331c8c1268718920f0f441e786bc908b21146814897920e225a7b6cadb15ce0d8c5714acb936e299c0f98aca9e43262c2758f21015d3dae73d8da49e43341c4c5849d09d63b4c6d784e5085608c40f78cf515aa39ec790817517a13da64d38a5503e62aea7aec4ab13170d144c584f49bd700ac21e8dea9d33348429e4deb835e115269bcd37185d293e15584131e3a2394073498b868a08c40f780af133e118c5f88cf51315265638f8c050e55262638f890f0e5507ee0de81b7131226540fd8a4e914b2064452820110a507fe59c81ff14bd08c66fb823104be11a402c81c3068a375474c8df91b86382c40884310a06184a675ca5b03e22afa2f2cceb0bca07f40fb8a4299db07bc6a38cec9bcf2b644d181fd14a1097e31b8a53134a080457e42319bee097c6f38d0708d207bc02d83451baa130c23b8deb09560a5c14f82311409097e6f38d0703de0d146fc8dd504be05d47ae4de788d2379a7b3ca5115662b6a676c87519da20627b2c41b082e2c3251dc42314753d8e1a383a705f20fd4638892e9ec3239474b4f5f9e3a091a7aec4ab1d0937260388dc8812b0ab41138223092a025466f4f5b8912104a7accf550381342603881ea8463104c1188d089eaf10ac7a34f2188ba369444c829a8ab309ac2ac8f209eab111447e43c388fa0f0c41c4f53843607027a8c58f0a7d15762ac855d0b6d3a362218e8c82b3164c0ac83989e9f15641354dcd8b12373229dce7b0a753d365ef8e0e9e970bf42a64f498af210c47a3cb9f096937ce6f98dba98b7316c29e8527034d079e24281e69b9b122478e455f8abe37327a2c523034d139e21884e70a313d0e25784a11e393c460078f109e832f8464c41e784c2079a0adc50506a9052e0a5815b0159332e6658bd4927f24fc16b4f3f913e23f279ec4c7055a126c25285771e773c742cc4f398b1209741234f37855a088c11280451e593cd602281a49e67131c1568f319cf61662797c24d0e353cb644f81a4872b2fec1ca4f2b88f215642094f2987ce14b420946938d2e09343494f27940a0a7a74ace9507513c962ed829c9e4728646e14f218aba104a78fc8bd06a92db607d82d696c328345b6836d16c13c76297852b08253c6e4128113077d120e24185989e3334d47324f1784b2143a78acccf04453c4e23e84129e23004c0764f0f80e22fca786c5770b31158628585609e1701bc04f45978b2e13ba784ce7b0a792ed65da8bf29e0f370c6894e07831601fc0ae8bb911f92dbe5b78b6b06fe2842369cf071c0e1b4a783c27d04f61b7a782c58b0a7215f2780c42b08fa3c02781cc8510f53006215847d09d606fc6008cf503d53bbe25284e70ae63bba780cefd09693bfe2c4853c9dfb0ab410d84451df13bee25a8ef99cf6226277bc43b08ab106c22a4ef586720b4a779cdfd1b313bc644f81a69ddf227c2094eed8a82150c2188e7a9dd7030400a456b8aca15ac57f476f886a1dba54bc0d30ce12a2e5458367152d3ba60ba810d02613b9e609857a9dcb) (q (ReplayFast.packedGroup 6 0x2b640c68aa2803f06d426a8915003d1a5e7138696922b2b6c5518d7f15d1007e00f89be88ab055c6a2401f922a26ec00f8997087a26fc22a89ba92df155414a46fb8dea301437d495b96a62acc53643e387a60f8a08bc1171a1e150244acd41189d045e76b811683430774209411781ca3aa408b81a088831c3c38986b50be21c120d0c1a1143606842318441188e140c6a0824e8883110444a895a8883068443787350a62093a0d0cea901ca110408bc1a109d225bc08b41a188c63aa45f88e7509e21954073898b0a7d045e758853f093e321408b81a092df13a40c5807f12b7118c754815488832b944378a2e822f076451f4047808e045a072c0e50576340c1a18441194e2a544a040f192b603c4504444192de0394220886d0a86150421882bb1cf611f46278ebe888325bc22084eb1a05110655a842b08d6110472c853f0ae633b44404d0387ee039267ccc4f17d925be07282bb1f162fb24a6c14907f11ef63de82511e5d1826304896f1299242e33f871f0e4e242c3964cf58cc62bca225ce8f0895326e724872a992f3ac42bd4c738b3223cc269494d95ca25344fc413b8276196a2d6c3ad0b592ade52d8949036e2b82549cf1d0491112e29882d31b3e112c1244a6b89a229aa537c0a30cfd29ae04e822883f707ec55b4a3f888a31ca50fc2f116bd25c678e824492df03d4079891c927710bc1f4493181ce195215ac16b05691ff62918a1e83f707ec43841558a66226447f8d94829b08c434c40e58ffa03945028ae481cb1ff45728a2f108a1ff464d8ae501ca28bc1188c5f0d310396572842d1c021ecc23584451262363c67c893b088629ac0a680e51aea0e940aa8a6e81cb110c299842d1d1a18540728d1d0a322de46b18064927708047654931945e2b923fec709108a326c3848c971f1624c43fe8d8f085a117434c824f00aa33d44b788250bd2387a498c931127606dc0dc8d0312e124c649881bd03622a4c51f8d03885a0fa267ccd8f085a14cc700846b0b321114381893499eb10b4440898b0f5932b625d8e409937286c5728c97874a1e9a618c42f1b9528be1d2872a943f148476e4a1b9ea23ac424f824e92ef02446f4424f8f12093c38447e9818a08e2358c3ed06390636699818c81bf149c06f436192ee0d841b98a1a86c325dc1b08a1e81bf25b406f468388221a0a357cc9b0f55032606486af0d620cb43f446af86520cbc35743a3874628ba06fc0df113117be2f78c96983315cc79d4c01989e21fa56ac5271a05262641283bc8fe7135c4ff47eb8b1e3732359c2391bfa2412064c6b30fe60cac3f540c5818a0322443c70518621c3a381c431173e15cc25a40df833a287203ec41d1831018667a8061005a2b5406c406180c60184193807d1a3e00bc67c8887007e341c0d98ec501be0e741a187031311037e030807d005e221c67c803f1d8a388468f81b300c6341c193805115520d0c38180de80fb018c03e8d070e151fc62a98e1906091c2e7c58420833f27bc1b189f680fb018c0508061154e32b429c85351a0e0be41a1833b0752067c38585790ae612cc250807d14321bc42678f808e1710c45b987f71802395c2078dcf1b3a3a240d987f10d69067e21888970a623a3c385819e995b018c6838f8b1f252a563a482510ddd1ff66838f8a8b1b267c12c825e80c3163403089ab0ffa2c9c52d8e211a3e2c9420e8b1308762a546568492952b01842c68d1f005e221c54a47fd8b1a0bec7c440618b1a00bc7108d1f00c63b4c6d780610ffa1f742c78e9880c305f403047fd8ffa018c6fc8daf1da616340178f83005e347c6a788871f0d1ff62c6802f1c42347c7c482fb0ffa221c0d94f9595b62bb41c089ea9ee715e415b458d9ee61632783c4b3041608441448d689927140c28c458d9f16018c6fc8daf1da61634783419f833e324c20788270fed3e1e0d98ec51f0d3e4e5728adb06ee27aa7c8cdfd11fd120e23f84829f1f23a41054f8d8cfa1c44197870e8e6307bc3984f5b8a061fda62ecf5b005200944bc4c318e26058435a4af782ea31722c6cad50b1a018a385caf7101d037e385870f01be1c1a2c6cc3111f6163203ec57915b629444d18adf13d62b64518806b00f93e2e38482510f2d3cb624f8f2c9f130c0c2b7830091df23bc4b6853a9f0f1f0437583290e313e1628b88989f0705ec030c03d00c13e0667285e49eff135c5324f7d9bee238244bc2ab0a4e2e7a271c4e3112d3dee55483a092cb25943ae4f7982920c9279dc2ab1e75273e4e7811f14653cbe79787bc9e53076479447578bc62ecc5e446f18eae1bc2577c02b15dd3dde21d8a568ffb2bac4d18ae115d22b743fe8a509eeb01d43e14f739a0e018a3abc251049e1d5a7b8c3d1079e1b7a7b7c10d12353d864fa837f165136e60218db88e67163c2c5850f07d91cc675b899e8e43121c182471786c62e52375c717049a1c822b7c43318910dd62b78375160e0dec59a437586ea0dc458446e599da3c342f245ed897617b2341c40b096919e6372867906561baa340c6810e661a0434187309ebb0fb41914f5b934e00844f74aef804a2612313ca5315662bba2dcc6270b713ca60ce84129e4f2b8c573836713d5353e11880628b5b17ac2d68d4e9e4334f4041806b15793c1e5738adb06fa27aa413c4af104d1ebe0dd87ae92c305ac4b04ef389ca) (ReplayFast.packedGroup 6 0x22223dbca61167e2c743db89b0939f1c641d4478984621e224e1c48503d125fe4e1897f139d270e50b89c302422dda2f7c61d053d0ac62f782b080330e7400c83a090e309543134447888e321a337ce5908662f0c2ac4447888e38aa2d9ca25145107d60fa866f0b6621c25b4cc711cb236aa2b5c38b1e3d15a62b4856b168d159e59f856716812b46035806915a1185e1d6861695932fac70c857a9517108c564849293c32a2c4f04b5b84be3c3c2f24b5981f60b62550c1731959281e5038b5b06da2d6254fc4b31e0e0c12115c22b17c12a767ac81ca94f30bf455345af96ea2dec2d78a7894d71c1c620870e949f134c44c4a0f8fc630143e5496f8af625bc2c047038aa631d235fc2550ea21afc620874887cb293c1cd4229971e2f0a065cc99045229ac70d4073819601ca1dac5890e0501ce03983b507c926fe5b48a0f024226fa350c6a10e55106620c8a9d083e2a7a20cc41d0832105c5504b819476299420b8a628ab7342c5d981eb0ab60ee257ac2fd04151a8639483c70d6d05a60b581690d410fce2cd83f2959b1a0c3fb4a319462295420e8b0a958f2b1c531439599ae0e52540c37b06c62cca111cc571e6a088a51cccb309e5274e5618e46899f14bc26747e787b60f7c1f087e693972c9452d81b915c125ee2ed829892c7286473d84ce914b198c0d3484f95022c8a38cc0d91a4e2e4a375cb2d06d22d0226cc6d50e321bac38883e309b1086610c8f0a83a7074c42742738e0a1c4c13987068c871074321845690f31154762478797922e021b0c39d06c11c8e67688a4843b120410e40e18b3e0382347cab51df11a3639184f480bf10c402f468b9472066c39b4679993e31dc5e142ef990e154c1778bf28cef21e42058c34824b2bd44d58125164519d625c878683ef1a3c345868d065a1db20f8c1f103ee2b32064c67507aa032233ac6790cee0cbc33a412393720494091897a8ceb19e433a86768b5f16bc4b149819302274c1b689ca972f089c78a81511865174e01185d2940732f409946bf8eaa1afc1e987509373280c5a6812113712e4e05e839a972311541234b8f88fa312c64f4b8d99d62bd2079c0f301ea247a10ec21d1bd107c60f88acc8a57103c29580e683a700940e94a2b8ce20c7a4e2c9c50146258a497cbc7063e133416c479b92a207147c6478b925e1ea23bdc7b10f361e2c4b0877a8b972b142e58b1c944b28ac1bf836514492e2610d8c90970f3d84591409b8642345404d4b8584b604c25c0c31d063e01147054a8380363912514ca2b171a0db45144a81929e028c4d84a35965a27ec1b68b40945728ac5c783671721252e5198b9b06da2e4a43cc879021e2bf24a1c955129e0d944a546c596522c8c1b28b1e8d8728d44a1469d9eee322a01ec12d025600f2284c00d1a690626284818915061064540469b8d9a1b0c36489610d8919866ac80998bc619847478407013119c60a483fa82c31a6c34e867102c21a525bec6ed1c8d2de63308d1496a714042818e228d5f0d14357817919b1232646481ec923711f448d4a1580ca2852587c179123704cc5e2891a960b2c14587836516112bfe72b83671cb52bee1b08e5716560d8c5834af18f261e5c13886ca94a732645ea8d589287294c57d894315e2359c5f4409b863e0c7404d8b6495fb30d443c840f1b5519862f18e8f0cc239741104aa5831601fa551c951038a242a1adc35b16092a6e6df8e7294ff088c33082210b1e162c62a80c11c7529f652d8b250376252253dca61167a06ec4a7478d8f1a1662524cb9f1ca2166233ac3290ce928be5278396925f1a6419787a6846708cc497850e8f3b002c69d478d8cc6134a3c4c7790f521e5c4b087888e2b304c2be46ff8f3a1e343be89610f690d462a983508a130624213841d17110d7e1af8a490a1109a638a872d0e3e258437f426384d2098a38bc7ab07aa1b2a284ca7d15050d7e54d8e8714fd09a65c0826906f628ba134cb810e2e2e12132cc511dbd04461348ab90221098e756835f170e0d745cb411184ca098c28481108777043c1dd487d85f221f2536c34708490c661808319084929261bd8363151d1b8e69e808300d6292233bc6790cee0cb43714a4f8b12163c2c98594945f0d945be4a27932e13ba50dc7071abe1c3a1e0c825078126960078bf292cb1b6c19586d68c03328430046e782e22efa369caeb15b6294437389a285b7269457a80a3128507260378bee831b030448240dd8a4a374a00fca1b094e063424e8f090956007c7ad8d40803f03740c682bb003e0724627429b85aa0b6c6e9401f831a007a12ac6d312c906360e080dd1436063415d84e5093a321412a418d81ba286c22e82bb0856139443b84ab095a12747b58f150536293c0c6425588d2313c1558d411d8a038c12a4a1b9c6a037222fc45f0af528261c48b78849f0ea45b6839a81bb037412785310a4e392a127c0dd0392093c26a8ae915b62a8c6f58a5091e3004404f80c48b87265c478435586aa170a4ddc5751799265e2608a7a822f0b3c1d440dd822e0aac6a085271d8a038c12a84e909ca289c2348f8b01b909566d28904822f11a408b82a71801045e234824f022e262a06ec23101ba2b8460a8c9a822f11742348539022e039427288ff04a9262e56d891595da0dec57341b595fe2bf42b28af883632a940d88942831b))) (q (ReplayFast.packedGroup 6 0x309225ec5311a2a2f7220cc551097909961328e6e86bf25b470e42659a7239520a9c5e91bb1042e2aa862a82132e1409a40cb81962f22015c21f0212042c132857b0aa200ac149899f0e95042e085826505260a2c63281091a4210d4161800b0a7214d404f81cb12860d3a015c02b191e31941fa829307d5042e01581350056323c63283f50262043c085815302120c146cd89bb159108ce2bd80370aa2153c2db410980563b5443b82650af215dc145821f0212358c6478c6507ea0d7c21588f3092a11ac1d3853708ee31a40988d9d08260544040823287d73724098435f84ca12bc25085791e1109960158134843f0cdc647402b991e00ac17c8c8f00560bdc015821f191e09946068e3905162eca132c33711d1087e632821f04ca0e9c6ba4265843e31942b182650a7228c2132c99f023a0d7c132899f134e2c3455d8a550fea01a40118d3e84cb267c1b18a5d135a2b0459882650d710d7e08e8b09167e2b143fe89b084cb32dc73f421f8af6154c2a781e590d6074e5828a810dd5042617c8c8e816b070c030402b80560a4c4bf84b30055027e0f581e5081a12041568898806f3bfc2bd402b9ac6323c63283f5013e04cc084802b1a3a0992015cc65191e027c4bf82fd006e00ac08e835f0a7229644c28a55146201ac0e9409f805600dc6b185e70ac6027c2ba85770aa2153c182886b1a961e7420c81eb14b229845328a5d0c2e290a04fcc8f0056169417e857914ce29841bd8a54806f027c2f380370af615443ce81eb133d00de6328c8f0056027c01b812b095e0bf4512835e806f323c63285e707ea00da04fcc8f0bce31941fa8d39060a15e401bcb5b026500ae0158013191e31941fa8343001a0044501811d0bce02d42848037017e16d440c8337013e0fac4cf86e50af212bc10f8a7e8b6b162429485a592b615ea1f5cc8f066e0d0c0158013002231941fa811d0bce02d4284800d140600dc05f809f0426030c1f58563103202642d245ad804635545ba45a58b7216b479085b50bba16945888abd0dd2251a2d2c5eb0b4916b64d88999135216b44d645b98046007448945a59332169401185b91e41206666f821d0b3116965608ac5075a0f5a01bc2ad00fe20640f280230e461ffc43a8f21006e1692015cc8f18ca0fd401581530266226c4668305110615e41bd88a88057323c2f38c6507ea00ac69c83050af212840998a7116b628646d38e0915a61bba015cc8f066e21dc2f38c6507ea2334182802b095e18c4095879d1ae2369c5f98dc30b16163c7008ef3074e070466380ed0cc92b4e0d48ab5128528961d38afc8057323c1a185e71ac631941fa8305094200ac5128132928706a42b6c061108900ae08e815102562d6c684856d160a00ac4a181a917b617542dd8f2113620d8c4d6494380c2329c4a14a718ae62f324bfc58112b734e418247fd8ffa39fa48acd3d0ffb32dc3fa47b58bca29c226fccbf00c1073e0e784de8f4710c421585428f0300b46b7477d80c235ac0e14779853a288414b4775839603923acc13512fe1b0239fcbfb1a16337235fc58119be15ea33ac18b00fe3e1231ec06101c913b629e87fd09d918d603289f887470a1c64a43a180c202ba1a7c99f0ded0d36122850308250b7e2418c728567082c35f413b9a3e01841d182df02760acc105413b8276341c1d1834d133e1d721a6c06105be0e8c159c46708c2018419d834e827704ec63682310f6a04ec48a83a305be0c9c0308c6d037e114c1a68635074232bc25b82b28c6b0c9c25d82b385661d421d0c3270e860acc19d8674869b0d3409d891507460b7c05580a9064e018463681bf08a6082c108826d07421df4683805900b6075c56a87be874337ec6ee413b84621ea42298061037e31b416f83a3122a04ec3d180a900b2016c0558ad5064e0e843bc8caf1b8a075c25b82b30e950d3e02c805b060a01d461f88e9175e3b941a78ee287430c9c6ee84bb15a6196c159826d0c6a08441d0863c82770b7c19d8061037e14c448a83a3069a0b7c63684531b8e341c29287bf0b460c9c126877512b62d4c39f8caf096e0acc76c8a0502761d6239fc7810e7e12e41594b5395a618dc6f7495b84621f023bac24d064e0184118820b042209b44ad87750f822b4e6ee8c6f18f9256e05580a9055a075c3dd42b38b4218dc159491582d605b46368d070f8d23961028bc290f314a42508cf287470e8c3d1c34d0783341c69243a387820b7c03081bf08a621e4298848b06761e8c1d187a090f308c43d443c180c231b40df83c10a620ea403081bf0a62350416f846708c2016402d82f91e3621e460e8f130a06098a1e0c34d1a0e31b43df434d80c21184233834d14a206a475c434d846207bc75f8bed17862b6c789851512290c663768ae485bf01840df8df91d8a0b7c6838c6d035208c46c88d2512b50b7e049806108ce11846368daf1bf23b4c058817517262d4c16f8f5107da004c6d783a919c20d3456983c106310b7e0308daf1bf23b4c04980b102ea2e4c3ee82df177e10441a6806511c92efe76782e90b6d2d4e233853316a63b3c47f84830b6d2d4e5a983ec9737082c50246bf853e097c35f4b9380c2016402d8ce90029239606788e50b6d2e3e03180e496f710ac77c4b7580460612512c5291e19285e3b48689065e1d9a1ccc2cf0731222665480ad0122) (q (ReplayFast.packedGroup 6 0x351c03883370056013c23e814b0b1e162c29c821d1e0a366415d8dc9052a3d8c78b414b9a8e0cdc05f8f0108fa2dec47985551e2901c66a383f90292052c1fb833700e202fc7808cd502f723cc43c40bf9a8e11f464f8c690aaa23cc5bd407182960fdc17c82ef066e0bf425783f902f2051c0388d4708fa07a464f800f00260cc42aa8b6d09c60d4c57d40719a8e11f4477404f809e01c42d5404f80e205ec038804f08fa25dc0ed8bf71a8e08a4056814714d212bc2bb80bf03d21fbc057800f00260cec17e8b6d09c60d4c13140bf80e2013c072804f03b611f44bb8bf7015a051c05f8a6883b7076c154804f00e202fc07242a9809e327c11481db0aaa15f20edc04f00e2052e3d18bc2809f01c4114847d0962076c0578ca906760bf417c804f0896335c7af8a4704c5013e10281db015e0be417e833b064e12cc03882290916308c6df8d0d009e052c62781d5190e1a6c37f877b078e2b9a027cc231b7e343465481cb0382111474782a9009e1e22154c1a703aa3a0c50a41db80e205ee114813b0a85052e7418c4f15b103a623e84af1e1102fe23e81cb038210ac77e407180e202fc11480e9181215bc49b40e9817e0bf4114893680e311f40a581e9001e03a472c8eb7178610cc180833b05ae0d0c0388771017e05ec3c880b5034e03ac1d4417b9d6e0c041a18c9f190e152c0bd80a11d0a095470f85ae82fb1e9c62087968297081407480bf045211f42458c2303b601841d08ca9064e0bf40a582ad08a610ac1f48e011cf60d0c19d886f1d8a2ff415484d902f90ab61148eff1b86127c11480bf01d208140ed83a105fa0ab46118c4e855b250c611817d994205f2154c71b0e4a1cec4b0870082fb2d345a5837b16a1052e074847d03b60184654814b017e07b40e4817d0552250c245839d110d0aa6030839d091610ac1f4886f110d076e114847d071a076c0f6800f00260ab40a58ca903960704222833b034e1acc40841db871a08a423e81db055204ec05a8c5900b602a40558e07089a14f2154c2a908fa072c0e0842b088a0cec7958c6909290e360578059045202bc156c13b18b602d2074c4b301d1077e23081ca82472e84209819b046d03a6257847d045203a409d8f0881d3327c2aa8eb708fa07a46a380bf045203a42be8331024610ac24a853711e6293c19d83cd063d048e64f82290aaa15f423e8de303d2003c6a38ef118ee077c784889508663e5208fc123137226f408f8a0c83bf155477881c681d308a45ec8eb708fa10ac78e8c9f0aaa07a40078de91a8e03a4207822d149e2f8419d892e81d3366424f40bf81d212cc0ba847d017e0a2c5f9879d07d503a623e80e9017e08146e480911b6e02441568e7311aa05d445c81df181e0a5a05fc0e902ea11f467b8091055a05d46db81d700c22ebc05f8cfc81d311f47b78d0d040a03a46f48db681d3151423e88f701d22c3c27e8da3068633a41c644fd8fde32ea074c54508fa0ea407484fc8a8b11f4005802d19ca2bdc0f640e982ea003c04780e9119113f665e817508fa13f410287e51bd2234c73944fd82ea246a114c22909f9044e6858d69022513f65018544845313f411487f689fb062c03f84fd043623fa2f5c05902ea07f227ec4fd0a06103c2a28061031601fc218847d00b2016c0d382471d020cec43142298966151409d86e1045115162a28573144a11f42598d4711e628622a2c6e118462894218847d091638440578ca91b7e052c193833b1a1a39ec2a28155150e3d4c43145458a7239ec36a851111e6118422285e70a8a17ac549872b120e2d9c1f887bc944b1b842188a2504522f0a512c4b31286072c3708c23015e0c9c6df8e111a1a18067c58600845310c423e857312c6286473d8d47045207a475b80fb05de2ae40098ba5101e31b47254a03827602d24d6c3ed1d9d26a623b84d2933304ec74780b492ff024468849119d1e070a3cdc2311b210b461988eea838b25fc2668bc702920c741678443089e0ff41688911038a1cd459042d1899a2f1c0a483fd12fe0c7416782d10886113c7678a390f3525fe266831d05a23b3c6d0830092b71a6403d86ca928f24a44a548338bc22dc4244473398261252238c3111b750f3618d8321159e20cc399800f1a5503f6035849301fa11c410085ad079a2a2a05cc41d09ae2f2c05c47ed835201823dac3a715510f9e09a87b4871b23a4180430b8862013422782d9071a0b5c6ad8b9f082613fc28183e709a230e2164c60d0b4e00e418587ed059115ae280856a9153055c1238f34875b2eec1f242e5875a0b922b4c46908c21c543fa4567866e24ba0dac1b50ad2159a1adc8a906b62c1a454c36306de2caa20cc4cb0831226e65c8db3113121d62c4858f17991e7e6b681ec8f2304ec5a78aa501691d562ec8c49080e31b441f83a9005a37cc38c45d98a12233227cc4f915ad09f61ca8c4284ef09dc1be8377166909de4fc836f13f509be13b879f0eaa09bc3ca42778ac6176413b827d0f2120660358d3e8ffb21ac55c8f4e863f0c7410e831e8feb14dc7ab453b96e214ea375c0d30d690ca625c83291c851ba678881c88dcb17845b88f2c8d7311a4315c4ad04622e3a30bc61f134a28fa2f5c39d0e6a3a342a045e79286111443745dd805a2f022dcc1bf00c116d609d80628b4b16545ac454b88fa379213cc54b04f2) (ReplayFast.packedGroup 6 0x147468f81db01b60b0c006800b121a31b415d81ef09660ae45f5857b1afa3b9c464811b0aa2153c22183350ce22b2418183a702f6003400480ed029505ee0bd854b142628020a5c443088a10e40a583f502ba118470a889504262dbc50382290d5600e40d6818e8a3b1474015806501b631b415d8c490e3a155415c857d0af60bf417d807107f620a40a289d11572076c2d9882300ca028a38ec71d096600da38ec0db18921474015806505760a542c0807107cd1bfe01582bb11aa3b7c6be84b305291aae55689e706ce2aba352cdd1038514761a0851c8ce30cdc3388f5c8b5f2a2409089dc85cb26344c782e5132514766fa84f288df256c2374229884608a2237c6990f2e1ea435587a0866b11144b842c1924a16bc48c4229883e29da0edc51d1402076c49141d786820cd2051c22901461a920ddc6990f421e5c45887a882f7152c4a58a0106ca28b206dc4af086a15ec2378555005635f45f582c1081205ec0f6801311aa036c0dd417b895e10d42bd858108de0aec2aa802b052a075c1608c6d0dfe05ea0ddc435085e1c1c0dd89fc8e0f28d41b3837f166505ee25784350af6160415d855500560a5421781cb108a05ec38346ff9afa3c62237c2bb095e10d42c0857b0aaa00ac105829484af296c59289490dfe1eba0bdc17b11f219b439684b304160734132871d0ac6019403086eb12f227fc4eb891d15161514237825687970f2c57c417b85120754763407f80fe05ea2b5c07f0ad521d603f8874937301fc6c546e980fe1ba229dc07f0a751fd603f87f4913701fc44d473380fe1cca2b4c07f0ad100f603f803c839301fc0e445a580fe16924c0c07f1e051b9603f86e492fb01fc5bd488980fe22224bbc07f153925ce03f8af28f1b01fc3c643cd80fe0f324b5c07f1491063603f818c92c301fc4dd424f80fe093a4abc07f19e9056e03f815a8fd301fc3f4415580fe0552062c07f0189251e03f8f46876b01fc1da448380fe120a498c07f1f2124be03f8f48925301fc6c6492180fe3c323ddc07f0f75139e03f84e68b2b01fc2ca44d980fe136248dc07f1ea9245603f8b6c920f01fc79f490580fe3be247fc07f1df523f603f8ce691f701fc658404b80fe012a22cc07f08b103ee03f80fa91e701fc5e848f180fe2f3211ac07f046923be03f8b9e91ab01fc4b548d380fe234a464c07f1209141603f8504917b01fc47f48b980fe23f2450c07f11f5226603f88f2910f01fc46a488380fe22f2440c07f113121fe03f888090f701fc43d449580fe1252431c07f10c5214603f88508b3301fc2cc415d80fe0572429c06110dd20be1a287df0dda2dda3b0c07f04361162045c76101161d02413c07f1bfa1412359c07f0d66004c478481f8846207a3b2c9d713e227f43e9891c8ec7055c71443498ec60d243b246a580ca2a5c352867306921a9a409c7d70f861b023ffc07f104d1fc612a89ec85bf01fc16f40f381e6259a3f7c95301de27fa3f2c193198e075c15147bd84be2a12067c0cf077e2e723d1c2e706491e262818c471a251dee03f842b0a6611845cf8a191e8d0c7e6778eb7063d1cee2318956817302e465584928e4b04ec057427b8e961e5c13d86ca8e4713140238eaa8e37267c59389ab14b62afc011842312291c066cc8dc283bb3a0c12a826d040e07540ee8c688dff2c9421d8b128b27108c20e8b42814b021c05242ab83de3d344cf42a79a46102c696407f80fe21fa0d5c75500c901fe15582a7189e164c45081ab00fe062c370cd1f0381164e0d585931a72114c68c459388a606ac2c98e99105e03bc3ff41ab83561c8c429862311051a6e2398a8a8d1f11144984679870e20022f6ca2302422722156c2ad1ce516be09089728acf0c1c182833911d1152e4a3892906fe0d9c5ca45459d1619ca296c0d30d9513f611887670ed217b43a0409b92822b6c56e8ae91a5e36a203ec09b0d45000621d881300fa19040008c268377275c27e81a90376018448e44fd93f610d4500843313fe275c27e89f305ee27d44bc8ee909ae2f4a27ec9fb086627fc4eb80fd12f1138e35c8eec81fb108c07e40cb813a032a1ccc42f1a6d08662968398822b045467d416982da05a2022c0450431013e118804e849f20fc12740e182e2038206fc2ab01bd1366215868e87d704ec72743cd9412056a14dcc2f05350e362b987f082b3056427140478886011a0aac42d02a90d4e2188c18866328642bd42ed88260bb45af42ef84620bbc108432b8896335a177c04f040d0ab665f8dbe855315044368f4484f309e42f8848b039a082a0a6c7a70f423644195814c81d300c45e040bf92b61d2a038c0bf074e01c205fc4af08fa0aa42c580bf12c603a205fc2a9043a162c05f84af009e11f424581e91d6e003c2b3893d055a19e42be826d15450ab6015804f0dc2019471987d712a21ada154c4af1a8e11f41548c9f0aaa3cc2154c0e9095e11f42b9896281d302fc0744229930208a45008367139908a61b2837f12f9076e1b289208297282c0a589e506ce2a3a0a5c36506fe277205fc071074e052c1fd8147198a12bc01580711a8e11f405f85790aee23cc29b8f1303b60964032850f04520bec7ca82639ebe3492114c2ef06a6003473541db97662fcc0058e6a817f0fec0a484af1a8e11f47828b7b081e110c22288f31eba155478a80be8297))))) (q (q (q (ReplayFast.packedGroup 6 0xd2087c5390075030e001803b06fa030c29c89088187000c20d8d8080e70014001890106fa211a02fc431094203ec2094005800a00ec061805f00060af45b98304800b00ec0618501186a01cc002805f00060af41f083db0aa60c1421884a10b2a0fb43e840c380be01cc00182bd0076215c1dc830509fe1fda039c5bd000b224419b805f00060af401d83e107ba0f7c1828073000a01941dd83d918c901ce448833707c20f743e78cbb00c9017e44882d5066e019416a83e107be31941d387cc800b1404701400381860f841ef83db00061f6419b87cc800701cc0c288371036000c0eb88c080070614061803b07c20f741ed800302821f6c3e88005021e0c44167805f0609050606180730425000e061807307c20f7400181790262043c1004003830a22bc0398d9d103600ec00183e107ba05042c283db0fb61f44002810f137204c4354814902ee1f1c6408219086210b446388c510b20b84249421985e60fb42068219064a0f941d988f0830b030c039803b07c20f741ef83db086a061417b829b0fb61f443ec8005021e0bcc1f68131059e3de214dc185042705e4098810f07c20f74100c3370f9d061640d8201030a048444e420185ee0bf41f08849109a20f40c283d5105a108c10040c380e6206c45a8841018623ac0ebc121030b0f841ee83db0dae1b6c6c186d88187047440d8841030a1724475803b1a42202406186250c5218342eb82a911ce217c15c853911d9030e01d83dd07b60f5c2b183670185061647583731081030e3b788e280e7221469c803a809711e443f403b9036075c455803b11ce23ac42f821306e217241bd88b50096238c03982a7119d01ce02588e306f622d41f08d4b1a5223b4169880880970d94475403b80e622ac1f0803b0096186c16288c080970b3401d88ab00e6107c460860706d223d4061829b004a00d415f88dd0c06012c2d3818511a10b561ee83db1d420b9c3ed42cd807601cc1f082c590d22f942e6860d103a0b1201dc8ab00e6107c1f0856506f60d941bf82cd007622dc17b886104022362166c37106f6159420f83e111760bdc432820111b500ee03988ab0aca107c1f0803b05aa0b9441682f705990b961f082f71a46102c696885b0402232a16ac1d7115e012c182403b8aca107c44282f707c200ec41682cd907a08061008804807700c46a58d23081630d41c5885507c2008c100880511be00ec43982cd100e0b4e6b382b8859b1774020823b197a1e42039c1d7114d012e1c3831105aa1f9c03983f500950b1617b88dc857308045f442a985f60ccc46b42299a5a0e1c114840f0822102c169831512090a6e6d3880a845334b41c3840f1dea1a0a109c37f1081083e5f382c483af22ac44882fd113a0dec44241af874e3b6a0c2c3e107be3a7a01dc43b07c20f7c0d7803b030a183c16641ad9022313a092c2510f95046e11880df8f821d6c3df40db809630ba051c1930381020e791890480e3234c01680ac80db084c0518539008b049403882b90146036c01582bb0a2a34e469082c30016003447080dd10020cd443a804505ee120c1fd81450292035c17a8e9b1eba25844788d89038e254444a811f0d690116636887501ba003400580090a2a0ae4259802b06061c0c19b83f502360a6c036841912da037c209896101da1144107804502b901b643a800d11c2002c004890d03de158c70a82a902ba23c40768e1d1a822d943c681a908da06b4036808313c62a341b38a988107075c568818103ae17342ea85bb01060b0411487d300722e6468d8b48845317b45c541d7939224643e989d480db2434198890d0452125c324864f0c1a16ec03686e30b5e075c090847513b5075e4ef80ef126501b64c182e500da26320d6c1d7035a0d3c211841714e50d3e24b864f0ca216ec2eb81850dc6261a19ac0a301b60b0c00680dd100201c415c88e1001600246908d3909660aec1fb854110da0bdc73d883308321e7c0e588951e4d0cc62118c8903090aa62a88575196908a620b89e083af2dac5b18367142106b64ec89bf083a301c2e685d10c1a193424b8b6b16c6270423a8b5c80e301c41a080a307ee14e4092c341095613cc0eb84c309820cc207eca5f167226bc59a80fd163501c60518d39024a01c42bc80db005606b410985390452071c4a8834e8453267c0e58ddf16f21d92109c1ad0146076e69c8608835b3484051412598da04940c7c02f00ba018c68f80410385049605180710aea049447880710146036c240857518d6002c4b181e8824b028c06d82bb07ee0cdc092893d117a15d4331802b05860024209829502aa0784154412583820392038c0db024a01c42bf85510aaa07ac0bdc00b058501c60518d2100e1049605180db18da00ac15d817b031e15fc25082fd07f6179469081470d8207044378a93024a19ec378863e831f05ec05180db00560aec1da85550aa6304c3e186c1031e01842f386f30dea1be413883ca831f1b840e1417b814605ec2bf8663094228620bdc0a3076a05ec01887bc82f731ac051414b946a1c1c4fb83651401028e06d82c3001a028c0a584b305722fac37f414b8146036c28e82c3001a347c01582bb12de0bf417d84ab00e20fec41481451dbe2ae44e840a38a3a347c0158065057631b40ed814b12de0bf417d85b3105201940bd83a70145052e015806502f6) (q (ReplayFast.packedGroup 6 0x5662818435082605640b4c2f1060505662818575086a09640ac841305e212241f6815d80da0d1a0acca1f082504ce4b28672821f377c0fb89f48217198c0d140ff87da0ba479d40cf8a060c4c6cd843507d901be0058d928033338c067806101ca03fc08580cf00c20a440378539108a145407f80190a2e1fec1ce8ce300561bbc3828f8d143503fe0378579026a033c03084310ae6338c07288f10f3a11dc29c8963128633942f286ee819f01bc0678579174603fc087858f044a01bc0678579026a04cc08741378386072c02088a48267163c2b9887f1ae2070c24f88a4821f01bc28a806f019e15cc2cc88ef0862104c6cc8449038503fe03780cf0af204d4218857319c6006423e80ff0a062e9c7898353087e11242678e331c1d03fe067847d19c630ec3ce81ea8007000c2c340df8aea1662067c0df1a2603fc03780cf0aea04d2067c10b00de145c06f859910fe127c09b85230a4a070c0e582350082069c07f80df19c601bc6ce810f197a3b240a482251766078c0678e64821f338c03780190056002c006802f100235445db875714d903fe03780df003235c466d81cb038211140aa40df81fe0064015810f01be13a41a340df98f6043c07f8ce300de0064015811d08d210b42c5856301be04ca07fc0ff021f3a6c03740ff8b1601bc00c81c30396198c0208da10a2a165c28b896d18220c1206fc4cb12c501be72a815d095603fc00c80df02ba056464f806f035200ac08e816905f61e2c17e810e82d303fc553415d846601ba0acc28b026904ce1818bb30e6204ca07fc06f01fe08ca097ceeb1d6503fe07f8159025e037c0378019005605ac096812b0b1e3d440b48cdb075225dc0758bdd063605720b4c12d025600f40cc897681ff18c4097806f003205a40cb80ff030a065e5d18322830b070c0e5804d19b505a63188ec3025e2e8c17c832501fe14f20acc12f01be01bc00c8c2b0516339475b863117460c945ef80ff039504be00c80df02b201bc0d4802b023a04bc615828b19ca019c1a386a314b63b842e989aa825f037c64f801905220564037802b02d2061409787810381061624586a316522c8c5c683710ea61cf43a88aa10e9105a600c815900560d1a097c4a1025604b42bb878d1e86241a06fc06f19c604bc6be819701be331c0c98bf30016070c1f581c081bf04bc26884c700320a4401584b702d2370c7a88453073a0d1c35180df15c104be6718185025d065e2aa8d56830b01bc6648193188a3b0c1458f14825f04bc037823302d714a4490412f99c601bc2c0816b081e065c5cb8227176204ba0b5cec300de1c54233853c82b312ac037845f1bfd04ce0fb871a821f15345948a5b13562c6421385ac81ff1284221897c80df05ac0ac8ce3021e0a440c280ff051604b4095857712420634037806102ba03941c8813317e6333c12186e882673afc1128957112901be07f828b030a043c0ac818d19c60a440ab806f035a3afa037c06f17e503fe67180ff021a2d6a07fc18502b20a446f38133028e3b0c6278ec50a7a03fc24f418582b211dc2c5858f0a7a226426c415982b216020bbc819179d05660ac816b99c60a4454a8ce3021e00ac03080e51316352c74a4159821e31141458ce3133e2ecc29e8d4b0609043e0ac8d7d19c6043c09a828b052236744cf8bed0d7e004c46481ac82b3056409a857711322a1c0ac81350aee126c4c0415982b204d41458ce3003200ac4a181771b3a05ac64f8f3d030a163c6da84d104961a0433583470b6506162bb849e82d7250c0878ba902d63ba20bbc943021e3bbc565816b826a09b4148802b06f20dfc535415999c604d40ac810f05160a440b58291189e2bb41bf89ea82d727ec5308b4113620db40f98b2d158a19ac6da889515cd056608781350516338c00c802b02b205ac087829119f105ae2458577124205ac0d98f150e1e19f43888705039e1bf20b5c89f089a06944d28f3682b313bc490849b094a39ea0a0c153093d043e671874a816312ac351408f95fe067c72b4019821e0a2c136808f04ca02c40ba8291005605046db8dbf1112024409882fd1a72267c6a58031064e311400c81cb0df606cc51e8d15139d043e0ba8ba30266137c6db408f821e02c41938175052200ac0a08db7195236fc0498091011e2e8c149828b111205ac2458577094212bc17c891518e205dc0c28ac302b21bb20c2cdb7011e02440498ca90462093c413886a82ef13f41ce8f7a82d709b4118830505ba267c0b58a0502ed05ae3a187730ebe1db40b5830d190505de602875c8283043c0ba806100b207f405880a9110e016c06c410f9ce6137c6df40b182ea36bc0988175016202341d080af00b6043c0498d27176e1092087c1750162023404983a1015e016c6d78e7308b62edc48182c31cda0c0a061c39d0a8501ce7b887e307aa1b6a025c42d117a104a01dcf410cc100d62b9887e800b3664216804b0825000e0018073000a0df41b5890111ea00d4468803b0186242201dc003000a0df4039810f120100160398005000621244238363108600d441d80c30076212a01ac8150069030e001841b1036009410782be807700ec00280730a72211a039c00500e6000a01ac005000600d4039c37706de212201ac005000600d446e837d107900d6039881b0666183430180050006030c087884b0836) (ReplayFast.packedGroup 6 0x75c2808614821b2f5466582870221025606a8d4b073a0bdc17e842f08a6046404a81770f7a0a7c14b8253021a321c0988179068e05ec08f899f03ce12520bbca21056e05dc14e417b8e7a1d44343885d0ea505de17b8c8704a6025406a82fd085e0aec607808b0292047c0cf8c310649047e184811f133e0e7c2e5411f899205ec0f4409581aa0bdc2178095056e022c510829d19a6178c5e484d11276065413081e10b49025608c80d51a960bf421787bd053e047c4cd83e90129047e09a8297021a067c09884d102f20d1a08ccd4b02ee341c0ed829f00e203546a582fd195e097c49d81930d821d2408c811e82ef01c424a8d4b05fa10bc161800b1386341c4cf81db1bbe0a7c3f840d59a960bf427484950bd22dfc06a87790f79035617e8ea9085e13a424a85890bd2084406a833907322dfc1a082f7031613ec0a3817683b7187409a41d984221ef20ebcd590ec219820e7c42b0395067e2ae8494832f35cc18e4141832e118c35c84c7033e149c0a0849f0a7e13fc28c419f832e118c22e8469098e08c411181551d623ccc0ec8b8e8333377c4f6419798c2064624e84e2831713ac75484630a6e21dc1828d4b01aa36740bbc39b075100860108d2115d9008628882fd17da0bdc17e8aed13d605dc4e08b5d00422dac090863b0b76175430c8a7482ef2bb420f89eb13462b9c56f8021024215940bb41858fbe29820b5c44311321e8c0c8410b8a66120c025408b9a0e0aec1a3400f944205ac085800f0822102c78485031a4a3674408400f8116042c0078d9d030a066c762418594423492045cedd0115042e0b5800f046204260e1823b0395022e0b58c6109de130404581090f3a385a084c16b1a1e003c085819901163a9c2778541098a376409a8d9d050e20443358503021205e4127410b82d631846ec8137001d022e0b58c611bb2003c09b816b1d4e08c4007808b0f1220440a7814701c6072c5ef88f2811705ac0078ea7046213bc63084350386072c155816b09de13d40c584c5064e318418282dd0115003e510816b00c206146878dd91d523a9c63084ef189e13040738503188e10d400f810b001e004470b82390b1a2a520c2ca2102d600646278527112e14f421884e70a4e14f4749868d1e66140c295416b944211a47c5411b8bd21252041c4af0942020a08ac04f18fd035e20784ff0cca069a040c3bd01ae2234412407182d60614182807106860cec08a8d07046204ec1ce83270b1612dc2c7845305be02446db86d5023601c4683813b1952163c0408f8a80e306141a1833b022a341c1ce807102d60c9c2c5858f027608c418282df1afa2b9c0488e691b6e0774507418586860cec08a8d07046204ec1ce807102d60c9c21f84b708a6122c543804f1352331c525815f131608c43df87450f8104567a8807182d601c423b847f060901c6216843f0b1e061408a806502ea01c20c2c231012602444314115887e04ec216853902d60d0c20985010a062864683858b046236fc6548e73077a28bc417829f053204542ed83c31c0905ae0b585390276076a0b5c2fd0b1e08c409d899b0a7e341c1a18d4b073a0cec0b58d7d1b7e39cc7a982b282d708c409d8d7d1a0e36fc6a58e73087e134c240820b053e204a0b4c38b075105763a587ab09221ea20adc6150a02376a0acc4690b69043e0398af881ff06cc38440fb84ee27bc1b98b0681d30a646fb829e81ab230c1e6815b11aa36ac1c483b6807b00b466d803d01a9033e1cd83170ec503363c880a901561a143f4404583fe1d6200bc5790aea145c022849f01f6082c00b80450aea15e424f851701d203ec06680cf0b56267c50240cd8aea011424f80170a06145c623896d01fe0334335827d088e0d5a07fc01900ca0d84074c5170aea011424f80fb0af2005c4c880170af2145c2ba8045093e03ec00c80e881f7140c12c883500260d7a074c20b1bbe18d2022c0190af2005c2818ba71b7a350c5fd873f1b820a2412c804513221b046ef8348808b2fec2818517046e00341618ba706c100ce5c186231521005e00b823101f60e742bc857504da00cc69080af195223c41938ec51a0e14e474d893d008a21140e5899f04161bea019c017046203ec2bc85750a060c1c636833b060a145c293849f0a72392c4b684830f1a14c200bc5790a06005c1448239001a03a200bc57901d20034470858d106a005c06780190ac6019401980610352377c4ff89e9103e275a07dc5790a0608dc00680e901f62eb4281823700222fec6de85750a2e23c41f6824e81f7140c11b801117f636f42ba80fb06860cec12740fb8a0608dc006857901d3145c0678307060a15d428180e901fe149c24f8539090625b4623878d068e0a8c1fa8bdf0d660a244a881c70b1a1bda074c0cf060a140c2ba82370e7e004c18988f0819f140c06780e90471033e06780e9801a31aa067c0fb0a0610d407483ed02ba033a074c0cf0a0608dc12c843501d103ee0678503046e096421a8c4701d3037c17b87ea819f140c11b84350aea33fc2818237060601b407d828904b210d412d801902b20fb406780d7133e03a408741598a0608dc2ba849e81f710d4281857501f6198c120841301be219c1f6815d02d103ee1448259086a15d42818159113203ec2978451188e0fb40ae81b3133e158c03681f713562c9c52d869b157d))) (q (ReplayFast.packedGroup 6 0x23bc230813b015e080419d8260827b14cc4778461009604f409d8071015d0a4e6928ad8827b0a54234819308d20a4429988ef085a251c6f8846100960adc0d484d1040e04f468f8bdf03da22cc149413d8522118429988ef009613442168df10b6e13fc15b81a9038204f413388b3029e3d7c452800911ee0a4a09ec469085a0a44299894708c223bc02584d1052a16dc28082b7027a35e43ce808e852b0a4429c82b718ca0a5417e83f6852b06a4149c3450c4d04f621682fb1a723a2409a87df1d0604f2148c46909661dea110cdc519a608844a68346841f0bf410780f282530f4c0944235820a08d2145c409082211ec358422d882208b40f6411f9a42047a01ec50900790a2617e8724842b39ec2a0413f994a17dc1d84007854a001c10a40f7865e03dc09f8bfe84ff222c072427d9b8613b2132c2bb12dd069619381a4814b0cbc05242619262104a12dc42b0ad1095e10383e6849f055c2b5424188760902125cab50fea14dc4904243917a1462120c1b91aca2cea09ec7970d321e9c64e87a882531b9c651813d025218ba11fc33701e508f6334817705a108ee7488708846b329413f85c70b05089e2a483f084470a5c00c8294840b0d6c5968b3506ba2c220d3c6750a79064e1a386a301e505de0168177021a082c108800b032612047a983a300c9064e01681770382043410581a7032608140e5803108b234944c541a7805a05dc0e581c1088a0434108820b001600240d38e3108b2149c24a853e840b0a340324177821a082c01680090e1221144378b890c3e07dc08680310e15048e7a08d40821b00b4111810d044e1c22086c223085600b40e0812302ee06a40f78031001a002c0048065051a391c75d8d25040a04320bbcc6500c9048e11180310a7205dc17c8123035e019433b81d2824708d40bb802d1116048c1a3423582ee088c01681c1088a00241778ca900e2080424a818d034d048e11a8223005a10ac0bb82f90382111439b84a3001a002c0048bc9034e08140918bdd075108d611185390062002469581d282ef00b44458177015e07ac3c5410d80ca043437642278bce12b45434223805a072c10cc8450e11084e45e87f6841f3e346608c9a8247064c00680090246083c7a742058326081423e8d790aba048c133820f829e2042100c0af00e204520ffc5750a2e258a0fec33b11d106362c48f39031a091a0fbc2b70f5a127c12e818c83e711a403141eb991e01920f2c2e90649078e294859883c33ac42f081dd88c205520edc96f053d075e108811184aa0a7c08841a58fba1e6a0d1cca91d89065611887e083171a94031418785fa03ca0bdcd610c9505e612f8dde822304444f6802f11ee04d412f82111bbd044603280610bd61762079c17713ea04440798b20809306fc024417782222c840bb8111164234e45948371164505de591836f1605047e29c81ca8223044429c811f1a962e1a08fc1110a72061c594411182f205ec5c3811f12922c9452d81770c22175433c800d18d604420c3cb0306f62c8a0bdc11f04ad05e60bc80311a4e05de3628177163e0d9c591417793ea34e429c8178823f047c6908b2902f627d41bf8b22823f05ec4fa8b03023e05da0bdc02d0f0204ec0bd8b2903562c0c1b48d27163d05ee6358179960605de4e58ab314b5047e29c8b0307022ca2088cb250b7e2c0c6d4894881e70dcc59140f192ce03cc07840ed83ca2a9a01ac515095e12841f684130ffe00d450e40eb90fa0c8a071c5730b3101f60d9807d14f9031e2cf83ef18ce136a062c0650a5a27aa05dc0651b0e27aa059cddf00ca27aa033c255149901260ac83e8803702cc0248445003611a464881a5028203ac33683a88037006c03389eb009204440d780bb0c3e03b4233800d018e0b0c5aa40bb803604440d780e30b7202ec00d80670f6624ec1aa40bb847a031400d806713d606a405d411180ce044407583a91f26019c68f86088223031400d80b300ce01240ab8147029e111430f891b08ce344429081110a1e20946098e1f16c104460248c3d00ce031c076838b0c11031600d806713d608fc5fd87068177250456b8a5115062bb200dc0b30092055c0a3814f003608fc06281768037047c68f80b303de019c4f58049028e053c22281111172068c11e80eb01c606a4400894115ae2944571801b01760602088c445022210b429c814108d5044608f842d0166230c08841778c3e044448d411f8a72047a05bc50106b2104c23f8daa816705dc2dc8445009202cc23481a5047e08f41188067128227ac56b80b714a2009c29c8aed1d22200a0bbc049016611a40a08c90823f019c7c940b38166019c2dc8608816714e4059892b00ce27ac2228a870fea06a424a85630e02294457684f7084e144c68040b3888a019c02485390166069449d87b301d6038c1aa40b3835214e403389eb0092294457680271476061c2e680b306da2b8c1c580c701da08f411f84f880cf1114024811f192205dc0a0838f02ae315c26380bd119a0694610806702f212b41828307088a0ce439d4179888a0124648815718ae0694121842110f613ac5da406780ce01d456f894114a22b6c2108add003a10a415f8ab309d6180c1648ab682ef02f44668177085610820bbc3e9023f06a46a58f6682332b9456d835d15c5044629c842d0092055c0c98d1101da) (q (ReplayFast.packedGroup 6 0xe741a183271329030e17b82fd0142030c3db415b802a2a6c0ad8165802a072a0adc04500e2056a061c0151536011419d83430462030c0e081cb127a056e683819f0531030e1d586bb07c60f1c35e40ad85ee0bf41a18015014236fc1df87df0f6d0116683804515ca0bf41a180c31736011457280c3074a0734022833b0686056c1a181950f8e005404880ad02be36fc1a18db7039a011417b87670db607540b287c518e209c415887da82b708c43e387850fc21f4445f82b481870bf45f6804587820054118815b008a24ec0d1404582b60cec19583430dda318c006800b1a9601c460d82fd085e05e423080151a0e0114654820b01862042022c5ef0089056e293834306760cac725412b802a056c095816916e21784683849f0396313a0adc169068606840ad84351d2906860b4812b05ee0cec1a18015075236fc68381cb18e2313c225822a82b7348c0b48015039600546df8e7302b604ac17e83430d6a0b044d080ef146d05e6230823304c224120b4c12b05fa00546a587ee82b70bf400a82310352056c49d893482b704ac17e8015168606f44a9412b85fa2baa089c52502b503367948cae818708b40d08238815705dc77540a98276070202dc215048900860438bfe802b016c0548015004204ec6e182251dfe04dc030405b804204ec5ec4015802a0bdc1a1804f004201840d480a9015604ec02d8883175e07240b480c301f9016e00a802100c2016c05480ab019a052c3aa8850819b04ec010854280b306d43eb86ce802b0084030805900b602a4055813b0676013c182801500ea23a42ab83b30ab6044c21b897e802b0cec182807511d200544418ee2804303340958021060a075c030805b015202ac469817900b23b44095888d0a6a341c066847103fe0a643428791049e342c19d8f8e83ff018405480ab041a01d41a187bb0751075e030805b015202ac469817900b23b4429a8d07019a04ac010829f04aa0d0c0eb830513da0ea46ef8f750f7505e6095806100b602a405588d3004200ea066c12b0fee03340308d070256016402d80a90156140427f8ee311a60d0c76487df1a4a2b9a066c2f900c2013c02d852708aa2e4428180cc825702a4055801911f604ac027857904ad04ae030805b18d6145428b8d07015202ac00c88fb052a07fc095857502f227b20ffc0a900c2016c28b851518d60a54030805b18d6341c00c83050afe005c111829b1d6e121c0ff429b8d0a274214acd11153d075e19d899880430084030805b00b20a52010c06100b601640558d391d92008417e8c2303ad00860308d0700b601640558ec905ee02a414c86851c4a1e445dc8d071a4a008214ac0ab1a723b246838110852305dc693426b88663124135427780da01ba135c955120624741bf894e84c3154443f41b7836e2aca0c6c3e910dd006e222846b003610ac0d4826b085e1b4a00dc26104d610bc2158ce31afa15ec00d8277031a3e5213bc61f0cd23e52135c46704c20a3c7c5426188561602117c53f044f149c32a42218bd221fa10ac01b048d054e27584e902a621fc2bd42019d36037a0dfcf510a7e3ac40f18c44832f01946f089ea82ff3adc180416d84da04ac2be416b80f6330a0a7c46f0e9504f63a087670d121dac043816d17ae0fca098c0bd01e504b62628e7682571b442aa8254821b15442a785b71dfd02360468e1681e30cb44ba40d9901a326a06bc29f05b502f605e8853017a18f425883e90ad902f617c804b091618f425984b1017a035c6328c6d1942242a06bc72d064e122c0c980611b7e32a406b85e1077e1c7c395872f0e4e1ca41e28ecc81af122c55a83e9022a035a05ec63d096212cc39682f9064e012c2458337067602f46788ab507d221f45e4815701af3b1413440bd8a861784288871f0cfe1cac397816f1d3a1adc6468729078a089a045ccf1032d012e0258f73056e15dc03f85428097022c203840d081e012c05e83ed0c7a0adc6078215050605240b540cb87da21f47ae40bd82fe18f425680bd0742064a045c04b011618f205ecd07068d022e02584ad094612c454382148097012c21884670a85012e60781491a0e022c0bf804b08f611dc24e88ef1c7e0c940c9408b981e052468381cf02fe012c0458477093a11f444b887d0cc20702045cc0f0292341c0e7817f009611ec23b849d178e064a025c215006620e201dc27701f62c22019c42d08d20a4423085330a7223bc4a38df103de04f447282010b6e012c27f85010076347c0df834d01160be46dc8e8904420e4c4d4833700660a346928f6c8067347c0d48032811711a447280cb08d201be3c580f2807711a4148853311de08042db850109fe14e42168947027a23946f881c100760e4c04580cb04d601bc0a7812b017901be234842d052214e42998947027a080447781c11be2239401d85b70a020e4c04584ff019609ac0378147025a02f67af80f10d461e1c17d826080df04c447e806f021a036411780bd01ad09ae47282950532303c0a28065077a1f7c13542958abe1f7c032826b909e2a5c3768a3281970aec632826b07f9022e23482910a6623bc10085b70a0214e46f8813d085a23944a381c100760e4c27f846100960be414a80cb068e022c63283f904d70a640a2826a852b0bf44d4833704c100ce3ef86ed006509860f781a916f90806234842d0a66) (ReplayFast.packedGroup 6 0x3ca042c2fd08662f0c7298085011a33143c5874b08662f0c7a5408d9b5a34141378135029d021617e84331786361417d8bc702a2314c337829d04ad01d603a8231010a0aec0258d210a72047c422820e810b01d411880850d72062c35c84ad0ee90216042857900ea348429c811f108a0bf425682fb01e60a7c118887718a60362042c075026a12ac15b8231010a348429c811f108a19f465084e705b5021615b84ad022209fa03ac08500ea10cc624808d0af20bec17e8e030ede223474487b3108a19f4389870d0792213a046c0330395021617e8075010a07bc25980f3056e10cc28c84ff111a0bec17e8c6b001231243c583fb07ee0e9c45e81450a72047c16c8ad304ce09cc361408585fa01d413b8acc80eb002c2198c49015d01c64468a8680af110c0d78d4d05b100e603a8b0b160210ec0798a3114aa250c22b86410c8a169c2d88071128a072c01c882b003a1cb4196805680e32b6c5858b01087601c44f780b50082336c5858a31160210ec4a184570c8e175c52a89a709262dd4586804f1ed101d656d800f00ca14b44f7407181a231746ae8a5480b319cc34f86ad027e1a9a022ca2914f63e3201bc42f1c021252018c4691bb204da00dc00b01e50056057800b806e002c29b852506860c6401b85270781002e00a81cb006e163c2c48d070686006c00589430a4e149447880448037024401880151d820bbc10582871ad2025a005c031001610dc01b801b0122341c2c88e7a808b313c03840378062002c18280450062024400a80371b6e3b040464037806e016403a80151952006c0488d070062002c17780e9035a262a03ac0310016119c21b4059806e005421681cb006e10b4018801b1a0e024417780e9002a32a41a18943035a26845734037803600dc207851900b101c639a8ae480b300dc00a81df00e201d401b8d0700160164627898a80b3011400a8ca9003602440188f5f049208f40ce81ed04b20162038c071012100de0228031012200546df801b1a0e104c01b8501131207f44bd820c806f006c0488d070062019417780e9053200546548d070016091c7ca8203006e313a038c03104150116018809100161c841054037802a01140e5401b9a0e0d0c0488ce30daa0c9c11880850b1e12dc00d8197017622b422980708037006c28a8517010a25b401b80911a0e00c400a8231012a005c74d8ca9041224f47514095989e163c0738449112902160488ce30036019401b8d0700160d0c19380850a4e14d462787a7017603ec32c40858122006c28a8517006e341c018800b06860c9c06f8599041215547388caf019a116462780718a8202543d3839d121d00de00d807102c9006e04280911a0e00c41a18231188a14fc1d4801b0466313a00dc0370a6208cc00d40859a0e026c0488e5500620c9c04c826d017602141ce8c96813300c42c040978062002c1824091813e341c7c580910032026c04b8d07064e02641ce80a88133024400c809b012e341c1938099015309ec602409986860264376409f8136025c018800b002a0c9c487839d01ca06a4369409b86861e9a04cc6571db601c603881dc812f341c3cb4095803202ea048c74b0686341c118815d0676397c3d387970f520ca43d0403186860054018883f0752024429c8071092a025419d8dbf012e05d454d80db02ee1c6204bc0310122005403884950132025c2158d070532157479585e70e1102660488343006220fc1d4853900e2125404a804f040d025e1a18031107e0ea4048853900e21254259809591de01c468382310ee224ac00c89210a6205b41494091868600c41d48383107e341c02780150462024404a8acd1cb20be46548dbf1dfe0efc04b8a69052e17bc3fe80ce812f00546df83431a1a027c032825503310256683800b002a08c429e8515086215cc071896d12d6020c3ff8ca901363824751409189660244018804f068600541188dc3111a2dcc19d89a919520264757409182ca00c408a83430752341c1938943012212f42988d15101e0a4457b86008123122c193823104d100c600a80910396024400a809703c2073c683804f068608c4230803111fe11ec19d81e3195236fc5b48095140a027c5348dad1c260e54376409f9a1a1f7c0f84095812206a4027800b13a500c61188343002a024404b82f9009e36fc0188ca90066045400584a3012a0194101409780e22dc204ac015039e05d415688a101563d7c4bb4091846202f203bcdfb09b90116038819e8063025c03b400b801600c4693801519520d0c022800b075220fc691840706763abc3b182d71b6e19a2005c2fd012a267c00a890d012a02440058435048607bc00a858b043a36dc056400b868601141d48383107e31ac00580090a7210d40f7812b05fa0cec00a80a10a2a02a404f855511e225b470740a983f207ec0fa8d9701bd024604a82fd02b6267c00a80a9012236dc00a80a917f202540f782fd03b502a604a81ef05fa341c0f3857b0bdd0256061815b04da02a402282fd02d20594038842f02f202520b4c045073a0d0c1938d070df5030e00a82310185056e17e81d881530bbc57a8015046202a4061c1a9128624ec43740a9802a2a6c0e682f706860c9c05480c302b61104643870c818700546df82f718e21e92054c26d008a0bf40618e3702d20594038842f0e6611140544169808a)))) (q (q (ReplayFast.packedGroup 6 0x15c01c801b171e0e7407980670db619cc2a2859b0a3e0ce436b406780361a6401c805700b6019c00d806300f601544894067803619fc35b872b02521bda02dc0f300b61eac29381530b85016e3c9805701e6006c01c8b8f00c61d2c3d586cb047602fc0a98bd904ea245c4cb896080af13540f7804f051a0adc44782830f261eac00d86990d96049c3d3404f8f2e016c079801b1c5e016c01c8057009e1cac1288c5e80b7016c15780f30032054c29385410b860e745788c0480b70abc01c8f8b0036168c02d83cf0cb1016e356805b01e60024118806709323832033c2af00721cbc092805500b621dc36f80d301f20e741fb405b864e00e439783390faa0224640404f868203ca01cc0571115008e0048e6701d5005600a800b804600e40058061095223da01cc13b00c206a401c805b003607bc0278a6314ce299426b817b09ae1004530404f807201840d4801b009e019c4db80b9168d019e027803902762e0401180610352016c00d81ef0142060c2e885cf0c9a16a403389b50f922cfc090836513fe01d622d8b3080cf135c698404f807204ec5c0802300c206a402d81ef01422d144d987c9167a31e422d8365165d008e09d8039031201840d4805b003607bc0508067161629544d380230272190c2e88abb080619340278d531619019e03081a900b6006c0f7813b01422bbc31182bf14c626143028bab0b52290c1ff804f1efd00e609d80671a42002c05a803906160c1a01cc0610352016c0f7813b001600e457786230d3a298a033c00b0036019c17f879a80cf348402d81ef00c206a475d805b00160184254833f027637e40498d7b00362dc40d28ecf1c7e0bac1748d250fca3b14091868b1cf9016e00580f318da1e6c09d800b0462016c2c78dc31d363a64033405b98da04ec0d2805b016a002c71f813b0462113c0d38d2100cf2b34183405b98da069471f813b0a790166339832f0db900de004803680af08c403184690a12015c0048051008a376468783270a820ce46a48ea71d52165c1ce8dbb075204dc02c8be117ba163409e4059826e3df45f040578682015a018c0091a9200c202bc23103e60112023c00909e1011600484f4801f15cc44c8a18801306442568057008a08c402c8009008e0aec007812d0089011e2558f8b00cd003e4a18c9a8013016c02b800909aa003c4a1804680b3015c02d80590352002426a800f008f268c56d8025008d016602b84a7008a0c9c03a83fb028a01647498dd50c260ef42808dc280b301d4022832700b60c0416e8009067a12ac15d82550462109402c8bdf01ad01d602d80570956129c022832700ea131c623817f00fa0adc60781451e4a09f203ec231008a01d42628133095638346d88281053e043a03ac045064e015c279405b808a0c9c00484ab05f63aac2b780570462072c04d88451935015e24e846909ca12540308057125201d202bc58908d2139424e801f1252369430b805b0f5a3e2a022c057001208c426a8061035211a42b7878118ba0114023406f8ae6198a02bc0f300ae13ac0e5405781e613ac10c402397b606044188023138d0026004846900dd0026030805709563a3c225801f11ee240c004800d127e0212037c91100af131402b806108d2224a02bc88b098a228c25580570856125423c89290246050c00f8d230109015e35c806f03a218f435c80570cae3262037c62b1d4a015e35c81c2808b01144f789f11dee27f2023cadd15d23bdc56d4045808a295c5598b00808b011477b837d167901165188b0b0482295201bc327006e01b405882fb094201146a58433011616dc019806f0a1a052a022c03700da0bec2198c49064e072c03e8f8c806f024417d83270866240c1618c49010a002401b86a30642011c251808d008a162c26683ed1bda0ee43ef884f00ae0ea47a840579db60e742458ad31f1a07045d08160808b128c19386a3178e0c740a8815700ae1cdc6f68e4d1b56141c28587df072e1254022408d8a060d2c3588057822e0712023c037008e285a01bc43305860034481808505f600dc3418057190e08e202bc0370866240c0428ab9064e3614729814b11e20fda01bc4331206021464984331892240c193808d09460c9c6628903010a024414c825d07ee0c9c2198c4905f600dc0e580571456398a01bc4331cf600dc29e4091864e323c3c5404785f610cc0f780471b0a0c9c3518bc71206314a023c1ef064e01d404886a30d0610cc7298d8505f61ac45e38cd1008e055c55c87f51b8101160e58044812307bc2198e531b0a0bec19380910fbe3344064409191ee00bc53d81cb1f1901d6481806f810a01bc03a843309423c22037c08500da12ac14482fd00dd021617e808501220aec04c809b095a323c088888a81370aec2568c8f04aa0a7c088892d0e11026615d8469191e0fec2568255053e051c0d68ad881230214219849d095a0bec04880f3029a1c8c60f8eab101a0b3c12b81510ab21de2048c0850122025e0a680f281230bec24e823100ea10cc7558321101a055c7af8d59058e071c11d826a810b0bf4042408d998a04d434c83450e2e2712042c085011a0bec03a84330122114c079878b198a015c51583fb0376051c25182628123250c0c581cb0e1102360058075015e0144135408585f610cc3418bc305fa02144d6808d198a17bc12b408d9b22) (q (ReplayFast.packedGroup 6 0x2c2f08e2d0ee9005e007801712c20ada00bc0590a2e14541f6800f057602da007c02d0a6a005c0078e9b01c5005e005802d0396211401285150a2e006401d857f11e2005c4b686eb012a27aa01dc00b0396211401280190aea155439c86eb13d900b600581cb0046002c01280190cae211439a86eb13f1008e012806d0075002e02e85391a42008c478800b09e60ce4047838c8017017400580230a6a038c69083068017002c02f805d004623c42a885530a2e14d444085390a2a027c04781171c960d5c01683ac8047145428b83ed188e017c00c80650a2e14541f6800f188e017429c87a90a5a008a02fc00b0119017628b8c490032019401d40598a2a145c623822100b10126004804880b300243fd405780121262025c00909dd012641282ec808706e46eb403f8012159a019c105078e2cda00ac00f002a0cdc002401581e600540194035864e323a019c00f0012122c04287ab01421e5c0b78d830f4a0f24333802b8d5e3982007c00f0012030a007c0f3000a00dc01582bb006a003c29c8535007e12cc5b9803300c202ec4ae895f06c6256201fc431001224bc4a38de7003202ca01ac00f005614e40028f8b0067002c0e5402b806600ac25884a31e1100ae00282bb0066002401b82f9000a00ac34180dd1dfe31d4076402b80120014015816d01621d2a019c00f000a0024245845300661fd415d802b02da1ea404284dd0cb6170401a86c90f321d240b1816a806b05bc03b4033806e2a9c14881d2804b0064032400f800a009400880090a7e148c54381a9085614847898eb100660aec007887918ca00dc6d688708067004429f85210a461cda012c0110a85005615d8004802300442b98431094201fc29d401180120044019807080232dc4109400f801e004411b8507174a14fa008c00f17f600340608011013e072c01988f70cbd004600a8011001e187c3724015806e027c007802503820052012c00f17f6046200ac04b189d003e436842b0a4e14fc4778503001e1462002c0350092002400a80370fea1a0c72c800506e9005600a803f0086015c0248009006a00942188d85076a23c401b803a807f012401a8009004a10c46c283b511e21dd2012c015004a03cc0248543006e00fc11481d2807f00dc55340258012028200ac049006a00fc0128009011a00543418e5900b205440a4897301fd0166004805c804b012401a803f0012023401286831cb2016402ec0bf019210c46e14059816a314a01fc049006a002434180b7006e0a2c25a8431007e0b9c076403f809200d400480b7051612d42188dc30639009601b8009007e02dc0248035004a0c7c14584b5082a10c47b48ac71d7e2bbc15f860b1b86175c18e882105ce0612012c009016e0054184804905f2016459e89b1163a2c54584806b0836009415f86030b4e18344158ab105c6253c562846d011e07a202cc03500e500fe02486c1009200240568769006a122c3b580630ece02dc0b883d3002a290425d8740806f00dc0c34035806a00fc0e184af0942020c0378f08807f00d402480090ef604340f180b709a206fc12d826d096e0e74229801909161ea402f8c0f18ee057c0a28969007e1d140638059065e0f1c02e403f807e1e143ed87c5020e1d9a02fc05f0daa38f202fc75d0f0602043fc87c6806b00640248009016e12bc29480350a7a06fc1258ab500c20fa424a82b70aaa154c3688ad915f206c435040358a2a15cc02f80348093012425880610e1200240c688448093012425980930a72072c057811f00cd024e04d80930395026e004809b014229e4079409b82ee352c69381d2812715bc0578aa68093027404d803300920bf41ba404981e602e4004809d0856012404d8037009606a40f787a91d76024c19787bf0a622df205cc0f3006e027404d8033035207bc7238ebb01ea30b204dc42b00120fa403080b901e621bc04d40b9801202f204ec009013a04c40048943013502760e580b91aee03140d4854303de027466b8b7c817303140d481ef0096349475d409d8386066c52985010e6d024e04e804b0125027604e842b001233c41f487b3016e3b140ab80b8813b00cc75a401589a2027400a4023804627f2065c0091d520552064c41307da0792009c177199a004c09740558e5e015403e40238fe603ca00ac0150045016600a8058806f005401b40c5802a062a061c0151cc502fe00a80ea8177005411d40b9802a032a01ec015007902de00a8192816b005408440b1802a11ba057c0150f0102b600a8a16815700544ad40a9802a29ba050c0150f15027e00a8508813700547c64099802a1a5a049c0150d25024600a8a96811f00545ef408d802a0d1a045c0150d29021600a86988103005434f407d802a1ab2031c0150d11017600a86a680830054348403f802a1aa2017cf8b0189002e0058041074e1424400803f005b00bc016808e808300fc017802d007500fe005806300ba010401f8539038500fe03e800b00ba00fc02187b50a122f7c03183f9028a022c230803308ce14cc182810b010a02dc040408b80161df2042c483066e0bd203ec00b031d019e5b9808e80b7002c16340578016336a027c2270d1d00c6447804f00120adc6078017028e00c431e8539144d00c600484690062343c123404f801237fc00485e90af5006e0798341009e288402b874b00b6) (ReplayFast.packedGroup 5 0x1d3c3a683af0e8d00c6007826d0f4e059c004801507a2085c31c85ff18fa1e5a016c7a702ce002400a83d1042e18e42ff80010e7a00b4447800f0f2e00be1368c7c805b0104000873d0f4e059c004801507a2085c31785c50efe3a743cb8029823a0adc14185f91d7a1dda00fc0010e950056042801f097e0c9c6c187a5002a33143cb401580221eac00a8327006a1b2c09f82dd0605006606986c68003000400c80148003000400c87ab0922002200cc02900320e740058c96803300a4016801903de002c132402d804626bc00c80aa8053002c00c8037126d002600487a8804f0024061401f8012028200ec0090d99006e00487b8802700243d8400d801202da000ca650026254c006800100c206a40d5801a8003004c4a98b39003e2c34000805b162d000659c801f161a003403a8b39070a004c4a9801f161a347c5a18a650b2600343f6801d0001007e0098953001a34a41ae8b30803b00f412f4013803e2d0c532801d00262d5c5554013803e2bac532801d1686004c0218b168027009c59c8051003e072c4da8927001a01340a18d151d1e149c2f1821b002607dc37b8637015232641d38994804f03d4575401f95d6007c58681b714c9007e6a5800d95d627fc00680ef12a500364ff800d1672009c5a1801f00b62c5c21d8aeb00522992013cd1f06ee2c32006c00d1a3e007a006c061035227fc5a18a65004e003430585d717e900364ff8a65004e2d0c03081a9001a016c6eb8b168053009c6ae401f80c229940d4801b95662c32006cb0d13fe00a41c08b470a722d0c7b282be8013002402580390e12002402283270072006c0d9400980ae002401784e9012d002600f8033008e0bdc02b800d08ba007c4ce8159005a00bc01c800910de1cd407e401f82b200c401d801e806300c401dc0d5008d00c601c845d0a6e046c6d28463092a209401885611152013c01f8c56806314dc0048030801b00242828e97001a00ec29b803080770034019c159005a007a018c483060900b601c802c801b0034018402d8282032c117400d8a0a3a5c231845d092a1214631800d005900c60ac84631a461822017c87700720aec017401b80362912016c04906ad001e04381030202001a012c00b17d5008e1ce802d00660e7401880a1001e0064002826d0016021436587a700460092019c74b073a003c147802d80320014007826d001605f436587a7078e00962bd85530f49008e03d8032802f034c626400f801e0046036800b003224da007c00b000a1602005c517001614e4008800f0afe226c2a9844302260d441028d4b03b1003e00580590a66080405b800b0a72008a005c00f002e))) (q (q (ReplayFast.packedGroup 4 0x54003879702e6085c31c85ff005e00141084007851a001c365400b80021d2c3d383cf000e1eac67186ca800f002c00687a707a2002400b8015001e0004003826d056d001e1e8802102ce085c3198bbd014a01e4329859f1a2e18b460b8c2908e601a425d80d3000d005e00b87a707a2059c0048015042e18bc2e2811d004601f200bc7a707a200340078001002e018c14182b6802f094c3d383d1001a002425d8167002a085c3198653177a18b460b859f185202941528c0b1a2e3b6440b843d082e177a003c3d1000e15c2007c7a702ce002400a8217023a00043cb893904da003c04c80e117c500363d38167001200541e882170c7217fc006801718061e5a00bc00d002e000408e80b2802f047400f8065186e223c00687a702ce002400a83d1042e18bc2e282b713d609b400c8279002d007e3d38167001200541e882170c5e1714000873d111e00a43bf400d805a002c00687970f4e059c004801507a2085c31c85ff003e329407b824d00a20154051878e803f1e5c652807c801b002c3d38167001200541e882170c5e171400f8c37056e09b400680168047022c0488ebc802f005c3ca400d801a007c61b87a7001200542f181cd0be21e4a005c7a702ce002400a83d1042e18b43108001000a003c011800b004a3b6c018888f050a) (ReplayFast.packedGroup 2 0xa842fe85f50bf617042f9865301e20c3c73c80530876123c246840508ae151c32080030b4e146c16540078012005411f8000800b09440028009004e02140d485a10f4202ec0534005800206a46c18337043e02ec03081eb000a0054296891e800b0004008801b003a08d4009400180021d2c00587a70012)) (q (ReplayFast.packedGroup 1 0x242d08085002a0abc25c800309c219742ff802b08c9000e002800100221eac00485a1010a005415780030b3a1194357874a8007022425c85a102de) (ReplayFast.packedGroup 0 0x800305761e5a001c003000e1e82001c0010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21597 : (runProg 6 (evenMask 217) (s21597,get4 s21597 0) p21597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h92 h100 h102 h106 h110 h124 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u42 := (R (R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100) u106 106)
  have good : Claims4 f s21597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5978,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R (R Z7094 u24 24) u88 88),Z1095,Z1095⟩,(R u49 Z2510 49),Z3620⟩,⟨⟨(R Z271 u38 38),(R (R Z6358 u24 24) u88 88),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1520,(R Z7254 u82 82),Z1520,Z1520⟩,(R u113 Z2739 113),Z4776⟩,⟨⟨(R u15 Z619 15),(R Z6675 u110 110),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R Z7522 u24 24) u88 88),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,(R u113 Z2946 113),Z5221⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z6897 u70 70) u110 110),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R u42 Z2156 42),Z7758,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R (R Z3229 u110 110) u128 128),Z5435⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6079 u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1176 u88 88),Z7136,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2547 49),Z3733⟩,⟨⟨Z353,(R (R Z6390 u24 24) u88 88),Z353,Z353⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7292 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u102 Z2787 102),Z4855⟩,⟨⟨Z689,Z6742,Z689,Z689⟩,⟨Z2027,(R (R Z7547 u24 24) u88 88),Z2027,Z2027⟩,(R u127 (R u124 Z3045 124) 127),Z5260⟩,⟨⟨(R Z965 u81 81),(R (R Z6942 u70 70) u110 110),(R Z965 u81 81),(R Z965 u81 81)⟩,(R u42 (R u12 Z2246 12) 42),(R u63 Z3273 63),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6143,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1382,(R Z7186 u82 82),Z1382,Z1382⟩,(R u113 Z2622 113),Z3793⟩,⟨⟨(R u65 Z440 65),(R Z6555 u110 110),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u102 Z1757 102),(R (R Z7405 u24 24) u88 88),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u127 Z2834 127),(R (R Z5078 u36 36) u100 100)⟩,⟨⟨(R u15 Z739 15),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z2070 102),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R (R u124 (R Z3122 u92 92) 124) u128 128),(R (R Z5317 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z6980 u70 70) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,Z2347,Z3397,(R (R Z5614 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6211 u82 82),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1482,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z1482,Z1482⟩,(R u124 Z2682 124),Z3854⟩,⟨⟨(R u15 Z524 15),Z6630,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R (R Z7505 u24 24) u88 88) u92 92),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R Z2884 u24 24),Z5167⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6827 u92 92),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u42 Z2140 42),(R (R Z7674 u92 92) u110 110),(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3175,(R (R Z5374 u36 36) u100 100)⟩,⟨⟨Z1064,(R Z7050 u82 82),Z1064,Z1064⟩,(R u63 (R u15 Z2421 15) 63),Z3521,(R (R Z5783 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6003,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z7111 u92 92),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R u113 Z2526 113),Z3639⟩,⟨⟨(R u15 Z309 15),(R (R Z6367 u24 24) u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1535,(R (R Z7279 u82 82) u110 110),Z1535,Z1535⟩,Z2750,(R (R Z4789 u36 36) u100 100)⟩,⟨⟨(R u79 Z645 79),(R Z6691 u110 110),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1977,(R (R (R Z7527 u24 24) u88 88) u110 110),Z1977,Z1977⟩,(R u113 Z2955 113),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R (R Z6906 u70 70) u82 82),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z2218,Z7767,Z2218,Z2218⟩,(R u127 Z3253 127),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6091 u70 70),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,(R Z7154 u110 110),Z1181,Z1181⟩,(R u49 Z2551 49),Z3749⟩,⟨⟨Z386,(R (R Z6398 u24 24) u88 88),Z386,Z386⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7317 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2792,(R (R Z4864 u36 36) u100 100)⟩,⟨⟨Z695,(R (R (R Z6750 u24 24) u82 82) u88 88),Z695,Z695⟩,⟨Z2038,(R (R Z7551 u24 24) u88 88),Z2038,Z2038⟩,(R u127 Z3056 127),(R (R Z5272 u36 36) u100 100)⟩,⟨⟨Z970,(R (R (R Z6951 u24 24) u70 70) u88 88),Z970,Z970⟩,(R (R (R Z2290 u76 76) u100 100) u106 106),Z3320,(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6155 u110 110),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1392 u92 92),(R Z7194 u82 82),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2633 113),Z3810⟩,⟨⟨(R u65 Z449 65),Z6568,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7409 u24 24) u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u127 Z2846 127),(R (R Z5104 u26 26) u90 90)⟩,⟨⟨(R u79 Z744 79),(R (R Z6799 u24 24) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u42 Z2084 42),Z7630,(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u63 Z3127 63),(R (R Z5329 u26 26) u90 90)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z7007 u70 70),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R u42 Z2354 42),Z3458,(R (R Z5714 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6219 u82 82) u110 110),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1497,(R (R Z7227 u82 82) u92 92),Z1497,Z1497⟩,(R u124 Z2691 124),Z3874⟩,⟨⟨(R u79 Z556 79),(R Z6638 u110 110),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1900 102),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2891,Z5186⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6866,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u42 Z2144 42),(R (R Z7682 u92 92) u110 110),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3196,(R (R Z5379 u36 36) u100 100)⟩,⟨⟨(R Z1072 u81 81),(R (R Z7068 u24 24) u88 88),(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R u127 (R u79 Z2447 79) 127),Z3542,Z5834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6023,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z7116 u92 92),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,(R u113 Z2534 113),Z3651⟩,⟨⟨(R u79 Z334 79),(R (R Z6375 u24 24) u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1542,(R (R Z7283 u82 82) u110 110),Z1542,Z1542⟩,Z2768,(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R u79 Z656 79),(R Z6716 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2004,(R (R Z7531 u24 24) u88 88),Z2004,Z2004⟩,Z2965,(R (R Z5232 u26 26) u90 90)⟩,⟨⟨(R Z941 u17 17),(R (R Z6912 u70 70) u82 82),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2225,(R Z7829 u110 110),Z2225,Z2225⟩,(R u127 Z3258 127),(R (R Z5521 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6115 u24 24) u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1280,Z7162,Z1280,Z1280⟩,(R u113 Z2572 113),Z3760⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z6538,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1629,(R Z7340 u92 92),Z1629,Z1629⟩,(R u102 Z2798 102),Z4900⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z6759 u82 82),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z7555 u24 24) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3063 127),Z5288⟩,⟨⟨Z978,(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),Z978,Z978⟩,Z2319,Z3357,(R (R Z5578 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,Z6168,Z141,Z141⟩,⟨(R u12 Z1411 12),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u12 Z1411 12),(R u12 Z1411 12)⟩,Z2645,Z3817⟩,⟨⟨Z459,(R Z6587 u110 110),Z459,Z459⟩,⟨Z1810,Z7466,Z1810,Z1810⟩,(R u127 Z2852 127),(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u79 Z748 79),(R (R Z6803 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z7642 u92 92),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3152 127),(R (R Z5336 u26 26) u90 90)⟩,⟨⟨(R Z1046 u17 17),(R Z7029 u70 70),(R Z1046 u17 17),(R Z1046 u17 17)⟩,(R u42 Z2361 42),Z3491,(R (R Z5764 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6238 u24 24) u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1503,(R (R (R Z7234 u82 82) u92 92) u110 110),Z1503,Z1503⟩,(R u49 Z2706 49),(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u12 Z580 12),Z6652,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u102 Z1907 102),(R (R Z7513 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R (R Z2909 u88 88) u128 128),Z5195⟩,⟨⟨(R u15 Z767 15),Z6875,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2148 42),Z7692,(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3201,Z5404⟩,⟨⟨Z1081,(R (R Z7086 u24 24) u88 88),Z1081,Z1081⟩,Z2478,Z3596,Z5865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z7127,Z1167,Z1167⟩,(R u49 Z2543 49),Z3686⟩,⟨⟨(R u79 Z343 79),(R (R Z6384 u24 24) u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1549 u90 90),(R (R Z7288 u82 82) u110 110),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R Z2779 u38 38),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z660 79),(R Z6729 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2015,(R (R Z7539 u24 24) u88 88),Z2015,Z2015⟩,(R (R Z3016 u90 90) u106 106),Z5243⟩,⟨⟨Z951,(R (R (R Z6932 u24 24) u70 70) u88 88),Z951,Z951⟩,⟨Z2240,Z7840,Z2240,Z2240⟩,(R (R u127 Z3263 127) u128 128),(R (R Z5534 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6132,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2594,Z3764⟩,⟨⟨(R u1 Z415 1),Z6548,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z7400 u24 24) u88 88),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R u63 Z2814 63),Z5068⟩,⟨⟨(R u15 Z727 15),Z6772,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z2059 102),(R (R Z7559 u24 24) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u124 Z3111 124),Z5309⟩,⟨⟨Z985,(R (R Z6971 u70 70) u92 92),Z985,Z985⟩,(R Z2342 u110 110),Z3376,(R (R Z5585 u26 26) u90 90)⟩⟩,⟨⟨⟨Z173,(R Z6195 u82 82),Z173,Z173⟩,⟨Z1478,(R (R (R Z7207 u24 24) u82 82) u88 88),Z1478,Z1478⟩,(R (R Z2672 u36 36) u60 60),Z3830⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z6607,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2880,(R (R Z5152 u36 36) u100 100)⟩,⟨⟨(R u79 Z752 79),(R Z6819 u92 92),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2135 u97 97),(R Z7654 u92 92),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3163 127),Z5344⟩,⟨⟨Z1053,(R (R Z7041 u82 82) u92 92),Z1053,Z1053⟩,Z2401,Z3498,(R (R Z5775 u36 36) u100 100)⟩⟩,⟨⟨⟨Z258,Z6314,Z258,Z258⟩,⟨Z1510,(R (R Z7244 u82 82) u110 110),Z1510,Z1510⟩,(R u113 Z2731 113),Z4765⟩,⟨⟨(R u12 Z589 12),Z6663,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u102 Z1953 102),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u49 Z2921 49),Z5203⟩,⟨⟨(R u79 Z788 79),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u42 Z2152 42),Z7726,(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3221,(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1085,(R (R Z7090 u24 24) u88 88),Z1085,Z1085⟩,(R (R Z2503 u110 110) u128 128),Z3616,(R Z5962 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5990,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1096,(R Z7107 u92 92),Z1096,Z1096⟩,(R u49 Z2514 49),Z3632⟩,⟨⟨(R Z272 u38 38),(R (R Z6362 u24 24) u88 88),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1528,(R Z7256 u82 82),Z1528,Z1528⟩,(R u113 Z2743 113),Z4780⟩,⟨⟨(R u15 Z621 15),(R Z6676 u110 110),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R Z7524 u24 24) u88 88),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,(R u113 Z2947 113),(R (R Z5222 u26 26) u90 90)⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R (R Z6902 u70 70) u82 82),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨Z2189,(R Z7759 u110 110),Z2189,Z2189⟩,(R u63 Z3234 63),(R (R Z5454 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6080 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1177 u88 88),Z7143,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2548 49),Z3735⟩,⟨⟨Z366,(R (R Z6391 u24 24) u88 88),Z366,Z366⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u102 Z2789 102),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨Z690,(R Z6744 u110 110),Z690,Z690⟩,⟨Z2028,(R (R (R Z7548 u24 24) u88 88) u110 110),Z2028,Z2028⟩,(R u127 (R u124 Z3049 124) 127),Z5264⟩,⟨⟨(R Z966 u81 81),(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u12 Z2249 12),(R u63 Z3274 63),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6147,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1387,(R (R (R Z7188 u24 24) u82 82) u88 88),Z1387,Z1387⟩,(R u113 Z2623 113),Z3794⟩,⟨⟨(R u65 Z441 65),(R Z6556 u110 110),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R Z7406 u24 24) u88 88),(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,(R u127 Z2837 127),(R (R Z5088 u26 26) u90 90)⟩,⟨⟨(R u15 Z741 15),(R (R Z6795 u24 24) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z2071 102),(R (R Z7564 u24 24) u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R (R u124 (R Z3123 u92 92) 124) u128 128),Z5323⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z6987 u70 70),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,(R u42 Z2349 42),Z3434,(R (R Z5653 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6212 u82 82),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1494,(R (R (R Z7212 u24 24) u82 82) u88 88),Z1494,Z1494⟩,(R u124 Z2684 124),Z3861⟩,⟨⟨(R u79 Z550 79),Z6631,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R (R Z7506 u24 24) u88 88) u92 92),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R Z2885 u24 24),Z5168⟩,⟨⟨(R u15 Z760 15),(R Z6835 u110 110),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2141 42),(R Z7676 u92 92),(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3177,(R (R Z5376 u36 36) u100 100)⟩,⟨⟨Z1065,(R Z7051 u82 82),Z1065,Z1065⟩,(R u127 (R u79 Z2437 79) 127),Z3524,(R (R Z5785 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6015 u110 110),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z7112 u92 92),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,(R u113 Z2527 113),Z3641⟩,⟨⟨(R u15 Z320 15),(R (R Z6370 u24 24) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1536,(R Z7280 u82 82),Z1536,Z1536⟩,Z2753,Z4791⟩,⟨⟨(R u79 Z646 79),Z6703,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1978,(R (R Z7528 u24 24) u88 88),Z1978,Z1978⟩,(R u113 Z2956 113),(R (R Z5229 u26 26) u90 90)⟩,⟨⟨Z917,(R (R Z6908 u70 70) u82 82),Z917,Z917⟩,⟨Z2219,(R Z7792 u110 110),Z2219,Z2219⟩,(R u127 Z3254 127),(R (R Z5516 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6102 u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1259 u17 17) u26 26),Z7157,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u113 Z2568 113),Z3756⟩,⟨⟨Z397,(R (R Z6399 u24 24) u88 88),Z397,Z397⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7318 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u102 Z2793 102),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨Z703,(R (R Z6752 u82 82) u92 92),Z703,Z703⟩,⟨Z2039,(R (R Z7552 u24 24) u88 88),Z2039,Z2039⟩,(R u127 Z3057 127),(R (R Z5273 u36 36) u100 100)⟩,⟨⟨Z972,(R (R (R Z6952 u24 24) u70 70) u88 88),Z972,Z972⟩,Z2295,Z3325,(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6159,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1393,(R Z7197 u82 82),Z1393,Z1393⟩,(R u113 Z2634 113),Z3811⟩,⟨⟨(R u65 Z450 65),Z6571,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7410 u24 24) u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u127 Z2847 127),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z745 79),(R (R Z6800 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2121,(R Z7633 u92 92),Z2121,Z2121⟩,(R u63 Z3128 63),(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z7023 u70 70) u110 110),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,(R u42 Z2355 42),Z3460,(R (R Z5716 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6220 u82 82) u110 110),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1499,(R (R Z7229 u82 82) u92 92),Z1499,Z1499⟩,(R Z2696 u100 100),Z3875⟩,⟨⟨(R u79 Z557 79),(R Z6639 u110 110),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2897,Z5187⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z6870 u110 110),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u42 Z2145 42),(R (R Z7683 u92 92) u110 110),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3197,(R (R Z5381 u36 36) u100 100)⟩,⟨⟨(R Z1074 u81 81),(R (R (R Z7083 u24 24) u88 88) u92 92),(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2454,Z3553,Z5836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6026,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z7117 u92 92),Z1129,Z1129⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3661⟩,⟨⟨(R u79 Z335 79),(R (R Z6379 u24 24) u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1546,(R Z7284 u82 82),Z1546,Z1546⟩,(R Z2776 u38 38),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2006,(R (R Z7532 u24 24) u88 88),Z2006,Z2006⟩,(R (R Z2987 u26 26) u60 60),(R (R Z5234 u26 26) u90 90)⟩,⟨⟨Z948,(R (R (R Z6913 u70 70) u82 82) u110 110),Z948,Z948⟩,⟨Z2236,(R Z7833 u110 110),Z2236,Z2236⟩,(R u127 Z3259 127),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z6116 u24 24) u88 88),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7163 u110 110),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2573 113),Z3761⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z6539,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1630 u24 24),(R Z7341 u92 92),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u102 Z2799 102),Z4902⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z6760 u82 82) u110 110),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z7556 u24 24) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u124 Z3099 124),Z5289⟩,⟨⟨Z979,(R (R (R Z6956 u24 24) u70 70) u88 88),Z979,Z979⟩,Z2338,Z3359,(R (R Z5580 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1447,(R (R (R Z7204 u24 24) u82 82) u88 88),Z1447,Z1447⟩,Z2647,Z3823⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z6591,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7481,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,Z2855,(R (R Z5138 u36 36) u100 100)⟩,⟨⟨(R u79 Z749 79),(R (R Z6804 u24 24) u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7645 u92 92),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3153 127),(R (R Z5337 u26 26) u90 90)⟩,⟨⟨(R Z1048 u17 17),(R (R Z7033 u70 70) u110 110),(R Z1048 u17 17),(R Z1048 u17 17)⟩,Z2364,Z3493,(R (R Z5765 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6263,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1504,(R (R Z7235 u82 82) u92 92),Z1504,Z1504⟩,(R u49 Z2707 49),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u12 Z581 12),Z6656,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1911,(R (R Z7514 u24 24) u88 88),Z1911,Z1911⟩,(R (R Z2910 u88 88) u128 128),Z5196⟩,⟨⟨(R u15 Z768 15),(R Z6879 u110 110),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2149 42),Z7696,(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3208,Z5412⟩,⟨⟨Z1082,(R (R Z7087 u24 24) u88 88),Z1082,Z1082⟩,Z2479,Z3613,Z5870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1168,Z7131,Z1168,Z1168⟩,(R u49 Z2544 49),Z3689⟩,⟨⟨(R u79 Z344 79),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1550,(R (R Z7289 u82 82) u110 110),Z1550,Z1550⟩,Z2781,(R (R Z4822 u26 26) u90 90)⟩,⟨⟨Z669,(R Z6731 u82 82),Z669,Z669⟩,⟨Z2022,(R (R Z7541 u24 24) u88 88),Z2022,Z2022⟩,(R u63 Z3030 63),Z5246⟩,⟨⟨Z952,(R Z6935 u70 70),Z952,Z952⟩,⟨Z2241,(R Z7845 u110 110),Z2241,Z2241⟩,(R u63 Z3267 63),(R (R Z5537 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6135,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1287 u81 81),(R (R Z7176 u82 82) u92 92),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2597 49),Z3765⟩,⟨⟨(R u1 Z426 1),Z6551,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R Z7401 u24 24) u88 88),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,(R u63 Z2815 63),Z5069⟩,⟨⟨(R u15 Z728 15),Z6774,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z2060 102),(R (R Z7560 u24 24) u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R (R u124 Z3118 124) u128 128),Z5311⟩,⟨⟨Z986,(R (R Z6972 u70 70) u92 92),Z986,Z986⟩,(R Z2343 u110 110),Z3378,(R (R Z5598 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,(R Z6199 u82 82),Z179,Z179⟩,⟨Z1479,(R (R (R Z7208 u24 24) u82 82) u88 88),Z1479,Z1479⟩,(R (R Z2673 u36 36) u60 60),Z3831⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6611,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1817 u97 97),(R (R (R Z7502 u24 24) u88 88) u92 92),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2881 u24 24),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R u79 Z754 79),(R Z6822 u92 92),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z2137 42),(R Z7659 u92 92),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u127 Z3164 127),(R (R Z5353 u36 36) u100 100)⟩,⟨⟨Z1057,(R Z7045 u82 82),Z1057,Z1057⟩,(R u63 (R u15 Z2411 15) 63),Z3501,(R (R Z5779 u36 36) u100 100)⟩⟩,⟨⟨⟨Z261,Z6322,Z261,Z261⟩,⟨Z1514,(R Z7245 u82 82),Z1514,Z1514⟩,(R u113 Z2732 113),Z4768⟩,⟨⟨(R u12 Z590 12),Z6668,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u102 Z1956 102),(R (R Z7519 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u49 Z2932 49),Z5204⟩,⟨⟨(R u79 Z792 79),(R (R Z6889 u70 70) u92 92),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u42 Z2153 42),(R Z7727 u110 110),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R (R Z3224 u110 110) u128 128),(R (R Z5426 u26 26) u90 90)⟩,⟨⟨Z1086,(R (R (R Z7091 u24 24) u88 88) u110 110),Z1086,Z1086⟩,(R (R Z2504 u110 110) u128 128),Z3617,(R Z5963 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5998,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,(R Z7108 u92 92),Z1111,Z1111⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3633⟩,⟨⟨(R Z273 u38 38),(R (R Z6363 u24 24) u88 88),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1530,(R Z7263 u82 82),Z1530,Z1530⟩,(R u113 Z2744 113),Z4781⟩,⟨⟨(R u15 Z622 15),Z6684,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R Z7525 u24 24) u88 88),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,(R u113 Z2952 113),(R (R Z5223 u26 26) u90 90)⟩,⟨⟨(R Z887 u17 17),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z2191,Z7762,Z2191,Z2191⟩,(R u63 Z3235 63),(R (R Z5469 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6083 u70 70),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1179 u88 88),Z7152,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2549 49),Z3742⟩,⟨⟨(R Z377 u24 24),(R (R Z6394 u24 24) u88 88),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7309 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2790,(R (R Z4862 u36 36) u100 100)⟩,⟨⟨Z691,Z6746,Z691,Z691⟩,⟨Z2029,(R (R Z7549 u24 24) u88 88),Z2029,Z2029⟩,(R u127 (R u124 Z3050 124) 127),Z5267⟩,⟨⟨(R Z967 u81 81),(R (R (R Z6948 u24 24) u70 70) u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u42 (R u12 Z2255 12) 42),Z3317,(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6148,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1389 u92 92),(R Z7191 u82 82),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2624 113),Z3799⟩,⟨⟨(R u65 Z446 65),Z6559,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R (R Z7407 u24 24) u88 88) u110 110),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u127 Z2840 127),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨(R u79 Z742 79),(R (R Z6796 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z2072 102),(R (R Z7565 u24 24) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3124,(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z6988 u70 70) u110 110),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2351,Z3452,(R (R Z5668 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z6215 u82 82),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1495,(R (R (R Z7213 u24 24) u82 82) u88 88),Z1495,Z1495⟩,Z2686,Z3866⟩,⟨⟨(R u79 Z551 79),Z6632,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R (R Z7507 u24 24) u88 88) u92 92),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z2886,Z5169⟩,⟨⟨(R u15 Z761 15),Z6836,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2142 42),(R Z7677 u92 92),(R u42 Z2142 42),(R u42 Z2142 42)⟩,Z3194,(R (R Z5377 u36 36) u100 100)⟩,⟨⟨(R Z1070 u81 81),(R Z7052 u82 82),(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R u127 (R u79 Z2443 79) 127),Z3536,Z5823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6019,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z7114 u92 92) u110 110),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,(R u113 Z2530 113),Z3642⟩,⟨⟨(R u79 Z328 79),(R (R Z6371 u24 24) u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1540,(R Z7281 u82 82),Z1540,Z1540⟩,Z2755,Z4795⟩,⟨⟨(R u79 Z647 79),(R Z6713 u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2001,(R (R Z7529 u24 24) u88 88),Z2001,Z2001⟩,(R u113 Z2958 113),(R (R Z5230 u26 26) u90 90)⟩,⟨⟨Z922,(R (R Z6909 u70 70) u82 82),Z922,Z922⟩,⟨Z2223,(R Z7819 u110 110),Z2223,Z2223⟩,(R u127 Z3255 127),(R (R Z5517 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6103 u82 82),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1274,Z7158,Z1274,Z1274⟩,(R u113 Z2569 113),Z3758⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z6534,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7337 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u102 Z2795 102),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨Z709,(R Z6753 u82 82),Z709,Z709⟩,⟨Z2040,(R (R (R Z7553 u24 24) u88 88) u110 110),Z2040,Z2040⟩,(R u127 Z3061 127),(R (R Z5274 u36 36) u100 100)⟩,⟨⟨Z973,(R (R (R Z6953 u24 24) u70 70) u88 88),Z973,Z973⟩,Z2300,Z3326,(R (R Z5562 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6163,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u12 Z1400 12),(R (R Z7198 u82 82) u110 110),(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u113 Z2635 113),Z3813⟩,⟨⟨(R u65 Z452 65),Z6574,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1791 u33 33),(R Z7440 u110 110),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u127 Z2849 127),(R (R Z5112 u26 26) u90 90)⟩,⟨⟨(R u79 Z746 79),(R (R Z6801 u24 24) u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2125,(R (R Z7639 u92 92) u110 110),Z2125,Z2125⟩,(R u63 Z3140 63),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z7026 u70 70),Z1023,Z1023⟩,Z2358,Z3488,(R (R Z5762 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6223 u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1500,(R (R Z7231 u82 82) u92 92),Z1500,Z1500⟩,Z2700,Z3880⟩,⟨⟨(R Z562 u76 76),Z6643,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u102 Z1905 102),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z2906 u128 128),Z5189⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6873,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u42 Z2146 42),(R (R Z7684 u92 92) u110 110),(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3198,Z5393⟩,⟨⟨(R Z1075 u81 81),(R (R Z7084 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2476,Z3589,Z5856⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6031 u70 70),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1153 u24 24),Z7118,(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2541,Z3663⟩,⟨⟨(R u79 Z340 79),(R (R Z6382 u24 24) u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1547 u90 90),(R Z7285 u82 82),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2777 u38 38),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨(R u79 Z658 79),(R (R Z6719 u70 70) u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2009,(R (R (R Z7535 u24 24) u88 88) u110 110),Z2009,Z2009⟩,(R u124 Z2992 124),(R (R Z5237 u36 36) u100 100)⟩,⟨⟨Z949,(R (R Z6914 u70 70) u82 82),Z949,Z949⟩,⟨Z2237,Z7836,Z2237,Z2237⟩,(R u127 Z3260 127),(R (R Z5531 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,Z6130,Z88,Z88⟩,⟨(R (R Z1283 u81 81) u90 90),Z7166,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2575 113),Z3762⟩,⟨⟨Z406,Z6543,Z406,Z406⟩,⟨(R Z1631 u24 24),Z7380,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2801,(R (R Z5059 u26 26) u90 90)⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z6762 u82 82),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z7557 u24 24) u88 88) u110 110),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u124 Z3100 124),Z5299⟩,⟨⟨Z980,(R (R (R Z6957 u24 24) u70 70) u88 88),Z980,Z980⟩,Z2339,Z3372,(R (R Z5581 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1470,(R (R (R Z7205 u24 24) u82 82) u88 88),Z1470,Z1470⟩,(R Z2670 u36 36),Z3826⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6602,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1813 u97 97) u100 100),Z7486,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2859,Z5144⟩,⟨⟨(R u79 Z750 79),(R (R Z6805 u24 24) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7646 u92 92),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3154 127),(R (R Z5339 u26 26) u90 90)⟩,⟨⟨Z1051,(R Z7034 u70 70),Z1051,Z1051⟩,(R u42 Z2367 42),Z3495,(R (R Z5767 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6294 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1508,(R (R Z7236 u82 82) u92 92),Z1508,Z1508⟩,(R u49 Z2719 49),Z4760⟩,⟨⟨(R u12 Z585 12),(R Z6659 u110 110),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1923 u97 97),(R (R Z7515 u24 24) u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R (R Z2911 u88 88) u128 128),Z5197⟩,⟨⟨(R u79 Z786 79),(R Z6880 u110 110),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2150 42),(R Z7701 u110 110),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3210,(R (R Z5418 u26 26) u90 90)⟩,⟨⟨Z1083,(R (R Z7088 u24 24) u88 88),Z1083,Z1083⟩,Z2498,Z3614,(R Z5954 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6062 u70 70),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1171,Z7132,Z1171,Z1171⟩,(R u49 Z2545 49),Z3690⟩,⟨⟨(R u79 Z346 79),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1551 u90 90),(R Z7290 u82 82),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u102 Z2782 102),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨Z671,(R (R Z6734 u24 24) u88 88),Z671,Z671⟩,⟨Z2024,(R (R (R Z7542 u24 24) u88 88) u110 110),Z2024,Z2024⟩,(R u63 Z3031 63),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z961,(R Z6937 u70 70),Z961,Z961⟩,Z2242,(R u63 Z3268 63),(R (R Z5538 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6139,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,(R Z7181 u82 82),Z1341,Z1341⟩,(R u49 Z2598 49),Z3767⟩,⟨⟨(R u65 Z434 65),Z6552,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,(R (R Z7403 u24 24) u88 88),Z1712,Z1712⟩,(R u63 Z2824 63),Z5072⟩,⟨⟨(R u15 Z732 15),Z6777,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2064,(R (R (R Z7561 u24 24) u88 88) u110 110),Z2064,Z2064⟩,(R (R u124 (R Z3119 u92 92) 124) u128 128),(R (R Z5313 u26 26) u90 90)⟩,⟨⟨Z990,(R (R (R Z6978 u70 70) u92 92) u110 110),Z990,Z990⟩,(R Z2344 u110 110),Z3380,Z5607⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6203 u82 82),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1480,(R (R (R Z7209 u24 24) u82 82) u88 88),Z1480,Z1480⟩,(R u124 Z2678 124),Z3832⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z6615 u110 110),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1871,(R (R (R Z7503 u24 24) u88 88) u92 92),Z1871,Z1871⟩,(R Z2882 u24 24),(R (R Z5154 u36 36) u100 100)⟩,⟨⟨(R u79 Z757 79),(R Z6823 u92 92),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2138 42),(R Z7665 u92 92),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u127 Z3165 127),(R (R Z5363 u36 36) u100 100)⟩,⟨⟨Z1058,(R Z7047 u82 82),Z1058,Z1058⟩,(R u63 (R u15 Z2417 15) 63),Z3517,(R (R Z5780 u36 36) u100 100)⟩⟩,⟨⟨⟨Z268,(R Z6335 u110 110),Z268,Z268⟩,⟨Z1515,(R Z7251 u82 82),Z1515,Z1515⟩,(R u113 Z2733 113),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨(R u12 Z591 12),Z6670,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u102 Z1962 102),(R (R Z7520 u24 24) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u113 Z2940 113),(R (R Z5208 u26 26) u90 90)⟩,⟨⟨(R u79 Z793 79),(R Z6895 u70 70),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u42 Z2154 42),Z7754,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R (R Z3226 u110 110) u128 128),(R (R Z5427 u26 26) u90 90)⟩,⟨⟨Z1093,(R (R Z7092 u24 24) u88 88),Z1093,Z1093⟩,(R Z2505 u128 128),Z3618,Z5970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5999,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z7109 u92 92),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,(R u113 Z2525 113),Z3635⟩,⟨⟨(R u15 Z308 15),(R (R Z6366 u24 24) u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1534,(R Z7275 u82 82),Z1534,Z1534⟩,(R u113 Z2745 113),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨(R u15 Z634 15),Z6688,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R Z7526 u24 24) u88 88),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,(R u113 Z2953 113),(R (R Z5224 u26 26) u90 90)⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R (R Z6905 u70 70) u82 82) u92 92),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2217,(R Z7765 u110 110),Z2217,Z2217⟩,(R u63 Z3247 63),Z5484⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6084 u70 70),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1180 u88 88),Z7153,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2550 49),Z3746⟩,⟨⟨(R Z378 u24 24),(R (R Z6395 u24 24) u88 88),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7313 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u102 Z2791 102),(R (R Z4863 u36 36) u100 100)⟩,⟨⟨Z694,(R Z6749 u82 82),Z694,Z694⟩,⟨Z2030,(R (R Z7550 u24 24) u88 88),Z2030,Z2030⟩,(R u127 (R u124 Z3051 124) 127),(R (R Z5269 u36 36) u100 100)⟩,⟨⟨(R Z969 u81 81),(R (R (R Z6949 u24 24) u70 70) u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u124 Z2274 124),Z3318,(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6151,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1390 u92 92),(R Z7193 u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2632 113),Z3800⟩,⟨⟨(R u65 Z447 65),Z6563,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z7408 u24 24) u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u127 Z2841 127),(R (R Z5103 u26 26) u90 90)⟩,⟨⟨(R u79 Z743 79),(R (R Z6798 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2081 u100 100),(R (R Z7566 u24 24) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u63 Z3125 63),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R Z6998 u70 70),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,Z2352,Z3456,(R (R Z5713 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,(R Z6216 u82 82),Z194,Z194⟩,⟨Z1496,(R (R (R Z7214 u24 24) u82 82) u88 88),Z1496,Z1496⟩,(R u124 Z2688 124),Z3868⟩,⟨⟨(R u79 Z555 79),Z6635,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1899 102),(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2888,Z5183⟩,⟨⟨(R u15 Z762 15),Z6864,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2143 42),(R (R Z7678 u92 92) u110 110),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3195,(R (R Z5378 u36 36) u100 100)⟩,⟨⟨(R Z1071 u81 81),(R Z7056 u92 92),(R Z1071 u81 81),(R Z1071 u81 81)⟩,(R u127 (R u79 Z2446 79) 127),Z3538,Z5824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6022,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1127 u70 70) u82 82),(R Z7115 u92 92),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,(R u113 Z2531 113),Z3649⟩,⟨⟨(R u79 Z331 79),(R (R Z6374 u24 24) u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1541,(R Z7282 u82 82),Z1541,Z1541⟩,Z2764,Z4796⟩,⟨⟨(R u79 Z648 79),(R (R Z6714 u70 70) u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2002,(R (R Z7530 u24 24) u88 88),Z2002,Z2002⟩,Z2961,(R (R Z5231 u26 26) u90 90)⟩,⟨⟨(R Z940 u17 17),(R (R Z6911 u70 70) u82 82),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2224,Z7822,Z2224,Z2224⟩,(R u127 Z3257 127),(R (R Z5520 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6114 u24 24) u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1277,(R Z7159 u110 110),Z1277,Z1277⟩,(R u113 Z2570 113),Z3759⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z6535,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1606,(R (R Z7339 u92 92) u110 110),Z1606,Z1606⟩,(R u102 Z2796 102),Z4882⟩,⟨⟨(R Z718 u70 70),(R Z6757 u82 82),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z2050,(R (R Z7554 u24 24) u88 88),Z2050,Z2050⟩,(R u127 Z3062 127),(R (R Z5276 u36 36) u100 100)⟩,⟨⟨Z974,(R (R (R Z6954 u24 24) u70 70) u88 88),Z974,Z974⟩,Z2318,Z3352,(R (R Z5577 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,Z6166,Z139,Z139⟩,⟨(R u12 Z1402 12),(R Z7199 u82 82),(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u113 Z2636 113),Z3816⟩,⟨⟨Z455,Z6575,Z455,Z455⟩,⟨Z1808,Z7459,Z1808,Z1808⟩,(R u127 Z2850 127),(R (R Z5114 u26 26) u90 90)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2128,(R Z7640 u92 92),Z2128,Z2128⟩,(R u127 Z3151 127),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨Z1025,(R (R Z7027 u70 70) u110 110),Z1025,Z1025⟩,(R u42 Z2360 42),Z3489,(R (R Z5763 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6227 u82 82),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1502,(R (R Z7232 u82 82) u92 92),Z1502,Z1502⟩,(R u49 Z2705 49),Z3881⟩,⟨⟨(R u12 Z579 12),Z6647,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u102 Z1906 102),(R (R Z7512 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R (R Z2907 u88 88) u128 128),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u15 Z766 15),(R Z6874 u110 110),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2147 42),(R Z7687 u92 92),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3200,Z5394⟩,⟨⟨Z1076,(R (R Z7085 u24 24) u88 88),Z1076,Z1076⟩,Z2477,Z3591,Z5863⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6042 u70 70),Z35,Z35⟩,⟨(R Z1154 u24 24),Z7123,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2542 49),Z3668⟩,⟨⟨(R u79 Z341 79),(R (R Z6383 u24 24) u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1548 u90 90),(R (R Z7287 u82 82) u110 110),(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R Z2778 u38 38),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨(R u79 Z659 79),(R Z6720 u70 70),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2010,(R (R Z7537 u24 24) u88 88),Z2010,Z2010⟩,(R u124 Z3002 124),Z5239⟩,⟨⟨Z950,(R (R Z6920 u70 70) u92 92),Z950,Z950⟩,⟨Z2238,(R Z7839 u110 110),Z2238,Z2238⟩,(R u127 Z3261 127),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6131,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z7168 u110 110),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R Z2593 u82 82),Z3763⟩,⟨⟨(R u1 Z414 1),Z6547,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z7399 u24 24) u88 88) u92 92),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,Z2806,(R (R Z5063 u36 36) u100 100)⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z6765 u24 24) u88 88),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u102 Z2058 102),(R (R Z7558 u24 24) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u124 Z3105 124),Z5307⟩,⟨⟨Z984,(R (R (R Z6958 u24 24) u70 70) u88 88),Z984,Z984⟩,Z2340,Z3375,(R (R Z5583 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z6186 u82 82) u92 92),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1471,(R (R (R Z7206 u24 24) u82 82) u88 88),Z1471,Z1471⟩,(R (R Z2671 u36 36) u60 60),Z3829⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z6603,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R (R Z7489 u24 24) u88 88) u92 92),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2871,(R (R Z5149 u36 36) u100 100)⟩,⟨⟨(R u79 Z751 79),(R Z6818 u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7651 u92 92),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u127 Z3162 127),Z5341⟩,⟨⟨Z1052,(R (R (R Z7039 u24 24) u82 82) u88 88),Z1052,Z1052⟩,(R Z2372 u38 38),Z3496,(R (R Z5774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z6310,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1509,(R (R Z7237 u82 82) u92 92),Z1509,Z1509⟩,(R u113 Z2727 113),Z4764⟩,⟨⟨(R u12 Z587 12),(R Z6660 u110 110),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u102 Z1951 102),(R (R Z7517 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2912,(R (R Z5198 u36 36) u100 100)⟩,⟨⟨(R u79 Z787 79),(R (R Z6884 u70 70) u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u42 Z2151 42),(R Z7723 u110 110),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3212,(R (R Z5419 u26 26) u90 90)⟩,⟨⟨Z1084,(R (R Z7089 u24 24) u88 88),Z1084,Z1084⟩,(R (R Z2501 u110 110) u128 128),Z3615,Z5958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6067 u70 70),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1174,(R Z7133 u110 110),Z1174,Z1174⟩,(R u49 Z2546 49),Z3691⟩,⟨⟨Z349,(R (R (R Z6388 u24 24) u88 88) u110 110),Z349,Z349⟩,⟨(R Z1552 u90 90),(R Z7291 u82 82),(R Z1552 u90 90),(R Z1552 u90 90)⟩,Z2783,(R (R Z4849 u36 36) u100 100)⟩,⟨⟨Z688,Z6741,Z688,Z688⟩,⟨Z2025,(R (R Z7546 u24 24) u88 88),Z2025,Z2025⟩,(R u63 Z3036 63),(R (R Z5258 u36 36) u100 100)⟩,⟨⟨(R Z964 u81 81),(R Z6941 u70 70),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u42 Z2243 42),(R u63 Z3272 63),(R (R Z5541 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6142,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1381,(R Z7183 u82 82),Z1381,Z1381⟩,(R u113 Z2621 113),Z3769⟩,⟨⟨(R u65 Z437 65),(R Z6554 u110 110),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z7404 u24 24) u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u63 Z2826 63),(R (R Z5074 u26 26) u90 90)⟩,⟨⟨(R u15 Z735 15),Z6791,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2065,(R (R (R Z7562 u24 24) u88 88) u110 110),Z2065,Z2065⟩,(R (R u124 (R Z3120 u92 92) 124) u128 128),Z5314⟩,⟨⟨Z1006,(R (R Z6979 u70 70) u92 92),Z1006,Z1006⟩,(R Z2345 u110 110),Z3395,(R (R Z5613 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6207 u82 82),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1481,(R (R (R Z7210 u24 24) u82 82) u88 88),Z1481,Z1481⟩,Z2680,Z3847⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6619,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R (R Z7504 u24 24) u88 88) u92 92),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R Z2883 u24 24),(R (R Z5156 u36 36) u100 100)⟩,⟨⟨Z758,(R (R Z6825 u92 92) u110 110),Z758,Z758⟩,⟨(R u42 Z2139 42),(R Z7668 u92 92),(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R u127 Z3166 127),Z5369⟩,⟨⟨Z1063,(R (R Z7049 u82 82) u110 110),Z1063,Z1063⟩,(R u63 (R u15 Z2420 15) 63),Z3519,(R (R Z5782 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1516,(R (R Z7253 u82 82) u110 110),Z1516,Z1516⟩,(R u113 Z2738 113),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z618,Z6672,Z618,Z618⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z7521 u24 24) u88 88),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u113 Z2943 113),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R u79 Z794 79),(R Z6896 u70 70),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u42 Z2155 42),(R Z7755 u110 110),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R (R Z3227 u110 110) u128 128),(R (R Z5430 u26 26) u90 90)⟩,⟨⟨Z1094,(R (R Z7093 u24 24) u88 88),Z1094,Z1094⟩,(R u49 Z2509 49),Z3619,(R (R Z5974 u24 24) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21597 ok21597)
