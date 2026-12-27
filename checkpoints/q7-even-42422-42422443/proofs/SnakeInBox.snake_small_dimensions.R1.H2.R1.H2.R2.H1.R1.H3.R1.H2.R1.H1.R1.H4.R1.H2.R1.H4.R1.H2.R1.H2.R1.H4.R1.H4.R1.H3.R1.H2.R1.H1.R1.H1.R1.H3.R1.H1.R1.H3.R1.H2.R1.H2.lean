import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s31322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 14765572166) (lf 57349)) (node (lf 88255274414894044026257412) (lf 100066497314868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 9150449846254446313516) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 891789697402585100) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3260743) (lf 7748542341442337062972) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 963883583041880142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15570903238) (lf 8855301948771138011194) (lf 15570903238) (lf 15570903238)) (node (lf 16846266603) (lf 103359462211604) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570224147) (lf 3449251) (lf 1098999269451268178) (lf 5570224147)) (node (lf 33538661834773) (lf 9150449830861283524624) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834460741651) (lf 90165322481672) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679219) (lf 7305712384087305895972) (lf 7852679219) (lf 7852679219))) (node (node (lf 103914654638221) (lf 878304192388087836) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393267) (lf 783718697629237288) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526426882121) (lf 738667307118788620) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284712) (lf 9002812839971183280166) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1335435) (lf 3260709) (lf 14093582418) (lf 1335435)) (node (lf 100617059360903) (lf 136347495456820) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 8855256906177794457646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 1062970467734618124) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020038157) (lf 3490127) (lf 7453376426261984362564) (lf 3020038157)) (node (lf 103915460059301) (lf 6862891436130552741904) (lf 103915460059301) (lf 103915460059301)) (node (lf 7315529803) (lf 9150666034429723279432) (lf 7315529803) (lf 7315529803)) (node (lf 7584194605) (lf 120959835652116) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840616371454885892) (lf 3473791) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 7084306414808068325404) (lf 1499191) (lf 1499191)) (node (lf 133605361344659) (lf 1062942977795899400) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679221) (lf 8560136017098110894116) (lf 7852679221) (lf 7852679221))) (node (node (lf 516119) (lf 783718705078321192) (lf 516119) (lf 516119)) (node (lf 4094124085) (lf 7084369471799921393704) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 738667310608580620) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 11409162282) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 7305739413381651562546) (lf 13221601413)) (node (lf 57727112224777) (lf 927843788759089210) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 1116992771199516724) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642281) (lf 846767993437601812) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154255887) (lf 3375457) (lf 990907379896434756) (lf 3154255887)) (node (lf 1433647) (lf 6420241635954756255760) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551622) (lf 9395339272) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584210991) (lf 134155183489044) (lf 7584210991) (lf 7584210991))) (node (node (lf 12349341846) (lf 783715955024183312) (lf 12349341846) (lf 12349341846)) (node (lf 9076653868811560468630) (lf 8855220867485170778140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 101160438923272) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 8707773020082839044132) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627507527822) (lf 981877088682983464) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 103916399599773) (lf 7896107275837910876200) (lf 103916399599773) (lf 103916399599773)) (node (lf 23622975520) (lf 103363488743436) (lf 23622975520) (lf 23622975520)) (node (lf 2105535) (lf 11946098738) (lf 2105535) (lf 2105535)))) (node (node (node (lf 22541129293831) (lf 3506491) (lf 1044936275599687736) (lf 22541129293831)) (node (lf 1400875) (lf 963877535526600768) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 1080977167783411764) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789388457) (lf 720916) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361898505) (lf 3309929) (lf 1062958370959065158) (lf 44531361898505)) (node (lf 32439284424723) (lf 927820693310439440) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523123217) (lf 111055640625160) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946257) (lf 765702101975515172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550643867) (lf 981874338628845584) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297257) (lf 8855301932278463594524) (lf 136901614297257) (lf 136901614297257)) (node (lf 65426781003847) (lf 108857557303304) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 93469628776486) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 319523) (lf 1116987276527599660) (lf 319523) (lf 319523)) (node (lf 11806208975238779568160) (lf 819749693805723692) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 7231970430594467725324) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 115461338054716) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 3326229) (lf 13556645962) (lf 286739)) (node (lf 1026913085091496068) (lf 105564055535668) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728707) (lf 8855364991469339918380) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 7748542315054057996300) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 3457353) (lf 120958896177212) (lf 11476885643)) (node (lf 24741897609229) (lf 981901280086278228) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181295691) (lf 9150566947541339553850) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 1098981670956531732) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3187075) (lf 1062977062656868440) (lf 14161207443)) (node (lf 64324987412501) (lf 9150485859658302554128) (lf 64324987412501) (lf 64324987412501)) (node (lf 63228026216531) (lf 1062939679260966920) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 8707664933691781955620) (lf 16577896691) (lf 16577896691))) (node (node (lf 846764701413228684) (lf 900827138327379996) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138001260109979) (lf 8855220874082240544808) (lf 138001260109979) (lf 138001260109979)) (node (lf 12691900403601495457864) (lf 76971719688204) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1153058410180968632) (lf 7453331373773036159014) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 134154512400466) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 900819991971561526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 43435608825863) (lf 8855301942174068244526) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638257831) (lf 801730896981164052) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 3277139) (lf 8707755023276515573828) (lf 95117487743109)) (node (lf 130304812884139) (lf 7895909104260166680592) (lf 130304812884139) (lf 130304812884139)) (node (lf 7315480589) (lf 9150666041026793046100) (lf 7315480589) (lf 7315480589)) (node (lf 132507057873069) (lf 14764605460) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691175943) (lf 94568939282476) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730989123407757334) (lf 9150341751067296202780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929206032956583854226) (lf 13153894408) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852564565) (lf 882795692287361060) (lf 7852564565) (lf 7852564565))) (node (node (lf 1319063) (lf 107213658423336) (lf 1319063) (lf 1319063)) (node (lf 35738221977645) (lf 7084387486198430908456) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832845012) (lf 6272640659568023879692) (lf 14832845012) (lf 14832845012)) (node (lf 208915397509228) (lf 129753781469226) (lf 208915397509228) (lf 208915397509228)))) (node (node (node (lf 1006706695) (lf 3227955) (lf 846774591849726002) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 963877535123947578) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8486466157489704943750) (lf 954865381221548084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 1098969576328445972) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731956875) (lf 3490145) (lf 1044942872669519940) (lf 9731956875)) (node (lf 96218744414351) (lf 7600833256674315042832) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 1044912086343319560) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 6272640672762163413028) (lf 7449731119) (lf 7449731119))) (node (node (lf 12349341846) (lf 878301992559493136) (lf 12349341846) (lf 12349341846)) (node (lf 66524279136309) (lf 954848888547082268) (lf 66524279136309) (lf 66524279136309)) (node (lf 134705007206611) (lf 103359462211592) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 1062939679261327396) (lf 7986896951) (lf 7986896951))) (node (node (lf 270365) (lf 107213926858796) (lf 270365) (lf 270365)) (node (lf 105565801365660) (lf 7896161319033439420456) (lf 105565801365660) (lf 105565801365660)) (node (lf 106994141370981130044981282) (lf 9395896332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 134152364916786) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9740061023700435124228) (lf 3440961) (lf 7453367414664683094076) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 1080971125838446656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 1117009263874179124) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789159081) (lf 16375513108) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10035389081661512728588) (lf 3408241) (lf 111056580640842) (lf 10035389081661512728588)) (node (lf 92487031319405306755432466) (lf 1080943082922737680) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 663625) (lf 127550328307720) (lf 663625) (lf 663625)) (node (lf 1657386792527921232) (lf 103365099356196) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12550627467) (lf 1116982327450206224) (lf 12550627467) (lf 12550627467)) (node (lf 16711688377) (lf 7896134290838605381660) (lf 16711688377) (lf 16711688377)) (node (lf 12618104419007622332438) (lf 1062960569982205960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66528305946681) (lf 103365233573926) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1368227) (lf 837765199141748782) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669792) (lf 927836086473228332) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8929278100447367282850) (lf 990895281510252556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 129754989428796) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 129755928952906) (lf 1204357)) (node (lf 56628003282983) (lf 116561319460916) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899512325) (lf 8855401020266358947884) (lf 4899512325) (lf 4899512325)) (node (lf 16443547813) (lf 76971720179724) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3342667) (lf 9002956967253887303740) (lf 1155085)) (node (lf 59926403964941) (lf 1080981571400237142) (lf 59926403964941) (lf 59926403964941)) (node (lf 99740291233317385788735498) (lf 8855365002464456196160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 120959432949780) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 945853788618670227) (lf 3416479) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339638464533) (lf 7896161305839299887120) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 91264834125832) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 828752496758816804) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873420) (lf 963877533110681628) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150619963546) (lf 864783491727261736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558312547387064346) (lf 6272631652368769122316) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1007707) (lf 9002893904764476096550) (lf 1007707) (lf 1007707)))) (node (node (node (lf 2483101701) (lf 3506473) (lf 16375513176) (lf 2483101701)) (node (lf 31338833174565) (lf 981884785264377910) (lf 31338833174565) (lf 31338833174565)) (node (lf 56630687883271) (lf 7896161322331974303790) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 909817289648668692) (lf 16577781927) (lf 16577781927))) (node (node (lf 702640716170477700) (lf 3424599) (lf 990902981849858116) (lf 702640716170477700)) (node (lf 130303739076749) (lf 6862945479326081286160) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315431437) (lf 14966620196) (lf 7315431437) (lf 7315431437)) (node (lf 1080994218402152620) (lf 120960372588564) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237127) (lf 105564055560256) (lf 1237127) (lf 1237127)) (node (lf 101717107859607) (lf 7379472334386467536924) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610195) (lf 14093533192) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641320661) (lf 8707745998485074772004) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269911) (lf 878304193193394216) (lf 1269911) (lf 1269911)) (node (lf 4362575917) (lf 7600923341861002149928) (lf 4362575917) (lf 4362575917)) (node (lf 121510666338460) (lf 93467883945996) (lf 121510666338460) (lf 121510666338460)) (node (lf 208914994790460) (lf 120957688217642) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 9002857882564526833714) (lf 4765048839)) (node (lf 128105521160359) (lf 1080971125435793466) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 954868679756480564) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 11945787412) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11745222795) (lf 3195235) (lf 1098999268511744068) (lf 11745222795)) (node (lf 1071961176664260774) (lf 6862972500923845558288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978770998050958) (lf 91262015406088) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 6936723459416915230756) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946378251) (lf 878307490117713936) (lf 1946378251) (lf 1946378251)) (node (lf 66524816023605) (lf 7084387479601361141788) (lf 66524816023605) (lf 66524816023605)) (node (lf 120960574963908) (lf 1062952873400696840) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130791) (lf 1044925280483475492) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319069) (lf 864785697394393132) (lf 1319069) (lf 1319069)) (node (lf 516155) (lf 8855401018067335692328) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 127552744914956) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 14765457464) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9740205152083120300038) (lf 3547567) (lf 990899682778054716) (lf 9740205152083120300038)) (node (lf 129204361732267) (lf 954873077803057187) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729796874249) (lf 7822284278442500816950) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855486620552901755048) (lf 97862440861716) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731948684) (lf 3539313) (lf 120959835766858) (lf 9731948684)) (node (lf 837769598262853778) (lf 7084387473004291375120) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583965201) (lf 765702099425329160) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837160) (lf 11006509092) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 33537050976269) (lf 774708756574732316) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064487979) (lf 6715389554328785485864) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568553951430) (lf 134148203872264) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872496543863466033208) (lf 11140726822) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 29140078370853) (lf 900827139535339566) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 1116987273641361452) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 7453367388276404027404) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 115461874925636) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1802320) (lf 1204359)) (node (lf 56628003266567) (lf 131952334995508) (lf 56628003266567) (lf 56628003266567)) (node (lf 125907571875973) (lf 900815587817979950) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 9002956940865608237068) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559941) (lf 3359055) (lf 1044956072446328892) (lf 15944059559941)) (node (lf 59927477723149) (lf 6198808649475800924176) (lf 59927477723149) (lf 59927477723149)) (node (lf 1053955576127045770) (lf 7822347338732888768584) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 893035) (lf 909835981346619412) (lf 893035) (lf 893035))) (node (node (lf 10182836931262867980292) (lf 3539325) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 9150548910053085855760) (lf 64325524299813) (lf 64325524299813)) (node (lf 133605092925651) (lf 891806189405683720) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 7453331372673524531236) (lf 16309182643) (lf 16309182643))) (node (node (lf 516129) (lf 1080971123422527516) (lf 516129) (lf 516129)) (node (lf 35738222026797) (lf 963862685005807656) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003542139083) (lf 6936714439023520940044) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 9003074048749571244070) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 129757942218856) (lf 2483200005)) (node (lf 57728185999399) (lf 1116999922186387510) (lf 57728185999399) (lf 57728185999399)) (node (lf 118211393167559) (lf 9150666020136072118318) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500754985) (lf 1044925280483049492) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 774704907479523460) (lf 3359067) (lf 120959433048132) (lf 774704907479523460)) (node (lf 1062944631225090188) (lf 7822176171160722800656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1495254455284170764) (lf 120959098388540) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1957999) (lf 127550328864788) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 756694357259911184) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 8855211860285916020764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158293) (lf 15838576648) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885498580) (lf 8560181053094384680996) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1237135) (lf 878307491728326696) (lf 1237135) (lf 1237135)) (node (lf 4094074909) (lf 8855301938875533361192) (lf 4094074909) (lf 4094074909)) (node (lf 1827023) (lf 990885385905455116) (lf 1827023) (lf 1827023)) (node (lf 1720442135784570942) (lf 103366038880306) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 9002956961756329164850) (lf 11208417415)) (node (lf 127554691580068) (lf 927847087293972544) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535120453641) (lf 963880277192015924) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 13288128532) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13892968591) (lf 3342691) (lf 108857557385286) (lf 13892968591)) (node (lf 1466419) (lf 9150368766067990708240) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 101158828015624) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 8707610890496253411364) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107127819) (lf 927848735286345744) (lf 6107127819) (lf 6107127819)) (node (lf 106115288719529) (lf 7600923335263932383260) (lf 106115288719529) (lf 106115288719529)) (node (lf 134155184283844) (lf 107758045659144) (lf 134155184283844) (lf 134155184283844)) (node (lf 16577880247) (lf 1098999266364260388) (lf 16577880247) (lf 16577880247))) (node (node (lf 1581217) (lf 963864889196724268) (lf 1581217) (lf 1581217)) (node (lf 1564859) (lf 783720896652492844) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 6936777489418304241676) (lf 1892547) (lf 1892547)) (node (lf 141303889133760) (lf 107764756545596) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 5033271307) (lf 3293509) (lf 7453376421863937851452) (lf 5033271307)) (node (lf 102816082649227) (lf 1080973874818842696) (lf 102816082649227) (lf 102816082649227)) (node (lf 128106595147973) (lf 7379562422871689527354) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742795) (lf 891813885987192852) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 3342709) (lf 134148203937872) (lf 1204243)) (node (lf 8929061901273685835922) (lf 7600923328666862616592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965201) (lf 846766893925957640) (lf 7583965201) (lf 7583965201)) (node (lf 140753663525096) (lf 127554355527716) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10478020867438799912972) (lf 107212853116956) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 94905178124558541550665754) (lf 7895981175048344272936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798001593970114710) (lf 127558113624072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 127554489745446) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88253503491431971867082756) (lf 963865988708352046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 7822257251347178405932) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 990899679556829196) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 129755526299716) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 127556637229126) (lf 155653)) (node (lf 774711505958748292) (lf 107214597963828) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1614019) (lf 7600959372857044434988) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 8560181039900245147660) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3293511) (lf 990902981312987196) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 1080977171206242382) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15570903236) (lf 9150449853951027707962) (lf 15570903236) (lf 15570903236)) (node (lf 15906726091) (lf 103359999082516) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570256915) (lf 3473785) (lf 127558113624152) (lf 5570256915)) (node (lf 64325524299827) (lf 7600959357463881646096) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026200147) (lf 90165859352584) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896979) (lf 801730898994544676) (lf 7986896979) (lf 7986896979))) (node (node (lf 121506840682637) (lf 864776894657355804) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001394393259) (lf 7084333443002902364200) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385289) (lf 9395404812) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315284664) (lf 6936804525309719674918) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1597579) (lf 3309861) (lf 14765670482) (lf 1597579)) (node (lf 127005875364007) (lf 136352529055796) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276495052932) (lf 7822257252446690033710) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 9003056020057410568204) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020136461) (lf 3162451) (lf 891820483728162884) (lf 3020136461)) (node (lf 95119232770189) (lf 7084252365015470014480) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436432397) (lf 9150666037728258162766) (lf 5436432397) (lf 5436432397)) (node (lf 893029) (lf 1062960569982205972) (lf 893029) (lf 893029))) (node (node (lf 10182981059645553156100) (lf 3506559) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 65424633258007) (lf 7379454319987958022172) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206034056162730178) (lf 11945787400) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121131109) (lf 9002857874867945439268) (lf 8121131109) (lf 8121131109))) (node (node (lf 516111) (lf 92362466721827) (lf 516111) (lf 516111)) (node (lf 33539064438813) (lf 7822239234749645635624) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029609626) (lf 990882087370522636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1130536563082215610) (lf 11409227818) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 7453313365971596410930) (lf 13221798021)) (node (lf 57728185999369) (lf 927848738104918074) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466157489772093634) (lf 864793387331960884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129453998121) (lf 882796790993436692) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5301739535) (lf 3408225) (lf 8707809066472044118084) (lf 5301739535)) (node (lf 61026049810471) (lf 774698304234946576) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322785372643846045710) (lf 891789696731021320) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449960527) (lf 1062977062656868372) (lf 7449960527) (lf 7449960527))) (node (node (lf 1310870) (lf 89619861766160) (lf 1310870) (lf 1310870)) (node (lf 1515577) (lf 837755296490618908) (lf 1515577) (lf 1515577)) (node (lf 12544308436063486623812) (lf 1044936275599491080) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147495) (lf 90165859713060) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 1080956280485314600) (lf 1318945) (lf 1318945)) (node (lf 106115557073053) (lf 8855337967672552390696) (lf 106115557073053) (lf 106115557073053)) (node (lf 193519952724000) (lf 107761535320076) (lf 193519952724000) (lf 193519952724000)) (node (lf 2056439) (lf 14765408306) (lf 2056439) (lf 2056439)))) (node (node (node (lf 22541129293829) (lf 3350935) (lf 1062970470687408184) (lf 22541129293829)) (node (lf 32438747504683) (lf 981890282822516800) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874309) (lf 1117005965339246644) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 1802260) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44531361882121) (lf 3342697) (lf 8707908146763358076998) (lf 44531361882121)) (node (lf 63225878470707) (lf 954842291477315600) (lf 63225878470707) (lf 63225878470707)) (node (lf 7583965263) (lf 5368872968) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 990885387516067876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14698127515) (lf 981891930814890000) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 9150449837458353291292) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 120959567183880) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 6936741474914936373286) (lf 2039929) (lf 2039929))) (node (node (lf 352291) (lf 1116999921515298860) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 837764092583641132) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 7305757406889440149516) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 12617187388) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 13556711498) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 107215269134388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 7896161321232462676012) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 990902978091761676) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624369291) (lf 3162443) (lf 1044938474622943292) (lf 13624369291)) (node (lf 59926403964965) (lf 1080980471888609364) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181393995) (lf 7600959383852160712768) (lf 7181393995) (lf 7181393995)) (node (lf 16846250187) (lf 891820483057057812) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013756563) (lf 3219847) (lf 1099005860212703320) (lf 12013756563)) (node (lf 33538930286629) (lf 7896134284241535614992) (lf 33538930286629) (lf 33538930286629)) (node (lf 63228026183699) (lf 11140382728) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846332147) (lf 9002812838871671652388) (lf 16846332147) (lf 16846332147))) (node (node (lf 990879889489084556) (lf 927831143905607708) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7010609527555859234970) (lf 9150368779262130241576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1794139) (lf 1044912086343385100) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 8560136018197622521894) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3326247) (lf 1802328) (lf 1089541)) (node (lf 8486322021408760414342) (lf 900827140072210486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687899719) (lf 9150449847353957941294) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 846766893925957652) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 3293523) (lf 9002902928456405270596) (lf 95118293082253)) (node (lf 130303739125901) (lf 9150287701274697891856) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315529797) (lf 4228022280) (lf 7315529797) (lf 7315529797)) (node (lf 132507057823917) (lf 129749620490260) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838659591) (lf 10939293748) (lf 5838659591) (lf 5838659591)) (node (lf 101717107957927) (lf 774704901304713244) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929206034056095482002) (lf 13288128520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852564533) (lf 882795692824231972) (lf 7852564533) (lf 7852564533))) (node (node (lf 1319055) (lf 819747502097350696) (lf 1319055) (lf 1319055)) (node (lf 35738221977629) (lf 8855274917277769089064) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510666338460) (lf 91268860657676) (lf 121510666338460) (lf 121510666338460)) (node (lf 1711434936395595836) (lf 134151828045866) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 1543577607) (lf 3309875) (lf 846774592386596914) (lf 1543577607)) (node (lf 10920940896786378424328) (lf 981886984287633466) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1646665) (lf 963872580610506804) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 11408850964) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956871) (lf 3514795) (lf 1062957271447437380) (lf 9731956871)) (node (lf 131403384971431) (lf 8855211853688846254096) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 1062926485121237000) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 91270471270436) (lf 16175194347) (lf 16175194347))) (node (node (lf 1507488) (lf 837759150552727568) (lf 1507488) (lf 1507488)) (node (lf 35737953558569) (lf 963856087936040988) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470319301) (lf 103359999082504) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798679) (lf 1098968476817162276) (lf 7986798679) (lf 7986798679))) (node (node (lf 4362346513) (lf 819749701120606252) (lf 4362346513) (lf 4362346513)) (node (lf 103916332482716) (lf 8043735271623384268840) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892581) (lf 115458116829196) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 103366441533496) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9740205138888510980100) (lf 3473729) (lf 882808886426894396) (lf 9740205138888510980100)) (node (lf 90068884532266470469812234) (lf 1116998271643877440) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 1117010363385823284) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 891810587452260372) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035389081661512728584) (lf 3457393) (lf 120959835701322) (lf 10035389081661512728584)) (node (lf 102816619585683) (lf 1116971880478572560) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436416017) (lf 129749619998728) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107241) (lf 107763145932836) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14698111115) (lf 1116999919636250640) (lf 14698111115) (lf 14698111115)) (node (lf 16711622825) (lf 8855392004271011168284) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 5906235400) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 107763280150566) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1400995) (lf 864786796906020910) (lf 1400995) (lf 1400995)) (node (lf 106115557171361) (lf 954857684640104492) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 8707709956493916209164) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 134153036005436) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 134153975529546) (lf 1335429)) (node (lf 30239321546759) (lf 117658683621428) (lf 30239321546759) (lf 30239321546759)) (node (lf 97926681115941660810297348) (lf 9150548925446248644652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1062926485121794060) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559947) (lf 3391821) (lf 120958896242748) (lf 15944059559947)) (node (lf 33538124849165) (lf 1117010368419266646) (lf 33538124849165) (lf 33538124849165)) (node (lf 129207314800843) (lf 8855392024062220468288) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 1044942872669356052) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465171) (lf 3441021) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 8043735258429244735504) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438020455122562727954) (lf 1044926379994693640) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 8560118002699601379364) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282853224588) (lf 981874339434151964) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9224227823600260169882) (lf 900812289283096616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558312547386998810) (lf 90169349013516) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1007675) (lf 1044926379995037734) (lf 1007675) (lf 1007675)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 15571058792) (lf 4630585349)) (node (lf 22542605918217) (lf 981891933365026870) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768226848834) (lf 8855392014166615818286) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 90165322481684) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 3490135) (lf 8707773037675025088580) (lf 774698310208405636)) (node (lf 130304812884109) (lf 7084306408210998558736) (lf 130304812884109) (lf 130304812884109)) (node (lf 1495254455284219972) (lf 12819333180) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 131957302050988) (lf 1062964968028782612) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1499287) (lf 109964249595939) (lf 1499287) (lf 1499287)) (node (lf 135802102669479) (lf 7822194192156302082076) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972369429) (lf 720904) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641205973) (lf 9002893903664964468772) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269903) (lf 864783491727163427) (lf 1269903) (lf 1269903)) (node (lf 4362575901) (lf 7822284270745919422504) (lf 4362575901) (lf 4362575901)) (node (lf 14832795804) (lf 7305676342096147333132) (lf 14832795804) (lf 14832795804)) (node (lf 1007735) (lf 1062942977796210730) (lf 1007735) (lf 1007735)))) (node (node (node (lf 79187223900077411688054791) (lf 3408183) (lf 9002902918560800620594) (lf 79187223900077411688054791)) (node (lf 128105521160357) (lf 1116999922454822970) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 1116998268757737524) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 12348489748) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706443) (lf 3228003) (lf 8707908145663846449220) (lf 13892706443)) (node (lf 1071961176664260750) (lf 7084333429808762830864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978770998018190) (lf 93461307097096) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 7453232293481722200100) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959660571) (lf 900809545336029200) (lf 3959660571) (lf 3959660571)) (node (lf 66524279119913) (lf 7379535384781250838556) (lf 66524279119913) (lf 66524279119913)) (node (lf 134155184283858) (lf 1098981670956531720) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712130775) (lf 1062939679261392932) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805813393) (lf 878307491996762156) (lf 10805813393) (lf 10805813393)) (node (lf 516151) (lf 9150548923247225389096) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 129751768203276) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 127555697705016) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740205152083120300036) (lf 3178821) (lf 8560172059089269456956) (lf 9740205152083120300036)) (node (lf 102815948431499) (lf 954873085252239432) (lf 102815948431499) (lf 102815948431499)) (node (lf 57730333745161) (lf 8855301946572114755638) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150634525732254580904) (lf 1044932977064558612) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 87970662170764) (lf 3178869) (lf 1062970471895367754) (lf 87970662170764)) (node (lf 1089973376620322978) (lf 7822257235954015617040) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965257) (lf 11006148616) (lf 7583965257) (lf 7583965257)) (node (lf 132507124990184) (lf 115459727441956) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85835946946058649289785356) (lf 878296495806578716) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064422427) (lf 7084324435803647606824) (lf 33539064422427) (lf 33539064422427)) (node (lf 999917328870719638) (lf 14764670984) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872496543862660726840) (lf 115459861659686) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 24741763391493) (lf 927837191689322542) (lf 24741763391493) (lf 24741763391493)) (node (lf 9445602264933595545760) (lf 7084369473998944649260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258149) (lf 882782498147827724) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 13154058308) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 15570108496) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 131954482479156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 954858784151732270) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 120955675017228) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140957189) (lf 3408207) (lf 1062970470955843644) (lf 1140957189)) (node (lf 11068532865973856059428) (lf 6346382602065745772560) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1053962173196812426) (lf 7896161336625625464904) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742765) (lf 1044943972181000212) (lf 7315742765) (lf 7315742765))) (node (node (lf 10182981046450943836164) (lf 3359103) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 64325524299797) (lf 9150666003643397701648) (lf 64325524299797) (lf 64325524299797)) (node (lf 133605361361107) (lf 93464394285064) (lf 133605361361107) (lf 133605361361107)) (node (lf 9224480056519836713138) (lf 846766895268331556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221207) (lf 1116982328255512604) (lf 221207) (lf 221207)) (node (lf 35738222026781) (lf 981877083783725096) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407855771) (lf 7305649320498383061004) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 103365502009386) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 134155988795496) (lf 4630683653)) (node (lf 57727112241161) (lf 864793393975787578) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007486189767) (lf 837769590141796404) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227497) (lf 1062939679260966932) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1171471) (lf 3391835) (lf 1044942872669454404) (lf 1171471)) (node (lf 1062952877763674252) (lf 7895963147455695224848) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1695823) (lf 107757508788287) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 129749620555796) (lf 7584211051) (lf 7584211051))) (node (node (lf 12282159239) (lf 878294295977984016) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 9150359765465805717532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610181) (lf 16375513096) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027414004498644) (lf 8707755005684329529380) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1564823) (lf 900812295390167080) (lf 1564823) (lf 1564823)) (node (lf 4094009373) (lf 9150449844055423057960) (lf 4094009373) (lf 4094009373)) (node (lf 23623041104) (lf 9002776796880513089548) (lf 23623041104) (lf 23623041104)) (node (lf 2105595) (lf 107764085456946) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 1098999267303784498) (lf 13355901063)) (node (lf 1044936279962468516) (lf 927848738507571264) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745223) (lf 1080973869248479284) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608430249) (lf 13556596756) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600842263877932630150) (lf 3178857) (lf 120959567265862) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 837748699420852240) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 103358119706632) (lf 5436465169) (lf 5436465169)) (node (lf 16040714415) (lf 9002758795676143108132) (lf 16040714415) (lf 16040714415))) (node (node (lf 6107389979) (lf 954870333050617872) (lf 6107389979) (lf 6107389979)) (node (lf 12953526455) (lf 7822284264148849655836) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 1044942872669356040) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8707908128071660404772) (lf 16577781975) (lf 16577781975))) (node (node (lf 12953329809) (lf 981879287706239020) (lf 12953329809) (lf 12953329809)) (node (lf 1564855) (lf 7822203208151649861676) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 9002812825677532119052) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 108864268189756) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5033517067) (lf 3342661) (lf 891816085681651772) (lf 5033517067)) (node (lf 129205167055019) (lf 1117002669690388552) (lf 129205167055019) (lf 129205167055019)) (node (lf 127556839325892) (lf 7600923351756606799930) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315742763) (lf 945857082320945172) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3252619) (lf 129757136912464) (lf 3422724115)) (node (lf 31339638579237) (lf 7822284257551779889168) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 882795691481792520) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 129753378816036) (lf 1990771) (lf 1990771))) (node (node (lf 103914386186381) (lf 819744752848519196) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550600218) (lf 8043555127638289121320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401685) (lf 1062977062656868360) (lf 5973401685) (lf 5973401685)) (node (lf 141303956283577) (lf 129753513033766) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88255274414894044227608610) (lf 981880387217866798) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8707745985290935238668) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 134153572876356) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 129755660517446) (lf 90119)) (node (lf 1026915284316102818) (lf 102265520603188) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630403) (lf 7896107278036934131756) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 8707754992490189996044) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3342663) (lf 9002920938456868274236) (lf 11476787339)) (node (lf 1417261) (lf 1117005970372755534) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9150485882748046737466) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 120958896013332) (lf 15906726059) (lf 15906726059))) (node (node (lf 5570453523) (lf 3506553) (lf 129757136912472) (lf 5570453523)) (node (lf 29140480991253) (lf 7822320286348798918672) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033483997203) (lf 120957285203976) (lf 50033483997203) (lf 50033483997203)) (node (lf 8255332435) (lf 7748434241857140441124) (lf 8255332435) (lf 8255332435))) (node (node (lf 121508719763613) (lf 864780749122306076) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393243) (lf 7379481348182792060968) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 891789696731086860) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521933496) (lf 8560118003799113007142) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335443) (lf 3326245) (lf 127557442535506) (lf 1335443)) (node (lf 6715398561535624495238) (lf 878304194132918326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 7822284274044454305838) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 9003074034455920082956) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743115) (lf 3195219) (lf 891820484265033796) (lf 95117487743115)) (node (lf 130303739125925) (lf 7379400270195359711248) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315480645) (lf 9150548947436481200212) (lf 7315480645) (lf 7315480645)) (node (lf 7315693613) (lf 1098989367538040852) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 7895963154052764991516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8043744303020015894674) (lf 12348489736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131093) (lf 7305793448880598712356) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551816850932691550222) (lf 92369915904040) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 4094124077) (lf 8855256902879259574312) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956382669815962) (lf 8707601870102859120652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255348845) (lf 14765342762) (lf 8255348845) (lf 8255348845)))) (node (node (node (lf 107763146522757) (lf 3506479) (lf 7748461271151486107698) (lf 107763146522757)) (node (lf 10920724715757726105608) (lf 954870335869190202) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8486430125394151096454) (lf 900822184887795764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 91265370996756) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3154239495) (lf 3440993) (lf 9002956971651933814852) (lf 3154239495)) (node (lf 11142328850567594852366) (lf 7084324422609508073488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920481182758551566) (lf 909804095508938760) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 1099005860212703252) (lf 7449927759) (lf 7449927759))) (node (node (lf 12349341846) (lf 107212047810576) (lf 12349341846) (lf 12349341846)) (node (lf 35737953558581) (lf 864776894657495068) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308436063486623764) (lf 882808885621522440) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147479) (lf 120957285564452) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830097) (lf 783720904101576748) (lf 2214830097) (lf 2214830097)) (node (lf 864795044787617948) (lf 9150485872852442087464) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 843877) (lf 108861046964236) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 127555295051826) (lf 2056431) (lf 2056431)))) (node (node (node (lf 40133315338245) (lf 3375425) (lf 9003074058645175894072) (lf 40133315338245)) (node (lf 58827831894059) (lf 981891934036115520) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535120437257) (lf 963886874261880884) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 15570108436) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907356971112272592904) (lf 3285391) (lf 9003056051943247773766) (lf 82209907356971112272592904)) (node (lf 92484965266054652776169490) (lf 963849490866274320) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5436465169) (lf 5905743880) (lf 5436465169) (lf 5436465169)) (node (lf 1657386792662171728) (lf 97867541135396) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12550627475) (lf 1080953530431176720) (lf 12550627475) (lf 12550627475)) (node (lf 12953526441) (lf 7822320292945868685340) (lf 12953526441) (lf 12953526441)) (node (lf 12618104419557713788950) (lf 1044943972181000200) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528306077785) (lf 97867675353126) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 417827) (lf 95668450787374) (lf 417827) (lf 417827)) (node (lf 11806208975238779568160) (lf 864785690750517292) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 846753701128798220) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 14765490236) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 14765604938) (lf 1106053)) (node (lf 1368103) (lf 109964249595956) (lf 1368103) (lf 1368103)) (node (lf 5704851525) (lf 8855392013067104190508) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 8707773006888699510796) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3244363) (lf 1062952873400860732) (lf 13624500363)) (node (lf 33538124898317) (lf 1117009268907638868) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107521035) (lf 7822320312737077985344) (lf 6107521035) (lf 6107521035)) (node (lf 16846250155) (lf 945863679390810132) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161240211) (lf 3375485) (lf 1099008066215379052) (lf 14161240211)) (node (lf 33538930286613) (lf 8855364976076177129488) (lf 33538930286613) (lf 33538930286613)) (node (lf 102158438020456222141603906) (lf 828753594659684360) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 6936804524210208047140) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282853224602) (lf 927848736091652124) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029098) (lf 819747494782468136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558312547387064394) (lf 1098955282677137420) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1007731) (lf 9002857875967457067046) (lf 1007731) (lf 1007731)))) (node (node (node (lf 872488965) (lf 3375401) (lf 15570108504) (lf 872488965)) (node (lf 8486322024707295297670) (lf 954870335600754742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47833655336967) (lf 7822320302841473335342) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911015) (lf 882795691481792532) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 3342675) (lf 909834882237677636) (lf 95118293049477)) (node (lf 103915460010125) (lf 6346436645261274316816) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436383245) (lf 14965440520) (lf 5436383245) (lf 5436383245)) (node (lf 131957302051044) (lf 134148203872276) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5838921751) (lf 102265520676922) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 6862963500321660567580) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 13556596744) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 990899681167441956) (lf 7852433461) (lf 7852433461))) (node (node (lf 1564833) (lf 878301994170105896) (lf 1564833) (lf 1564833)) (node (lf 4362575925) (lf 9150422822457658785832) (lf 4362575925) (lf 4362575925)) (node (lf 121510666338460) (lf 747674509326467084) (lf 121510666338460) (lf 121510666338460)) (node (lf 208915397509180) (lf 990895283523518506) (lf 208915397509180) (lf 208915397509180)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 990895284060389426) (lf 2617319431)) (node (lf 101716168335525) (lf 981891933633462330) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 1116994970222805044) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 93463857414164) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745239183) (lf 3539297) (lf 1098986069003272260) (lf 11745239183)) (node (lf 131403384938639) (lf 783705503489703952) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770998051014) (lf 1098955282677071880) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 6567788577942053109796) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 878304191582781456) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 1116978477548339228) (lf 66524279136297) (lf 66524279136297)) (node (lf 134705007206597) (lf 120958896013320) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 8707809048879858073636) (lf 7986667575) (lf 7986667575))) (node (node (lf 270353) (lf 878301994438541356) (lf 270353) (lf 270353)) (node (lf 105565801250972) (lf 8855392010868080934952) (lf 105565801250972) (lf 105565801250972)) (node (lf 1925349) (lf 9395961868) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 12348686392) (lf 1958111) (lf 1958111)))) (node (node (node (lf 79791760605864921497911300) (lf 3506497) (lf 7748515319844572790844) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 1116999922857476160) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333810761) (lf 1117012562409111604) (lf 57730333810761) (lf 57730333810761)) (node (lf 9150666052579048063176) (lf 97861903990804) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10035389081661512712200) (lf 3482023) (lf 1062960569982255178) (lf 10035389081661512712200)) (node (lf 133603213631667) (lf 7822239221555506102288) (lf 133603213631667) (lf 133603213631667)) (node (lf 925777) (lf 134148203380744) (lf 925777) (lf 925777)) (node (lf 141303419347177) (lf 108862657576996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14698373275) (lf 756694358065217564) (lf 14698373275) (lf 14698373275)) (node (lf 1116998273120780456) (lf 6420241649148895789096) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 118211661586583) (lf 14764605448) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 108862791794726) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1466531) (lf 878307492130979886) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 963864884029063212) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 9002857861673805905932) (lf 7315726437) (lf 7315726437)) (node (lf 3408135) (lf 111063828348996) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 14093533264) (lf 1597573)) (node (lf 56628540153895) (lf 117660831105076) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377215173) (lf 9150666019036560490540) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 1098955282677628940) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1140957195) (lf 3457357) (lf 1044938474623008828) (lf 1140957195)) (node (lf 59927477723173) (lf 1117012567442522202) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053962173398212802) (lf 8855401031261475225664) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194667) (lf 1062957271447273492) (lf 7584194667) (lf 7584194667))) (node (node (lf 29139004465157) (lf 3473789) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864341) (lf 8855391997673941401616) (lf 64325255864341) (lf 64325255864341)) (node (lf 102158438020456222074355730) (lf 11408850952) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 8707691955289546227748) (lf 16846315731) (lf 16846315731))) (node (node (lf 270363) (lf 981891931620196380) (lf 270363) (lf 270363)) (node (lf 1548349) (lf 927833887449972776) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 6567779557548658819084) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332411) (lf 1098969576328855590) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 15839494252) (lf 1409392645)) (node (lf 57727112241189) (lf 1080963977066709046) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 9150539919346505515054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 945846087204503572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907479523466) (lf 3178841) (lf 945863679390908484) (lf 774704907479523466)) (node (lf 846771849111306380) (lf 7379454313390888255504) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1495239061718728716) (lf 655423) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 130307833233580) (lf 1098993765584617492) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1761431) (lf 734172510832263184) (lf 1761431) (lf 1761431)) (node (lf 135802102669463) (lf 7895981168451274506268) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158341) (lf 1802248) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004498644) (lf 7453376408669798318116) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1564827) (lf 864783498371137576) (lf 1564827) (lf 1564827)) (node (lf 33538661785629) (lf 7896071247040891846696) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827035) (lf 765688907835981836) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 9003074050948594499626) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 120958225088562) (lf 11208351879)) (node (lf 101166412513444) (lf 900825489529700416) (lf 101166412513444) (lf 101166412513444)) (node (lf 48933703852103) (lf 927851479636181044) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404873) (lf 12616957972) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222791) (lf 3260771) (lf 9003074065242245660740) (lf 11745222791)) (node (lf 1071961176664227982) (lf 7822203192758487072784) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 163848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 747687703466000420) (lf 16040943791) (lf 16040943791))) (node (node (lf 6107144219) (lf 900827137522073616) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023593) (lf 9150422815860589019164) (lf 66524816023593) (lf 66524816023593)) (node (lf 134154714497220) (lf 891820483057057800) (lf 134154714497220) (lf 134154714497220)) (node (lf 16712130743) (lf 1098968476817227812) (lf 16712130743) (lf 16712130743))) (node (node (lf 12953329821) (lf 927836092177694764) (lf 12953329821) (lf 12953329821)) (node (lf 516143) (lf 8855419032465845207080) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 134149814779916) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 129754720993336) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1138699) (lf 3195205) (lf 8707746011679214305340) (lf 1138699)) (node (lf 129205167038635) (lf 963880284506996808) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877828) (lf 9150449851752004452406) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 1062947375842476052) (lf 1925227) (lf 1925227))) (node (node (lf 10738606222) (lf 3277173) (lf 14764671056) (lf 10738606222)) (node (lf 1089971177395601554) (lf 9150422809263519252496) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5436416017) (lf 801730896981164040) (lf 5436416017) (lf 5436416017)) (node (lf 140753663541484) (lf 11006574628) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10478020867438799962132) (lf 783715955829489692) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 32439015923739) (lf 7379472340983537303592) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568553951382) (lf 127550328864776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554793) (lf 11140792358) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 55528357437477) (lf 954858784151855150) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231151776) (lf 8855256905078282829868) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852630117) (lf 7748515293456293724172) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 14765555780) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 15838576720) (lf 1597575)) (node (lf 100617059377319) (lf 136347495333923) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276696404162) (lf 1116988373152989230) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927751) (lf 1044912086343942156) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957921293) (lf 3440975) (lf 1098999267974873148) (lf 24740957921293)) (node (lf 11068532865973856059404) (lf 6420169578360718196752) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8634058124478159274122) (lf 9150539933640156676168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 925805) (lf 1062958370958917652) (lf 925805) (lf 925805))) (node (node (lf 10182981059645553156114) (lf 3383707) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 64324987297813) (lf 6346436651858344083484) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410819158163) (lf 120957687906312) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 846766895805202468) (lf 2007157) (lf 2007157))) (node (node (lf 221199) (lf 1116999920441557020) (lf 221199) (lf 221199)) (node (lf 4362575931) (lf 1080956277062271016) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675210) (lf 738667310071709708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 107763548586026) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 134156257230956) (lf 4630814725)) (node (lf 31338833158153) (lf 878307492936286266) (lf 31338833158153) (lf 31338833158153)) (node (lf 113812943986823) (lf 954863182198259764) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500738633) (lf 1098968476816801812) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140973579) (lf 3490139) (lf 1062957271447371844) (lf 1140973579)) (node (lf 8707709974640019669132) (lf 8855193839290336739344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139655) (lf 76967156219912) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211047) (lf 134148203937812) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429642887) (lf 774708755769425936) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 7084333436405832597532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 846774590507466760) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416615636) (lf 909817290588504100) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1826967) (lf 900827139132686376) (lf 1826967) (lf 1826967)) (node (lf 106115557187757) (lf 7600959370658021179432) (lf 106115557187757) (lf 106115557187757)) (node (lf 193519952724000) (lf 97865930522636) (lf 193519952724000) (lf 193519952724000)) (node (lf 2105591) (lf 108863597101106) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 9003056040948131495986) (lf 13356032135)) (node (lf 127555698237606) (lf 954870336271843392) (lf 127555698237606) (lf 127555698237606)) (node (lf 48933166964745) (lf 1117002666804314164) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803301) (lf 655380) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187857) (lf 3211625) (lf 1044943972181082182) (lf 1187857)) (node (lf 30240126951443) (lf 864770297587728400) (lf 30240126951443) (lf 30240126951443)) (node (lf 5436465225) (lf 107756703088648) (lf 5436465225) (lf 5436465225)) (node (lf 8855513644349823500462) (lf 93469494558756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537361555) (lf 963859940119330832) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 7896071240443822080028) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106587207) (lf 1062957271447273480) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 9003056033251550101540) (lf 16577781943) (lf 16577781943))) (node (node (lf 1335331) (lf 1080958479508570156) (lf 1335331) (lf 1335331)) (node (lf 1564847) (lf 8855220876281263800364) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 828739302619283468) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 111063291478076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597722763) (lf 3162439) (lf 8560181066288524214332) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 1117002671837872200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490503876) (lf 7822284280641524072506) (lf 13490503876) (lf 13490503876)) (node (lf 7181262891) (lf 1062950674377408532) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570207763) (lf 3375481) (lf 134155183489104) (lf 5570207763)) (node (lf 31339638579221) (lf 7896071233846752313360) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033618231379) (lf 891802890870751240) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 134151425392676) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572230797) (lf 878301993364799516) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399648939) (lf 8855211866882985787432) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973401673) (lf 1099005860212703240) (lf 5973401673) (lf 5973401673)) (node (lf 136905641238713) (lf 134151559610406) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274378863047984037892) (lf 1080959579020197934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 7822284272944942678060) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 9002893890470824935436) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 13288210502) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 134153707094086) (lf 155655)) (node (lf 8412490009117514285188) (lf 107214866432052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 9150485875051465343020) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 909804095912099852) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3424585) (lf 103359999246396) (lf 13624270987)) (node (lf 33538124898341) (lf 963886881576763476) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107553867) (lf 8855392020763685584954) (lf 6107553867) (lf 6107553867)) (node (lf 16040943819) (lf 1062952873400696852) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3539321) (lf 134155183489112) (lf 12013723795)) (node (lf 64324987412517) (lf 8855337954478412857360) (lf 64324987412517) (lf 64324987412517)) (node (lf 63227623530515) (lf 1044925280483049480) (lf 63227623530515) (lf 63227623530515)) (node (lf 7718199347) (lf 8560090981101837107236) (lf 7718199347) (lf 7718199347))) (node (node (lf 121508719730829) (lf 878307490923020316) (lf 121508719730829) (lf 121508719730829)) (node (lf 102816351084699) (lf 7822203205952626606120) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 945832893064839180) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315186360) (lf 7231970444888118886438) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597587) (lf 3211559) (lf 129756465823826) (lf 1597587)) (node (lf 8486322024707362447522) (lf 864791194952532022) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 47834058006599) (lf 7896071250339426730030) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 11006148628) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 3227987) (lf 8560181070686570725444) (lf 95118293049483)) (node (lf 103915460059277) (lf 7822122127965194256400) (lf 103915460059277) (lf 103915460059277)) (node (lf 5033730061) (lf 8855419056655101018196) (lf 5033730061) (lf 5033730061)) (node (lf 892973) (lf 5906235412) (lf 892973) (lf 892973))) (node (node (lf 3691175955) (lf 89619861889040) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 8855193845887406506012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 12616957960) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131061) (lf 7453367401470543560740) (lf 8121131061) (lf 8121131061))) (node (node (lf 1319067) (lf 92363473453096) (lf 1319067) (lf 1319067)) (node (lf 4094124061) (lf 9150404808059149271080) (lf 4094124061) (lf 4094124061)) (node (lf 121510733455517) (lf 9002749775282748817420) (lf 121510733455517) (lf 121510733455517)) (node (lf 7852630077) (lf 127554758180906) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 1105927) (lf 3162419) (lf 7231970451485188653106) (lf 1105927)) (node (lf 10920940896786378440740) (lf 963872585778118714) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8486466154191170060422) (lf 927843783054671924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820872) (lf 1062940778772611092) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5301985295) (lf 3473761) (lf 120959433113668) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 7379472327789397770256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920481182758518798) (lf 120955674394632) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449927727) (lf 1099008059235991572) (lf 7449927727) (lf 7449927727))) (node (node (lf 1507478) (lf 819744752043212816) (lf 1507478) (lf 1507478)) (node (lf 31339772813353) (lf 900805692213329948) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510330785989) (lf 891816085010481160) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 1044925280483409956) (lf 8121147447) (lf 8121147447))) (node (node (lf 4362346525) (lf 94568939159596) (lf 4362346525) (lf 4362346525)) (node (lf 105565801365676) (lf 9150512894450206359592) (lf 105565801365676) (lf 105565801365676)) (node (lf 942183) (lf 111060070252556) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 129754318340146) (lf 2056383) (lf 2056383)))) (node (node (node (lf 40134926016521) (lf 3408193) (lf 7305793462074738245692) (lf 40134926016521)) (node (lf 90068884532267570048622626) (lf 1080969474624847936) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57730333745221) (lf 1080980466318344244) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803241) (lf 15838576660) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10035389073414974177288) (lf 3375473) (lf 945866977925791818) (lf 10035389073414974177288)) (node (lf 92487031301390908245950482) (lf 981863889644191760) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434513) (lf 14764113928) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657386792662138960) (lf 101166076067876) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14698111123) (lf 1080971122617221136) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184553) (lf 9150485866255372320796) (lf 136902151184553) (lf 136902151184553)) (node (lf 12618104419557713690646) (lf 1062958370958917640) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528306077753) (lf 101166210285606) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1351843) (lf 819750800632234030) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702560) (lf 900814488306352172) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1597603) (lf 7748479264659274694668) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 127555966140476) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 127556905664586) (lf 1138821)) (node (lf 30239724216359) (lf 113262784528436) (lf 30239724216359) (lf 30239724216359)) (node (lf 6778593349) (lf 9150539918246993887276) (lf 6778593349) (lf 6778593349)) (node (lf 16443547845) (lf 945832893065330700) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 1098981670956695612) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 981902379597906006) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033081278475) (lf 8855337980866691924032) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 107758045659156) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161436819) (lf 3391869) (lf 9003074085033454960744) (lf 14161436819)) (node (lf 64325524332597) (lf 9150512881256066826256) (lf 64325524332597) (lf 64325524332597)) (node (lf 102157552558725185994768402) (lf 846767993437601800) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 7453313358275015016484) (lf 16443662515) (lf 16443662515))) (node (node (lf 8117414157133615939724) (lf 954870333855924252) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 837761893560385576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558295504352788506) (lf 6125057699778824273932) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1007723) (lf 882796792335859750) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1409359877) (lf 3424553) (lf 15838576728) (lf 1409359877)) (node (lf 1384489) (lf 963877534855512118) (lf 1384489) (lf 1384489)) (node (lf 56630151012359) (lf 7822347324439237607470) (lf 56630151012359) (lf 56630151012359)) (node (lf 16577781959) (lf 891802890870751252) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 7748542345840383574084) (lf 6346382602072256233604)) (node (lf 130304812884133) (lf 756683905725431824) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315529741) (lf 11006369828) (lf 7315529741) (lf 7315529741)) (node (lf 1080994218402152620) (lf 115454627168276) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237139) (lf 107215269134371) (lf 1237139) (lf 1237139)) (node (lf 135802102669491) (lf 7084324429206577840156) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972369477) (lf 655368) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434528969722038816768052) (lf 8560172045895129923620) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1826977) (lf 837761900606865448) (lf 1826977) (lf 1826977)) (node (lf 35738221912093) (lf 7379562412976084877352) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832844956) (lf 9002758782482003574796) (lf 14832844956) (lf 14832844956)) (node (lf 208915397443644) (lf 945849385739747370) (lf 208915397443644) (lf 208915397443644)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 8707709977384637136946) (lf 4764803079)) (node (lf 128104447402149) (lf 1080966176089964602) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 900825483422728244) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487591464) (lf 1062942977795899412) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13892722831) (lf 3162467) (lf 1062970471492714564) (lf 13892722831)) (node (lf 855780147877691534) (lf 6715398548333900709904) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999912930287337614) (lf 90162369560584) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 6789149506826970382372) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946378259) (lf 864780748316999696) (lf 1946378259) (lf 1946378259)) (node (lf 35737953542185) (lf 7379517370382741323804) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269653364932) (lf 1044938474622779400) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130803) (lf 9002956954059747770404) (lf 16712130803) (lf 16712130803))) (node (node (lf 532513) (lf 837764099630121004) (lf 532513) (lf 532513)) (node (lf 532543) (lf 9150539916047970631720) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 14765096972) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 12348751928) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9740205152082650513412) (lf 3522881) (lf 882808886963765308) (lf 9740205152082650513412)) (node (lf 96218878664843) (lf 927851487487967304) (lf 96218878664843) (lf 96218878664843)) (node (lf 48933703852041) (lf 1117024657037197364) (lf 48933703852041) (lf 48933703852041)) (node (lf 9150666052579048063144) (lf 945853783786012692) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 87970662170764) (lf 3506545) (lf 8707809069770579001418) (lf 87970662170764)) (node (lf 133603213598867) (lf 9150404794865009737744) (lf 133603213598867) (lf 133603213598867)) (node (lf 663569) (lf 747687700647411720) (lf 663569) (lf 663569)) (node (lf 1153054011731837160) (lf 111061680865316) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1286173) (lf 878294296783290396) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 774711498374479912) (lf 1531963) (lf 1531963)) (node (lf 135804116164759) (lf 127550328799240) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872496543863466164280) (lf 111061815083046) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351717) (lf 900815593925050414) (lf 1351717) (lf 1351717)) (node (lf 869299194305118368) (lf 1080958476085526572) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852597349) (lf 7305793435686459179020) (lf 7852597349) (lf 7852597349)) (node (lf 3457287) (lf 13153992772) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 720976) (lf 1138823)) (node (lf 56627600613383) (lf 119857706909748) (lf 56627600613383) (lf 56627600613383)) (node (lf 117111478853765) (lf 837765192095268910) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 8707809035685718540300) (lf 7449944167) (lf 7449944167))) (node (node (lf 1946263563) (lf 3490125) (lf 1098981670956761148) (lf 1946263563)) (node (lf 59926403915789) (lf 1117024662070427760) (lf 59926403915789) (lf 59926403915789)) (node (lf 981897982089117834) (lf 8855419045659984740416) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194667) (lf 1098986069003108372) (lf 7584194667) (lf 7584194667))) (node (node (lf 46732801187861) (lf 3506557) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 9150539902853831098384) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410953392339) (lf 801734195516096520) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 7231970443788607258660) (lf 16846315699) (lf 16846315699))) (node (node (lf 270351) (lf 1080953531236483100) (lf 270351) (lf 270351)) (node (lf 35738222026805) (lf 954855485616848936) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003542139091) (lf 6789140486433576091660) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 1062970469479448614) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 16376365172) (lf 2483134469)) (node (lf 31338833174537) (lf 1080971125167358006) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 8855401021365870575662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 90165859352596) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 3211609) (lf 107758045757508) (lf 774704907278172292)) (node (lf 1062952877763674276) (lf 7600815242275805528080) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1495254455284219916) (lf 1564752) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 131957302001836) (lf 14764670996) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 12282159251) (lf 878287698908119056) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 8043555121041219354652) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 15570108424) (lf 46734814781461) (lf 46734814781461)) (node (lf 136355885498596) (lf 891802892078989348) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1826971) (lf 864783491928686632) (lf 1826971) (lf 1826971)) (node (lf 4094074925) (lf 8043645199630836695080) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 7748398199865981878284) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 101167015591986) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 1098976173398556722) (lf 13355835527)) (node (lf 1044936279962468516) (lf 900827140743299136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 954873077803057204) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404841) (lf 13153894420) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892706439) (lf 3309923) (lf 8707773038774536716358) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 8855220860888101011472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663631) (lf 97859890479112) (lf 663631) (lf 663631)) (node (lf 16040911055) (lf 8560036937906308562980) (lf 16040911055) (lf 16040911055))) (node (node (lf 6107127827) (lf 927831143100301328) (lf 6107127827) (lf 6107127827)) (node (lf 11511056563710617616424) (lf 7379562406379015110684) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1098999269653364932) (lf 107757508788232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 1062970469345230884) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319057) (lf 927848737165393964) (lf 1319057) (lf 1319057)) (node (lf 1581247) (lf 9150666016837537234984) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 6789203536828359393292) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 134152767569976) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2885787659) (lf 3260741) (lf 9002893916859104002108) (lf 2885787659)) (node (lf 129204227498123) (lf 981894683016511560) (lf 129204227498123) (lf 129204227498123)) (node (lf 99135754527527676485861384) (lf 8855392018564662329398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976939) (lf 1098976173398310932) (lf 7449976939) (lf 7449976939))) (node (node (lf 10738606220) (lf 3309941) (lf 127550328864848) (lf 10738606220)) (node (lf 1089973376418857106) (lf 7379562399781945344016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843385361) (lf 828752495148040200) (lf 62127843385361) (lf 62127843385361)) (node (lf 140753663541480) (lf 14765293604) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10478020867438799962124) (lf 89620667072540) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550665770) (lf 7600833269868454576168) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108007568553853078) (lf 129749620555784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 14765309990) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29139809902597) (lf 954870335063883822) (lf 29139809902597) (lf 29139809902597)) (node (lf 1153027620231119008) (lf 7084387488397454164012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 882782498684698636) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 127556503011396) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 16375513168) (lf 1204363)) (node (lf 127005338443943) (lf 136350381572148) (lf 127005338443943) (lf 127005338443943)) (node (lf 954873085387358340) (lf 7822239238048180518958) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986798663) (lf 1044956069225103372) (lf 7986798663) (lf 7986798663))) (node (node (lf 1946296333) (lf 3457359) (lf 9003074060844199149628) (lf 1946296333)) (node (lf 11068532865973856010252) (lf 702640710196887568) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436432453) (lf 9150548940839411433544) (lf 5436432453) (lf 5436432453)) (node (lf 7584194605) (lf 111056580591636) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981059645083369476) (lf 3408255) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593337380) (lf 756690502795198492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 133604958691475) (lf 1044928579017981960) (lf 133604958691475) (lf 133604958691475)) (node (lf 7852679253) (lf 990895283120865316) (lf 7852679253) (lf 7852679253))) (node (node (lf 188431) (lf 774711505823563816) (lf 188431) (lf 188431)) (node (lf 33539064504365) (lf 1116985074618105896) (lf 33539064504365) (lf 33539064504365)) (node (lf 8191345281055680184474) (lf 7748371178268217606156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 111062083518506) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 7231952437086679138354) (lf 11074117765)) (node (lf 57728185999397) (lf 900827140340645946) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023060679) (lf 963870381587218484) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 11140382740) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140973575) (lf 3318163) (lf 945863679793578052) (lf 1140973575)) (node (lf 1062952877763625100) (lf 9150341744470226436112) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197556295) (lf 738667307118723080) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 129757136912404) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429905047) (lf 878296495001272336) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 7822203199355556839452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610133) (lf 1062947375842476040) (lf 64327403610133) (lf 64327403610133)) (node (lf 136355885383892) (lf 990902979702374436) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1564815) (lf 954870334661230632) (lf 1564815) (lf 1564815)) (node (lf 106115557187741) (lf 7822320299542938452008) (lf 106115557187741) (lf 106115557187741)) (node (lf 23623041056) (lf 101164465455116) (lf 23623041056) (lf 23623041056)) (node (lf 2105583) (lf 11946033202) (lf 2105583) (lf 2105583)))) (node (node (node (lf 891803995751956615) (lf 3440955) (lf 9003074055346641010738) (lf 891803995751956615)) (node (lf 127555698237604) (lf 963875884313002048) (lf 127555698237604) (lf 127555698237604)) (node (lf 57729259986953) (lf 954876376337989684) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 14093533204) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 3260777) (lf 1044943972181147718) (lf 9346855575561)) (node (lf 63225610018867) (lf 900799095143563280) (lf 63225610018867) (lf 63225610018867)) (node (lf 62127843434569) (lf 108856348934152) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 6789167521225479897124) (lf 1974385) (lf 1974385))) (node (node (lf 10537361547) (lf 963877532305375248) (lf 10537361547) (lf 10537361547)) (node (lf 12416639145) (lf 8043645193033766928412) (lf 12416639145) (lf 12416639145)) (node (lf 65426915254343) (lf 108857020432392) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 9003074047650059616292) (lf 16577650871) (lf 16577650871))) (node (node (lf 303139) (lf 1080971124496269356) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9150368781461153497132) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 9002839847275296391180) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 12617121852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10403029131) (lf 3211591) (lf 9002902924058358759484) (lf 10403029131)) (node (lf 8633859947400709554314) (lf 954876383787122766) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127556839325892) (lf 8043645209526441345082) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040960235) (lf 882808885621522452) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 3424633) (lf 120960372637778) (lf 3422740499)) (node (lf 33538661834789) (lf 8855301925681393827856) (lf 33538661834789) (lf 33538661834789)) (node (lf 63227757764691) (lf 909817289648668680) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679251) (lf 6936777502612443775012) (lf 7852679251) (lf 7852679251))) (node (node (lf 121508719730843) (lf 837759151358033948) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399648923) (lf 9150359772062875484200) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901719) (lf 1099008059235991560) (lf 8120901719) (lf 8120901719)) (node (lf 141303956185273) (lf 6936777503711955402790) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88255274414891845003001860) (lf 1116988376039227438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 8855301941074556616748) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 7453376395475658784780) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 13288276038) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p31322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fc29d8e8c9c8b391429c85351d1d39167578541217d149e20485269c87390c7c785411c89390e29f853b1c8548fe1ee80cd22b548a609a9228a18314e4860523d839223340ba881390e2204a91dc1d701de01540668224a47318a433952378d9a1b2c2f4433987b604cc19c52358ff61db4919c8c511ff240447f4ce79a9a339c0b88cc6a46318a4337483f8c2620fa862ce97219a14cc86250d19d82434429b9100a45f0fec01d811f217a104a293c7190a4d48b620484030aa948ae0af80a7031148a62db875b087e15da913ce89212214dc83b50299ff639a429b90288a4f043c2935225880e1a3c2f45223807e0ac405c52218bb20074115438f87b20e3a90fc67b00ee172413488d91073218c41c521d8086108a90dc6310c5a1f4290cc26d07190b9e0f282e685330a646c952178812149a90ac619009e1934909c06f242323843fac8bf0fe9483e099833ea41b07a43148226a417401c41a8f7ca413030416352078b92086c3f588d887230f641c852058d1e023414052038e4e1eb216ac3dd05a948061eb81d507dd47fe16891fd8db21b542f450c98aba1622710c1e300ee09aa705ce0b2192117c8524e0b88d6114c86f4df99c1637e42528e20a3f711ac2f88412a3f334940718dbea3ef1f0c3dd8786a3eb12c47bd51f39ed608ec7fb51f1826a15d28f7c3d90e161c3c1c950cf894e433a8f6c1a70362050a8f5c3d90e161c3c1c6407b83c601ec13551e983ce0ab41054879917e21e28f3c1b1029108263098043041147963088736a3c703f401c831d0a72458c8b751e1917e201a8efc03f040547760f68131020e08ac2eb82f4841700fc10551db8c121cda85ec87b1013218c404483f808602e241ac633217920a608b81748ff716142df474989f2073436083d501820dbc46088c7123a23b440a883f12361fec47591d9058e03a407586e50dce098430d804d00ee00b433d85ed04d620dc41a88bf11f61f9446988290016172410d81270e9206943dc814d0f160e428ecc6c107aa030416251d7819a03ca8eac6c123a71a7c37251d189f217028e7c1db07e947362fc867b03c601dc8bc8269239720cc40e51c98e0214fc07d811f05ce471e07b8800a38b1de43bf87d0a38714fc08f484780f609a207bc909108d03c607b81ab01e143568e185fd0bf243528e1cf310bea3cca0a5ceeb04663daa0a3c1470352052a8e0c10f0a550c9e1e98326a37f1fcc43a5193879e464a8dec40500ae036422451bb865642f28dcd0b7096238428dbc083092d46d648e883ea367389c1198e3ea363230c8d7c911101946b609a8148a2633bc47b882331a5d081e34386dc8173079c10340b5816a003c05c422983d208a2876c083093142f60f49130a15b407425290089c0f0f5c3ea835d07ed37ce70390bd1be642b2703ce07094e12947094e07a1da12c470351ab87ae0fda8d4c6030efa19ba8d3c19d01d146960ed80f69be712a42528df2a3471b0437351a18d82083c16344d18b720364268519f8106126a8cec7990a3616828cdc6010d061ac28ccc1cf2326465e2e0919590da232646588c8a327073c1f45191826607641ad8148a31f1e5c0ad8378a31b0f643cf86cb0fa1462e38c810f05e9462606681db01dd064e38485e90ea21cea0c8c191034e064a8c3c3090a8203ec09051858be607fa8c1c62100a210da8c0c81f0fe7242c3f9517f8da21bd28bec16f0b611e260b7858b0b611e163c487bd0f0945ee12081fca2f3077c01b8297040120160e881448fc721dc3f18805023545de07e811ea2eb1bb437587d0a2e71c5c3d082f6a2e314e407e8120a2df17f418e8200a2db1d7c09f8574a2d7100437f80fd0a2545a60909167904245964728804a2c720843f18805023d45860208420a2bf1b3c37a515d835606a416a87c9067d456e36882d4a2b31dcc428891d11f9455e3038204a2ab02040575153880e454a37cc62904a20cc402c822a8de71bcc3df86f8a2a71a3c0468498a2a31e7c1c6514d908e242447940e181c24532268c6db09a1453e1ee82d2a29b00bc72e488b8b721342415d13503811fae3f5882a910722fc441487d9212222a3eec7dd10f9452e0f38208912b23b444a4833921220ca8a4c135038122a63f188a8a28f186421a48dd8c9a1f863f088dc90ff1f8443f51458eca37528a1c6132279209e4858826911f37041578dd2859f0f7416747e78fce223a8a0c849227f23ec41a513d83ce082a89dc61b0c9944e6463913791da1fea35bc139027a00a2359c6b70b9a1aca09dc13b026e00a289ac131025e00a21fac3d707e944ce35380a1096d44c602e822a98eb0efc0ea83f48347068c0ce879306f61ebc39fc85b123a24321f3c3cf07cd1ce639f85cf0e712e9e63a8351068a0d3c5d34c75a26231d41a38bbaa2630d241a98ba0a25f36c414b8fa8a25b364c77d82911db931f614b8dd4873f0e7c63e512b962e15fc588512983a2449e0998148a24b057c0b1849aa247114423584671ac107f60ef81fca24307a42eb82ed045937666ec8d99060e37b23e0c7c10f7609cc1c8511f8f821eec0b0838ea23b3ba41838fb8a2373fa43718fe6a23313b42748b0789de2c1a88bc05500b2070288ac35f0266051a889c041084536068899115005a00c46c05115a226333c01b8cbca22700bc01a8039197d444614782951db9) (ReplayFast.packedGroup 6 0x1ff2005c8630015209643188248fef218c3fb484d90c621323f2c8bf0fc922ae45f88aa8fd323b43f448eb91da23aa44fc8ed113d22264768888908723b442148af920222ba427c901109d22c648088b0910f240444348f59222243a45dc9111175224e488889290bb244442e483b922220ea469c91d11a51fb648e87ec9173247445c4899923a226242dc91d10b5214648e885091cb239447a488d91f6223245bc90b116d216648588589037242440d47db92121f6a451c90911451ee649087b891b324943dc48d7923e1ee246ac9230f71234e48d87b88b9323542e448d191a61722467c8d10b91206e46785c8903323642e4481591ae17220d2c81903491fbe40d81a48fdb20540d240538fda014a3f4c7ef00a5002e3f4800a8fcb1f9400547df8fbe002a3edc7db001520360e485c111862444406815302ea243c3c987ad1182247442d830906f30f441bc437b87a20dea289c4010a2548762019242a417073c2df51138806444a902c403243947c62db91f0a3bf07ac91251bb8c6646ea105c1e7041547460f391dea38307348e8407b8cfa01ea8dbc407236d467e38c91c0a33b101c8cf51798bf245e28b9c1ed22e5463e1e8918ea2af079c8ab50ed880e43b28c1c3fd230545862019160a31716d48ce515b87ba456a8a8c3d922a10b461ee82d085af0f7416b420383ce080a102c1e7040913562dc84d484fb07ac13e427f83d609fa8b6c4072225108620184208b3b16d42ce441f8806107a211c40308451076201841c893b101c24e4497880e125a24ac4070929133e2dc84ce899b16e426644d38b72134a19dc3db06750cfe1ed833e86830f6c1a045238812148a1c9c3d907250e361ec838c87170f641c5422b83d208aa113c1e9044d08b60f4822c850307ac14042f183da0bc217ac1ed05e914ae204852a8a4b1024292422583d20892223c405088d15e62db85788aef16dc2bb45758b6e15d219ec3db067931d61ec8c7485f307b417c42f383da0bca17bc1ed05ed0a0e0f58282889310142244445880a1112221c4050885126620384988937101c24d4529881214a22b8c5b70ae115ce2db857287e30f5c1f843f387ae0fca1f7c3d707dd16962da85a48b4316d42d0459f8b6a167a2d1c5b50b4544962039124a17f101485f4eaf86c63aba7cac60d24453e460f592048bcf179c910420983ce08227c3c5b722d939260f6918a8df307a437c4e2b9c560efc62686fb143e0d6c62082f31c870b8c7724e2b9c561ce4634871f1df938ae1ad83eb105f0f5c5118a1f02863b2c09881b9037a0b4c41782250456105c90d9135070609bc1e54cb18c061cda1fbc6d10ded052602a822881bf05241eb81d901be0fda42fc125026604d47218c4081bf052406f8e2b06b607641eb8ecb106a3bb46588a1f02863bd493281b9026231ac169822b0aba17542eb921b1de60e0c3d185971ded215662083d3143e4994635874d025a0ca442b88551196240440c885f034a0dec05d826105a70894115862d05a520be41a822b0c5211fa1f2cf871dd5052671583e518a60e541e783e310d2240442a83cd03a220bc8948149235a31040928e4398d61d34194482f879a20b60e8836d0266050a1f2c0df1dce38ac06f836d02660f6c1908b9f18a60e541e783e310d22404417824510de21c448c8a1d1d963bd41958ee507ca0a9c92a91ed1c4e0f241c9802f2392205e3c587ac87cb0db40998c53079e364c0a181d715d6038c8cc42e1902e069206fca1f041238ac62e882d0e724794308852d0e1e08141f2814701be0b82416ca1f041238ac62e83e507ae07641fb8c5d143e08241f2835b105a31a42aa918b01be0b848ab847f084a482a170c35b18820ef46268e3f1ed63d94170922e81bf0d6c62083d303b2287c06f482d943e08244168e431c923e5429e8f90905b287c10483e506b631041e981d901bf4994635874d025a0ca44288857123a232c405882d103248ec1e180df169948ee41a820922ae11fa06fc35b18820f4c1ca8a1f173e0ab41de923b189a2bac0a981c502ee069406f824487cb2e7c629814706da04cc1f2520b9a16482c7b58f871ee93bfe01d84129c8342f42094e2ba4b2390439c852d248e051c5cf8c5306da04cc92b8321079e3b4471583e3065621a477f890101f620bc1738245109600bc403c8bf100e047a934c6030cde49862eb87369c83390492c9260a4cf240441752619dce491c9305265826a050a459c8cb1165498e4808854a4c32e7c629836d06420cac198926124af0ecc92b5261879e28747918e2b07c63bfc4348901105e091401791c91e3945368a682e69f0f14ec7c3525f98de497636886f0a4b331749238c5324b2496e099836d028d49665cf8a1f04120f961f29257969a49560e88142a4a7075c07a43e5879e071c1d983e510d22404417824724a318dc241524b82c20622720ce411d953e1e019924e9c83287c104924718a639041d883b3073a2fc45a68c4d03a205840c482b1249539067c68f871c8200ec2a0924f8e5e104c43c88f6a49b03ec917524b9ef61e9c7be524983aa0fd2923c1d907e949168f088f6a487182c211524180ba11fa166c7d1059a070285fc05d0c6611227c7c0d501a200a2209c3fb082502e600a85d101713abe1ed875502660cf2747ce631fca05c46e747c182d21f02722ce450a62)) (q (ReplayFast.packedGroup 6 0x1e3c3c8878d033a053c0a885410e5e23cc43e881b0fb6124421784c6a54b48840ed92a389ae4a86631929f819e03d294ecbf1189a4a6e3c992998d4e4a5e8e685c0a34f469c0bb52958c5208a2949c60b08394a463068204a51f058c2d1528d833a1afc262528b80ce03aa944c633088d4a1e0aa92858f22164a941c863122d46c60e491b0a50307440c548e781861afc37288ef1142131c212847c848b1e4c8ea86c104c6239c8da885b048a0b120d1c7930f5e068c48691b5058949f60b687a10b45310621c84d3122b1f242bb419998de2e7c27683950d3a49fc2e091c1032e06540cc81c9039e2bac5a68c5307860efc8c88bf1189a31043c987af121a24548da885b11d649f48d0837b0dca307413086b9229d49fe46188c711ea23ac3d787b50dc949f605d80cd183a1b0413182c4a4f71ff44365279819a453a8d8d1c1236205da93bc0cd24b149d68cb83e6a4e744dc075525f9fea12b46e7524f810602da907c4ab1b8523c60bb91b10b8120be35f8427098d037e43788f08197032c62980df072a073c9074245833a0dea065c82f077e31343c981d101be2e7c1ca91ab06860d6c62080cb15d613d403381cd0b822314461926711ea091412587af041e18dc321869324be3072065c82f03a246ac1ad83bf0786032c1e1818723a23bda065cc41189a2fc45cf918901de307406580c904c6083c112827d1ec120be5a680df105e314c0e38395241f0f9c43688c9249d20be417920ea4e31704937c8c911dd49b6066926b84da4966368914ea4af1b6c8a7482f969a20bc6298395038e0d0c1f0886d1192493c06f482f969a037c417925698d31b24163482fa39208240e48343173e31a46948d3308c2119c2e0882f0495495e1f580df1dea15f49328c6aa49f13a42e05243918623d48d788c110b60e541de8c4d02a61e4c1bd81770f5e09840488693057131a60338c68a053391481451c9855a4742715c6050839203e89b880e87cb1e442c840df828e0f9441683e507860efc5f88c4d01be08148ab82030b961734306800d001e0a048e48e2b24ba31bc34f835b04563dea715cc1d0452098c7b040df87ca037c62e91c91c550f961f28146a39b1ebc721c8f511851bee89c80ea87cb037c3c6839506860f9462983cf07c6247c432886711ea1ebc3d686930dfa234c35c86e10dea31ba1f2c0df0df60d6c1f282091c86080c00882f506b6080c00682050b9608ac00785cd079631045a68b9f239a47b460e827f0726083c3d0923b8b5e3dda721cc410df60ef415682af189a0bcc1718dbd1f7612c47e343e586b631045a680df18ba2e7c715820f183a390c1de8bf107ca2bac04e80b51b250f961068b9f019a33cc1f2923584763be2721cc410df631341798e4281bf037c0a3522590722062911c607229548862778aeaa43f234c46052198fca205290ac6270c0219ba907c1d923551ffe07486e50ffe23c2904c6cf09a547762fd924e81bf037c629834306da04cc8ee46ef8d9e1bba8ffc4390aed47768ee8142a3c71b3c37b51dd83ae2bac150c4ef123d037e06f82a123932e7c1e18bf1077e47241029157040647442e6860d001e0a048ee51c9973e08341e18bf119e608ec77c83eb06b631041078c1d23520f9616a915b0db231bc337869f0c023bea150c0df07d60f942f591e3040a0a841068b9f06b64724620820f1839478e5cf835b1882083c60e85eb041a0fac679823b1df2050c0dc91e2a3f73bac2fd8efca3c70b548ad86d90cdd47768ee823b198234e41488d14a3bb374481c82911f4d0f965a680df041a2e7c1ad8c41041e30741f291cd87d64724150820522ae2fc48e8860d24ba46246378aeb0d3e02746e951c9859e46a60dc8142a33313bc2e043e5973e037c1ad8c41041e307410683eb1dea33cc11d81431df206e416a915b0db246a43378efd0c0a0f92634c0f115d5215647586e490a71b44168429b821e1c6417b40df87d60d0c62e839501be17ac14d8209040a452c15783c3077a00345a68c4d0f26054c1eb834323322bac0e2835b10aa3dec2fb8f6a905f2324418429b87d60d0c1ca882f07860efc5f88c4d0d4a0d6c1e883d702863b2c0dc813110be0b4c429826110760a6a417c3eb06b620bc39c8c690e523bf28ccc1c92331470e47a87b0a3331e4c0a99187122e20440bb809101e1461e3d685f50f5d1d261ec8748859b0f74166518583c6487a8b7c6090d590b4e0f482d2a2bb161491a514787b6483a867c3dd23fd431622f9214924b07948e449239c8a4312490c02f2385247e1e79198923b12a4867491b806647ea14cc295053124461ea9208921f0f7490c490b82664772484c1df23c5240614b91cc908f19f442348fb8fae1bd2476c1ad22b9232e1fe9146917f00e48b748bd83be4612438c03b230d0b960f282e483f3077c0fc43e9879e0fa2162c3d50589099e0f1826684d7078c135426983c609a2248c3ff092110ce1fe8432886f0ff421b432987a60ca210dc1e104350b1e1ea82c6864b0f4c192437787a20dda0ffc1df03fd07ee0ef81fa8403077c10042e983ca0ba21f1c3cf07c50f861e783e08a231004288443587fa10d2286c4010a19145620085148a1f100428747ef90e21fba437c87110dd1ffe43887fe834b232c0d248119196204244bc8cb112d228646588a090c7232c45e47fd9196) (ReplayFast.packedGroup 6 0x328a995c4f909c62c3a994c6db01b2134a993cee91b820a247cd532588f2096292bc12d24ad4a7e0e9929ea647073c1f341f58f2e07d2581c4d709de13a4581532189de13b458d51d9839647648da886507d14b4e0e2809f25a5469e0e287fd1022469a98fc09f038a13bc98d531d81860714272931b8b824c6689c80e88fff07343ff422181aa088416a53178a2e15d2982d30502ce0bc298ac04d04354af636d92bca6270b3c988c1b906814c16724930505e54c3e3468280a61b0724985c4ed0b814c263c887aea60f0c1c69d53058e2e16828b9c7c322e60cf244fc89f118d4c0e16d918ea60304fc2bb52ff8b7e4ba672187ac8347098c0d1459f8812101c2cf52bd81b20b5292bc74d064d48862688f911839227695e889c99131e4c3c88c88867f0d648d587bd0f7e0cfa90eca1d02ed28860a98793144205da42ac69f09f2470495888c70f6a2152637c26f229d0cfe10e82d503720cfa629c20f068e3d9a217c3bd085d307606c9256829f044c0a74bf180824872575c3d925d120ae84b8e830a8241ba0a8ce430b7d03264158151019120ae4158aea969b46bc0bb482b89de03260648fdf169a2fc441583b118a520ae5a68bf1019220ac97a8c1d18dd2d365a69221105542b68568fee8e7717342ee873aa5fb184410252cd8406081400785cd04fd2d365a681c9105603247ef83b318a64bd49668c6ea5f710f42694d119ade340411a8d10831f07440c748bb9176230a96ac3e702ee2044436485f818603a2415c0c910be314c4158bf107623f7a631d1b108251ffe35f80c30ffd313680e82951de120ae42f8aeb18c6313405380ad012207344159018989b314c0648fdf073a31340b080c9259307440c44c63969a217c62980c907663f7a42fcaeb01924b249738c6f10be2fc460ec69f0d66407242fc0c925ce31bc0e692d5183a10bc62691c1118e23ac34e901d0dca1afc63184d10d06217a964d2c901924b3c63752c9a5922baa217d2a304da0fd40d381ab085d4be63e28db4a5934b245a652f78c0e19ca97ac7d7239d057e13080cb82a6032a0aec15d02be00a2966c5c11186231c47a88eb03b603241fa87bf0d3a1b943da86bf0d821ebc6318c1d074e0eec06792cca5e704d42bb40cb874e032a978c8bb1135490e0e891ed0311288e31b847e943f0e74921482b9446287c0be81830b82231c89b80e9259602ec0618c1d18c60f742dc882aa5df1d5c3e852ed890e4bae36484c4a5d31e6c1c787138e261f42973c1d525cb1f5c1fa42c58d920b12971c1d103194b8632692df8fc2207a42fc3d101b21b6c16a83dd01921a743c991c1256223141ce926318a648041b2834303aa08342dc835b10be20d40e0912509a94b7643688c90b854b6e7fa84a720194b663cf8390a5af145c2d087c30ae94b5696a809125a71a7496952d58192470446392d511d647545f852d58d82230446391b511d6476437282610d260aea969c0c10d821ffa968c3b307cd4b3e3eb9246a55b07142e083a725594b365f88db518994b2e06080e8a593470446388eb226e230c8d7809f0d3a07148d380e90dca0eec1d380bb01821ae45f88c4d1b6a3072951c26d0f761efc1c881b31b69468e46388eb226e23048da80c10d82468c488823b01d510be6da87c50721032e3c9837a81930324065842f03a64a8a910c0ab01e145262db9148885f488421752c78fae1bda962c3e725871ebc960c8f510cd4afe0e580a1248510be2178aeaa53b098c1bd442fa53a314c0e6842ea53b0734065839507860efc94e52b781564ada95ec8b10acd4aee8f6928081930e540648c5324eb073c93a40c981924ae61b28146a56f033407752b58a2e47c2958d1cd23814a9e020841ea5430d0c0a3527f859e0b5436a8280a363209443d51a98f2e121c2c9414186860502635c0c7098d032e5a680c901962fc41e68c6b18de46663eb8b9e98db1e842d24b9f83b22e7a635c39518ba2bac0ed8c6b09c64a82635c3950d3e072493f414f829e05d262ec1c909f202748e091b1118e067489b80e8819703249538c6f2332032c2748c5d0cd246a437940cb969a07249538c6f23324ac41e4926d183a314c06483950b82233443783e1068631b462e8c6b01954ace35585e898db19a437982af04bd31ae5a681c90b82230444c86c9018e13142638485090e109c6368c6b0f4205b42d285a30a2e16ca958c0c90fae076c5cf5199a54e31bc5a681c9072a2bac8cc8c53079213bc04f85c124a6233460e886f0da20f846da8343035606e40a052af8e9a04b42b3519983920e541de8c4d23324ab60a981c9118646bc04f8176a54f4a9c5a640ef83ae03ba955c4f924e94aa6099833ca54f07241ca84ed0d3a49fe93f85c0a54b173c17a52538182490e1f3927b01d146a615980f09b6b09b48a740df81be1b925cfc365235528863d78a1d902624620ccc2971b6903260cc80c918a61e360e7842f872a49d20fac15b0b2507ce14182b8833305449104179835646a20a8c4d70197318c067925281934a940659019077e31343c983c317e207541ca818701922bac079c1cd253103266268bf1231203cc60e80c904c609f47d040cb943a28841ca92a5169a07242e081990fae032c0f7924317e22e7c0fa81f30392170446188f5112646bc460889901461a9c94c84b902ee05e425b87b10f6a))) (q (q (ReplayFast.packedGroup 6 0x111c24d8d9494e336bc195933691c7117c02784a911c6126c24c858b0976144c44088ca91c73c3c1958ed28fd7172c2f58ccd0dfe03f42e785cd0802366418d831505ea0bdc3f58885115a238c28885130ab6162c223849b1b2a186422f804f086a192c538848710321a5c7a04d959e7612a479a47eb86de0c8441c87eb1b2a36bc1958f151e1a369c1be8ede9b5f0dbc76c8da71da20df47644da78cf60a447104da58a22156c2238f369b3303f49fd85eb199a1bfc07e85cd1b2f4e4c6c58d918dfe03f4289858b09363d4c2548f3c999b03f418e824126e91fce37f80fd08021fcc6c88d97048207fc40e882311464784289892122e2162c0b78ccc9b2f100437f8d911b2e36626d0c32b0455366637f80fd115a14442ad84471b36117c62b4d9788021bfc6c880fd101224846d04d958c364c526c8c31d06360c5417a82f71b4a36646cb832106560df46c78d9103c2186c11d804d0cf6481a3f9c7f306120c746ca47f38fe609046c947f38dfe03f408f88011006459445187f31042144445e855b088e4fa46cd4ccd8b62386a413c5cf0bd600ac00888271b4e33341208daf26fe376a6d7c0fd1b4e09049cf8ddf1c4a4dd4120831705ea0bdc6f6832106560df46d78dbb0c360134145821b281e07f2413c0fd0b9e17ac0158011080238747af8d7f03be09049cf90651c46417c71c831705ea0bdc84f832106560df47cc8fb50c36013403b821b104e1f7a71cd3751ebd388e120802b26fd387670e8d71895e35c270ec0fd0bd600ac2578e1d052e09040fe882323c21fd487c847300e6027c08d4e1d895e3d2a701c32b05e935f622f88ca9993173c2e5802b002200346be8cc9221603f401586ff22123d4470e81df052e0c7470188bf0a26208c2c591e122e205bc2d891029c070c746c5d3fd115935f67618ec51c7233a46c58d7d0ab6111c74d855d1d7135f675c8d7d088e326c22e8e9a9afb1bfc27d8f871c0645e440e88a30a2204146be4e03860e35f617a8e72999313ec66484470ab63e1c7118e031afa443a711cd7d1c45380e07e8d7d1eba380c783d16322f1380e18282f520b935f607e86ff0a2222b4404811f06120c7417a8f06999333247018f3921c6439414b8908999303f42ae941708ba35ec6be8d0719921bfc0ef82970a224e9c45f54178aba13ec64d9415826a15caa09c5330a623b12879c75f21e5504601e8200a81f209c40f4215803e02ca109c1e10426085490c52d5838e4b52a06c0fb22c5502e08287070a255026304873ca80f1a0c35a5405873a2f92a01c6092705241e4378906a803213440c53ff8d260ada9fec809023d4fee40388f6943f072c50f53f98fd621ea9fbc01701654fd6008801f01614fce00f82f0a7e3013403753ef8bba0bca9f6c29703f94fae2388619009e192c03684e708694fa622f93c4a7cf01b4908864aa7cb46049ad53e38e1a485a9eec3d907ba4f729f0d1bf08254f7e18981fea7bb0afc15a86850505220e44188148cfb19f4912807aa7b7090c01993baa7b3175435a53d78baa1ab29eac5dd0d594f4e34190eca7a3182439a524d8a8249329e7c76701914f3601c823d269d4f2e2ee8736a7931a6440d53c798c607fa9e2c04f00dd4f0e17982f10bae4f0600c822ca77f020414153af809e4eba9d2c04f27494ef6347808d05054eee43d87f700dd4ee69d38510a76f00c418388bca76b4ebc0fe53b38cf6206a922c0fb06124eac9228920a75717bc18493aaa7631444440c8a911014b862f992e111794ebe8c0806ea75b17bc3b290c4a6ff03ec182937ea7571c049c94121903a208c3ed91e1012e04829d4c81d0fba232a9d3c8ab10454e963f8806ea7471f9441153a18c660174116539f80720c449bf539d8cca1e029cdc68323394e6600b80b0a72f318c10053958b2a46729c9c7650a7e1cba9c7c60f271d4e463868734a71f1534889538d8d061ab29c5c60522254e2608f92450e5d4e1e38782f2a70b1834158820aa7071c3439e5381968a0e745a1537f823e459c45e537d88be18640278436a6f700e49ba53798c4e111a9bbc707020a14429bad16303fd4dce100872f11ca20829b8c7010e5d4dbe5cb834b18a14db60dd81ad02854dae36086e4a6d30eb41f0536787a21e4c4694c7998f2313c1ce8c4498f30e841d68c78a6cb0e74096874d05b60d1419383e110a221929b1cb47074e31128d8d1b103f94d860f581e905a14d7e3e986670de11c4e38b8712a6bb1e4c3d74c6f80523e3c637535b807207e29acc60f22c14d5e8a782d504e2087c2f4476d8e8a16043b652eb818e4baa9aac7bd0f921bc29a9c8c910c617040ca8592a5d31e440e485c107724ba29a8c1d907dd4d3e037934da30207fa9a5c16d0f42168293dd27b07d14d260a9879306f14d1e3ae8340a68b121c26b90eaa6870f0c1fa485f839a139442f5341839a13d42e1533f8e9a04b4194533986ce4ce293fc2d524fe1efc63a533d8bfe104a99dce430f614ce63ea91aa94430e9c51053379a4a3f4c1208ee68d6f1adc2bb53358146374a8aec72522b94cce34f87b0a1e704fc2bc50b18f224a5a6fcc7450ee124766fc891d216212c4879410d821a04240e053318a2e15c2997cdf90d3a24748794b0f89de135c587532d8f224b12995c3d902c2070297dc0d70d9e4bea651c16107212c6e9958b1b09ca) (ReplayFast.packedGroup 6 0x3164688cec80a7100445187db0a26144409580c5043210c48c7885d00a51d0e2e482d9001a0044015804300da14b420b8cad0d1e1a0c33a86ff0802077c2fe87e9109a03f4081881d104232ac6758cd31066206c47282970f4e2404710872f0d8e1e4c3a188d710ba0de22e4c5c90fd2041407e8cd68fd314b42fe800d002200ac021806d082e32b437f86830d1e21340ef86750802207440d88a30baa144c288855b0f22111c45487e91a32157468d47e98e96077c03b89010fb60f54363812b018a086421887e90f7122a66908d6700ee10c43ed484da2f208041448d208b930034008802b008601b42968417195a1a3c34185d50cea1bfc2008ccf1a1233c467a80fd0bea0a440f1807711a209a41608d0319ce144445688a9109a002c2e482e704320c841168cee99cf156c2ae8ce691a3175433a8401106e44fc45587e511a214442ad843119cd32b66568d1d9a3a0c1c1848cce9a3b335c18e8cf4995b1a3c34185dd0baa1bfc20082f705ea0dbc1ec8cad199e342467880fd062a078c03b8da719ee20dc19588ab0fca33bc28880510ab6339e2238cfc995b1a3c34586870d06175433a81df063a17f41898cad19d6334c66c82971b4e0cac419913f19a2207446881fd0c3608bc6738ce899db38841b782f699cf47143394ce58c4e11123f9c2930fe533368b49178999712ec25e844519f933262238cde8837106c66a478986fa0a0220dc41b1a76010c3c48cf2998b0c6c0b891708f1301b401581df063a1e24662917122ca208445f828505121ad43428d1c998b1e24036804119ce32fc68e8cc38512242265fc68505521ad23c4c31d03be14e407e802b0f1222fc65f80a322e132fe37f88011146144c2c585a88f130c7429c86ff01fa1e22490c5d704551fce18b817122d208022d8c68309311436142919a883701b420e80430056143423c841b01fa1bfc29c85b103be0c743f98d771ace157449085108fe70c7429c80fd1e0d1436015841b0a1a1fca65ec69d0c8d1fce02185b19a1212bc680450d8a721bfc07e831d0a1a35ec8bc881d1046228c8f0851322e2162c0b785b11af114362868d388f13207441188a323c2144c3c491708fd7175411446398d1e126a286c5fd063a14e43f9441b9ae235fa0f2d2df03f901b602080430c1e182c20c841b0c0a0794006800f002200ac03685390a6640c2036c06d28263ae2036c06d19da14c4672406d8b9e17342f585cb0a1a1fac0368639095e3ab241cc5a902c616ca413c5a90b66207e0b185a48c7314c42578ea680db3b1c71d8ea30dfe090431c849b09322074411858b09761f7445187f5199a3a74223855b1d56145423880e3000e01b23f5c4a91d8e14c475d46398482207c9db8e748a1b36342988d8883cb00ac008800f001a332431c87eb1b06173c2e685eb0b9610040f28ec71c761bfc0ef82410a1a3a7422f804f104e1fc440e806d014207f2413c6190fba206c666848909761264751450d84821bfc223855b104e39d440f850d103a3a8c45188390935209e12086ff020a4ee49db450d8482077c37f8401103e207441088a311ca1434245881b0c36391c413831305ea0cac73e48278e5e1d9475d481f83fa0a4c1448e871c9e1a5e1be82f683cb173c2e685eb0b9612bc0f28e33095e3ab4120829703fa207c3f0881d03be100437f882709521a5c27d8e99088e29c67c382f4904f1bfc120829703fa207445187dd093612642c584bb0a261434003855b088e35f472c41e58bd6079440e882704824fb2413c4af1c6507962e685cb0802228c4138e3d1c521bfc0f28105281614442c5855b0936111c7188e2f00f2013c3ed4827914617344138e77281612a42c5849b1d49209e2f584af0b9a209c479c3071cd91a5e30c845f10361a5c32548278dfe0a5c12081fd104223943978765104e39c241cc58b0a19209e451940b0952162c24d8e9e8fd7173c2e6840119d6333c6768cbd0dfe1fac8bc881d1066228c3d38cdb104e335ca05858b093612a4670482785ee0dbc1be8da719a51fae0ef85cf0bd60c1c18c831319ae336c66c82f505ee0cac1b7837d19a2334c30d867b244a369a31cc5cf0b9a17ac2e5802b0022003c00680fd104e1bfc3f586391a1232fc3d38cf914e222b4451883911e6330c1848cf505ee0dbc1be8da719e1330e37f93931a0529c6289858b0936238e2548cfe8c731bfc07e840103be0c744718ccb0c721444289855b0b16111c24d8cc3198a186433c85c9198e45948be91708c730c740ef88ad1152228c41288f3117a22fc39786390d361722471c31d03be238c490c8ad101220948b880a3117d238e47186ff01fa14442ad84471ace15746bb48e3863a1fce37f80fd22f22074411882111464784472851322e24e4c2c5816f0b6235ca3f5c6ff01fa173c2e685eb0b961fcc3f588e3063a09040ff881d1046228c8f08513124245c42c5816f093616c488284a921e1238e37f80fd0b9a17ac2e5840111c636440f2830914e24784455892122e2369402780970fc936462578f02999b186422f804f086929c647b86ff272645dc40088a31b21238e37f80fd1e120c2447188f71b2d238e07e91e112423d4a3f5c5eb0b9633343f5822f048608ec4718f151b423b62471c6ff01fa173c2e685cb0f4e4a9417b823b0486238c538883711561444289855b0b16)) (q (ReplayFast.packedGroup 6 0x458e905919507c5453696e83e2a243076c8d5510f803e02ba885c187016944263df87c90f01440e2c390f19992170a79fc7470ee53cb679684a51e7d30262728c08a1cb48cc2e150e38d3a2ffa86ec0cd059d42ee1d68beea14f0eb41d08bf6a14b03340e980f4a147020405950658d4e2df282fc03b0a821c048ee505d861249327dac3bb16413e6607d8d889ebb2c741d98b7285f3173c2e5832b1b42006417c467d87fe19f2637d36118dd3d468fe93569e830a448c24f3d80724dfa79ac31127991ffe27387fe9e2b13c49694245874a0912787c1cb24a520361d0880c924b0c244924e998a763a626ccc1cd1b3134262f98d089aff00dc9f64d218be235fa662c3091a4100d601a8cc49e1b031c9764f0982b646a2783c1cb259531761dd8c5c905f137c4174edf839a4aaa76cc3d523413b4e3eb91aa99af00c466b4ec7874e4d22762c1c725a13b0e0e485c092370fec48d484783c6211a45fc1df117d3aee06792089d7307b40f58eab878e3a961e6816107253a8e30991e89d3f19ec1344e9d88d214f42094e998bf611a42094e7d8b2a126a73ac75f260139ce31186250fa1393e30291609c8f07549a142198b0a086270ec5a71c3938ee3a3832684bb0954303825c9c7309b43c44e31810201f48a74e238b82227c2634e1d8a2e3872710c69d26764c3270ec1630b41386e2ec85d10cd937b66f6846508b242926f6cd61089a35626efc1b10352062a6b2c62b0889356e02b81c08987030c27284c29aaf405c69980e31b9935566aa8d571bda117c6ef4d579aaa35946ab84571ab535566aa8ded1c36377a6aacd651aa9386e6f684712145377e6ef90ba9bdb11946f64d3d81f634f2479c8f3060a0c7482b48f391e63ab26f6c46b08a643726efc47108b2429a6b2cd651ade11446af4d6588c611346b24ddba436445c1154dbb8e260bda6d7c57f1bf1369683884a521051b4e36985e89b33030427c93192381365e040828088631f542184d9582aa36326c8c1cd09ca17026c6c1c902ed362e466886f2325362638082e69aff114477f4d7d914614426bdc55d26ed35e607d8305245d35ce2bf8bc89ae31c342954d518e1e380a69fc70f0e6d34f601c916903fd30f69b78c3c9a4303ec380914d2755347e0ef88bf2396211a68ec60f2225346e18a93ce9a3303f4299811e9a2f09341044d09848207fa682c039023d33fe2ee85cf0d6933d601e93c699e3020413f48858fee2212676c04d269d33ae19582f299cf182c8b04ce183c617b49d9469585ea0e4a323c6950c8d204e40988d899b70cac1124cd98c26481266bc5f322f5334e2f981fc99a311ac9ed4ccf8d0a0a02285c7db0a16206a666d26f0dc9332e1b8807a8a1f17fca0844338fba228c288850f0b8e121c2194cc9a4661dca105c2ad0415330e2e593d8995b17742954cab86de0f22480c08d0d1e127247cc70f05ed082e308820a91c7031c16248b7916e21d246fc1bd035e050a46bc4f92382234693786e6915b073c3c883ad26d222a696087ac914f239446f488d8812467a426c2af25211fce18e81fe8fd31a0c24a47898f4205b41c84743856602d234bd2db1b9d10c60ec83692355095e0f481e704ad106e02e928884331c943fd92330ee1085e3e9878680ef03ec3808309023e471c174405380a601da090c32b22420bd208dc5ef272501de0218cf280a734ec20d807719aa014c18e852d00563c1a029cd3b19aa242408d802b00ee34ec2fe841b0a5a33543f9831d00a601b40078285024217f441186b5109a1e246a841218a5a201a08dc02b00ee34ec20d8cd500a601b40078909050a0a5c14485fd0a5a1fcc18e86ff100e208c425811b0d6a0ba4426836f0501046e69e8d3f197e345a062c6710ce61b3c8e240978c523682029c05300ef03f466a4053883634ec10c85dd0cea1bfc20b852d008600ac008800d0802014c6678ce103be17f403c8097103a01dc68e831906260bdc17a8cdb19b20dbc1be832b19a633441448e2103fa19f441b82170fc9025e2ea86750802228c40d87db0a22156c2188cc880ef45e41008ceb05121a146694053883634ec2ea86ff0a5a00ac029830900ee362c04b40779a76106c02983090a5a00ac7838d3b12120a2469c86851a29014e08d80c50bfa0c74021805300ee175433a86ff082e14b4036802b080222b447c88190a221cbc3b186970c3210c409088bf03fe0a2411786731af61a1468f4697882e00342ea855b088e359c3428cc31a31046e01580c50a5a0c749fe40c5808608642ea86ff082e00ac0068cff00f2025c45688a710122234682852d018a162c08d85c982de16ba062c5d50cea12446658d00812f105c2968043001a14446738d0280ef077c0f18d090d0a33c2029c2190086014c0ef88e280a717d433a86ff0802014c03b881a80a7014c3d385dd0086004440e809719e233d434b8cf8812f0a5c45f4077805608642ea86ff082e14b4021800d0802228c288855b088e01dc3ed843119fa0c74783407780f233fc18e80971999014e01585f50f4e19d437f852d0802078c148807700a6206a03bc29100ee078c01585f50bba19d437f84170a5a010c008800d103a22fc0628cf480a701dc0f188331c42014c13442198bba19d437f84170a5a010c0158011001a1a0c34785c90e86333c6848cf101fa17d414881e300ee) (ReplayFast.packedGroup 6 0x11bc2308d28a91f34bc2348fee8993132480b548da03a0a2c7d0548b9a6640b411d8f7488c7118c697901b08d63fba231d48b08c611c4694548b9a6e11947fb5489893e3bbaa3bcd331dea0904816542d873651da7c9cbc50afe2f0276ac587285934466888f930476090476a4f939e8e08cc7c944c99a6611947f942078992081aa43c03b0a824772a42c04f009a3db2a26c7192899520e2fc81fea90317dc86a54799de20a5c6e45111a22251e2a3fcd3708d23fdaa3ec4a109563fb2a3dcf9d05163baa888d1111f520a1c77d54799f363fa41458ee8991f13b4647547782a64b52a3ac013004202da468c5c30c7e2342a39c7c90c5604f4a2054719d6214d4748526f8b7649bc37447679f9e40b43b39030858f46d41634c8f89d2323aa37c1cf0b8646549915083a106127c838546d880a100c23f546b880a100c23e5469821e1552a33c26d02c20f041c854658f2205542c85463a62e16ba28ec1670a392d561ce83b316a9518628d85b2a7f70eb48e193faa777182469f50e5a73e4eea3efc7e10fbd36be2bf90e51b5d023e0d881b9011e44d23e7c7cf0f9a1a2414190df010a070271dce3b03360de2478c1cd11e14a0e392858525fd448e2bf91229e130e74784928326b9517e26b8958a3372b8426e8ade91e3027c4784907920e466aa2ec1eb03ce0ad2578c3b915b9086e028821a82bf216c0af4aa195422a8c1d38af0a837506c0654d4ba0de352aa2dc25f06620962550c39d07662a82a2cc3171d59515e33f86aca8ab073c2e1545391ea1ea2a28c4ed15fd039607285c0a1e31d142bf90f0a89f10e473a544d821e14a2a25c1cd09ea440aa24c3ad07662a7aa23c013004202c2a22c43d00bd510e1d08b52a73300349cc528989ae13a453752538cc21aac37950f78f9e1f340839288a1bf022492950d98c56112284ac69d2161147628e85a49aeb1a7494b4d6b8e1e0bd2067c0cf099d14762d1851d0b6535866b58d7508e2115c6b04d759aea116486f4d6b9ad6436422f90f6a0e716cc2d785470b4941be837846708e63512837d07308d2353a6a5d09520de11ac6a552538d120a0a6f6cded24a635aaa20c62b08851ade9dc86b6a87f282c3938a6c81eb06a407a54258e1e5092a1ec1eb03ce0ae253eca7d0b0e15fc53a4a7d952615f453e543b85760e3c1414c3f8e8a30faa15c7cf0f8a1f343df942aa8731a1c24c498994ae26241d58a0ca3cb1c3c8f2543780fe01f40e0543589de135c55b543389ba2adaa18c057088950be16d9256a85b15f45e9542ba43608b2a14c2f70681509e2a885590e1a1cdaa12c8ed0aa9508e36586b4a843135c52d541f83660e4aa0ec1eb03da298c8d48a3aa8371cfc9ae4a1d8f22055450e53498e4e4d22a0cc34304a94c4e0f581e903da4c4aa0bc20f267d504e3df87c92739503e26e8427281e170aa08c6230ce1503e44f8c6aa81713d49a653fd83d20962263c0c709ba131a9fdc1c707560f829fcc1e903ce09529f6c1cd09ca170a36ec5d70bba1b7250ec175143a480a596cb2d16560e6c5f14b2d87560e5c59640f5837203d29edc6690de52fa626b8be8a7b314642ba53cf8d1233c29a4d3490b7d3ace311866e8da71b5c3694e959d6614bc74a53cd802a008c05b53c787722cba9ddd3b90bd104f62ba8571027a11129dcc409080a15c209fc13f06823e1c476c1ed08121c642f4433f86b20cfc10e88ec93c727844f185e8a76f0d445b753b386363d529d5c5870afa304a79ccf3908a63cba9d3c1eb03d243729cfc51923e14e4e2f485191f0d4dfe1af822ca6eb036c0e0534f8e4e4d3a9b7c1c915454d5e09a92548a8b1cb408b8544a6a7182c241534fa69216ea9a6cac909ba2b1a9a4c8c5118623fc47a87710f66480a9a1c08504fd4bc678492f11e19131e09684c6a6771eb450e8174a62b4c5461a93378e5a032298cc7270e4a2e5a98ac7270e4a306a986c4d71c454c063c9837682a305449ae52ed890e1e4448bd30926a6245a263c4270e9a131a8b1c3ad22c54b7e20684b8a5b7027c59852d3827e0d0291ec72724794b460968564a47b3b0c1dc933a9e0748f42e048f389f2138c564489d91e63d2c71983091e05131e44e84c6a5570ecc8b152a58b0e43da8cbc1b10681382e8cb83e29ab3382c6ac4f2588d6117c7924069a69a01a2944c10b0381470e8e18866a4a7436422990b6a49b05b40b28528a2b345640fe51698f7e2e7a8acd1691039039689c80e4a1c3058417a838ea197456499f437f82160dfa6bbc1c71acf0ecc1f04d5d82aa4874984444fa19635dc6b3844f1ab9432e87090a908ba432a870c45308d24382920c4311675489645c8f08a40f00e40fe4813902636328ded0bf237a0b3a06ac44501aa0b3a630cc6109ca2ba2902c4e3156d471e02c822a9e53020c0594d039a063ca4237846119f53ca679484691a01340e6818f4308ca3caa8d4c16d07253cb67968f56a3430174114517b80b245ea586c4d71619448e1f089070ee535666ba91231ab10dfe1bf82f6a33f1efc3e48786a3371c9c3b8518f8df207028c2d24104553b361848ecca2fb4fe4690517b866208aa79bcf3722f633ec2278cfca2f711742348f24a29b073c8a6517990d2498c99f4f379a063cac2298f3692072ddc8bc8b7491131dcc4448902a2f3109c5bc5177809a4eea8b4c833108d)))) (q (q (q (ReplayFast.packedGroup 6 0x13bc47854bb86123bf214fc0a30d4e0a7a7b3c5cb0bae1cf2712c3a11c75349611882331a49342e6858f669c2b52ec7128dfd09563852793cef11e4e364aa9dcffb1baa12b480f4f27894612b479355398d06126aa9bc5e10ba61ad2a9ad52b28793866297853b1c3146e630095310d5937de8dc84af095637da960d2c107c554ce34e86a7182954c62ea85cd0cdd54be2ec85d10cdd54b62ed85d30cdd54ae2f085d30d5954a62ef85d10d59549e2ea85cd0cd90b5e0f582d68f0f199c3e983610f0d5496302862708f219caa91d2370de13a5674a853d0a66430aa75c04329d53b3e0f08ecea6fb15749be552181fa14e4a8fc6ff0a255476305938caa3701040585519906609a271dc34905b61e4c3938e3b121a1eb271dc85110b638ea8cad4a5232a0fa2a8bc7530ae1545639987310bd1544e1ee86d90fa1544691b86f6a9fb189c221521d813e48720b5c16b29f9543e1e192e4aa1b177439e521da43a1eb21f3d2c107cd5036a7c85e90926168a9add35b00725032a84c16d18da149ca84550b82da54263d0838eaa0f0da41f851ff8ea647faa82c70d23e1540e307841ca9db101c30494ecaa03199437b54ff82f2222aa7ec167005153ee64f85e8a947528c2f44c6d82da31b2a7cc7990f3a17a2a7bc6cf111553d6045849a8eaf18943ab85e8a9e70104a78c083016153be01f914aa9db1a0c2f453df847e4f7aa75c613084153a603e808311154fc601793f0a9cf1d4c8f84cd1809a33428a1c043228553968ab94e384a6051a705c1cf1c154f5630493d523b553861ed87550fa14ace35492b2a9bf1b4409154dd8d0a1ad231cc08d0c71341e02e8d06a5b7197432985e8842b004410a5117802600840594f39a22e08b2792c0a125b533ee67d8f251e71341e319844499fb472c1004cfb9a0e33ec2288cfca9b72f9ca6cc727180d15de3ad8576a61f0e0c98740d18da2456c06882d0a9af17542e68672a9ab1c4c179533784560ccc3e84c9da66e315c3938c9ca6e717f49b954d3a66e2a343938a10a31f463c8ad53378e4a4cdaa68c2a70169533e38a87110fa115e63ab87d10e2a15e2a66c2b32215532e2a3929281a30344140543199ca189ca18805d22b553261299156a98f18a4115473f8f26032c39f87aca98b129480954c38e161c243e854c1894e3752a5fc251247152f63be8738a97740f4a5cc4b11ff552de0e283bb013a05daa5ac6110e794a2e0e583b107cd13860e584e1251552ce3e9917e98d3031c63454b18d92083c48854af8c0219b2a56c7510e9e17a2a55c425265103ae0e580eaa9530d8c8a340eba4f603aa16ec2dd064d529e0488188a94b073427c85c2a947008424d456d8ada016c22345218ea615da039c5210b4901c6039800100e151fea3f847308ce34a2a40c62f0fa1510620d82d50db6510291ac63f17390b5e0f482d6a2cf072c7894d718ab235c42a8512986be44a2874c1cb07cd07fe01c81ff0233459c08c4bfd8e1a148a5fcc6c111a50e7e1cf8bfd17d60e5c5fc4bfd87520e64624439f97fa0e7c6284f8ba1d248d47c55405a80a2f9c1d68bfaa80b0edc1d88c4ea7b3175ca1853a39fea40dc2a08e62a73f172c2ea86ae80af111c02b888aa72f50145f144958d161252468c4f311a14b763dd87c30f0149c688d8fdea343073c8c9858725b946063e287bb0de944be099834081bf037c1f141238cce04763e986f68007048c001811ca25b18042ea8681238a19ba0fcd3a303f13ece30586ac9be710146f94c7b96b20e9c63d4fa78a82318a7c9cdd105123e9a74ec02f1d3917de2ff85f69dab1a4ca404e998eae4f62635c6c918d5384e0198e989a1300c46844d7f8bf235fa64fc757273d239e31991a08a171004285480789ce239a2dcc0fd100d03162dc80c49937326c709857b193d37ee76a8f929be718ac2f44df19be637ec25584af094237c23b5c7670ed21dac81d4f49a25a3d6c89782891ba5384e2c28c9a8c47188c3028670993732742bf8c9a833306647d98e1305123d22874cf8b1c1b14ec29e8e689bf737ec25184ad216537ee6fd849f1c193ad62768bc29c23384487484a7216d39167788c631fdd248e4918e450a7a14bc75a4ec98c021ac26c7cd8f051a3b22880c03d272d3ece0cc8fb2999b33342dd462d8c5a089a372d2710dc936762a38cd88333367414581989b3b36741488ee09f0b247c5fd4f5ba25a0a2c8974f4fa07234e41208efa9e27037c1f34ed78a664402758c53f0a623ac26d4c293050e36a2767c0512431318e28785ff007a318a6a1ce451eaa248c722852f1e9d342e11e8d0a9a27075c0a14d0d81fa14dc9174cf7806201ac8c0820099df17f481e42399d9e34346838cef047233da686cd0d047e08c46894d0d9a1a350a767cecf048608dc11e8ed69d9f3d6c767823b1e253d6e12082331f0917de2fb85f11eb5434e2f985f90bfe434aa50c62d0451527e81e85411ccd343611a8d0ca93b08d497051fba3f617f42ff8ffaa9373beca4cceef09423bc2a4bcfa3051640ba91ad0310a8239827c5cffb1fe614fc72b4d0f9e4234dc6878cf29e433c8491a8eca9e4309041198f789a1f090411a8d0a99f33c846a78cf9046a343a790cf8b1e4208ec7684f8b846609047c554959a7233cc1458d14a92734cc7ba949184663bd2a47c4611bd913262648461a91e) (ReplayFast.packedGroup 6 0x12fe2e880230bbe005405986b5221906f6a878403080e54a427790fb21721294875415781ca008c00a80b102ad06be1d3941a82af44340de86930ba2177c35a9529085e13bc0d78395055212fc92c81b30b3e055a0d7c7d70da210bc1ee85e3003a177c2ec92e52a7e069c0d581af0b3e456c3d19336897f07142778429216223c4526814d0b3d10a63c991c2837b44348cc952882af25e44c08995039a55c2072c9512b26296c26d85e30ba2100c20284070812073434b815714ca31b451e80e50f26170446191af11ea06f425f842914da14d44c385a714ba1cd439287a9094a42aa29ac09f02ed10a6072959314b606f425f895109b6201c20284290cca199c52b89b900ce357a214c8072b26296c4a884db039a170446188f50812101c0ab8a6518da14d451e41bd92a2564c52d84db039a170446188f511821024203815714ca31b451e88070186388c9b381bd14da10a4530842714ae199429ac7d30a6a1a4c92e45358f261ebc261c3a1141510a63a093b8837b1014acb40e592a2564c52d84db0d2e030c0e68895037a12dc34984b502ae299440385c101ca23044618899235e130c26284530f6e295c204840718da28f40bb89870b4e207c52e87bb24ba18dc332915d14d906f6ac98a5b12a2136c0e68697112a055c5328403080e102404f89870b4e207c52e878b0b82230c47a81bd09623fb20dec407081212cc3d4853521cd055e34b8951039a564c52d84db018624bc1fc858b090e06f43498895096e12cc04a809b0b5217043c8852d1182230caa18899117223d40ab84c3098a16343d4861d0d861bfc2fd881510f21f942148412912b22548c7c8c70b8106f620184071be21a5c4a881cd2b26296c26d880707ba008c00a80b30162060c0be922524ba050c0a381bd0372463a34bd59314b6008c00a84070d2e02c488f934514c9519e2bf958d14c14896ac98a5b0f761704a3388c1244a28f234bc403080e1a5aacdc4090b0e15f453694e714c14cee08b872d267551b65328a0b07723652417c66b28d9201e4a8959314b629a42738403080e20bc4038693215920be4a881cd0d7e295c4178a6d11a3161c468482f92a2295c417958f14c156661d3935cab2f1d043a292f314c1564e36d9592ab2b28f43c88c6d14c9564e202840701b21352ac8c5e30ba21cf2ac7c7532771563620284092829562e36784cca23f058c2cf418f831e263a886c403080e24720c7c18f0366058c5448405080e133c9a28a7ea137447c924418f9422063c2f185d10e7a426c1d68a5d03aa4b94a948a8b2a0e1a74a69910ca137178c2e8873d0b3e2a242018407213a534cac58da59b4a426aac5c7910d264e143d78f1f12320c4c43783e32a0e2972a91c5cb0bae194ca915589a54e062a893c363224d561e276869d0dc9561641a92bc828304d40a053b796e64edc5bf55838b0e4aaa995c1d1265556061d98b509e1707643eb835b235538f6a73829b1d5d38a671483191ced38a67858e3d060638a2785c30106363c2aa31d4630b6555fe15483cc83b7076c703557da99e14a28a6c58706a24532925c3c1249555ee1ad8338aaf342dc87c85411d4d55de0e48f02aaeb0e749ae51c383924a5a6b3cd670766470aab9c67f0d021f42986c0c70d924c329ebd2ab15314dd6a1b9374a40b172c9eb51b18bfe46c221fc4f1240904fe21f875f027d55c61d090b0a7971ef48d55163a3fa17a4342914e981330245654f31a57a50e479850d38b9a4f2a798d15305a13cbe2bd916291770c4429e8cf4827304e445d45f7a1a617dc79885ed1e5d55be1e19200a36300f48d84ae989de2ba28d8d1b108253a2627c880c905720acab78e7f0a763a22ab7c53d0a7e41daab6d2bd22a52f4e2c2857b17a555ae3aa8340aad316cc2d795678b2a155228ec51d0b5d4e4e202843f272553ee202843f29f5559615f8081056d558e3de87c90ded16e629985b899eb17fc67a5561a02e406c3b2901e883f1b3c86c406d883e01b420e48bb8ea615d244fc79102aa22ea417c0c30afa20bc44f94a487ef1f4c33283f6aabf07342e1536b89e24daa720ce4100050a6614c8efb0526374a969c75f25a555767e483051cd1556e13a95598f3e0e4aaa7c04d2a9d555e1af93a0aa9f08dc0374f259e4a2b1a65ec5492a9d1fae24d8cbd0fd5166634585990935197632e94ac997b18e460e8496914b175c2e7866c892b166424a46478456483402a914e8013157430c83fd0eca14c437f88a50012001c21b87dd10fe236c32388ce914b1bfc30c85f50aba1d9428888a50fc232f2aaac4af1f7d554e307873caaa3335c12093aeaa9f1c34828c5950a5139de73b8305062e414273bce8905fe39daaa6c21d05a952a63aa94a8aa1b0d949a8415f944205dc349880b02be0ada0bbc153074e05daa83c7d52a0d22ee0e485c111761642837c5cd2a1935668378d58aa97153439c54c3831a4e3c0c453818a9a33625a8d381075a0e845a852ef8efa09522dbc5d70b9e19ca1bcc8df29850dde2db92ee864b0b6c46288c124c6216c1bc837703360984192820d05a155262e786ac9e27139c789550f83aa543aaa3c5591cfa15529c4c6ff01fa4e22aa2c54d032f183c21140ed87960fd2073c0e7032e03b284ac4ed21294b560aa92d4aa87121caa0c5c11176164aa9fc7d707e154f62728ec291e3)) (q (ReplayFast.packedGroup 6 0x121c35a86a727b6435c8598a5708a635a20a6ca65090e4042072d5930196034452d8a6901ca274c2e885df080e1024357869f1fd240441d2814d1479055e4e980230bbe101c204911120220a040a6cc6d090e2992076c1f11df503961ca80cb01a2274cac98a5b0046177c203840901ca0a046368a650f2250843538487122d039606585e3004e49e43e280e502c21a52072c0cb078e03460e980cd0bc6174401184030812034495b927f01da179c99c80e481db03442f185d1080610240ed80e58e6e155ca69903681a3174400a80d1067e452c07280ab2a1e1a5a072c0d1067e074c066801d0046177c2ec927f01ca49e414083bf0f5e36841f740e583a61f243df87cd0f8a4484924833102fe0b32068c5e3004e008c2ef82f5256e1ebc14092790f7e49240c391888197564c072815701da032c0a680d10b1a0c945078a1b0d7e139c2cf89a90d8a23bc4038e470faa235c32080c8900f286c50786bf23a62722362c8c92381167e07683251436564c50784e703aa17442ef933901921d1c2cf89c90d5e1a7c80e459fab26283c35f842f140e4d9c46091c0864b03b420384090b3e1b1421783c32ade391c1a187bb0f7e1f5440f83251c4a54344d84325952e294c64491c107420c923d7c3bf21351b162e885df0d5e008c2018015080e02cc6f8459f803a0c842ec822f0456174400a914b01da564c36281f10f5e391c3ea859e8f5f275c4ef80c30d7e139c0e691c111ae231c12092728d8b174400a822f2296101ca94949a8d2f0f0ca9482be8b1b0344190801d0bb21634115896f0ba200548a584310b3f54bc687458d86ca03b406889992b2626342738979081207648d5933907de1ef44ce839506924d3c2bf91f113210346190859f01a246644b740d18fae17442ef81d52a1e31d476980d10b1a179a2cfc7d7003a177c2ec822f04561a5c00e85d9045e08ac8ad80ed2b2626344bc84e503564b941ca8ed3068606e4218899d269e1014204857f0ae626420a6c0cb01ca05340ab43f5a26e463a0a6c0ed0ba2008c2ef80150b3e1b141fa8187077e0f0c140913d029a1eba1fac5d1002a0fd489e87af06b6178c2e88a03076e541c1b28737147226b439381f11e450fd60ea85e3004e10bc1fa82f7100e1f54a87880f06b628da407d1c1118623d41ad8a2514721e4c1d09202900f0cf450147af86b62732362c1d50ba2177c769956f0d5e1b123cbc1cd0dc91b162e88015227a178c01380230bbe48040c383bf05020bdc7a4833d1399167e2f180270ba20054202840912fa25e40ec90f3067e0d6c7698991229625bc2cf842f05ee0cf22cfc9990ba2177c202840912e61abc0f8869f1e763d342ae8f52829b1ad47a440cb81ca055c2cf842f01da564c06580c3148610c40a68a0f1c4a2a12065c59f085e03b4065814d838a178c013843105ee053419e8a39140628943938793074e487219ec1d906b604cc9e5833c829b009c2038409029a05540a98a4d144a16941ad813322e5032eac9842f003a1764203840906420f4c065814d02aa054c5268a430b4a10c43c587bb0f8a281c5298b9f248e0ee43a3920306921c9c1158913121a0b4447f88d305521dbc35f863724ba2942065c42f038a564c3cb88cd0862032c092812d0d8a10c41d387af1c7654f450747afaa7a2a12362c405081215cc52440cb8bc6174439b83d30fda069440588610196281c1dc8829245a2912065c91907a6564c16083f90f260e9c0bb80cb1d8e0b6c1718a0f01921d1cacc918711b21b147a0479787a610bc0e287ef024a04b42188797142a29247128a928f2f101420485728d8728544068a488b3f03b42cf809f2b264c744eb459f81da05bc0118015015e02742e885df0806101c6e38dc30d6a12946e944df880e102451f8c6d14ed06f64078d9481db06f449b80ed09be10bc4a6880d1289137eac9945e81db167c4b387d7037a008c2ef84df050249640d580ec89bf137c46181bd126e10242038c6d0b3e259c368959312b2178c2e884030b5a3b0c26e92c712aa199439b855489bf06f449b893f0d8610242038c6d12c605548d784de8b3f167c218896a8d870ed44a2461d8d3e4d722cfc1bd126e0724ac9895909c6170446486bf080a10242cf894d07a21e4c46a87470e8a2524879895e8b3f06f449b959312b2138c217893f0812101c636896302aa07242e088c3235e25141da84df814636320ded59312b2178c01381bd12920f4c30e896b0e8e167c4b386bf09c6137c46088d30f161b0c4a683bf21c1137e2dd857f09bd1b0e20384090f161e5c40f89628b3f1f5c63a859f249118760de81d50bbe1f5499c85e70c3a1a5ea878c7501a118760ea93390ba200548a587d50ba2008c2ef8e4718ea492449f86af0502061c7a441bd83aa06f4703896a837b2514202840921e6257c3a2857f067e24ecac9895906a63c2c4b384e30c8233242dd415781ca055c0de8f0b037a1f5c923843112d606f43eb85e3004e174400a840708120e542cf8c6d085e31d44b18937128a0bd439b913d03921c9c50e8f59060a416a2cfc3951292253471d8944837b51ac0de44dfab1a257a0ded593037a25ac70d896712aa18fc4ac84df254906f64b3959312b2255426f84052b1e257c21390da82af03940de81568b1b1ad42c644bf8e6e155a0dec1bd097d163692e825101a1) (ReplayFast.packedGroup 6 0x1724067895e8b933b7c0668a908b2710142048de30aba379a2c7c3b303921704461922d11ea1c7434b44e78b161722260c405080e102483c855d21010cf62c9858f0f6a15742604145ab1a139c24483950bc6009c2e8833d150e1ea4546873d0c3a0bd41b181448c3b14542ab831d0c391ea6244833d0afe2a1a19ec5e30ba20cf43b187878e6e48b22c6c1c702aa05d219ec58d0686178c2e8922d0e6e0cf4757878706d20e54065859f151e28cc92b885110ca0f8a3c3c4e70b1a48b438e85e30ba21cdc1a18369115a032a34bc7910f59167e203840918da169c1e4433da45a178c2e88737004e0cf22c6c5e3004e101c204859f0b1a0bdc2f3cc6d0b5d1636273858d0bcd1876202840920b2157482945e789ce2a4c7578a2f0806101c21880cb068a40fc6eb84a72085167e27383950bc617440c285a7245a1cdc38e859f0b1a2a3c8938791145e1eb4486885b260629241df80cb0b6b0d14456459f8bc6009c89382f48b1b101420485150aae0c44820855d2089155e20284091e0a15747804515880a1024737855d1cd5139e273958d1429139e2be946b1419131611e8cf4828b1014203840921e604cc5438145034e075c0ec81d112b6032c2d6857d1dbe15fc2d28a7315162a3433291f689870d8c0a3448988061024491852d2b2110ce2198ef4889f525c77a44339f460a246e641b7836e1f42174c75506750416082837105d2450403d43f982c20e2a1abc3d3079e0d5a1fbc00b112212421f8c319062e3af21f7c7d5239d0dcea8380ca867f10c4065433d86c60bd2192c0b904fd086e3ea83f083a71d543c34079a8d6178c01385d107f2100c00a8405080e10246998ff3204237b47ff900b009e00cc49981d3045e086c77a8325145644f450682f51f82041416d93a5050a20cc3ed807b00f23e8c1518dcc864b51ac20184051bda34cc88a81d2843734cc20184051bda3fcc7ff804f0bfe086c7e78f351cc1086ea358d33080610146f681d3141a086c166cfc1060a398210dc5e3004e076e1af82f483a700742e885d9137a074c77a9491048208f47ba902d1f9e48e46d0877d1f8240c41838a0c83a7174400a914a83471f0c3dd878282ef0f0ca83414d8c42086a081c0a101cd04063498f5a81a3101420380ce819703444c3814d0206068c06585a714ba1cb450540cb820229940a680b913da25440e685c1118222640658f0d14b5032e06681db019505362028407029a25440679420829b13e42728a69019a296a081c0cb0d2603444c380b913da05dc0e9814d080e10240808951039a170446188f50f5a040c2d441db8d3a29a2080c10101961a4c20184071be1074e065869301a2261c20184070d4e274c0e98951015637c20e9c0cb01a2261c0d1869d14d2169c53280b913da101420381cd0b82230444c8f0d2b16296a0d1c0cb0d2603444c380b913da05de88f910d14ca024408089511b3205dc5344101819603444c380ab0d4e274a065c0cb14d2040406694208203032c53480d1130e040488f8a6502ef101c066934514b504060658a69017227b408081770122033452d8f0d090e226c44984b682ef032c5348403080a101c708959b28ce295c53681578cca11ea080c0d1130e29942d38a5d080e102440f87c5029a02e44f6892f080a133452d8157020207340788950820731b42618a3c8203031c36483d507f2100c20485c1261a2304461889911a623d4262861f0f52122437e8729102a22ac08090b5094e383a080c5610a2a040408187ec82af02e44f680d1130e101c204881f0f8a10142668a5b018e1b242d38a5d0f8e31b451e80230bbe0a0c0b185b5029a0f5400e80910306055c055895126ea073409285c1252e230446187ed11260dcc25c8faf0a6e39320abca3d017227b44e983a50345032e36f952902ae032c05c89ed0d82100c20284070812333473390052022113c81394671d2a43242ae80fd086622d2065c405080e138c0654157817227b43608951039a13e4372414d880e10243c9959481cb13e437340d181a254a43498405080e10240a681c91d76254404f84ef1442170451e88c318da46bca3640d1880a03940a680d11d7629a20a6c1c9017227b4203840914b650842e088c1118622648d788f51e1a4bac5328c6d147a05dc254959881cb07240b7802308060054203840912a202c4277891d0b8216bc4618c6d235e14d451e40d1817227b420284071e2a033c4a840cd880a101cac540cb819e296a05cc0cb0172033450580cb017203344c3959314b6178c2e88405080e0ee406880e509ba138c52b8a6907ee49b4a1f8737079a421425e907e81cb032c05c80cd130e102420380d118da29940aa87910772072499d8a5d25d21c7491640d1819602e40668a3d130e564ca10880c819b178c01380d1085e0bdc066801d0bb20cf4072822b21ba0b543df91cf054e4622072c0cd173e543407787bf054e49e2068d3cd231102e606581d3017202ac8eb40b9ab26032c0688a5b019a174401185df080e10244e980e5029a1b4493b954d05021ad405c942118da1a9c0ab8a65072a4bb20a6c0cb01a2274c534869f2b26296c2e885df0d5e101c20481db18da05320edc9d314d21afc51e83a509b2474c47488f50c39039606580d113a6564c52d85d10046177c2018405080e1024072923f24ee179c1408c6d14ca))) (q (q (ReplayFast.packedGroup 6 0x155e45483e28a2b4064806849f1fe9137688e8fea898f00543cd879f25b512fe3108ece89130c1c9b9445588aa117423790da88ab35b422a8d6288f71b3c08e440983da07ac3d08392880f511ca2e4405875a0ecc5a444038c021ab21f2c5fb0825008e1b3802287371b2426343738fa64e7219fc2a7261d0cf606184e50df64fb2192c09d04c636c2185cd251a15096e2b2819b07c908c6aba8e432415068e6d48d8e831f135c97841578c8a0d34a2541459b165152068c3bf07f102e61d6835107c501e6364940e802b005403c401da8a6230a00ad58d017200542f185d1080610242bd857f003a12fc54640cb868e505a00ec0b90af6007400a84030812032c2a8898e81970dcc00a84030812154406581c9017215f42bd8a7302ae425454540cb8392034405c857b002a100c20384090a9e2a24636859d148a068c1b48363019628449b28a2c81a300542f185d1080610242a8873c81730054201840909121544543401d861602e419281d1224e15ec05c801d0bb215f4539882f045602e42be8a7302ae02e400a911f151215f4539882f137e05bc0c785d10806101c5459529067a4cbc34e8f9706d247a47ab823120c5033635f8f128173005420184090aa1009e1b580238cce096a00ac0232b1a51ac53e80150afa10c406580b9004e033494440b9941a11ec1a781d31379009e06581cf0b82233443793691419008eac6946b14fa005405c80910afa29e40118955067e009c202840709c6033c537402787be49d448f89890aae11ea011cd99238227c44639593226e217c5374015804e02e401180150162009c4c884070812034454085af09ae31b436140278172061c01380cb0736541c0a2439baa0e0e6a013c027028a0e6a013c0b9142a178c013840708120eb42e48a810a2a28bc75782f718da2a3c2ab89910b5a51ac2c784dd14e9155e0c191268a2b1724540946b068a29d426e8e0a820b1c1c08244df83a2479c0c4447b941a0d1451540b9817211ec2e8801505f6452a23dd58d06150bee1b5814681730bec23d855b017215f428a8a7d0aae0b647578a2b0b5e162c26f82db1419155e16c8eaf145617442ef81d10d6a283492582db147d145617d847b0ba2177c3568403080a11fc17d857f0af611ec34985e30ba2177c2ec86650dda2a3407880cd12d62c3c5428515013e02844ce89e30b4e07447238a952496032c7848a528a2b101420485151c1d0dce1ca837289830afc15c83bd050511ee20184050812130423d858d0952164c6fa44c1880a10242ab84c1094e385c2ae8e048b2715746f7458d8806101420384090f5d11ee25884a508f5155e20184050812430c2ae90a88a2b1574700447b880a101c2048dff0aba382217dd58d05f60c962448a8685f70bec185d46b14f90bee05c82fb0862032c16c8403081228542cf830b0e3a1552185ca8f115a3abc1a28a2e85f70c2c17d899101720b6454985e30ba2100c2038a150e6e0ee43938dd920ee129c842430b85f6264405c950701960b6450a830b1d5e28ba185c3b3080e102416d8345149235dc636886d10ce2a3c40888f50f22163418487ac85f702e42d38a8f028a285428a8407075a172454084d7090e382c17d8f18828b178c2e887868173178c2e881452b1a02e41858991064a1e1c1928403081211ec2aa451581961f54924447b8e3a28542d38a8f03a2541c89380cb0b6a28ba192c3250736541c06583ad14290e6e543858515250c9654385e30ba2100c204832515261cd439290910a5e41da192d50701962a1c2f180270ba2101c20485a9039e1724636881f15021e2c26b92970e7a0bdcaaa839a861715ec0a2847b0afe0c2c28a8a8c8617178c2e88787028a02e423d830b064a0744a838189019605841ce8a06864b178c013832505ea07448934157880610140ab433d8196073c2be8a7315164c2c27688c1118e226445c913711d6155c2c98a7f251a0cf22c9ca8b08061014ac980d113ee256c3608a2311ad155e2438a7f2b2603444fb895b26d612a4783430b8afe0c2c4ce4515aa0e032c1d68a1089831014203840921de157486b430baa0e032c1d68978817302e42bf80b92b1a1614543816f080e102418585ae86e70ecc1b9439b8806102470c8df50a6237f2192c515062e155a05cd58d028a02e4192839b08f7130430e8592873705bc20384090af62a34a8380cb073611ec522432582de101c2048a871526160c53a950701960c941cd8a4908f731b42d54325aa0e032c20184050b922a0419287a9151e0554abb84e308f6199454847a98392101c2048c6d1492054c26b8f02864b100c20485330a7a41b205cd58d080e102427380b9151e0c2e6368a490f263b1c1d3885b121a48b438e87ac8173139c2968145080a10242be830b0b2602e4192855d1b360c5c6c243259b3e0c5c6c340b98046177c2018409064a15746cf8df518c60a141d78287017209fc6db43258046177c20184051bde366c6318287050a0ebc1928db286170c2c3d447afa15e1574850430b82e215f429685e3004e100c202840708121f342ae85151c5e3a2c14985ff22020eac18582f505ee032c3d78e788f9b15f429681710bc6009c2018407081214547468e350526318c1d5830b05ea0bdc0658e7b0f5f31b41ae8a948f53130430ec4a708061014204906d0aba419a2e4c405080e) (ReplayFast.packedGroup 6 0x26d41d9896c857b03440b982bd07e6083c243899e857b07b40f5838b02c20e343c588290812079c51389cb146225ec0e382bc87e707a40f38ed103da3dfc0f58f63071605841c6878b105210241b780d107e6121c2038347060e3e0c7c6836d0efa33e2243c1ed03d60e2c0b08409136a27044b681c70e690af696a82bd2589101e0f681eb071605844bb801503d207ac0f6838b03660e343e2878b081203442f285d30bc2176c203855714c6528c7c4848711162962287c07b2396143a2abc1c72589101e0f481e701a20dbc20481ed03d60e343c5838b02c23d8c7bf8ed127fe0fce4e8899f13b625c41a581c725aa155c9968037060e17f467e8da681a307b40f580d10df65434361899f080e0e343dd83f2880f034437d86c302e6101ca86899f041e07b40f489cf0abe271c16d8f7e880f174c2f080d125ea1bec35781a3080d0d760f681e906b91b0e2e985e101a24bd437d86af0d8520a60f681e903d60e341c587c3232d1ffe4e389e11c4a273a361c1e703d64442203c1e703d644444e540d1aa1a034216bc7271fd5034606882d7080e079c0f495072a5a343a16bc0d1080e05cc0f381eb1272270c0e686c109f2366437282bd8d26024415e40d182e6079c2e985e103d207ac06886af2222267c49e89dd039a13e48d18ec312e2480416b8d0e81a31f5c06883f3133d0d761ae82e881a3034436141a383da07a4abd40d18abe07b40f3802103d207ac00980d1071a0e2c05787c30362068c1a081730ffe0eec107897a87e705cc2f281ed03ce174c0f481d92a0e0fcc4f08737138e0d6c39389cb041e3e047c682ff1db51ffe0f681eb133e0eec1d289af01a225b23e6c2331a4d101e3eb8e47080d1b0e142802100264b9c05787cc8b2302442c8455f8abe271c1d28a048abf0e841db89ce8a4307b40f4833889b304d4290437183ce07a468742d786d254b214ac55f12b90a3e95f899e82e705cc14793a709b20a54272882f12c90a3e4148173051e07b40f481eb274e4d8416789390f921efc3e281b326260e4c5cf894f128e0b5c4a183451c150b5e4a7839d12950a3e414817303da07a40f59361059e1f243e281b326260e4c14789af13560dc44d2428f82e60a3c9b087c926261efc16b8b9f144d0b5e0b9936103d207ac14782d703da1f1416781b3072628ec504837185b63efa16bd16926c10a3e06e882902e61b0c14782d709c60a3c0f681eb1f7e0dc47d042d7905e270c1ce81e703d25064705428f82e60a3c0f681e903d64d8442982cf0f8a507c52742958d8607a40f5885315050a3e93a86c303ce07ac1ca82d714820a3c4e7945d056e024434987fe851f079c0f588510ffe0a3c14a8ee090a3079c0f5828d05263b82417c1e903d6214a414c17303d207ac42981730d864e9c40884d912ca1394541481183ce07a489844d982e61b0c26c44e39dbe49d42718956901f0e744e742d783da07ac1c5838d03661f1416b480794121f8e1ce8a04819b072c06647a9873a43a226cc4d909e2255a361c0d90db60b5a0bac5e10ba61ac40f381eb222e3d220b9c1730f521b0c4f588071c1505ce0b9817528ea445c26b929f13e505d60ba8173138a079c0f58f488fab13d48d047cd83ce07ac99347a982e6271436189eb075227920bad53702e71b0c4f581e703d605cc4ba81c702ea0ecc15a8735012227ec204815f13d11cd60f381eb056e0ad434980911ab905d60b981748b231a4ca1e417592ea1b0c4f283c902ea10244fd41738f5e27a40b986c313d616441ca89e50fc61cd44a080ab287a1a4c96095748e6b1f8c3c986c313d6072c3e6886711ea55d4901869313fe1f4c70584f509ca27bc4f987078cca1bba2c8c7af13d21b0c4f581e703d61cd44a081cb09de170446188f5056e1a4caba41738f521b0c4f587d512ea071c1d989e50f9a21b4432881110b605d44fd840913d20f24763817306121c1a0bac6c313d6071c3e6886711ea21b4431881110d2498c3f183b303d205543c88697240605d42c889ff061213eca5494e713ce495c4fc41738d8627ac1d981c702a605cc048945c8fab1f54403c9e50fc71b0c4f581e906a20d144ff94a913cd1f563d789e90f261b0c4f5839d13fa079c4f287d50fc6219c47a953505661a743d58efb063a399a3f1c9e50d8627ac9b481cb128202aca9a47d58d8627ac0f381eb0fc61f549b447e38d3a1ebc4f487930d8627ac1ce92c28f531ea44fe47d58396250405582b48f531b0c4f589e5075a1c740e787a912ea1ebc4f4879311521f3636189eb075a07b40f483e106860d1419c89e68f5f07b40f583c107f11ea636189eb13ca0eb4710478789da49d239ac0ab28b91b0e0f681e90d8655ec4f346c3886227fc36189e91c4a279237dc1e703d64bd4a9582b68d8707b40f580d10d860e2c1c681a70f761bec1f9470783da079c73b8f228df71bec4ba89e5077217940f385d303d2541c1b2873713423e3479182331aa51bee4f2872706d227fa361c1ed03d603441de89c503ce07aca3a95371e9110260b684088c430da439c461d877e1e222f1cabf0afe2aea2efc38f07161a3467845d98b0a35ca2e8cef50a663bca2e4c61b0be608d432645b58bfe17c477c458d807616322d5c4f915c5167e73390391ef63bec7e382351e79164e80a901f1cba2424778458f807603f42c6c7e30825)) (q (ReplayFast.packedGroup 6 0x23d49ae4079839a05cc06080e91022027c03c415f86de006c1e480d080f326148cc896c804b20344a140238046006c0b9893512ae24f40e4826311c6065442240238042006c00980af0f5a008c0b981eb13160c944ea402381a20dbc1e28173004625c4012884518d246644cf820f0346272a012c7fd013e217a011c99902e5006e0688079077e0f0c3d6802102e60b0400d80db02be03441df83c303aa0f5c01189cf004a291c0e387911496058c8a4402581a20efc1e18023139e179401280210bc2156c0e3878b0f22292c24c928f103e169c90b41c7839a03441ca92988047073406883950f26008c94c89d480471e4c0b983d503da079c0f486c9038e211446a88e304c608dc4ec92d313961ffca588023133d08de2f285d30bc2176c3a2874d13c60d744e541c7839a065646485c082bf03441ca817307aa07b40f48957127a252c4a186c90f26098c47188451082210c46488a110ba1ee46359301253a0b6c0ca89470b864b4c14a40798f5a03441ca807924ea253a03cc173018207b40f4815f039a1e3452c80dd144e1b2417492d3136a297c03c8a55046e170c19e88c1038e0b1a11bc1e903da4b4c52f85210afe0d8c53541c783ce07a47908237047619948788a6a82bf03441ca9275039a03441ca817314b2057c51d83c10812274453185c12162230446391b5226e238c148885e82bf05cc36480dd039a03041ea81ed03d207ac2438a6b038e26d410794b11ec23d941ba815e838f199c0e342e982e60f540f681e925a60ba452f8a6b0afe1d1490f955e8fff1ffc4e547ad92ca1eb44cb8173150603443c68a6707860efc4ee8a4f1333098c4718845119236423c6c78d01a11eb64b28a8301a20e5498e809d24ea277453383bd1432203452746fd816250f20fcc0fb03f119f60b986c912ee0714068839507aa0f341e48a09050a0dbc2048ec5142e21b443288670f224cb443188a1236a234c47a87ad0bea4a1c63588e30c3e1bf433e4245848a252a4cac9190285264662c857b18ad263ea048781127e3b224c6c05b1ab5198e33186590bd1262604f91a6930f05740c54981811a1a3c13f497d86661d824bdc0d7005125e61d7927492eb07349414149872607041648148880f169c203497391ce1344683496f82aa0724aa0496b8d06182c313847908420034007844709361d5c4a491752a39259e302804108f21082000c001000e047a441c8830869258e07e851292bf176c2e98672870b0e141e446518f22234c46085be83f3077c0fc464f8e1a152c90b45c58ca21714327495d805e01ba4adc62b290125661db9202920f0d444839368802b00548b14955802a548a32ec0150cb9254600a9514929b0054a064949802a53e23abc0150ead05ae00a816a928b0054a88415d802a05724a0c015295924fe00a92da92770054959408f802a023a369c0150da524de00a8c6e926700547a8492f802a47f2491c015246d247600a90ce832700540c9413b802a04ea48cc015226900a600a80288bd300542f4491787424c0a489d4bb1dc9122601c8701091124360f681e703d20c74766490992ba073c89147078fa61c1a477c72d0f5921463e286f6836f06d40db46fb83da07a41b686fb10a123a60f681e92ad505460e48150900f173c40341578e8e055a46bc3df2b0122d61ca8e2891530ecc96a489ba6da0de2448c1cf23290b762f993de824f049c16e44e1818613821cdc57d0735214675c80d0905f1f5c8bf482983960fa2039c16700e50cfe040833e901f005416081731f1d201e2eb94248ed70d0c3b547e38896502a03cc57d00f119f60f1867c8f9b14fc76b47a981ae511239acc1d237903d607a81428df71f0c1a0430b86163b2c773823719e5157ea468ef087e712646f843238466345215ec1cb24f5095e6d882871b25071e0f393fc82bf211442181a506461ee2068c0d1050a079c0f59537222103763c587910f265072068c0d103da07ac06e815f038e157c1d9838b02c225c20e3c2bd02be071c1b585e50ba6271c39b82571fd5071e9fc82bc82bf037415e81e703d20954068815f0f5e071c1d68806838f51740af80ab0f5e0d0c0f381eb056e1a4c04881c704ae0fcc3c992c10f550fcea2e80ab0f5e05bc048817312960fcc787425783da079c88e41c782e628144a180c109de287a0afc34303ce517404882570df6071c39a87a9142e10240af8a048f53079c0f582b703da447434993fa8df7095c1b589770bca174c39b82d71335095e1d683b312ed037615e80d113a2037412b836b0df5095e0f581e7056e095c37d42e983da07a41b082e88df7034450485e50ba629ac39b82d684af174c2f082570cce1ab2243ce251411037606889d128ba034406e894f015626141dc8a0881bb034406e87a91475037606e945d0f5e511a15ec0d1057a121c51d86fb0f530e8450446fb83ce034437d89b4890f121c15e87a9075a1f8a3d4c1e70df707a4361cf690f9a3ba2243c2bd02e60f540f681e903d6267c4d784870d8624e47b48f9b1f7203040e587a905860dd44368865034a4d9c09283230e820d044d546c3a8ba02440f380ab12da071c0af455f901e27422abc1630b4e4a02243c39d135d101e0b192e287e725fc05584ef12950af60b980d103da07ac1c58161057a0fcc4148407041e10240f4923a880f289c1d9897a87e7) (q (ReplayFast.packedGroup 6 0x148646f8e7289c7237c389410d91be0432247c8df15d5121e46f921a886b237c8e2440991be45d21eac8df23190f1646f87d08383237c0e0437597a62f3a1b8c9410f050d762f7872f114e193219ec5b70e6d002622d85ef00110cee2eb85cf0ce10ce62bf8c58864b15f465243238afe3192185c5cf0cdd0c1e2bf80c885d300c41198cec85c717ec82e42c78bf648ba162c7f712b90b0e37f8ce0852b094c104414da2fa0532148c88503310a3e018933d237e0992140c46923610996018804d046601ba04bc251012d098e00f828083bb11740ee4245a37e25720f3c627089107762ae819911024dda0e3c6290ce1068e01d8e40833315748c14195807252720bac1cf0afe1d14483415f918e44dc0aa415b911211d2096c7f512b904a630586b0822b495405a4113801a4fda080c7510e9e1f2449d935e81ff030c16240f3a4a6248c4a286f50cae24ea06ec74d25a101e64738e74804f094c41f40258c061df469f40239c9231b2009c1eb03d217842e981e702e6008c0138013138e0094500820f1ec23b2c14586b51ef500960098027045e07b40f48eaf03460ce409986fa8027008c012801303462802009c0230202034401283c312ee0ef4502801310160262009c02301a200941de8a0503da009c0f481730202083c7b282e303d63d8413283c312ee054c0e2892b018208bc00984bb07aa07748da87ed1db22444096812914321b1c509819508623df4064872306e2233c4af887f089610e421a8f6c804b008c0138173020203441ca8a09039643a4434886524c600941e48a0500f2058c06e820f06964db499f817903a2452450940dd804605cc08081ed03d2280406e80f305864d9c3a0912e81e7009c0f381eb06463b7206ec1e903da28048da892b02e603041ea85e50ba607740f58f611eca244413283750d8e1fb409280ff11d2032439b8f7d0e023624391940080f3281406883c9141205cc1ca90e910ca072c06083d5142e056c3f6812524a9009620487af142e00944bb40278046250c013807901e613bc06e40f3aa6e004c07987d722bd03cea9b91170046079c0f5815f09e206644e34079804601e48cc8115141101e603c84f1143101e650c8079022503760688395022a274406e80f2822b03441ca8236822705cc78a897680f303441e180788203008c4a140c7813a4c6a013c9a50047009c0808023018e091413140c7852218dc14780d1072a07b40f492d30672068c099834306821d04063894f121225a2063c133034607a40f683390202004c08a81750d9e044c37a8295038e038c0634295851e009c06882b30df5044e1478027022a04040f681e90f7a1f5c0894291851e009c00981150d9e04040f681e90dee4b1c3de8113a25e044a147c013022a1b3c3e99501004e04040f68eaf0046031c1318291051e26ea148c173041e019c514426382e624e41078946804f04540f381e9004e04540f381e904c619a412c42638202098c4b48a7b051f13d40ba4263822a4664068839504c6253c4a984e92299098e080824589de05d211bc4ef24e906f634e936a822b04540de41c783da079c6c98dbd060e37520dec10102eb07b40f3889c82270db45d38112804707b40f381e90045031e0f681e7018d044e0f681e71fae3b9c1838fb6820317942e9810102ea1cda080c1010862044a0cac371037a10c44af4113822620440ca41bd8cca04020cac113127226d438e80d1072a43a443388f5032a1a4c3d587910f26270420489ae832b05cc06883951e1e0244060943d051d05d60f381e925de09620afc17513b905560e680e8829f41547a283051d51044e0098113022a1b3c0918100822b13b42778964822707b40f48113022a0dc4a96877d0eea0cec0a78a3509f2251a0a7c17303d2314a08ac9c309f224e2089c01303ce07a436781010fa61bdc332877d061624e427a89ba820317942e98736818f33cc9838d2280473d9476583071ef9004e01184ef002502660e28534804b03441ca88a90b224cb2011c95709ae004e00980d1072a02642718173129e008c49a8ec3118e23ac8ea893d004a250c406894a8133004c0b9807b8d820734ac3407982e61b04068839514121a748b3402381a205cc1e183bf048a24f200dce691ca20c1c71340138036008c0638013050a05cc06080d1072a0734080878d00f20ef45028a410d923b0c71188c1118646d444c91af25d6053c98e8c6901260264496817303ba01443f2883700f6238a03cc1cd02e60304068839507aa24c452c8a3b0d921024531867d02aa3b0c06e807921610406068839512fe0ef493a8984804346bca5b40138042006c00980af018e008c068839503ce07ac0e6811312e225fc2048993020242c2089c1cd02e6044c08a809d259644dc4638ec2822b273c20489da822707340b980c101a20e541ea81550226275449486c9138e3b0c858879100f3388c97488c112de55dc33c88d30e5601e2089c1cd01a20e540b9809d037a4b2a063c023003603441ca817307aa24d44ab89271296072406386c9081225840aa8025127a250c76190b10f22388c97488c112de55dc352869b11a601e6390890d091e0454089861f1d9d0096204896102aa03441ca83bd129e250c70592e9062a55da011c01b0046009449a40238046006c3d680210026057c1ef86fd01a20e5434980790ff2) (ReplayFast.packedGroup 6 0x42c0e04695803e05a434a4a3f947e2d9a525c36707912926393876e948f34ec2348ffa948b252438d42ef84ea0bbc1c74a43874e310a520d3a104b1272649189c8947f2d4c7128b4e93172d9c4068c848113022414140a99a6a3ddc1198ef6814b029405489191a251dd6868898b21821dd251ec3d706d90c962c1858706491a965a383b3189d165e2d985970aa9043608686a4947747342dd4a39803a17023adc75b078925563e989549447288c5f24a37a14e4e5a51ac3ad278d05461d38150946743dc1784a318e1a0442229ccfb08a60c5c6ac462d8da218b2517c35306aa30021c0c38105e528b602c82289457197c2f4449d893a17a2514c3810cf1289e1078be0944b0e9c5fb4355869e0d540644a2387662caa510c3b31661287e8468de5096241aa50cc5410a7241b250bca17143215ec6094a17942e303a50ec4ab095e3782243c22726da121a50dc30717d928662c28a178afe302a50ac9512a0501e603c92d294271204508c05b028512f625e8fdc941f3c7c6a6824121310a366d1828d1dc50a4e14982871b710ebe1db83b116890e8e1d18b4487330e641d78b42941b0e440b288890719282e7d68de905123c7a504c4731a5515e617a8eaa831f2e3c5ca8b81031e2e6a2bbc5790aee17a2503c5550b5128166ea8efd05123eaa501c3d90381052e0a58d289403370c77582891f3901a60188068889317e407d937a80b7016c09a8448925b08ec49644bf87fa12fa4ffcfd908d2349a1cdcb99171a2e041cd8b9493fb2f042bd8bbe93f7427c83a8e8705c6413a4fcc333137127de48f8bae93e73f9c693823b1ed127c61dd8b5093df51ec7fc49ed9dd23f9c1208d268c4b18943b049eb9caa0c747f54257a64e095c149828d1db90a6614c8ee91b820a5c7f441d78d021ad207ac1d701e927a637a86cb21da20424f3c81f095a127c6e349e58076389a4f1c0c90b0e315a4f0c5f919dd277e6de95551f8d2776271893e93b7076476949d98eba4aa233ec6010d690cfe31286290cfa0cfc42949d783721be416a49d5a622456a4e9c0d928824ca24e8c72715c9273e1be82f30bba365a4e6c75d0681097612a825d23d1272e0ea8ed293931a442f4479fa8c216ba331c79f0f36198a4e3c98513720cbc1c949c5a4724d1a3d1c5e50f45270e2fd85ff1daa3d7a4b6c3930f3625b24e0c60306f21cda26ac08309a926fe1bc85e50aa926f6678855e9377189c2bb49b987b20f144bfc3d512fd26d63cd8392936318244d7c6b10d5d26b63d091a8928325041b949ab86f2476a4d4c6cb12a2504a4d2d2650ec126862f29216933f097c12c955708fd21463dd88508bb31c4c22343758bb20dd24cec0590449266e9e082f483ff17cc0ff49998eba0f124cbc0550455256e1018205001a256a4c9c5351a1d2636243822a93171dd42a090d0930b1a044bfc79b0bd11d6e1bb875b0bd125de0e689750f6608624b8c60b197d25be91090be92db1e7c2f4445392da3a4c67484531d3525b64b6846b08a2337a4b6ccdd08be3a2a3aec75d0eb217a236cc4ed12d91b5616081730db21b544a8910892db13bc586496b8eee1dec1e24961858205cc16482790d3524e634285e888b31c9c571444d8112333a06dc93901b6351c2268d4481b711642329066810b021406d445792c2353c22b8d4892c3258483e8459211525864b0845788ae11c46a34969814602845524965813a2d5a4b0c45f20f5257e35886b48bbf094c241427d8102177c13e40af80fe02ba1aec76506b9256e2e5822a866f4db427183370d6217a24abc3b107762d5a05bc0410da238c405990a5016d254e1289230858b14f474e858d10f6001c16245ab8b56319a4a7c3b11f69252e188937a928f07448a44943a106422249ec60b0d690bbe17785e8914322848474939a0f63524229906a8d37246434d4935808202ca498c32b274124b6026861b27cd24ae3e9919f0ded24a630f80b29227182435a48cf919e244a493c60f0a964e0a488c311062a3bf2486c3111de1242648c88048fc71f8c9a64907a8f24072474c16b0b41238e979884491bf1ef43e486f48abb03f468c855d1afa20023f1c7e309ca300a467c31d2ab922a677b8fa5051640d23f9c5fd00721fca19cc33901910dc64a8837090171d1c405449da3161272453cdc91de20a247d048a1863a3a0244cc31d212d222627182f48b37166c0db48859292168a440c3d9098e0f12166c2cd1de921fe14d927d111906662ae80fd0dfe4ec40cc43398b0e0ce2438c3d70fae148242ec317063239a2422d3ab180e15fc60248438d9e5042420c4f52865207e6e18fef09463fb2408d0ad28fa404424f8ff8826f04dc088480b841e0d34865414589ea05123ffcea507191fe630580148fdb0df414d405980b201540e04719821e1c6470147e588d6090467a47d1809e090c22f895c8f7317bc89d47af8bfe35e23d6c5fb1dfd1eae1848f988f1b150443890bd07c91e0e1a283e28eeb51c476047518fa654023a0c31d1f4d1cae77e903b048234ea390cdd11b8611ac660414991be0522389c8df13191bf646f895a8df7237c4b546c991be5352363c8df26e91ac646f95728d4b237cabe469b91be4caa33ec8df2a2515e646f85788cf3237c6dd461f91be50da2f2c8df299d178646f8f388b87237c896459191be538229ac8df1bb5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6a501c68329e9228650182f48d8f1b1c4504ae989da2ba2484c4dd1c9240a2363ccad1e960c6c719435586aa4eda0c1c18302fa1b1a26fc90909bd3616341867c99f725242d2464b809a186c32540c7839a031a4b2d27512c91a464b683c8891f123c3488cfa9afb37047ef80e31a4d017e48c805e9af71d748a349a187b226846364d7989ea2bc26bbc019088d242605680a7121133ee2478cfa94430044887495792ae28824b4c9691e4935cea7e8447002e035ca9c888a9adb13d456e4d699ab62dbc1d68b7292cb259457b4d679116320c06b8446803b00742df44d580fa1352558cd2f1de2406c3f28fee95332a640a88ab0951b02345464d63a7ae2aca578d44915e22a8a352ccc90d49357e86384ab2209357604381c0958b2cbc04f8ac49ab70edc1d88b909aa72e441d08ba894771a9c3c98a3a9a9f4e64114464ba426192a6a6c61f016129468db89c8937726ec2f4875714a12d565aa912a97931b4454249fd979227f213bc277016135264da82a7071d1a4613a85e884ef020c13b86909a8f00fc91145198a32155264ccb0509ca326202bc05729f92d562c2857b16310c8e0648585064529565aa8a549a8b1a745be4ce18c163382029ccc100a634c2066cab5175e2ef40668bc28aef04d43ad85770f9254146f94ba397462ecc1a28b9690bf0fd442f490392063ff25e4c57d0b062f22183c307173128be31385d886ab0d545178be486470c8c0644d4189a6035c94a4d2ba3f23f3268cc6052461345605180a11531344e2778ab49a171d744dc4cfd81f60b9267dd2d90bd1191e314864680d700cc0354cef91ce11f24b7c96f11cd33b60f882c499d341846a082411e2133862a6841c8c6303d456f45739f0e20d42b885730c62471a34fc69f0dd1337e313867099bb041c17b4ccf85ea392409c4ccd8d424192641c6d309992d8e256907494ab2d8c1d38c82880b101452a8c5099930eb41dc8b5696cb1cfc5b24cad86325162450c8a11e352be627784d715f13296358840298f731ec2728aa0916b1d940ca44dd916a137255ccab9046e2eca644d06920d6128c6f04b6396aa2d8a36dc6db21b132163ec86b0946b06c451a44898912405a637c6e31ccd31ae0ca8f6a98d306040bd81c098cb172c9304c619caa3fac1848fb898b3397418d901e98af46c472b4b6796ce389a526d02f1fe612ac80b4107820e2932629ce551fb23fac3c68fb88b371f0c70e43879cfa1774828410d8b3604321bfc37f05ee0e1c15d4b9f9cb22e7c8034c138aaa1564aa385951959303e6b5870f1407042c0838a0305e5302e18e8ef486270c4c7738e53063a3f5a322c0c90c8a2e4c3208c5a8c8b191491a452b862e14aa603ceed1de635ec7724c059fea40d42588dce98073d241be82988a570c147dc4493aa8e15542ee84930a5530067748bfba3623f625fbc53d0a5e397a345c6870d1610d4a984bed8e1e1cf25e9d5670ab12f3e4c083bd27792f065b584f9154d2efe55784f917392e9e18d903a922313bc2768abc8627244471383131cd12e7e18e8eec96cf0c6c77e4b5b89da31820f2c5c90be60792486c90d1cb9245648a8ef896a741bc8b74b4f9fde3bc480f87411cb92d2613683c893d727ac7744b458f3e15525a1ca5705ed2cc672e831d203d2546346868912d52456732831d2075233e3bd89508037233c00d4577922a15da596cb3116862cb46e94b43895e12846e34b319b924024254901c965b128c8084b0d89463bba575ca91080528865108bfa93330f6c4cc4a8d9e622a3254bc68f05061e76a858638892f50e424c84970f3a25aa54acc631c4e3b9482f8efc95275614994422384e2088a548c5d50b9a19c2547c1610111122672e8ef1203e3efc29f8488920324049de4a8d8c72542c9de4901aa162402185c5d7061517462e88e26951738fc2998f729513398c29f90368ed7170c76447678ed61d9c7e987651fad2a1e36984d2950b088449b4a83983a239a540cfef1f7e407c3c68e5c94ff1e347724a7d9fda395c7758f9d1a3e3fea111c2230bd129ee2ee954894f3239c319873494ef399477c83051f8929d67fd94c1202525463bb86b112a128d60d48188858b11a416247f98a521fe2440c7d3110123be09994288b1f0ee447745378a6e163a00ac52900290e661cc8b2c87530edc51a439987520e624f3c683127926a636689a8939f0a9c4e7478d80761e3214fc3bb053d201e2ee8806926714a4499491d8a5224721c0c71707011e6601e933c80e71e640394529a74e004a24dc5950a8e173424d801f0b9e14a21fbc3ff07ed207e29c93888e7f07246b3413f827e39d233fc3a70e7d170e33f85c2832b186c0ca42ef93ce207c80484a71b910a5e7138e67052e360a0b2c16505dd29ce7f1902f0f4e40c2537ce571dd60c147dd49c981ea004c4e44a6d9fe6398477a8741206129ae2aa85590b4e14aa534cffb1dd60c7472b4a679bee40ba532cffb1f763bac2448e5694631c3c51844bd9fb612f47ef4a63935a0f22530c5a50b46297e2a385b2912b22542594a5d90e6104a4e2c9c50ce5296e15c8a570505296652c8dd3241e372252cca591fde12c480e4a59895e12b47fc4a5785720df415f49dd8fa607b437589dc94ab0ee45ad4a538b4a151c4424a518bca15d2527c27307250406080821685df03441778390949b) (ReplayFast.packedGroup 6 0x39626e0cd0f122222d480b47c18f8200a26ddce3f063a3b2a45ace5d203e3bc480d8f71063a22d26dcd5610911321664286ac9b531b647d08e5d203e3bc468f90089b3f43ac7a28fb121fa347c7544d979a6a038c6e745399d6e441c29c90fe9ac745146e84d4f9aae358a683c5fd05d12bc66ab8af11fc5337e46b8fe4820b222c36c901f1f7e402480a8fa106060412659cfdb1ed23f847dc81dd1a4d32966978f711ffa3efc0ee9014897b12f46ed4c8f9fce1d947f54c89802629ec9c68c830db11d661b691db0eb2366261fcdc106d9302e0088b519c06175c6d0438580362ba20dfc1bf16a20e146594b859cfe0c7483b4b4f9fee46c477c45bb87b20bc20b5c16b19f509be13785ba960f367c7a14ad1877a0bca1c2c3c907b20e12567cc0b1cc10236046948f15a202342258627159e52ba568c46301192b3e046844b06d6337a555c0d52741262e3a38c3e88532b447128ace838f09440e3438583820e141e240d5983a36e468385cb01a9100e2a49390811b10a4046840315d60daca934429811a10a40468aab0cd6262a555c08d23720944300938d04a608bc1428f8b23f62d3c5838a6915563daa583c28523625222555ceeb05d234a254bcefd1efa08cc69d47578eae4bca549d36d08692a0ea498a988047008c1794a3f94f61894652498ba6da170a214c77d27a902ae94a800d2445017e02f8028811b023405582b3234a10a42419118885302341ad836901560f0c1de83950d26120c2148a3f247a262a214cb4708523112520c9110db22a0c68747159556203457a46e58f6a1b922ddc80f059d0fbe7b8901b047634ba1c4cd971d02423c184904881a34c6481b40ab811a1a4c06883ef239e48143df835b2a1a0e2415882ab015649e41138d0f0906379c5e28b93247a2c8a1c4c08d234a0346068808d07ae0a1424182290b760ac41c445bb8e2a1b1c2dd471589da2c1a2ddcae9169d16c61ac8a4089773b2c6318f6a82bf057c2dd43dd87ba0c6c184904a87bb39c41818e82835f0c2482640cd953e06bc56d40a5a40a353a046c0a5055603c405282ab054a0aa413082850686120c06683dd0976023468744378ab610da25dcbaf17862ad48ec8b8487bb120c06680a505560a94154828504b20236342916f19360bbc04685b1152e39f425d89311bb62d3c8148c8f075a15546f240cd89060294152826d07ba1c543498c79019a0d8c54943dd8e2a0294137826d07ba120c34282ab055248148b78def22f60b2c6dd836d066636a238ac0a5054a08bc13684830d0a0aac154916f19121c526c5c4d10db13226296826f04da0a1463c954719111c56142883918f21c546c54def9e620bba6f6c25906c24e826f4ceeb1fee09046944b8197222abc8ec8b8093ef27dc1b64da98fb20f146d48558907320e496485b29bcf09646878eb49bcb2c142778e449bc73fcc8d88ef49bc302b45214dc786564f0a06fc3010a563b92052c0df014a0acc0688db3815a029c521c1d1132902961a180df05620acc05282591a1e120c75a8a42845329ec9028db316a5029606f84830d4a481415980d1014a4e646e3822d06be08a239aca790e6a4dfa6ebcee91a4e00c46eb4ddb9dd23f9c6938fdb19ae013c9d44dd9aaae09626ebcee91fce349caa88fda9b8f307436c8fde872f306c1cb8c229b831d746cc40d7899e133406b94a09b733074683891d27b20b3a6cdc24d2375365e6cb8e6d0636415a6cbc30106063ab21c6c40511ae0e343ba421d843a096262ccc591fbd326e92f901896cb33546948d230f1a34ea58dc1b30356062206fc0df071318349c682ee81df3ee472a8fd905c63faa06fc2850d260d0c15a838901be08bc1af836b04b21ce407793a108fe327477e8ffb1f1646c2077c73902f203bc8a78b1b26ae120c64e9119193643e258dc7c50e7247b41e483931c9240a42418c9d16c90e2602282b502f203bc8f6936d2a560d0c06f835f06d6096424183891636365c0e88dc09b2f0f244da91db0036365a58dc17923da30748a787c507260f240e892bb0b4e1fa46cd4389a77639242aa40df856a0e540bc80ef050a1a4c1a1838906c636e46e38d0f09062ebc5e18b851636037a6e3d205044d0e260bc91ed06860db409992550792371c68784830711371e1b6832b136a0e4c8ed87c5229e239c03c8a6d003611fc19c4dc1a40a17826ddcc9d18f23faa6dcc2b5072a1a4c60e8483019b033488c8db79de2406c1208d2e93ef04fc1ba4389963627da0dbc32d065e0e240db81c09b67233c8ed4cf9a6c60ee4a214b5187ae0f6446b497d8ae625f246bc8d707722d42521c9f70d4a33e246bc8d714862d426d8c835272642fa58dcab509f22f0a4bdc7271635034e069897a9b5349542cb85ae9b4f01542694d9fa36242da646c4d301a654e25b2cb651919366e04781429b3344bc1b64d9798b62b7c6278d9589f2247a06fc6c101bd01ce03982f099bf180466f4d9198b613c456f4d8f862e0c6474b4cdd8906485423e4c899e4e46c4644438983820e2466e4d8d803236826c5ca0f1e3e46c48384d89826a15d43adc7bd0eb50e363c4944d07191c56849909d0a7641c21c6c38d07161c549264d878c821ba23adc7c30f921d6a656c2f5025e050a192c3251935039e04f80e6963f2e745578b811e2a2c7a2e1c5c308051f2e3e187c90f96)) (q (ReplayFast.packedGroup 6 0x2c942f181af077235f209bcdb111ce46ec3678136835f0c1c6a74137950a04dc1114107a486029e05380ad0026290a03fc0cd014a0a14009851f020e0ac41558db3082e19a412c825f016201f492c807f27ea4e6422591151bb208b42eb82f507161c5a083c51f014a19a406686a90d56086c3498013248644548f68851090253ec08385471c920e3c46b8d7d04623a140d7909c820f02943348481028e490c06685530b5e041c71c8789054a3762083c0cd014a1aac00986a90cd21204a7d8147068605e49b691152486086c34988d71afa08c438a842905e2041c0e1843b107215fc5548afd13a24fea41cc8d7269110ee5778b1916024d9457a4429884a029433488512ac61aac10d80130e360f7449d893308762be458784290afe073c9868b0a8e2b321438a4231819208c43cfc57f15c918d60e68894878b0f1431a89488e2f235c6eb451f814a0e36334848286472a7c9558adc861f16bc3cf8a4482bb02b4053815d005204de28f813681a3365c80c40cd814a1aa4355821b00260334967830f17e233642118147001e0db49ee883902f21d7409992bb01a2195437686eb1376102449d83230e2e1372068c36d09020e340688323141e01e493588d6871b137408291bb1a1e27da191c32320550c3e05292cf019a0c3c1528f9523da4b2441c838d1fc90c3e05286a90d56086c349801323da4db424186550dda1bac49d848f248e17942718d892052137418741ed83da2762066c0a50d561a4c3349199090612045f88cd90846051c8f6911502f20ad46ec8011259209843688db511ae0bc46be84dd01990c3e1918938814b086c05240d181a2032210dc01305922504335830f07ae170c10d49418f0a541c00a42c98d561aa44a0408585920212543c1e708f9294e5668ae715b64bc45704a4189de2a82514cce9145235bc11f8d009453090c11e8f46941b10ec5434a0b971e0e745c84a038a9a4f424c2c7f5000e01ba4aac66b0f0908c656e823115b524e6624823118a10fc61f890e4925f1e6c6a4487f8f7621fa479c3b7214d176e2ed8954916b07ac49c489981ea004a0a4c3d90291220e1fe88828abb252452943378a6615720f6c1ed066d21fe3e28a28901f2614651429391e63022146c293051a282a3e5c4ef28a1029605286b2874736ec7be43998732310c1d18be48f8355b44c046ad94063574a9c45e789da13bc56542938526282a2c8c80f09bf24bc8a740a5814a137c00a81d52456004c6f0924289bf029400984de87e31ef43e540a587e20c3c0528209011a4d42052c3f123721644046860b2a3a1ab4a2b8685056a4fd49cc8041016224dc03e80a511161b643638d11163d16469a8830e87e3543418743db839a4dba186c30d07b50c3e00a8146861b0c3c734830d1fd50c3e18783151ca90f6e7e58fd70636394a09fc10705e101e609f8e75126201e2082c10507e24ecc71b435d8d020f648a88a0d07b60cbc35841059d06226478e401586ba005408242f7863a33ca082d11920310056046951d06ba041415780150ec6182c14294cb14f6108488c816b00220f0417b8488888319ac6f6435d811a005408282af05520d74a8e860b0db2322426884791bda29021aec08d0c161ab43409457002a041415782a92a3a112c1428cb71f42397480f90091de210d468f8db9202e0b0445a832b274212020b5c5e707910416046860b0d5a1a146d4808d0c161ab4342868128ae547408280150ec6004c142816b17e20ac4020855306ba392443f829b021e164473a84410f8105ae15a836b04110416046860b0d5a1a143408a7b240a547400a8763050a04145f882b10082151c0b58ca306ba0d8c179435d89ba2ba42444105811a182c35686850d0229eca2b951d002a0a1415a80430412345ca758cd91b3a094c1b0844b0a5a0d7458d8ca311160bcc36c81051fbd0d765788df50a3a37cc17a835c82d7004c9cc816b0b5d37d628e8df305ea0e226f9c0130a3a37bc36c4dc1847638fa642d08721161d948474a899b72405c80d8d2f065611cc45a4645951240aa00ac01506da04cc1ed86450552023430591ed0286074435683c9190a0cbcaac4645802a0234104864486bb3efc80d8f71203e34bc380861b04760d72322c015237200546f98dc122321b1c322901a9b83112c6e04df3802a02341b6832b0412137468c828515d236e2592cb290afe2c926bccd790d490056046951d002928fe00d808f95d2341a00ac015011a182c04782af0d5a28fca938258947f005404782a9011a182c35682af06be4c9412c936d1be61f6451f4df3a3da4d5ca0a83c91c925562047c08d0c161ab4342808f1b5353ac67382b4811f0054046860b0d5a1a1453d945706be112c04782b1264a47b426692d905e613745ad8d06811f023430586ad0d0a1a0400982b50086023c92a91ed14c24b642d78cde802b023400a860b084200341af920514f608b40bc8932802b0234a8e8251002a0aa412682851bce12046d482c11bb100561268251002602343058df317e205e46d994f31bce12046ec8633217e327c00a4de7849a09441af84d11bb2379a6f9c24d056a1a147d9808c81af134447380d69bdf034c369888a9bcf13342678055285507e61fe804f03f137964928fbe9a0f397480f8ef1063a407c6978ef11a0e3dc21eec3dd212d376e66a8e6508be) (ReplayFast.packedGroup 6 0xf341e3817f030a169c446814913a903be102834308964954077888d053623b413d878881df137415283af01dd05762aa8cef068251a4403888d17a637c453580b4814b16841b681330aaa0dd42e187bf02ba02940bc92551b6a0f22052c3750b421bcc46f85e3026611f492a88e707920d0452b837d0149057600983750aaa16841b685c30f7e1bcc32f88df0ab2079c95182210536366413b82bf056e088c28d815d0b5d09de1ba85a10aaa0db42e187bf03ce4a8c14d86f306420d0c22592231a8e00ac92188d71afa27ec13b81af071212ac83b9047124a39fa13bc3dd0645079e1ba86f30cbe19548c088df026615542f182bf08fa239c1a0817924aa23b40f382768bc7488c0bc81e708f9170e379865f0caa237c37a917f0d9623b42ddccef1b3116d632f84828b430dd43eb86f322be19542cec1d90b2f284423e452b847640ea20fc665083d146646f92f283cf0034007801103ce304ca7b4493943a14aa20fd35506e50296379865f0caa46042aa93f52732029428c851708722942052c6f30ab2079c20f94e90926195432f80a48b2731ec52a8aa10afe13941d98b688a572d8c6f540a5814a16bc2cb89c88a3f129475042319fde08c480b448f8b6a3bac2f98ff688771d9421d44419f263be221dcffb19ea3bf217fc2ff1ca10bde66a82f71a750eee00d807e875f0eec1d744299b0637541848dbc86eb0dd40f643ed9caa14ac774438d8b7622221bac38d0451016e02d925528c50d9e7f98cf51de90cce7058ac480ff01fc7758e571a7a3eea03fccf500fe3bf2114c22906661dfc3bc86650c0201e49b689ae86bb2abc2728b94866701e467f83330c121cf4114833300f2004c9b68cc3119d0cce114807922120474359430789ba0b4662f84e515c50b2692c899705a108a666e822900f20af63048cff0e6d0a965f282a115850546595815117c508a603c80130906180432a86ed0dd608a4152835b079a0af41e342a580f2120c32a847d06da07640bc82a4845311f424186eb0dda01e4948844b00264b3c1b68133045219f4342868306ba4b3c0bc81431a0e53dc0e8943511ae1b0a114c6eb0dda1954300822913f225ba15ec161197e271a152c14300b63614a7b42298c0245ec114936d137508a69b686850d620ccc323421b9c3e331c1208da283db01e435941bf84763dca0d6ccc1047636aa03fccf514fe389a03cc079055e01fc0d6821b0cd6097a0d6c07f04360d9c0098079055e07b4152801505662d4c11481ad07b206fc52542a58cd6537c22084808453004c114801483db086c0f6807f00f20abc335808d04bd08c629e8e5c8437051c0f6808d1f66434c15e41ed80fe01e4157866904be01fc334807905520abc240821b1bb106be3cf80c8826f07b46bd407f80fe051a066c5e3153101fe03c807f019a0f0c09b8193002904de03c80cd078601fc332882c819b01fc0668193026d033603f80130d520334009807f0caa24ec37586ed0d52180403c82b305520abc34986650caa0a1400981af054a0ef41ad864704610a961e48d0b06d906be32a801307e2199432a801326da47b427185e512da0f241ad8647035e006c064879f09de164a118c5b300264db40d785e51b1202a41ba41af9aae2a0a03fc0790566004c03f83c3035e023400a81d116a606fe2a68229036a062a0d7c1bf0d521aac03c807f03a20aa400981af1ece1ce43e982310ded06be0d782a4837f004c03c807f07860b24416407f837e023430583070026515c9ea822906d21ddc3bd81ad00fd0c1e0df82bd80f200541f681d906b60da41eb808d1f6629ec90289a50d6106fe03c82a900261aac35481bf054a1f4c1b4894523da47bc1e442a58e72319469f848129f629e43ac81d9258e08c63678a12843705e492c41bf80260b240df836d00f20f2415782a90d56214414291ed02f20e4c19582ed1a1e24ec5069435151106fe96386cd0d9e076450941938efa49a209bc01507ae170a091cef11fbe0c5c72e407980f2051a03fc1bb037d01e603f8079002602345a9854d04520f5c0da81ad07b2530c091407f80fe051a091c8d7197101fe09b836b00fe1ce403c407f826e004c03f89a9024501fe09b86692ac601e48ed870d23e2004c35481370cd2214403c91db259e0e342a6870d082e01fc0c980790a9a182469f91ed04b20e3c158924319bd064e632848100ba42fc39a86391bcd04de00980790d5204dc066c6090efa32c437686eb0e1603344e04137826e01e439c87d30d52004c304819328061bdc2408483084600348f8841e826f01e43048013026e06be3e98731128904de35480790c12004c8ed8c651a7e1c3438484810906105c96791ed23e230fc1b6805d026e1cd2066c999147902965a285b281170af4783407f8b4223a42ce808b25f6126203cc0a5259e041c03f80a50d521aac10d8013019a0aac9cc93f5028e47b49b6817924b201e432a86ed0dd64a542478679187d01e605286a9019a0aac0bc925900fe1aac0a3821b06da01e48f682b1020e21442408483072229e4a7988d71a1e53dca1a8fde819b0294083807f019a1aa4355821b0026051c9b6836d0eba06bc32a86ed0dd624ec27185e5061e154a0d7c07f035e070e1048482835f01fc10d814706da0d0c8f680a5020e033435486ab00260ad4240848329f6105c09b8d0f1a9e))) (q (q (ReplayFast.packedGroup 6 0x88a19ac665138d088e80c80a92869056e0a880f5018a01e4785813324aa0f320a8c3710d0a03d4062807902b6051c376936d0d62177424a883f0a1e13341979151066a11e473a86810caa1994375869323da495424489d51382088c2da8150899b03d403c883f0cca271c266450f81ea4b9c266c0b514be26ba24ac0c502b611e4a0a80c50caa03d403c815b028e0dc42ee86650dda4db4358897d08f21a0cac58685107e112c3b0832f066a125450184dd1a0e01e42448be8892b0dc434280f5018a01e40ad81470dda4db435886550cca17743b0832f22a20cd44be84790d06562c244902b142e14b407a8ca519663c2c92a8592891301e441f811504ad110e3ad857086e303d430080c500f21ad20adc0c501ea2742062d36d0dda1bac30080f500260dc4354815b0f860314313893b129217948f88d72818b4db41b886a902b6031437584430a421bb4923444388864db41b886a902b60a1406286eb01ea153c24482b10556125426694e9273616643d08c791fc912560488b0321da3fbc7ef8ef11f42402424a8c8b15ee073442f4495873a0eb42874489818a0dc49b686a902b6122437584948a9f1bac290c2b30912125626984cd010e166464d448985de125464d4443818a13221b8c6010d6a4db437686b129ae1de40a340c5a9d603120eeceed19e63b2c77981dd1dc9056e376860101ea004c20485210cba19ca062c0f519ce110c6ab8601018a1084949800d02b6524c55a84e9202d056e35486ed0c0203d400986292472531c1b18370818b03d40628ce70886355c20586010c6e051c1a184890a9e48e4a4989e7156a2aec55f958b1082056c55b454f828e4db437d448981ea051c062936d0c021bec009867c888703d49b686eb0c0253ac94980c50912051c2a786fb247237ec0bc844322611bee37686010ef2257a2a7c60101ea004c2a7867da9ae1d5a2a7d36d0dda1bac07a80130ef210d4a8b84c70d624cc43d144898c0203d406280130d521d5c35482850c02108400680f529d603149b686eb002605e40a384d31606153c8988dfb0ec6194c50a89dd0911153e3148da1298e3abca5f444389a62c0a062c6270c0219cc0a38779018a189c376860101ea004c2f4813da6da1ac2062c0c50bba19f2062c6270c021bb437580f5002624ec35481bb028e132409e84431ae625249b680c4827b1804339936d0efa1d3c3008013086a17944dd8949027a06e4445939b140e1dd42a780d1160906ee313860108424a4c0068ce5088e3a640dc81bb0df6222a3d6c5410f59283e3c28d1a941b11a467a4a0b88f253aa504c4692a9d117e2f9824108be27fe027893893f703d403c40ab849e02aa39ac0e30e6927e607a94cc93ef094c91141a38a7a11a40d149eb8f7a1f5c6cc49d993d621745b349d58c16286c67f91db116a3aac26e49d186ea051a4e4c079057d0d1e1a38ba2938f4d5c31247899b1e1e224e1c04d046624e228fcebf0a3e3a424ded3a3077526c65618be700ce2dba4d7c2571d1e0862450c0a115bd06de0db88a0934b173c2e58d8d1c051006724934b26090b0e20082c2933744c48af8b02933303d402d47b3829647ec00d8b65034646ca10cc219165e03d454d82370712086610c92408f2f102c241421981ea1e5c59c87d70432491a3cbc0f50f2d08661ca8a9b039a26642e088c5118623fc47a899b0d262cac39392030f661e448cc8b37163a0d4c10c8a491b5e2ccc31b8b35026a4d5498b499b872a266c3d847978f2e2a6c4cc81cd0d3a561c3da8a391336541c59d499b8e4e2caa3cbc69d133203d454d81cd072a4a5c3da8796933313bc07a8a9a83e70f040f94997950e120a131cf491806098c178496f97b2289c5b7496d8cf609aa4a0c2b92aca09cc1e44581937a241a213c0f50161056e2c08745084e056a192c6690cce0c9249cc031276924ce9d08da7045924b67e28d2304823b920a4c1b3029124967138e6511d3090466a48959b2633041208dd0911b33346a245c38b863f9a444d49f1ff120e66318ef8905b3fec69d846b20751e7ea5c8dd486cf3e2c77a8e6120620c741b3479b8f6e440a3c6c605084109f609f88a102c21e6c13e83908f132e1478b475d8b96173c4cd4759aaf22c1a315c62b040d1cd6371892c8e2f12848064715923e2f92191c32308b62822388d0350f4e40da28dc51b1cad1c265e986388c5f17d42f6903a8ad715ac31787110ec1029650580a48dfb1a7462d46ab86fa04fa226c299089a095a33cc6fd088d01ae026806a868f30f41a7834718e1178e7328dc119a9170e81d87a7207116d61e68c6084fb33c413e85dd114116964e190d48b4345e41f143c58b4a1f141e24597869e0d1c5f9451b9cca11ac66a438987520e2220fcee91fb21b0c67a43dd9caa3ba47ec87af1f710ebe4ff8fe287370234359406b80d600cc9f04399890611f4313859687130ebc51143418f861eec4d843239a6e117480142a58656483213dca5727de296a13bc39b1725088e26e838f073107ae47b91e11a09079e0d883cd07920e4c0f58273123106167fc903d1f8e1e34733417f9ff233d477d415d9ff61e9c7fc41498372044406940ef84ea0ada052d2751721016e1ba841f27b602942d0836d1cea1d7ca27922900b61562052c0a506ea16d42d0836d026615542ac86f311be460432a815d01de) (ReplayFast.packedGroup 6 0x4f8c884400380062e4a062c36b06d24d5c1a180f3018a2f345ce8bb91e5e2f42079c2850a5a1acc446859e818b03d41b59255025e04c49ab817902c20f6400980dd018a09e416a92bd12321f243df87c50db644241c793e301e6377c02294390c1e0f142d440f3a6ae01040c3848313fa40aa06ec28502c205bc07a801307260fe44da95590f861eec96e898f0e7a3d2422794950bd6183c0c38e63058a27ba062c36901ea0dac1a182611702006c38e836901ea0dac6ad8343018a0f8c42a8ab2818b219c47a9332802b005415f40a587b2004c581911922be131c204409b89c606da04ac683025101961e983cf17e5007601b823503c9002e2498a1e800703140e880f5155e13ac0e685bd118a22c4001800b01924d5c5cc87450aca04940a1400ba24e2e3406e80a4800705bc005852d01e6000c8f088f7100203d455784eb018a07342de88c311ea231445881d1089613ec07e8141012a0324a73912717322e3428492af08561e4400e871d0e5e15542f5918722c20e54921401d934e268c3c88065003a103c9e44095818a03d455784eb001603cc0a080fd02de14b40018801114607342de88c511fe074404a85110dfe026a04ac0c501ea2abc00580f30282269c4d1812b012905060b7852d0006200445180f5155e07345cd916b12c6101c382839525fd04ae095819b01fa05bc2968003100213ac0e685bd118222e40a084110fb6123494241418ac61d142de88c5110e11d431e8140812b03d455784eb018a07342de88c511621d142b3816f001614b407980031002228c47f815122d61db4228809482a303d455784eb018a07342de88c511621d142b3842b085a002c07980fd02de14b4001916510ee200c42c88011186224c47f88cd134e268c2848151012a1c8c40d848b0d3212ca0a8c4111a421f6c3b980bd02b20d5c3f741418b7a231445888c11172096c2848791110e066c0d085632a82194423a848b0c2e206a079c0f5155e13ac0628ea681371c0c284877102822e6204ac16f001614b4001880101fa031407a8aaf09d607340e880650e0a4bfc1ca8407173614240524065914616f44628887134e268c28885130f22007497f86990d3a1a8c1ca8b9d10364b943a5842b172211d41e786170ca1002e07a8aaf09d603140e685bd118623d444988c5116207445cb80f30192025427d94e7173213f427f8b9b02c6026c00592af00c9026e39486a30f624b7c1ca94a6812b03cc06480f5155e13ac06281cd0b7a231445881d1012a026c052d2651731026e2ad80dd0a4e3abc5c6409581ea2abc27580c5039a16f446280f3019222c40e894e717320374032d1271719002e5cb80f3019213eca738b9909fa2e6c280844b00da103407a8aaf09d603140e685bd1186224c46288871192269c4d1842d085615840a8809500ca026c3ed800b08ee236c40c86490f1e1aec65d88d480cb03d45578095172e13eca738b9909fa2e6c280840d039a13ac4d389a300ca002c40c878f0d324a5c31a8395090a541c63680a482a32e5c2068aaf09d64b7c25a869d0d4e12145ce8b6f18da543c05240f3972e1c943b18b97081a03d455784eb018a07342de88c5115e112c2a1806d0e724332062c57d26ae2e62044c7bd065e0e3202bd2f9121d009e37586ed004e03d400980c501e61aa4334860100ae022421081bb001e1264089c17909a5022604486eb0dda4db401380f50026031407983790bca19a481489bf099203462778b0481131bac9b686ed004e03d400980c501e603441bc8285028e094c11789bf064a13243ac4057804e051c128808910a61bac376936d01ea004c06280f30bca034412986570cce19a430080572b162c0c089815123da33ea0a8cb0306f2138c2d7815119ce0ad444e83c10672355c5294151937e16a2089c6eb0dda4db401380f50026031407983790bca03440a840898dd61bb49b6802701ea004c06280f306f2138c2f286a901a2051c12886570cd2180415482ab151a015cac58b030112044c0a8c55302b5022667d81b305aa31b40444113a48616ba062c0d1004e031432b866726da1bb4300815112bd0346013814704a2031432b86670cd24db437686eb0c0203d400980d104461794a6585e9116a24ec48e86830d6215ac2b7958b05de044c0c180b48447505407a80130c02009c32b82230bd21a0c3758669066a108400694ff19c90cd69b680f5002618040138657044617a4340868301a20cd42aa88268447034437580f50026009c32b936d0cd21bb430085dd06f20ddc22189490376281a068c6eb01ea004c013865726da051c1298251018a199c33486ed0c02088c2f285e9116a24ec34186b10ad6562c581833501a24a4ca478d0681a3156467388a701a2115487a40d181a22b1a19ac6eb0dda199c4d542238dd6009c9b686670dda088c4d585528447009c33486012526088c35a86830a29088e30080f500264db43548d8882b70c9487a415199fe1d8209bcc8d0fd1031609b80c501ea004c37580270cae19a49b6860103ae1ad467f84090d061a143af8d6729c619a407a8b030ebe199c33480f5202e21144538133100a02d209bc0c5004e195c37686eb0c0203d400986a9026d03161af8027818a03d40a3837508f201e430086b50d06562c0ad86eb02a232fc323866526da075c2048cff0c4a009ca0a833514be)) (q (ReplayFast.packedGroup 6 0x3343eb86f503861b348af859d040e03343eb86f501ea004c0e1865f12461c3c78591990c5a457c218954b015250d40a742078fae3c2c06686f5259e076400d8207077a05e451942079e16466406687d70dea18b40e1801b08961b2c8af81d901ea05e46838a3318ea02d413180648387466421880cd0fae1bd436686730c0e18142db8cb11e16033496787d70dea1b2c8c0915f01ea006c17982f506fa31d41de869514420fca066c1c313b64b3c8cc86930862076407a86eb040e088c1de950f00f20acc9328dfb1aae0332111c6cf0d961bac07a86b50c161824114846317262ad45e28bbd09b61c9c80f42079e16466431689db259e213468881f38d9e1b2c07a8b0306ea01e449e41e19a2a086404f8aac8387009c96341bb806200e467141b788e234ca0d0cd0f04b22dd20cdd2bd0c664ca20cac7cd0a7106468c5894c831b09044ff4185847a24e20c1c5f308d6270a039c0f506e9008e724802318da01ca0add1090239056621984410eca28120a8c191135d050627a919a8257064410c41298e223f92092c0f5016903fe01386f480ff17249088264805731e4627823715bd00760a3802b03a2449c17d877b024a04ac0bc925526ae04c400e92bd05aa4364240401d824a4db400182fb03a2449c01581470ef603fc03f812b025203d403c93870896070c14287631a1e0ae44a893bd03e601d400e8f651d9638fc79e8f78803b36040f0801d1df2389c7728efb1dde33cc30d80fb0bda0ffc02687df0c9900760a085f3003a270c66041419cca3f1481c8a77089104ae9b6883503a247b495d847f0a6a1c2c03b41298056051c03f812501ea01e417d877b0a5a070c15c8f67050a000c0e89127270e112c3b187970252183c493873d0ba21c2c0a0889b02560b2c24341418282399400e8d82828305040ca801d060a36f20a0d02d0a664092095ca8b1ee904a6225918514de395c7758c6b1fed049603f80a781ea029a083ce630a7a40aa07fc0f5020e01fe00181d1224e051c9c3836905f6112c97e807f0a5a0f1c04d854d01bb0f7403dc8f300f501fe0a382fb25fa0da400181d1224e4e1c225807f073e03741f683dd17d6530c3079113089903760a38369014b000c1e3407f828e0bec97e836900060744893807f078e4e1c47983ec80ff051c1b4800300fd026e0e891ed031901fe1e3807b1caa3f8c29e85331fb2249c7f0407b946e0e941d88c42805701ec0e88179224e000c9b6813f24aa051c37c82fb089605bc07a802b06ea3e2c0c2807f1a8e2a0404784af0851023e07a8ae880ff006c03f402ba4aa051c37c844b01ea082451f400383a2050c01581d102c20f6407a813501e653940a382fb0ef21dfc37c8003004e1994517801311021b441ea86cf0cca02944cd85811205000e01581470df20bec07994e50136074489383d901ea004c001844b0cc6196421a80dd011d01fe8fd87b300fd03760a386f901e653940dc83d903a2276400d8cad0d561dac16786dd01ba11f4103881081bb112c0a386f901e606e407a84791a0e133c2f38c03018b01047944003805603cca72809b01ea0bec0a381d1224e04bc19d82f500361be457491310005026e015807b8efa051a015c02b028d01de2a6955280cb13bc26b8ac8805700ac3bd81d1224e49540978d6b00f60194079813102f20da41b5816107b2343c1699477106a45ec29a838306463d9ca61852d08fe50141ee402b80f601940799255025e04c49ab817906d20dac1a181d1224e05841ec836f01ea026c3958d0f05a651dc4ce917b121625842eb939f003624b401580c50a5a29ac03b8ae900820a5c38a40c5906a0c8c240899081374b7403d806506d60744893816107b21f4c4c9407b81e64954097817906d20dac0e8912702c201ea032c0f324aa04bc0bc836906d60744893816100ca01ee4ad820523a24bf42e792c925ba44242bc82d5259901960799255025e04c40bc836906d6074489383d901ea019488480c5195a2d4404d85dd0b9e1f4c35782d501ba2ab45be807b16d903766b48e4903a203d4131827d2216154c3228ab8818b0194079935706d20dac1a181d1224e03746b480c5041a006c5c68b910b422e62032c0f324aa04bc1b4836b06860744893816107b203d438e8d6b1ad201940928b73155a072c1f0886510ce46d447a8817072625ac13086d10d9e2db407f8b76824b01941b580f303a2449c92a812f1ad603148bd8cc30bb501961b5836901e607448939255025e35ac6b4877b026205e40b083d900ca031441a917b0a6a0b4c7b383830a5a530c6ac83dc80cb0da407a80f306d607448939255025e35ac6b4877b02624d5c0bc816107b22dbc03283ed0a6a0e0c16940f383a203d40098db3249501961a1816107b235a40328b7116e62de45568b7d0e9a072c1f0886501e61ae43e288d307261e441308b7b23b204945b686d527c504963e08c6c81e725ac16a878b17f22db206ec36b02c24b741c783c100362dba062d255025e4d5c0b080c50fa6037407992dd0f020e4c1c7874f14d625c49aa40f381ea004c3e982850e661cc43bb892307aa26e435a85da81bb03143e9828524aa04bc9ab817906d20dac1a1915b01ba2604079812517962ecc5cb88ad0e3a006a092d35724aa04bc3e98285130203cc0b083d903a216a40c5864512a233c2079cc6d1342) (q (ReplayFast.packedGroup 6 0x2672214d36d128d01669b6805888334db43644415a6da187a208d36d0bc1103e9b6914888134db420441c1a6da0702086d36d29ce1d4c0868946881b13e4a3743f980f2339a0c6cddb1c4e39647328cd506ee06321f9ce0b16e50fbe0079438814b02941e643db88ce22ea1ecc9f104320ecc512430386020c0c73443d78f8625fa1e9c0f516050f46468863f09e61e6a137c00f04dd011620b804484df007c13741018cce04021e3d0d30bd104ae14c8e8f02550f1636780fe873f01e44f3439396920f32004c0091cc90ad637986d8822304442d18bfc8013002473441bfa6da24a20d6c05b06d900d6687822f073e08248f98035035a37449c2903909560fba0d6c39f045e343c10491f3095a0fba01ac5e3073e08bc687823b035a0e4c01a8dab270a47247bd87a713e500d60d68393073e08bc687820923e60f1448d887b101208ec25884a71ef63dbc7bb860d109a1a0c8a589f3001e00d473e81be835b0e7c1178d0f041247cc2f8823b0c224bf4a7781ad078e3dcc1e889f302e20ad4a4543d1855e47d21e3cd0f073e08ec3868f770a9252d21e2c5e30a7a522a0dfc1bf20490e7e69b8d0f073e00fc0d6822f041234a42568d2e873f08bc68782091a52452c3068d39095634ba1c9cd3b0a563df21c6c24d134a452a1c5d3a11f0e42fa1c3c6cf265235021c1c03f13ee051a0f2c76503c90dfe34e8b1480af09b41c581b300ad0de69b680411a990dde2fc85f320710b2e18e82ca86eb17e417442c38c360b0a1b8c6691c550d769c0903486af034c267433f9ba6038c80e40778e1e01da187c04d06761d94187433b88e62572187d211061d0cd607a8abe865f0cbc12982091ff10cbe19782531a8e374a197c4ad20390c8e2b98a7886231e747c8430f84761ee2177c25325ed0b762bf85be85ab2864913427f8eca3de20aec15d1fb106ee013811c811b009c337808d273d005e0dd8e33005e3402004c0170c1a399c0048e5704fe00fc16a82ad1cc6061c92784a51cb50b5600b860d1cce1e9c72a427f802e1834733800900db395c023c4b11b05005e73087650012395c29d871d08ce18dc2e785eb1c4e185401e879910e621ec43b88750fba1fdc41288e50fc20b742e48e531c7e397400b832b19aa09fc12093eb0fca39644ec8aab06fa33aa00bc71d1ca2006c9b840098c26389c4748e6100da1064225860f1cd2182c73380091cba1d942e985cd0dc612bc2508e630b8a360c72d88db272a020c8ce88a31cbe00a42c5853101f2547a004c4150896183c734860b1cce173400b80091cb210f472e84990942396a004c019008e1d942e785eb0c32002416a8e5f11b6485c3ee843680db184c71388e91cc6182c73382ef00da4a9c72f8d83093612a472d42ef8c1e39a43058e670c26173c2e586370a8e398472f87651cba1bcc371846d178632843c283610012316c72c801b027235dc17a42d58c32116c32642d39ba212bc80d42d18936151c211800f00220e1a032c0f500c9021e04380d309310b2e01c87f326f6261441142c9862208f49bd429781ea0a5a163c0f5273104e609c8a70856b11a429b4297855a442a0dac82300720c742dc410d836a043213fc60126a505a60198a0881131f24044408582d2293a02ac055010909e63e3887e8457102c40842258456175c0f485cb09be089212fc1cf01ea0f6a12dc457097908a62d8825e821b069c086410b82160dfa111c5290b21037e1ca80de840f0e9451d41c3862a0b1a0d7c19d11e103fe07f86f6831f3154272863082af0afc1c4414f86463582066d21112b9016e06686f300b602be0ec926480b73c2c96787d72332276c218814f00b60ef4a878157015e0a9c0e180910c6e03341ca8343031e1ae437a418f8192262c0c781ae83871b4419f82c8835f312c5a583d10f26054c409418f8192063c5c78c3b182e15fc405418f8192262c9b388fd0afe1dca0abc0c90c6e0d0c8cc87d707ae03d438e8cb10c42270464f86b90da21b3c4c5876f11fa46d49b38c17171e30ec56d94b1188d02be02d950f259e0ef40a780cd23321f5c78580f500261bd48bf88df22be460436686cb0c5a02bc32f892302ae082415c84c121be2f3c00f82f104120c3c53080a9031d055e057865f019a1f5c37a86cb22be45fc02d92cf077a46640ec81570446452a0abc1d9057213043e78017026a265a057cf0b233203343eb86f50c5a1b348af917f259e016c1de814f0862076407a86730c0e0ae43e78135133609da02dc431029e03348cc87d713b603d4a64815700b6535c0e186f522fe457c2c08a59279e27bca4a846515be136c62a405b82ae276ca64814f019a466421887d71e1603d4114920d00b6549437a88df22be4bcc365858106ba524c27781ae80b708a432f815713b6532406687d703b20f5c07a86f522be4604365825b00b6004c103847d001a005c098871304fe49540578f4884b7053c07a80cd0fae457c0ab89db299208a437a86cb0b0210c439c8f8b05a108a6066882e82af03344178157029e4b3c1ca89db068603d45618431019225dc22594c9019a4664785920d12de12ec7ba95250a32286a0abc431029e03247858be101ea2b0c8cc8b6f02ae2f9a0e1c5b70fae03d4009860512461bd20a7c0cd0fae457c8cc81d90386197c0a7914b0412088e0069265132d081e2bb8996829f) (ReplayFast.packedGroup 6 0x36aa1b0cdad1a2e37721aac44b061e0c2418a86371b7e36f423f8d9b1b550c3e11d830e82371d9401c831d0fe64b8441085c711ca046a1a5d01b048634ba19cc03704b10c9607a8910854f089401a427d9c6e15047aa418f8792295c1e64037828e00dc13e817906be46640c794e30cc219a4013865711be296407f8b2d09a61e341b8800d00224de409a8c9f26ae477c17a9463057204040a84037831e00dca7186670cd2009c07a8b0311be296459689070f1a454c00682b919ca238a13ec18f0cd2009c3678a59165a0fbc3c6418f828e063c13e80f527ea00dc19286690cce19848b094e306be1ce47c589e30036392404491f084fb00dc0c793570649063e334866122c20d2c048803729c6199c32b80f5002646640c780b527ea051c1af91ed04fa0ce464f83f105ea556c2648b47189e50b4622427d81ea19a4333866129c600dc8b0834b031e051c8cc865727ea02d4009835f23da09f440382f484fb037c1538690831f495489481d1284e4d5c0a38179030e0ce44eb80a704fa037a01bc6610cd2009c01b9161149900dea718027045e40bc6e68ef514ce12a401b8d7f06e2402c815881d1046398429682d10a9a228c8f09021031e40c21a5c0270f7e1b3c4f4428ba07a0a2c7d5418f863a1bfc4b184e722e105060a0818e803f007c175828284ab0d8412a4345a2725292193c0f50026248a17fcfc71df60c1473342df807a2794775403d807a00e472b40df87da037c17f8e2685b73cb428f83171b490aae81a8ff50956406212dc35504b6130c2cb8b73068a2dc2150c01b06560c4a12dcbe516de0d541a584c317c1092e013845081a313a40684239839225944bc8af71d86031c461819d1699084e013892b047218243e980f500261df4125828507f20ac403c82ab056604744a291eb08f61cc438693d308c651cc109950f0b6633e44a142138d9a03d4009821304b5092e11c87d30eee04f448942498a5e3f8211cc02702b5085e1958486842731e440786a483ef009ca8e41d388ce17c420941cb8bf60f948ee88750b8e23720b9c69d0d4e2fba0a2c4470996103a093c3c3017d04660e880f5002648ac4ca410d807204641004103830e2962080c7bb1d5503ae2ef814681c32a4ca6b40bfa4b64952057c1310285019e05780f515aa03841a18369184a072c03383e1072a0402033c0bf185a03d456a80af01c20dac5c3806718360d8c60f8369184a0d0c4fa886d0ffa040c0758c330fa605e427a81450afa30c408680e7167d03ae43588eb10d2498c933806709ee190c37480eb0dce092c12485f9033e02f43db867703ee0c9c09382df0425040e05f8c2d01ea2b5405780e106d230941b58b8710da1ff42708c2f10d623ac35c86cf186613dc32186e6820302bc0708c1b06d230940808003167e0eac05f8c2d01ea2b541b58b8700ce349a080c0f515aa02bc0708369184a072c60d8363183e0d0c611839705b60f84434926324ae30c4a73829b1f7103860578431184a03d456a81cb020202fc6168b8700ce040c31b80e107d221a4933824b1a4a0922070c101184a03845c34103817e040460d8c25170e30b4057834f0206085c61986431fa5040e3c291f70f7a1d543a78487296a08e2080c10117b602fc61680af01ea2b540818c3318ba2cfc0018c2301ea2b540e683a509ea4a6a081c0f515aa02fc61684f502022f6c0578667233230941d8946f0afa085c3a98c30820302bc0b98103020230ca081c0af086203d456a8c2503a6307c0818891068a306a081c0bf185a30942be8c3118360a840818b3e854307448d641d3815e10c461281d3054230ca0e9c1d3015d0a8605780bf185a03d456a82a1167e000c1cb8e3d081a15f461842a19836040e1d5878681c30d3c60d40bf81ea02fc6198ad509f2038461281470686247a070c0e1017e30cc05780f515aa541c0bb83bd167e11d460d40e98902239c01a40e181ea2b5405f8c33015e13e40e68bdb18ba2cfc0018c23074a4a6a05fc0af0cca1bcc057866501ea2b54349807917b6073427780a10b82230c4498483081612e2057c0bf015e309205fc0f515aa0a8461a80af09123092057c05b186a02bc6128489186602bc61280f515aa20a443588eb10da225c3fe848b17b6072c1e8844b186a13c405086a1020603a43748d87017e038403787f710f6246c25c448b98661a7407a8ad509e20f4403c901c815f30cc61a80f515aa073427c848b170e1904246834321e202bc618448d986a30cc2458b870c8203d456a84f9039a076460d835321e246b4618448b986a0d940ec91ad186215fc39c9315206111d67448c2287a330d46168587185a30d407a8ad5039a11d4619848b091a2e1c1e883531835123661a8c2d06ca03d456a84f526a212345ed83bd2ade306c611880d167d123631f80f515aa4d0446388eb09ea1a7a245c0f515aa3094244814488eb30b461a805b184a11d407a8ad5184a13d48a68c1a820703d456a810317b512261a88c1a88ef18dc01a4475875a306a232cc670e4e32a222dc30526b5065629c81951d6239a222bcd0900624eba22ad36d0cf109f69b6827c88a34db43b5413fa6da04fa227d36d145911369b686ac88934db45174443a6da1a2a1a0d36d068111069b68c68887b4db424b4437a6da233a21ad36d0bb110ce9b689c0885b4db44c6442ba6da))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac2178bad0f260e8407a8abf039a35d20ffc0f5157e543c037cbbb00de08da0f5c0f509de2afa0f4c0f5157e13bc0e681e92a1e1f5c63a924916fe2eb41ca929a83d303d455f81cd09de1704466886f06862eec9b480c883bf358c6e641c39a8e1bca0d2c2c1252905c63a491c082cf40ac69a8ef705023fd20abd119000105267758cf308d63be2091c6890d1a2a4a088c0f51391043632a8a2a821306446b840f9872a055a067c0cf00260d5a078cd5f21e9027607a82b481274464ac58b02811b14b40cb864480ff166c95a406f875a0322035c3e70d2d01561828cd480a32294658401785420e8a003cc83099e1c3438781488003000400b8209000e36dc697806b203e0004307805100aa34fc3b1890d1f9a001c80d8ef10be6397401c8017202e11cc8628ffd237601fc7b840559cba01ac80f800100aa152c80a80fd0a5a001c80d8ef10be64dec0038db680ab0144035901f0002183c5f640519de2005c003901b00d6407c000860f1cba405c65a8fbf01f60c140288f7103d201bc6978db700aa11cc68481ff0a66115c40e8823202a3ff441980f70fea444c386863311ce20d419d80711b9217a41608321000a012c02481c5013a05c433a826905ca0b9c3ca81a480df14b402acef1000e406c72e8db71e7901467df80072036405c02884731a5d014672e8305000e406c01c8235117a208c3fa82651a5d005e003801704b2014466c8000802f0154126801680ab3bc4028822f000e406c035901f0002183c72e901717da3efc79e8533124e4052028c06b203e00042a69018800f001c00bd2a11f99001e000806b203e397414a80f10efa3bc4697801703be001c02895251ffa0ff4027806f1a3211ec01280f5004e0e1c7df901d01f617e402a8201021a33dc40e87db012637249c7901880ab00041428c4d0abe241c7ef8055008211048aa406f800234bc035901f0efa0144a928ffd009e001c72e82951de203c47b8913106ea0a4480e82850495014600390171cba0004697806b203e0a54778877d01e2183c1178251006e3dc4026829104ca0dd414287f1203a1f74286834100de3ff48c180510ab64054386854b0c9e280c293852302ce0424088406fa64a124a003c0011a5e01ac80f877d0c1e405c225845d06f6189c7fe40019cba3fbc01d8231202e34bc264808d2036120c000891b0be23bc45588db7000e21ec162828f0f5e048c14087f702de3dc47df828500de0cac1e5837d1555023607c838300d6407c30192a11f9a1df4129808d14b103e680b8e5d1a5e13241188fef00d6407c77887af1f7e00947e6890d038501ae72e806b1de20c742fe80f91fde07ac12a84c922620b8c6868fbf0e32405212ac0f91fde39740358ef1063a405c29f8a0d1a5d082e52c802715d507ae07c8fef00d63bc472e831d202e14fc1058fcc81f3051c80b8e5d00d63bc46978169203618142fe831d0a7e1c740f58d072262112c22e87f326f63ff40da80f901f6189c80a8fbf06f6392414d88ed01121dfc12a83d5152107ae80b8e5d00d63bc40b4901b007218a412881eb0ec63464013822706420cac6f24227844e20bc1b641eba02e39740358ef10bfa0c7401c853f103e405438c8fbf01f607ac9b841698a7e11cc1b0406b9cba405c0358043041234bc0b489f7049a406c7b882fd88e60c3a0b4d0171cba1c7403582091f9a1da418a80c912aa53aa035cfef0bf6397480b853f0e3a34bc26480011c260b8c80d887310f63efc41987f705fa3dc40b4806b1f9a27dca64803f1b920c0462c82af14b10c0614290171cba068c6868171012640547ef829b0fda0abc1b78fa112da407217ece5d05c63efc1279223001a025c0a3420b9a5e070e23484c4829b017404b413981ea3ca2078cef1092a2cc2037c48d1a5d001e51483db1cb9000672e80f11fde34bc48d887b0fee202423592510c6e00cc0a68fcd069633443e8806f1ee23ff400380010836070c80f870f05fa52d480c8549027105367f7891b10f61fdc2358637202e05347fe8d9b1ee200d49f8414d923621cc3ee814d26fa40520a6c6371c921c641908f71006a0532078c497203e39747df80fb1fde494431b84630be248bc2c6830102de3f7c1058dc901e229641578968892f39747df8fef0c6e118c17144959de20c140128fbe8927189c1bd43db9f9a3bc47f7901b07b6405a246d48f278a3ff2245caa515be2bdc58487270e7d0e2e6f782230715122604f80a10431121e300837a805b00b42f684710e6911ee37c8146853f0a7c4c4883c85fb397418a890d05fa407c8f28fbe88eb17542e6837a88a304d496b412b857e04aa029c12b13b2151c4d88052852300e49f2806e80a3014422e829112b9066629f8198888f12bc6e8402b89ba00aa206c40d21f5103ea1a958b12210dfe277837e881b42243d390fc881713a468943ef804e0fb607a81ec87d3253c7ae437b8ce600dc33640b1808202d405883f92ac9047608e8027296506960a981a510c20dea08ec6d102390f961d99274825b4dec4118007025909be1378f3087c31c04184948685c32d3417043d181ea01e41d2c0370de50e5e36780f500f223ea1b8c54d0c1e1074501807919fd0cde37f833686c317bc12082ca86ab0c746c9831b062a112c187876506aa0824117914306c2223c37185c511c21fd40388d2b1a2e) (ReplayFast.packedGroup 6 0x5d44568bd100fe2f5204cc0f5157a073448885c1118646bc06d8b2701322eac05583e5177203be1de950681b703d455e81cd12221704466886f01b62ee40e88003224e2eac5d2839d0f062e7206dc177015703d455e81cd0196244444680a10b82008446188cd164e20ec47a886f01560a74984928b26ba09845ea8bb90c3a2eaa055c3b7173902a63a7871a812717342ee86831905021e15b805280bf00dc473825480af009c01b805f0b6e32c402b8053056e0afc0158475277e021ca9289d911ce000407a81410d9e23ec07984c91f1635e420f40878002021c01b805f0b6e32c402b8053056e0afc07a8e4f0e12024a043c8df230200dc02f805700a60adc15f802b08ea4efcab280f5002602ac05492e7015a0db46cc80010d360bac0438092815316cc015805700a60afc15b805f230202ac01b80f5000202a420540ab806e16dc6588475277e03d4a5f89a504aa13741c7950b02822a3c2d6840c80bf014c08c805b11be015c02982bf005600dc07a805f016233bc4cc80251b31017e05585b300bd02ae01b805b06da237c02b8053056e0afc01580f500264ef4a7980ef0b75017e39c865f0caa015c0158053006e017ca9288e7015202aa02fc2bf08fa010439c956501ea004c46f86b72b16460402d800102f247b41b6888501b6017c292832b032a0c1a06dc16519bd02ae9d182db172d015e015803713ee02ac6a3800f0022015c02980270576199407a8013006e237c02d836d1b32036c086827511dd036e2ee82ed0505015e4fb800f001a00dc6a3802b0c0e082402980f50026015c3be8653004e0aec0918283127e07ac11a86cf1aca523c07a91ed000250ec7c588071931015e01b8d47005602ac303820900a603d400984750b6e0bbc39b862700ae30fc013810b259200046bc8d7d01b62b7c16b8b0880af181c01b85b7064e009c47d402b80ae0474029803701ea0b74015802722fe4a8c07882090386266415d8261017e235c6be882b162e2bcc22c867f154d03c636889d724aa03d40298027057e02c40158053004e45fc951844b05ba015c23e88d7105605e48ad814d07b900ae01592bd004e014c08e819b05de0afc01b82552a4a45fc95194bf05f2274c06b88df08ea015c36889d70aea4e5407884dd274615644f1402b805605e48ad402ba8620474a5f8605291e009c029862905de45fc951803705f20b7402b80f50055015e0138603023a00dc19e80370c6e015c1048d4703ed015e07a801300a61b4408e865508661f5c225802500ae275c01b82bf056e09c408689eb0e72089c296822124aa47b446b8a31126e01041ee41eb81ea004c3bc888080a703d40f580b5061e00dc0298e2b0415014e013918101ea07ac05a830f2992045401b83290c0a1084188877d00a50ca607a81eb016a0c3c01b820a862303d418794c9004e04541a1860506f60c0443882e0861f53240138115006e19941879525000201943678112861f03d40f580b5004e18dc0fb89990b663012170cbe501922b0c3ea8be684ef1f8c00041eba992009c97382e1006e0c0492a8133026a11ec18787d30cca457c0f58276861f04cc01b836c85c3532401381150002019401b9329183a4af426891bb06210b76013882e822b0a64888828505ba33c436889d701ea045216ec2850532444434780f52146010440842a78c4e523a0fbca59027b04f401381f7206504f609e839a83ef18240fb8403027a0e6c013839b000240947fb80f500e640b4231852f01a207cc96384ad093e374480789f927363f9c2d38cc9016a0a14158883883ef04f41cd80271fee084c1538dd0827b18240fb8ce101ea07b403c83710fa61ad43bb813c83ef40cc1f7800103ee339c80684a31b9d0a9e256800084933f8c1248fd88527189c2434219871a003460540cb97de0a9c07a8acb043230441708c150afe051c1b2835b16fa2fd4065885711920b72065c219182215fc56580cb17ba0c3c48288c91166557c95794ab05250c3e1a1933f041a11dc79f42e188620a9e15380f5159608646088bff264621a4436926311922fbc0a3834305c23054261836b17ea2df499f9257041a0b6401a877d2992006a170c0f50afe0b762f3955e854f0a9c85d8bfe854f2fbc0a383952a0e305407a8acb039a086460883430e4e0b72073c3f501cd08669ab821901ea2b2c5f78243877206ba11dc24304760ca20a9c15305c106be0d7931e8383360c6ea85411b8503be17680ef021904ee11782a681a70d5c069808302760702109c2130de50c0e104914307a253aa16ec57f1bf248cc16e430181be00944ec42e786363942172c30318c10ad6488800085230f0c08cc1d1028604640568a3484cb1b64000426387a600020abc0f502ad095601b8386846b1eec1eb423187f202d20f5c0f5133507a68fd89bc833b0a1413140c7805e207a060c2b30d6501be0608b7f00de2ca407a8abf03d600860638ec3033a008446140c180de2ca40608bad02a60e9c07a88f1157d03060f48b8b00de2ca407a8abf01824c7a0f4c06f165210bc1368bbb076603d455f8c1d178e139493a406f83d22eec0378b7f01ea2afc1d8823683d301bc5bf81e9076e03220f4c1e917ae01bc5bf80f510aa2afa0ffc1cd09de4a620f4c1e9139501be19a806f03fe2f5c07a8abf039a08c45c586c12b0d08c606481ff17ae)) (q (ReplayFast.packedGroup 6 0x2c540e680730b82233443781d107be028c65482fb224e319c1a39368814703d458a81cd00e61704466886f0172319a050c1cd2635017602e8c92812b04d48ff4093876a319a02ec05d05223032039c0f509de2c5202ec0f5162a028414286a70d66374c02e807f050a319c8e880ec80bb075499c84650e7240f2013c28514ca006c54a400d814602dc04a800d29ba182c039810d04c5003604a80d7001a182c05b8cff012a009c1938cc30d6a03cc1af8101014603d4009802712664c94049400d81e603a4064800d016e33fc66180f100e603d4000805d01b22c0a064c0b719fe330c078807301fe009c04a80370192017406c84451aaa536ca9d405d80ba2762064c0b700e6028c04a802706862f9c01b80f51aaa08a4170400d816e33fc07a8027001a032410a81da819303a406480b719fe330c07880f3004e025401b8158801b009c04a800d006e118a006c0e90192003405b8cff198603c40798027012a00dc247807302de03d411781e90776228439281c11f563bf44fc828718a503ce04a8027016e450c03980f28147048c03980a2824702dc8a18095004e0ce410f8cff02f21fe2080c027001a4d5c04a80b722860ce485f80370901036600681012442274c06c81610851040604a810d0202183489e8011012a1b3c0138037258e21440068cff0d6a1a0ca7b8b1b06be15e2080c095021a009c01b86cf0dee06ec963885101fe0ce415e8cc3045a0cac080410d8d0a26049a194f6820303d408087ff04ae01ec6be8ac7158613a436340ff801a04c492a40f181ea004c8ed8437281103a61b58026801b003405bc9fb0147035c04a400d801a009c0788094801b009c1b28073228602540138339004e0d7c04a802700e600dc42889e7228603d4118860b0026537467f800d0146000424093a109a203fc03240a3882e14742a3838b0901003666180730c161ad4a6e809501461d444f3914301ea08c421185b30e76003411682c109a203fc0328d9e814701cc04a860b284502561f6815680f3389c1208e64804f000407a802700f2092c04a80a3004e01cc07a94350d9e0e7ca7f4095812a03a401340a381ea07b40134095812a03d4013807900e602dc1cf84d1014503fe12b9259036606ac0c583cc814703d40138073073e01e4305820900ca50d4a6e8895021a2c3204ac0f5004e01e403980951b15009e07a9119014603d488c802701ea03fc88c411d8f5624b2086d291000204342568a00821b0a243058001280e128c7cf40c18c0a11e4249405d80360c4c06082b301ea08543a1808904f206042048cff05ea0cb40df804100e60172085c6e10f4a2362083c0d70de503fe37989fb028e035e013805d81ae098c8f180a300ba03cc02d834301ea1f4c000840b0d2635e44f68fe71a4e4e14447847101c6122a06bc0a300ba03cc02d80f5055203fc3df800107a6102c60e803511ce035c2698137036606ac215832b14c503fe8f18262814747b46618cff01ea017405a802701e64a4402d801302f2028c20583d329ee279ca7684632ad225a410d40a3816a4a441a180ff020e2254231860b29ba075c05183cd07220f62051c4890216028c199410b9c162a8a083ccc3016a4a441a1801307d20784390860b083a279ca6e855d079a0fcc2d7828c81ff255c7c28239123e2d5a02ec02701ea03cc0e880ff00ba47b4661800108160f4c994844f00690176079802701ea01740008683081625cc01a40ff81e61aa407f805d83a203d4000840b07a607cc0dd8293006a25cc02e8633224a051207fc00107a607cc08940f381e2074407980ff00020f4c0f981070672044c932841a820f4e1415792c881ff03cc07881d106be03d4009800119860f4c07f9265086903fe661809326521ad4208860d067103ce07881d1036206cc0b1844d29ee098a078c03706d60d7c349805b0dbe0d0c07a80ff0f7e00046bc81070216122c07983cd2afe0acc0788aab02260f4a085c107000200dc1b5805b068603d42318303021a13ac085410d922a11c417b410b819235b4ac18a9e820f03fc00087bf06d60d7c349805b068603d400986090e723194869813d07e2041c245846d036d041e0008d7904c6274c4998339270a35f407883cc81ff03fc00086cf07a503ce1178feb1a4e3f9c72a8c9d005e17bc296864b06c23da41268ee881e30ce41578d7c81b7045c59140bb96b60002056c1071fe902ae30894ee813317e4096948280ff02ac04c8bb9015a2f5403f8bcd028e0d0c5ce872d1159026603f8bcd01322c9c0568bd501ea2af40e6950700de1fec46188f50522032c3c88959173902b607a8abd01322c9c0e681d100fe2f340b180ab0312024448885c11186224c0568bb92a0e0a4403780cb0b0a057c8998207017612145d584292a1102b607a8abd01322c9c0e681d102c602ac48885c1119a21bc46391370312024444c8f0725162e245be8e39245602b45d58919073a382c1a1880481570e54055839500fe2f3404c8b2701ea2af41df8bab0f2625d4218806e80ff01fc04cc0f5157a090c5ce407f813201bc5ce80db00fe0d248c88ba480ff01fc0658b9d076e03d455e80f117aa1e440ff40f1813201bc5ce8727164e03d455e81cd02c6169c2288bd1122236ba06dc07f01962e741db80ab81ea2af411b8bb880ff2c9c04c806f05222ee45ce872706a2) (ReplayFast.packedGroup 6 0x3fc48a80970035059e09282ad050a064c056816683270104046819100ea0494156828502820174163800d1cc63bdc7d290351a6a17e422d92071f8620744198b5112da3ddc1b789c311f20a6c2258553254d03d607a8a40832303d4a8d40d39132034a062c0f50189063e07a840e831703d41bf418981ea0de2068c0f501a105de07a87ca82db03d46bc416b81ea36420b2c0f512f5058607a81be82bf226467d415b81ea2d6a0acc0f515f1054607a8934829b03d48514145913226520a1c0f5087d050607a94d0816703d4059413d81ea2aca09bc0f5153904c607a8ac0825f03d4569412d81ea2bb2095c0f516a9048e07a8afe822303d456c410d81ea2a8a085c0f515ad03a607a80e882131b8c22341079a96092460041038be608fc4a5410180d6055a07fca9705ee0c748d940f9882a56248b082630aa6172c2b684d4816b03d415680b481e703d499040f18bfe33b40d140ef807e27da06bc5472715021605186f28103093410c4073801a2962035c0a30749005607a86d88027055c04280af028e0dac104800d00d63abc07a801302f200540208995010255941128073000e03ba00ac14706d601ac7578015000e120441a807386d603d40394015810a051c1b5820906d203d406b801501df051c07a801300460214044814306d608241b4806b0792198c0f38001082e006c32285aa81af051c1b5806b1d5e03d4240883500e5022605392ba810b00040a3836b01ea08240358385028e0da41b580f5041201ac00e800707120f344f680df177d01ae893806b0e1e32b2035c147224e008c1b48e490aa606540bc802301ea008472494e7080204fc001825f080a00045e084f916262bec5768b11265a01ac76283cf0e9a21bc0854023828e0d8c042802300060bc4097925480e700d415a40238b5e051c1b18085011201cc1b5820906d2003407a802329e6055c07c818f24e2044414c80ca81130224008954500e6056a044c08500e6051c1b18d6b01120dcc083408581ea004c0a3808501de035c3e9800d00e61bc2077c77b0a9a183c44d906f1ece17a206bc001028e0dac07a8ae90412006a042c0732212153406b9503003a021206bc7c50f92051c07a80130d9e035c1b989a9124e5514413800f0879035e0398107028d01ce0a3836b04120d8c00680f5000e18140398e4f01ae210c31186cb0da203bc000801b028103be0ce827704f60ae413993f281db0744214844881af051c54980d7001a460206bc15700e7051c3bf800706d608241b180f50026199423c817901ae134c5498663083201ca074c3850001035e3e2865908f219942258605028e001c3bf877906d6082407a801301ae0b4422185e90e361f14000836b01ea1b644888ae92652085ca498a97173e0bdc1d191b30466066477940d788f205e426786650051032616a8e54808b011413e8f2a81771b9451c40b788d23a7445b8588816300cc20940a3801a051a00fc01f1685024e77d903d2072046c73340858a9a16ca03dc0f50161014e40e867b2a31014607a94f2808b3834716853f1e6500f601e8200804b003415f8052800f1df4042860301763acc1b28045000e254c39c854d02f2014401292bd059e0e4c0e88398804b01443be80850c0602ec75980070e7215342968403004a0d941178953016e003416f8103079a0a14049862b02d501463be80850c0602ec75980070e7247b42a6852d004a0d943e28045089602dc1c783dd00f6046446b4045810a1df402840078efa0214028808501ea001c132402981ea0992003d4bd016e03d4009800d0c06001c0d381ab03a2076405180c90cb6064401486d3111618e415c83cd02a100a605194bd016e001c02286030efa02144a981a90f5207640e881a701ea004c0068a31005204ac4a083cc8147001c0e881ab297a03d430180d701d21c342a88479014503a600986d329e2222a06bc60301ea004ca5e84170aa21c343be83c7010a035a06cc6c31801001e3018085297a03d400980070022105c93291ed0212035e32d8192800f52f406b814301ea004c30181b1037204bc09a89190106222c36b810908f2001a06bc0af0c0652f405b80f5002600344c380c90cb60d7c1b2814324ca47b40bc8c0f025e042423c81130f8a079c09540c9810a064a05dc0850efa49a421983650fb1028ea7984ce810b009402d80370efa02fc3be80370c06016c1b68133138a028c65887390caa03d400990d3139a1c2c00683cd079202148f691ef125e09b4677805f2a96127459640b78c060a5412994ef0c6e07da051c77d00ad024ea478de303ba46c45378ff91cae02646944087801a021a039c6d9113a02ea02ec0f527e900860108431016d008663380a300fe01745b580f5162a0084065807303e2024c14f4021995202dc633805d16d6119439c8021085e01cc4068c868043319c05b81d9014601fc1a9802106b63f5a010c06700ba2dac63383b9004202dc051807f18ee38941078c87077a05b42158f8c8043329c05b805d16d603d458a80c900e600849568c0d01de321a064c05d16d6319c232807325d102de07a8c9318ce01745b583ab035e2c52051c05d16d603d458a80a3019601cc01040a38146324c039805d16d603d458a950d077a4ab464340a380ba2dac07a8b150766028c43690e88147232402e8b6b00e63b0a02ec05d01ea))) (q (q (ReplayFast.packedGroup 6 0x14c117801b004d02c601e8125055a00c40298259028202a61af8aaa8127118c029c4c900620494156800d000e1694128822f050a02a40038092807b00c41178125055a0a14006844b007a001c12880530b4a024c003844b0153389c7758efd19e63b2c3d6804d0489024e7c5808da362035a029c031007a19ac1288007089608bc09282ad050a003402880c10002526c4f080531a7212846964053a90a24e2024cc571c4d009e1428f8b06ce2d3c21d8026807300e477c8cf31dca3bf49228ef4807307ec01c80a8807b112c018822f024a0ab4142814100ba0b1c006803d00a2064402080750092096404c80531f8e399c77d902f08b6024c9c7808c80a70b1c02e8141024a0ab40188051032201d40248259013208bc142800d00a602c40708ef919e63bd477292451dfa4e3c77b40e186ee481a058c051028202c40928285032201d440e883312da0dbc156848104520f2201cc03910461fd407d80e1278a400a07dc039059a3f040fc8ffe81c300e441187f5008205a49f490071f7a4e3c046845a80a7014407d8e5a809308bc142800d058201240708e2719aa392c732805319ad0386070949881f7128400040e186ee00e40fe881d10663a7c058cf9f09423e82024cfa91cce3bec80883770072456201ec44b006208bc09282ad0282003401e82c1183a096405880051ff20bfc0244005858205040928285055a00c41178067091e0b7c7758f9d1a5207f433d881d106609a40028938816304941568031045e0a140a0805d00f2380c38c8d510bba40a48768a7d236202c204cc1211b8d01e61178125050a01740068ff91df646c44448d5104b10126733817f0a7a40ba01ec031024a0ab44cf4031824a0ab4142805d007a012403c803101f6053c006837705be07f441188790132038423f8d51164606345c981170f3229ba07dc03d024a012403c80310282118c07d88e70906035207dc28501c300341bb80d701c203de66a8e3f03063992070d1b10a7a34cc4e18f7481af34a44e18f6a81330d9c7c58b4f0f3234a472b81691ff500c6006804900f20ddc01e8167024a0ab4142814100ba0b1c02881910082551403e809901ae00c422592a722c2151c0049207103a03dc0708d3b036a34c207bd0311eea40bc7d1902d05864082070c473207606d48124031850a038466a8e691c7e3984732803103c90386006828501520004042807f01c2402c250902e81c30ddc04989c30dc63de206bc22511ce30745e4807f02860002054cd3b1a6e046c699409980f2059c0209545009200f409282ad050a02640a78b9305ee245422f8b9e8133120403cc03d00f201447278479031e000203cc03d024a0a14024800d000e278415682df03fa208c43c816700ba132403c8f8b0f3234a40038285001a278416f81fd104621e47c5879914d202647fc4079800e00347338e57094a46c472d9029010602a2033c4ab0001012e5239030809300f409282ad02820b1c7138049000e3bf40258eeb00ce3b2c94a80971dca0b8c22580d51e6d019e7758cf3009a019c2348ef480cf001c77e82450f59012e00680512935012609282ad19e6389c01781411dba00f40b380911df2012402095451dea3bf417e9245275a3b2c77291bb1dd901266798eeb0292012429e8ef480933bac0068efb1df217b433d8caf050a0e5448d8ef510f61fdc4398833058a0cec03880050092012c0e2815304d500f60b38125055a050402e82c7001a00f477d8cf31c4e019c77e8007271e123c01a8ef51dd62d4474e853d10e6228c2528eef197a0c8c6034067824a0ab401e8e27028201741638067006a01e40c88eeb02920b8c5a88ee480f33be401a807d02760c841958ee5198a3bd2033c125055a003401e8efb0bea33cc713802f02823b7433d8167050a0b1c03c8ecb01c201d40418eef01ae3bcc03380fd0dfe393c23c84bf1dd9035e06b84a51dd5038609282ad007a0b1c142816702823b7471380790e3a003477d805d03223bac03380a90163129477740a9a72a16642ee868701c2110c4cc905080cf3bac1fd871d19e603ec765800d1df617d433d81e3050a3bcc37f80a9106e205410888471dde09bc2aa806681533bac67988791a0602c203cc637001a3bec33d8343041a4a5404b94c7048e0b04772832110621eac431884b109222ac89f884704d2099c77781f500ea1faca9085951de500f60b38125055a0a140a0805d058e062401e819101fe03dc66a91b3015201e207fc72b152e02a606b80a881ef01f414288bf103a03dc07f80d70152524c0da8f73046634c2054c60500824a5404b94c71c622f2411187c50152346207fc03502760c84195811c807b0b1c02e8125050a0ab40b38189007903ee8d9814b0a822a5a01ecf8b007a34cc69482f708c2318a01ecf8b033200344f0824101fe00f441191e1149a0b7c0c98de90296047c04b80fb1f75066666a8e57032639820c4c007271e51dca3f80351bd2354449681890a7a24920c4c19300aa318a0b3c125055a0a140a0805d058e00340b3819500a2064403e8ef70332001c68e854b006a0ddc09d83231aa20c84198818d031224b401c83eb060a080440e80f7195633f20ccc00d1a6a08cc0cd81991ccd066e38b8000833340f47d48f4f20223dec0d28d1e832b00341554193848211a463180ff000e00d46a88a7681ff) (ReplayFast.packedGroup 6 0xfe077807280730194077806c802f005c2318147001e181c2258253054e19c200bc01514d20bdc2348ace802b005c00a8ffb00720c3400680251c2a009c01f8139298900e601c803b8146009201cc017002a1e7c05a8187206d005e00a8039062620b40068efd13b2006c7fd90311f1634ec70a872b05020a3c00b4039802a3fec01c89d90626003401284b1000a375200bc28b002e273a01cc0150c0e00e4a7791570f3e009403282af061900e600a8253049e0c3412e8a750c0e1e7c01282af280d005601c80150086450c4fb8027061a3754157803a807300e400ac9d90626003400a40399cd234ec104822f2076028c8188039004a18bc0268f7d1a2e051a026c4730c360134066864c80731d9c02b8d17007234ea02bc7670146276400ac0151baa00ee04b8024807300e481d903108e639a401a80a3004a00bc317864b0dc6000201ccf7504fe3df2019c32b007100ae007815680530adc013c00f0052009c07581568053000401391ed02f20ab408c950d05460144014888b0f8a0e4404d80f51fc900a60078028804f003c05582ad056200cc015830d1a8e020401a807f004e0002015c20901560ac4012802b00ce3fea015c0330562009405587a7055a00ac6a38fe68057082431b82ad1fc6323c7f58e55005614b46a58fd90076072c01a8081141e3f2a019c2b1004a02ac015852d05460ab4142820929de351c0ae85cd0b8615542ac800914e64e5401d846703a621cc41980331fd6323c1f08fb880671e9c7d58fc91996404a018cc6105ca0b9c7e4402b806200ac02b85b302fa16a430894b51ece1c340af402b806600aa02bc03100560ac4012861122da02b42d4859500ce395c7f885331fe500ae158802b004900ce66c80ac80630ac40128cd91f1600ae007818b0001009e01286e322362e9c01340258056009469c402b828e399c69c802b00ca01d468b9039207a3dec17e902e80573bec733802b063a40f417f8077206900ae77d802b1e9e40e47338d39005e22f441187f5006240f4817847300e240d49c7833e80633bec69c8e67005640e40b4902e8057003c7338147000e40f418e89e10c0a34e401581c71c9e3dec19f804d046601a2015c00f206a399c0a38007207a0c744f086051a72112c1748f7b0046254a012d02f1ff2009477d85ff08d2399c74e887b104a00c4078802b266900c677d85ff006607f43a08f4f047a40f40038fd480570a14078816f024900967fc8a5904560aac01f808301260a5c08c80b2801f003c01580a31659003e0a38085001e00943e983c4804b003c36780250182044a012c00f0062000402c80071f1603445e985af0ab1003e0a3805b001e004c042400f80b6028c8a9800f00560ae404283cd0049003e0a3806b001e1264104826300ae266421e90d280af015c03582090056326a02bc263028e01ac02d82090906004c2d9400f80d608240079223013100ae0a38005010a00ac33280568057051c002805f028e00ac042405f813a051c0358085241a0cac02f80ef0146021c4808e4f1021027602d8147000a051c0428013000203bc0b68d27014604547748fe31fd23da42fc846f1385026e02890728133120c1314097895e0002049c083084d022e002809a811300140a3407d89de043203ccd3b0636335203ac00d06b90196006832e806f13b46ba401380ca001c03a81d1006e0d8c33280131f1601e4077800303a205e4053813f014a037203cc03700ca19940e880130146296201bc079017e00dc047800080f300040e880af000e01f400d809700ea028c92a80bf026600dc03c872701e501f612980be80f3001c69d903d1efa3bf42fc89c306ea31f414589cf060101d6225806582ae016602d8059020202fa02cc2630fa6028c0bc86cf0dde134c8f680ec80a713e41a28154804f009c732403985e20bcc00c89208063051c018803900b2120a018c1792412028c383803101461c1c029805b090600dc05f85b3024a3012029c0a30e0e000401c808500ca051c0038053133213bc0954065826a05e46204053810a00e40a3805300b3001c4cc4053810a00e41cb80a3074a1c1c0a3805313ee00fc60280bf0b65014e0428039028e001c142844b14d900e6051870702f24824018c0c10109009e6378000800b001400a818703290056002817b030e060400680411d46009c0038e4f271611e42a98001002a00dc3328031024e05344548064806300dc0d6800d01a6457c12a810f13d5005600080e9002a043c0698e48804f3a8c0028187011200c4002818100820584a2d814d04b2009c00684812742000460e809c806300c401c8325000100e6002817b030e060401a8059011200d40208151029a058403e8331027500c6109800500b602fa013c041000a05ec0c3818126b2055c13186cf01f20512002c05d0282049414282ad006200f400281911c9e458403a82590b9e380c01380a9029d009e0358e4f04b24d648b080090bd608bc0488343003600e455580d506b23064627816b011618c2002c125055a0a1400680530162001477d90391a72117c802400580620d7c029803d024a0ab4018809300d601e4013800504b208bc1428141058e08b42e585d50bae1cf439b86fd0a5a292c53789ad236212948ce8eee80f3049415680310126014c12c805d058e01e40028098804f00c40498125055a)) (q (ReplayFast.packedGroup 6 0x2a5c8d8404380b607bc06c403b875e0c64025401980b600a40008147007207bc4ec80410076336c00c8d508083352c18b851a8053051c01c81ef005200fc0f78259000e0d7c020403f8a5a000438c832b0eba2fb404e402980b608bc0008147007207bc01f800710ba00a408282811a4d00fe0f7805b045e00040a3803904b224c422991b1007e0c5c72b403f80b62fea01cc1ef0072051c003805b007e010c69f8739134a14b4231803a808700fc02d8039028e001c000870f014607bc3bd846306c635ac9c38381199e0064241842d08aa068401a803b031a0f0406d403f807207bc0a380070e1e09641958ceb06fa0bec69f875d183a026201cc089028e00fc000800d004a00e4023403f800207bc534403785be005c5348f8b082500a60f78788804700c401f40218052008417d8022805300a401b805b026100de01480430392073c01b40438052044400080512616233443784ed0d3a48f405c8037826e0a440974029805200dc02782910085013e01b8c2b00020eb411b404380b62f7a01bc0370052051c02184f9039a0d0c00087271b5e36549ab8c26808701c4000817526ae01aa01bc0212572008a014c0a10116013a010c029014600dc0108056806f08bc01b4029811608bc0288029011e0a4402781d900a613bc0e680970b82067c46292632322010c3a3834d047643c4932806a80a708bc014808b00a213bc037804f0522023a020c909000100de21880298006008c014834f000100a601484ef123e000a014c08b00a1008e05180250d3a01fa00ec00100362b444ec4003800602a40e6801d014e022c007857b0056010426c8095084a056403685c10186388c46187b511ea4d5c033858f0001000e05481cd014e008c000802900ba090cac38b5f0f6a000c01b83a118fd00a605481cd01021704460885b014e0004045824300ce000c0e8805f224e245c03240238152028c014808100b201ec0008243039a1704033869d2346561c59e87b525620e5471c88d6803b008c00e85af2055008e045802b00b6021408c91ed0112023200ec02b014600740108068803b34cc014806100c6073404880230896029c00e806700fa260ca528053118a230c0cf80bd018622c44498b59012a2d7434e958724de02ec25b84b90f6e1aec35e863b0156024c2b4401d814e058c00e808d0002009c04481048123028405440239a66029c05180910152038c04f80670d3a49bc88286370046120a048c09102c6023605392810046023424140ab9196220c3ee871f14b902a60458068814f022c03480bf00ce0286121800080df0734073405980b60164012402980522edc3c8807f027a13e40e6806f0d3a28e43938000805301fc09e91c1118e23ac0148395015206f45c18e391aa500a605480a7014601fc09e81cd005202ac0508ba8815702a414289b3136e04f403f826d02e22e0a054c05b16e5029e03f806f014e0f0459080010e4e3882053cba900fe04f40e680a18f2600da037c0a1176a01bc09e807f028e0d0c1b18ba10002029c5908003175250bc3628856814f0004121813c814301bc26c8425027a01fc0e684f9014210e45d880c30d7e388a050c07f027a13e4050806f29ce13ec09a8753175e160c5d99255262e2c8444f8bb6814304f403f80a1115e2314a5240a180de539c27d8135027a01fca5288c1117249545909465176e145c5d985450001020e0438641010502766a1885d019101ee2ab8089080d000603d8000813709b40144097813e0282049c3ff012612441fb887d0fce21cc40a85070825024e2858873082614142819218805300a415d408f80b60212046c013028d007e00f82b8804f009c8e8408b8146008634e8024801f003c010407f801e01fa043c00f2a65021600780ca803b003c00e4083801e2232040c00f02ed01ee007808e80f3003c0b24077801e49a203ac00f061501ce007953080e3003c614406d801e3242035c00f186d01a6007812280cf003c5b04065801e31ca02fc00f190101760078c9680af003c61c4051801e042a027c00f1681010e0078c208083003c64a403b801a17dc01a808c806300ec00786930062010402780430bda014402b80971baa077c59682d102ae372c6c18cc106aa031a02bc0970062013c6e640518062013c02880971b990146018804f00a2025c6c1405180a200c4aa28011009e1a4c04b8dcb197a2cb2028c00f00621534020804f0a6600840848000809f4e3c02b404385a6010600780310d26181400084af008233046c18b2d1b9a00bc168846f1b9603f429980431b2617e41648dbf000e375401c82cb103e0dd41178763246236aa021cd83198200bc6e68043141627dcaa28dc51b7e375418a83368083017c007938f1c9e11e40208001009e00140c3831301260174067815a809f003c9c7800113b2023a018c6930062066c00084af00ca373c69a8ef71c9e259c06285f908964004142804f030a3f440038005025100c6033804100ae065c296854b000212848198e632046403407e803100a23bdc081808b1fa1019e04b8dce80cb017c6e74057801e051c02f800500f6015c0068025023205ca02fc027228500e618e80148063009c062402d804a0e544ec8015061a00c418d80811b0600e471f8e6500f200b4000403984a6082401c405b81461a9c0124059801e438a02bc00513b1) (q (ReplayFast.packedGroup 5 0x1c0008003008600cc013802d0412002405f8037001500260018007000200cc00a8019003a002418481470b9e010c00d8011004e0d8c17a89de8007001c02d8001007a00ec001800d0026003a006c00d0002001c05f8003001f0eb401b8040801b001c01f800100b600f401d800d004a013c2f680030ec60d8c023802f009200d441a8029218a014c1d689ec800f00041178147003e00c4010800704a2012c024803f23f611a4007401f8072007c241802a8073028c117803902de011201cc001006e00e40204005800a020a029c005014901460028086809b00140424043800a4a4201ec00504b500e600283a8806f00141e64033800a4bf2010c00529c9007e0029142803b00148ab401b800a080a00cc0050409005e002805b002a005ca6c40058056051c002836900a2008c028800506ca001c03a835b003900160288013089601440188007000a08bc129825113f61694000800f85be00fc01b917700650016028802300a2001c00289d900010016028802306860064001839507c621ac475886924c601443b18001000e00c44fd844b0b4a00140248015008e012c01f8039061202dc92b8363000e00c431b83811c922a4c2aa86b9001e039409640198002014400c802306010066028802300a2001c4fd800106da01d4039801b0542006401e801e80330e5416c83430006464c434884f003200841ca834300f2382a01cc04b0072011c1718042806b013c01a804d006501460188482808b00940278049007e011c2f682c50062012a00fc2c1003d0016002804480434af4010404f800a3be2025c0051dd501260028ef4808f00147134043800a3b92020c0051dd100fe0028cf2807700147734039800a3bf2019c0051d9500a60028eec80330c7c002c0a3028e001400c8000800b000401c8031000a00ca00cc029000e00640f7803b125a090402a4033806600ee00c81ef0036001c53b403380b607bc16f8cd3104621e42f9801914de00942588033198100e600c81ef01bd00ce00c81ef14de00941668e9d008d00a60f7801b003300c40f7803900b600040a3800d0076001c00c822f006a27b48dd8317031900660a3800d03de00ec00385f70002016c01c803f003201040148b75237611fa00cc03f028e00340f7803b000e17dc00080190072026c0198028807f051c01d80070002006401c81ef043a392402d81ef0082041c18b8e611cae2fdc024403b807200040f789d8803300e40f7814700020c040008147001a00942fc81ef0072006401f802980b60104014831701ee395a014c05b1a4e270c7b44019805200040a380390032001c152803b00b607bc02183191ff6) (ReplayFast.packedGroup 1 0x51c00480a3004a00040018431000a082401180330906005a002c007000610c40058077000a013a005c0150e4e0142004d2b90005001e02d804c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31322 : (runProg 6 (evenMask 217) (s31322,get4 s31322 0) p31322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h62 h68 h74 h76 h88 h90 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R (R (R Z7535 u24 24) u46 46) u88 88),(R u1 Z3 1)⟩,⟨Z889,(R Z4370 u90 90),Z889,Z889⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5371,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),(R Z7002 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3647,Z7706,(R u65 Z226 65)⟩,⟨Z1074,Z4628,Z1074,Z1074⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5660,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u113 Z2731 113),(R (R Z7121 u74 74) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3861,(R Z7839 u46 46),(R u1 Z421 1)⟩,⟨Z1294,Z4857,Z1294,Z1294⟩,⟨Z2087,(R (R Z6757 u68 68) u104 104),Z2087,Z2087⟩,⟨(R u49 Z2921 49),Z7218,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z711,Z4144,Z711,Z711⟩,⟨Z1480,(R Z5208 u90 90),Z1480,Z1480⟩,⟨Z2250,(R Z6884 u74 74),Z2250,Z2250⟩,⟨(R Z3118 u108 108),Z7331,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u65 Z29 65)⟩,⟨Z960,(R Z4415 u90 90),Z960,Z960⟩,⟨(R Z1761 u102 102),Z5440,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2610 49),(R Z7032 u46 46),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3686,Z7733,(R u38 Z263 38)⟩,⟨Z1107,Z4756,Z1107,Z1107⟩,⟨(R u38 Z1927 38),Z5786,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2769 38),(R (R Z7148 u46 46) u74 74),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z484,Z3884,Z484,Z484⟩,⟨Z1341,Z5062,Z1341,Z1341⟩,⟨Z2128,(R Z6791 u68 68),Z2128,Z2128⟩,⟨(R u62 Z2972 62),Z7245,(R u62 Z2972 62),(R u62 Z2972 62)⟩⟩,⟨⟨(R u15 Z736 15),Z4194,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u62 Z1507 62),Z5236,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2344,(R Z6912 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,Z7569,(R u65 Z68 65)⟩,⟨Z986,Z4482,Z986,Z986⟩,⟨Z1800,(R Z5519 u90 90),Z1800,Z1800⟩,⟨Z2665,(R Z7057 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z308 15),Z3758,(R Z7755 u46 46),(R u15 Z308 15)⟩,⟨Z1129,Z4784,Z1129,Z1129⟩,⟨(R Z1998 u47 47),(R (R (R Z6717 u24 24) u68 68) u88 88),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u63 Z2815 63),(R (R Z7169 u46 46) u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),Z3990,(R u76 (R (R Z612 u68 68) u74 74) 76),(R u76 (R (R Z612 u68 68) u74 74) 76)⟩,⟨Z1393,Z5099,Z1393,Z1393⟩,⟨Z2156,(R (R Z6822 u68 68) u104 104),Z2156,Z2156⟩,⟨Z3018,Z7270,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z757 79),Z4234,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1534,Z5271,Z1534,Z1534⟩,⟨(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R Z6948 u24 24) u88 88),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64)⟩,⟨(R u127 Z3252 127),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z147,Z3595,(R Z7670 u104 104),Z147⟩,⟨Z1023,Z4532,Z1023,Z1023⟩,⟨Z1829,(R Z5563 u90 90),Z1829,Z1829⟩,⟨Z2686,(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),Z2686,Z2686⟩⟩,⟨⟨Z360,Z3799,(R Z7789 u108 108),Z360⟩,⟨Z1247,(R Z4818 u90 90),Z1247,Z1247⟩,⟨Z2037,(R (R Z6740 u68 68) u74 74),Z2037,Z2037⟩,⟨Z2862,(R Z7195 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z647 79),Z4030,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1429,Z5145,Z1429,Z1429⟩,⟨Z2203,(R (R Z6851 u68 68) u108 108),Z2203,Z2203⟩,⟨Z3068,(R (R Z7293 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4306,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1627 u24 24),(R Z5327 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2536 113),Z6982,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R (R Z7516 u24 24) u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u1 Z15 1)⟩,⟨(R Z914 u90 90),(R Z4378 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5394,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z7010,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3656,(R (R Z7714 u46 46) u104 104),(R u65 Z237 65)⟩,⟨Z1082,Z4656,Z1082,Z1082⟩,⟨(R u38 Z1874 38),Z5700,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2739 113),(R Z7127 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R Z7846 u108 108),(R u65 Z447 65)⟩,⟨Z1298,Z4866,Z1298,Z1298⟩,⟨Z2095,(R Z6762 u68 68),Z2095,Z2095⟩,⟨(R u113 Z2940 113),Z7225,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z718 u74 74),Z4152,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1492,Z5219,Z1492,Z1492⟩,⟨(R Z2266 u12 12),(R (R Z6896 u74 74) u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3123 u108 108),Z7345,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R (R Z7556 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z966,Z4430,Z966,Z966⟩,⟨Z1772,Z5461,Z1772,Z1772⟩,⟨(R u113 Z2624 113),(R Z7040 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z285,Z3703,Z7739,Z285⟩,⟨Z1111,Z4762,Z1111,Z1111⟩,⟨(R u38 Z1934 38),Z5850,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2783,(R (R (R Z7154 u46 46) u74 74) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z529 15),Z3911,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1366,Z5071,Z1366,Z1366⟩,⟨Z2134,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2134,Z2134⟩,⟨(R u62 Z2982 62),(R Z7250 u104 104),(R u62 Z2982 62),(R u62 Z2982 62)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4200 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1511,Z5247,Z1511,Z1511⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),Z6917,(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,⟨(R (R u62 (R Z3198 u46 46) 62) u64 64),(R (R Z7409 u24 24) u88 88),(R (R u62 (R Z3198 u46 46) 62) u64 64),(R (R u62 (R Z3198 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3557,(R Z7581 u104 104),(R u1 Z89 1)⟩,⟨(R Z995 u24 24),Z4492,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1817,(R Z5525 u90 90),Z1817,Z1817⟩,⟨Z2669,(R Z7067 u74 74),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R Z7760 u108 108),(R u79 Z328 79)⟩,⟨Z1167,Z4791,Z1167,Z1167⟩,⟨Z2015,(R Z6728 u68 68),Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z7173,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4000,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1398,(R Z5108 u90 90),Z1398,Z1398⟩,⟨Z2168,(R (R Z6832 u68 68) u104 104),Z2168,Z2168⟩,⟨(R u63 Z3031 63),(R Z7276 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4260 u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z1549 u90 90) u126 126),Z5292,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2524 49),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3616,Z7689,(R Z162 u12 12)⟩,⟨Z1046,Z4544,Z1046,Z1046⟩,⟨Z1833,(R Z5570 u90 90),Z1833,Z1833⟩,⟨Z2692,(R (R (R Z7094 u24 24) u74 74) u88 88),Z2692,Z2692⟩⟩,⟨⟨(R Z377 u24 24),Z3827,(R (R Z7798 u104 104) u108 108),(R Z377 u24 24)⟩,⟨Z1260,(R Z4823 u90 90),Z1260,Z1260⟩,⟨(R u48 (R u38 Z2041 38) 48),(R (R Z6745 u68 68) u74 74),(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,⟨(R (R Z2885 u24 24) u64 64),(R (R Z7204 u24 24) u88 88),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨(R u79 Z658 79),Z4042,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u76 Z1439 76),Z5166,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2215 u47 47),(R Z6861 u68 68),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3087,(R (R Z7309 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4322,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5332 u90 90),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2540 113),(R Z6988 u46 46),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R (R Z7520 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R (R Z7544 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z924,(R Z4396 u90 90),Z924,Z924⟩,⟨(R u38 Z1725 38),Z5405,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2576 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z247,Z3670,Z7722,Z247⟩,⟨Z1086,Z4684,Z1086,Z1086⟩,⟨Z1897,Z5729,Z1897,Z1897⟩,⟨Z2750,(R (R Z7133 u46 46) u74 74),Z2750,Z2750⟩⟩,⟨⟨(R Z455 u74 74),Z3875,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1302,Z4883,Z1302,Z1302⟩,⟨Z2107,(R (R Z6772 u68 68) u104 104),Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R Z7231 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z722 u74 74),Z4168,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1497,(R Z5224 u90 90),Z1497,Z1497⟩,⟨(R (R Z2318 u46 46) u47 47),Z6902,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u63 (R u62 Z3127 62) 63),Z7361,(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3514,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u1 Z38 1)⟩,⟨Z972,Z4450,Z972,Z972⟩,⟨Z1785,Z5488,Z1785,Z1785⟩,⟨(R u113 Z2635 113),(R Z7045 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3719,(R Z7744 u46 46),(R Z295 u102 102)⟩,⟨Z1121,Z4772,Z1121,Z1121⟩,⟨(R u38 Z1943 38),(R (R Z6180 u24 24) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2802 u102 102),(R (R Z7159 u46 46) u74 74),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3931,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1375,Z5078,Z1375,Z1375⟩,⟨Z2139,(R (R (R Z6800 u24 24) u68 68) u88 88),Z2139,Z2139⟩,⟨Z2994,Z7255,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z747 79),Z4208,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u62 Z1515 62),Z5260,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2399 u102 102) u126 126),(R (R Z6932 u24 24) u88 88),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R (R u62 (R Z3203 u46 46) 62) u64 64),(R (R Z7470 u46 46) u104 104),(R (R u62 (R Z3203 u46 46) 62) u64 64),(R (R u62 (R Z3203 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7587,(R u1 Z104 1)⟩,⟨Z1005,Z4504,Z1005,Z1005⟩,⟨Z1821,(R Z5535 u90 90),Z1821,Z1821⟩,⟨Z2673,(R (R (R Z7082 u24 24) u74 74) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u79 Z340 79),Z3767,(R Z7765 u46 46),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),Z4801,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2027 u104 104),(R (R Z6732 u68 68) u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),Z7177,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4008,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6837 u68 68),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u127 Z3049 127),(R Z7284 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4270,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5300,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7508 u24 24) u46 46) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3620,(R Z7693 u46 46),(R Z166 u12 12)⟩,⟨Z1053,Z4561,Z1053,Z1053⟩,⟨Z1837,Z5601,Z1837,Z1837⟩,⟨Z2696,(R (R Z7102 u74 74) u108 108),Z2696,Z2696⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3832,(R (R Z7808 u46 46) u108 108),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R Z1282 u90 90),Z4838,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2046 38),(R Z6749 u68 68),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2907 u88 88),(R (R (R Z7208 u24 24) u88 88) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z688,Z4126,Z688,Z688⟩,⟨Z1452,Z5195,Z1452,Z1452⟩,⟨(R Z2236 u108 108),(R (R Z6868 u68 68) u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3094 u64 64),(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨Z875,Z4332,Z875,Z875⟩,⟨(R Z1654 u88 88),(R Z5338 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2544 49),Z6993,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R (R Z7525 u24 24) u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R (R (R (R Z7548 u24 24) u46 46) u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z936,(R Z4410 u90 90),Z936,Z936⟩,⟨Z1754,(R Z5421 u90 90),Z1754,Z1754⟩,⟨(R u49 Z2597 49),Z7026,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z258,Z3680,(R Z7727 u46 46),Z258⟩,⟨Z1096,Z4751,Z1096,Z1096⟩,⟨(R Z1920 u102 102),Z5761,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 (R u38 Z2761 38) 62),(R Z7137 u74 74),(R u62 (R u38 Z2761 38) 62),(R u62 (R u38 Z2761 38) 62)⟩⟩,⟨⟨(R Z480 u12 12),Z3879,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1306,Z4892,Z1306,Z1306⟩,⟨Z2112,(R Z6784 u68 68),Z2112,Z2112⟩,⟨(R u113 Z2958 113),Z7240,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z729 15),Z4180,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1502,(R Z5229 u90 90),Z1502,Z1502⟩,⟨Z2329,Z6906,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z7397,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R (R Z7564 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z979,Z4464,Z979,Z979⟩,⟨Z1796,Z5506,Z1796,Z1796⟩,⟨Z2656,(R Z7050 u74 74),Z2656,Z2656⟩⟩,⟨⟨(R Z299 u102 102),Z3733,(R (R Z7750 u46 46) u104 104),(R Z299 u102 102)⟩,⟨(R Z1125 u88 88),Z4777,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6518 u46 46),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2806,(R (R Z7164 u74 74) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z551 79),Z3982,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,Z5085,Z1388,Z1388⟩,⟨Z2146,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2146,Z2146⟩,⟨(R (R Z3014 u90 90) u126 126),Z7262,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z751 79),Z4212,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u62 Z1519 62),Z5265,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6942 u46 46),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R u63 (R Z3247 u47 47) 63) u64 64),(R (R Z7490 u24 24) u88 88),(R (R u63 (R Z3247 u47 47) 63) u64 64),(R (R u63 (R Z3247 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,Z7622,(R u65 Z128 65)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4522,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1825,(R Z5545 u90 90),Z1825,Z1825⟩,⟨Z2681,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u79 Z346 79),Z3774,(R (R Z7777 u104 104) u108 108),(R u79 Z346 79)⟩,⟨Z1235,Z4811,Z1235,Z1235⟩,⟨(R u38 Z2033 38),(R (R Z6736 u68 68) u74 74),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2850 127),Z7186,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4020,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1425,Z5140,Z1425,Z1425⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6843 u68 68) u108 108),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u127 Z3057 127),(R Z7289 u46 46),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4290,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5313 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6960,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R Z3316 u112 112) u126 126),(R (R Z7512 u24 24) u88 88),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3639,Z7697,(R u1 Z201 1)⟩,⟨Z1063,Z4580,Z1063,Z1063⟩,⟨Z1847,Z5653,Z1847,Z1847⟩,⟨(R u49 Z2706 49),(R Z7109 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z406,Z3849,(R (R Z7826 u104 104) u108 108),Z406⟩,⟨Z1287,Z4851,Z1287,Z1287⟩,⟨(R u48 Z2050 48),(R Z6753 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7212 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4136 u90 90),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1470,Z5202,Z1470,Z1470⟩,⟨Z2241,(R (R Z6878 u46 46) u68 68),Z2241,Z2241⟩,⟨Z3106,(R (R Z7317 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z885,Z4346,Z885,Z885⟩,⟨Z1659,Z5356,Z1659,Z1659⟩,⟨(R u49 Z2548 49),(R Z6997 u46 46),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3393,(R (R Z7529 u24 24) u88 88),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R (R Z7536 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R Z911 u90 90),(R Z4372 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5374,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z7006,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R Z7708 u46 46),(R u65 Z227 65)⟩,⟨Z1075,Z4638,Z1075,Z1075⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5661,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R u113 Z2732 113),(R (R Z7123 u74 74) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3862,(R (R Z7843 u46 46) u108 108),(R u1 Z424 1)⟩,⟨Z1295,Z4860,Z1295,Z1295⟩,⟨Z2089,(R (R Z6759 u68 68) u108 108),Z2089,Z2089⟩,⟨(R u49 Z2926 49),(R Z7220 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z712,Z4145,Z712,Z712⟩,⟨Z1482,Z5211,Z1482,Z1482⟩,⟨(R u48 Z2253 48),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3120 u108 108),Z7332,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R (R (R Z7553 u24 24) u46 46) u88 88),(R u65 Z30 65)⟩,⟨Z961,(R Z4416 u90 90),Z961,Z961⟩,⟨(R Z1763 u102 102),Z5447,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2621 113),Z7035,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3697,(R Z7734 u104 104),(R u38 Z267 38)⟩,⟨Z1108,Z4757,Z1108,Z1108⟩,⟨(R u38 Z1928 38),Z5835,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u62 (R u38 Z2770 38) 62),(R Z7150 u74 74),(R u62 (R u38 Z2770 38) 62),(R u62 (R u38 Z2770 38) 62)⟩⟩,⟨⟨(R Z485 u12 12),Z3885,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1357,Z5063,Z1357,Z1357⟩,⟨Z2130,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2130,Z2130⟩,⟨(R u62 Z2976 62),Z7247,(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4197 u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1508,Z5240,Z1508,Z1508⟩,⟨Z2345,(R Z6913 u46 46),Z2345,Z2345⟩,⟨(R Z3175 u126 126),(R (R (R Z7406 u24 24) u88 88) u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,Z7570,(R u65 Z71 65)⟩,⟨Z990,Z4484,Z990,Z990⟩,⟨Z1812,(R Z5521 u90 90),Z1812,Z1812⟩,⟨Z2666,(R Z7058 u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u15 Z309 15),Z3759,Z7757,(R u15 Z309 15)⟩,⟨Z1142,(R Z4785 u90 90),Z1142,Z1142⟩,⟨(R Z1999 u47 47),(R Z6722 u68 68),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u63 Z2820 63),(R Z7170 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),(R Z3994 u90 90),(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108)⟩,⟨Z1394,(R Z5103 u90 90),Z1394,Z1394⟩,⟨(R Z2157 u46 46),(R Z6826 u68 68),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3023 63),(R (R Z7273 u104 104) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z758,Z4242,Z758,Z758⟩,⟨Z1540,Z5274,Z1540,Z1540⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R Z6949 u24 24) u88 88),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨(R u127 Z3253 127),(R (R (R Z7497 u24 24) u46 46) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z153,Z3613,(R Z7683 u46 46),Z153⟩,⟨Z1025,Z4534,Z1025,Z1025⟩,⟨Z1830,(R Z5564 u90 90),Z1830,Z1830⟩,⟨Z2687,(R (R (R (R Z7091 u24 24) u46 46) u74 74) u88 88),Z2687,Z2687⟩⟩,⟨⟨Z366,Z3800,Z7794,Z366⟩,⟨Z1248,(R Z4819 u90 90),Z1248,Z1248⟩,⟨(R u48 Z2038 48),(R (R (R Z6741 u68 68) u74 74) u104 104),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2871,(R Z7198 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z648 79),Z4032,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u76 Z1430 76),Z5146,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2204,(R (R Z6852 u46 46) u68 68),Z2204,Z2204⟩,⟨Z3071,Z7296,Z3071,Z3071⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4308,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5328 u90 90),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2537 113),Z6983,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R Z4380 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R Z7012 u46 46),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3661,(R Z7715 u104 104),(R u65 Z238 65)⟩,⟨Z1083,Z4664,Z1083,Z1083⟩,⟨(R u38 Z1879 38),Z5709,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2743 113),(R Z7128 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R Z7847 u108 108),(R u65 Z449 65)⟩,⟨Z1299,Z4877,Z1299,Z1299⟩,⟨Z2102,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2102,Z2102⟩,⟨(R u113 Z2943 113),Z7226,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z719 u74 74),Z4158,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1494,Z5220,Z1494,Z1494⟩,⟨Z2295,(R Z6898 u74 74),Z2295,Z2295⟩,⟨Z3124,Z7350,Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R (R (R (R Z7557 u24 24) u46 46) u88 88) u108 108),Z35⟩,⟨Z967,Z4432,Z967,Z967⟩,⟨Z1773,Z5462,Z1773,Z1773⟩,⟨(R u113 Z2632 113),(R Z7042 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z287,Z3704,Z7740,Z287⟩,⟨Z1112,Z4766,Z1112,Z1112⟩,⟨(R u38 Z1936 38),(R (R Z5957 u68 68) u74 74),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2792,(R (R Z7156 u74 74) u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u15 Z530 15),(R Z3919 u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1369,(R Z5074 u90 90),Z1369,Z1369⟩,⟨Z2135,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2135,Z2135⟩,⟨(R u62 Z2983 62),(R Z7252 u108 108),(R u62 Z2983 62),(R u62 Z2983 62)⟩⟩,⟨⟨(R u79 Z744 79),Z4202,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1512,Z5255,Z1512,Z1512⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6918 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R (R u62 Z3199 62) u64 64),(R (R Z7410 u24 24) u88 88),(R (R u62 Z3199 62) u64 64),(R (R u62 Z3199 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3560,(R Z7583 u108 108),(R u1 Z90 1)⟩,⟨(R Z996 u24 24),Z4494,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1818,(R Z5526 u90 90),Z1818,Z1818⟩,⟨Z2670,(R (R (R Z7068 u24 24) u74 74) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R Z7761 u108 108),(R u79 Z331 79)⟩,⟨Z1168,Z4796,Z1168,Z1168⟩,⟨Z2016,(R Z6729 u68 68),Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R (R Z7174 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),Z4002,(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108)⟩,⟨Z1399,(R Z5109 u90 90),Z1399,Z1399⟩,⟨Z2170,(R (R Z6834 u68 68) u108 108),Z2170,Z2170⟩,⟨(R u63 Z3035 63),(R Z7277 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4262,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5293,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2525 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3617,(R Z7690 u104 104),(R Z163 u12 12)⟩,⟨Z1048,Z4546,Z1048,Z1048⟩,⟨Z1834,(R Z5575 u90 90),Z1834,Z1834⟩,⟨Z2693,(R Z7098 u74 74),Z2693,Z2693⟩⟩,⟨⟨(R Z378 u24 24),Z3829,(R (R Z7799 u46 46) u104 104),(R Z378 u24 24)⟩,⟨Z1273,(R Z4824 u90 90),Z1273,Z1273⟩,⟨(R u38 Z2043 38),(R (R Z6746 u68 68) u74 74),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2886,(R (R Z7205 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z659 79),Z4044,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u76 Z1440 76),Z5175,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2229,(R (R (R Z6864 u68 68) u104 104) u108 108),Z2229,Z2229⟩,⟨Z3091,(R (R Z7310 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4326,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1644,(R Z5333 u90 90),Z1644,Z1644⟩,⟨Z2541,Z6990,Z2541,Z2541⟩,⟨Z3328,(R (R Z7521 u24 24) u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R (R Z7545 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z925,(R Z4398 u90 90),Z925,Z925⟩,⟨Z1736,Z5406,Z1736,Z1736⟩,⟨(R u113 Z2577 113),(R Z7020 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z249,Z3672,(R (R Z7723 u46 46) u108 108),Z249⟩,⟨Z1093,Z4688,Z1093,Z1093⟩,⟨Z1911,Z5735,Z1911,Z1911⟩,⟨Z2753,(R Z7134 u74 74),Z2753,Z2753⟩⟩,⟨⟨Z465,Z3876,Z465,Z465⟩,⟨Z1303,Z4884,Z1303,Z1303⟩,⟨Z2108,(R Z6776 u68 68),Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z7235,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z723 u74 74),Z4170,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1499,(R Z5225 u90 90),Z1499,Z1499⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6903 u24 24) u88 88),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u63 (R u62 Z3128 62) 63),(R Z7380 u104 104),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R (R (R Z7561 u24 24) u46 46) u88 88),(R u1 Z39 1)⟩,⟨Z973,Z4452,Z973,Z973⟩,⟨Z1786,Z5491,Z1786,Z1786⟩,⟨(R u113 Z2636 113),(R (R Z7046 u74 74) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3722,Z7746,(R Z296 u102 102)⟩,⟨Z1122,Z4773,Z1122,Z1122⟩,⟨(R (R u38 Z1945 38) u46 46),(R (R Z6358 u24 24) u88 88),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z7161 u74 74),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3934,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1376,Z5081,Z1376,Z1376⟩,⟨Z2140,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z2140,Z2140⟩,⟨Z3005,Z7256,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z748 79),Z4209,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u62 Z1516 62),Z5261,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2400 u102 102) u112 112) u126 126),Z6937,(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R (R Z2400 u102 102) u112 112) u126 126)⟩,⟨(R u63 Z3237 63),(R Z7472 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z113,Z3574,Z7604,Z113⟩,⟨Z1011,Z4508,Z1011,Z1011⟩,⟨Z1822,(R Z5540 u90 90),Z1822,Z1822⟩,⟨Z2678,(R (R (R Z7083 u24 24) u74 74) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z341 79),Z3769,Z7766,(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z4802,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2028 u104 104),(R (R Z6733 u68 68) u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),Z7180,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4010,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1409,Z5128,Z1409,Z1409⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6838 u68 68),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u127 Z3050 127),(R Z7285 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4272,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5301,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3632,Z7694,(R Z167 u12 12)⟩,⟨Z1057,Z4564,Z1057,Z1057⟩,⟨Z1838,Z5605,Z1838,Z1838⟩,⟨Z2697,(R Z7104 u74 74),Z2697,Z2697⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3842,(R Z7813 u46 46),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1283 u90 90),Z4842,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u48 Z2047 48),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7209 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z692,Z4128,Z692,Z692⟩,⟨Z1455,Z5197,Z1455,Z1455⟩,⟨(R Z2237 u108 108),(R (R (R Z6874 u46 46) u68 68) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3096 u64 64),(R (R Z7314 u24 24) u88 88),(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨Z876,Z4338,Z876,Z876⟩,⟨Z1655,Z5341,Z1655,Z1655⟩,⟨(R u49 Z2545 49),(R Z6994 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z941,(R Z4412 u90 90),Z941,Z941⟩,⟨Z1758,(R Z5424 u90 90),Z1758,Z1758⟩,⟨(R u49 Z2598 49),(R (R Z7027 u46 46) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3682,(R Z7728 u46 46),(R u38 Z260 38)⟩,⟨(R Z1098 u24 24),Z4752,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z1922 u102 102),Z5768,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2762 62),(R Z7142 u74 74),(R u62 Z2762 62),(R u62 Z2762 62)⟩⟩,⟨⟨(R Z481 u12 12),Z3880,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1307,Z4901,Z1307,Z1307⟩,⟨Z2115,(R (R Z6788 u68 68) u108 108),Z2115,Z2115⟩,⟨Z2961,(R Z7241 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z731 15),Z4182,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1503,(R Z5230 u90 90),Z1503,Z1503⟩,⟨Z2340,Z6908,Z2340,Z2340⟩,⟨(R u127 Z3163 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R (R Z7565 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z980,Z4470,Z980,Z980⟩,⟨Z1797,(R Z5509 u90 90),Z1797,Z1797⟩,⟨Z2660,(R Z7051 u74 74),Z2660,Z2660⟩⟩,⟨⟨Z300,Z3735,(R Z7751 u104 104),Z300⟩,⟨(R Z1126 u88 88),Z4778,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1977,(R Z6541 u104 104),Z1977,Z1977⟩,⟨(R u63 Z2808 63),(R (R Z7165 u74 74) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3984,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,Z5086,Z1389,Z1389⟩,⟨Z2150,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2150,Z2150⟩,⟨(R Z3015 u90 90),Z7263,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z752 79),Z4214,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u62 Z1520 62),Z5266,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),Z6945,(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,⟨(R u127 Z3248 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z7629 u46 46),(R u65 Z129 65)⟩,⟨(R Z1020 u68 68),Z4524,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z1826,(R Z5548 u90 90),Z1826,Z1826⟩,⟨Z2683,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2683,Z2683⟩⟩,⟨⟨Z349,Z3793,(R (R Z7778 u46 46) u104 104),Z349⟩,⟨Z1236,(R Z4814 u90 90),Z1236,Z1236⟩,⟨(R u38 Z2034 38),(R (R Z6737 u68 68) u74 74),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2852 127),Z7187,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4024,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u76 Z1426 76),Z5141,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2189,(R Z6845 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z7290,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4294,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5320,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6970,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R (R Z7513 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3641,(R Z7698 u104 104),(R u1 Z213 1)⟩,⟨Z1064,Z4582,Z1064,Z1064⟩,⟨(R (R Z1865 u104 104) u108 108),Z5655,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2707 49),(R Z7112 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R (R Z7828 u46 46) u104 104),(R u1 Z414 1)⟩,⟨Z1290,Z4852,Z1290,Z1290⟩,⟨Z2083,(R Z6754 u68 68),Z2083,Z2083⟩,⟨Z2912,(R (R Z7213 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z705,Z4138,Z705,Z705⟩,⟨Z1471,Z5203,Z1471,Z1471⟩,⟨(R u48 Z2243 48),(R Z6881 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3110,(R (R Z7318 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z886,Z4350,Z886,Z886⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5363,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6999,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R (R Z7530 u24 24) u88 88),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R (R Z7537 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R Z912 u90 90),(R Z4374 u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5376,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z7007,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,Z7711,(R u65 Z232 65)⟩,⟨Z1076,Z4644,Z1076,Z1076⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R (R Z7124 u46 46) u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R (R Z7844 u46 46) u108 108),(R u1 Z426 1)⟩,⟨Z1296,Z4861,Z1296,Z1296⟩,⟨Z2090,(R (R Z6760 u46 46) u68 68),Z2090,Z2090⟩,⟨(R u49 Z2929 49),Z7221,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z713,Z4146,Z713,Z713⟩,⟨Z1483,Z5212,Z1483,Z1483⟩,⟨(R u48 Z2254 48),(R Z6892 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3121 u108 108),Z7340,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R (R Z7554 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z964,Z4424,Z964,Z964⟩,⟨Z1765,Z5457,Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z7036,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z276,Z3699,(R Z7736 u108 108),Z276⟩,⟨Z1109,Z4758,Z1109,Z1109⟩,⟨(R u38 Z1930 38),Z5841,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u62 Z2771 62),(R Z7151 u74 74),(R u62 Z2771 62),(R u62 Z2771 62)⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨Z1362,Z5067,Z1362,Z1362⟩,⟨Z2131,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2131,Z2131⟩,⟨(R u62 Z2977 62),Z7248,(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4198 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u62 Z1509 62),Z5244,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2347,Z6915,Z2347,Z2347⟩,⟨(R u62 Z3182 62),(R (R (R Z7407 u24 24) u46 46) u88 88),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3542,Z7572,(R (R Z87 u68 68) u74 74)⟩,⟨(R Z991 u24 24),Z4488,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1814,(R Z5522 u90 90),Z1814,Z1814⟩,⟨Z2667,(R (R Z7063 u74 74) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u15 Z317 15),Z3760,Z7758,(R u15 Z317 15)⟩,⟨(R Z1153 u24 24),Z4788,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2001 u47 47),(R Z6723 u68 68),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u63 Z2823 63),(R Z7171 u74 74),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z3996 u90 90),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1395,(R Z5104 u90 90),Z1395,Z1395⟩,⟨(R Z2159 u46 46),(R Z6829 u68 68),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3024 63),(R (R Z7274 u46 46) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4254,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1547 u90 90),Z5275,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2509 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z154,Z3614,Z7687,Z154⟩,⟨Z1038,Z4536,Z1038,Z1038⟩,⟨Z1831,(R Z5566 u90 90),Z1831,Z1831⟩,⟨Z2690,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2690,Z2690⟩⟩,⟨⟨Z375,Z3823,Z7795,Z375⟩,⟨Z1256,(R Z4820 u90 90),Z1256,Z1256⟩,⟨(R u48 Z2039 48),(R (R (R Z6743 u68 68) u74 74) u108 108),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2883 u24 24) u64 64),(R (R Z7202 u24 24) u88 88),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨(R u79 Z656 79),Z4038,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u76 Z1437 76),Z5150,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2212 u47 47),(R Z6853 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3085,(R (R Z7307 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4314 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1629 u64 64),(R Z5329 u90 90),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2538 113),(R Z6985 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R (R Z7518 u24 24) u46 46) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R (R (R Z7542 u24 24) u46 46) u88 88),(R u65 Z19 65)⟩,⟨Z917,(R Z4384 u90 90),Z917,Z917⟩,⟨(R u38 Z1723 38),Z5400,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2574 113),Z7014,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R Z7716 u104 104),(R u65 Z239 65)⟩,⟨Z1084,Z4668,Z1084,Z1084⟩,⟨(R u38 Z1880 38),Z5710,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2744 113),(R Z7131 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R Z7851 u46 46),(R u65 Z450 65)⟩,⟨Z1300,Z4880,Z1300,Z1300⟩,⟨Z2104,(R Z6767 u68 68),Z2104,Z2104⟩,⟨(R u113 Z2946 113),Z7227,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z720 u74 74),Z4160,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1495,(R Z5222 u90 90),Z1495,Z1495⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6900 u74 74),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u63 (R u62 Z3125 62) 63),Z7352,(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3508,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u1 Z36 1)⟩,⟨Z969,Z4444,Z969,Z969⟩,⟨Z1774,Z5466,Z1774,Z1774⟩,⟨(R u113 Z2633 113),(R Z7043 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z290,Z3706,(R Z7741 u104 104),Z290⟩,⟨Z1119,Z4768,Z1119,Z1119⟩,⟨(R u38 Z1937 38),(R (R Z5960 u68 68) u74 74),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z7157 u74 74) u104 104),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u15 Z531 15),Z3927,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1370,Z5076,Z1370,Z1370⟩,⟨Z2136,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2136,Z2136⟩,⟨(R u62 Z2984 62),(R Z7253 u46 46),(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨(R u79 Z745 79),Z4204,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u62 Z1513 62),Z5256,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2397 u112 112) u126 126),(R Z6925 u104 104),(R (R Z2397 u112 112) u126 126),(R (R Z2397 u112 112) u126 126)⟩,⟨(R (R u62 (R Z3200 u46 46) 62) u64 64),(R Z7440 u46 46),(R (R u62 (R Z3200 u46 46) 62) u64 64),(R (R u62 (R Z3200 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,(R Z7584 u46 46),(R u1 Z91 1)⟩,⟨Z998,Z4496,Z998,Z998⟩,⟨Z1819,(R Z5530 u90 90),Z1819,Z1819⟩,⟨Z2671,(R (R Z7075 u74 74) u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u79 Z334 79),Z3764,(R Z7762 u108 108),(R u79 Z334 79)⟩,⟨Z1174,(R Z4799 u90 90),Z1174,Z1174⟩,⟨(R Z2024 u104 104),(R Z6730 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),Z7175,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z618,Z4004,Z618,Z618⟩,⟨Z1403,(R Z5113 u90 90),Z1403,Z1403⟩,⟨Z2179,(R (R Z6835 u46 46) u68 68),Z2179,Z2179⟩,⟨(R u63 Z3037 63),Z7281,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4264,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z1552 u90 90) u126 126),Z5295,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2526 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z164,Z3618,Z7691,Z164⟩,⟨Z1051,Z4548,Z1051,Z1051⟩,⟨Z1835,(R Z5579 u90 90),Z1835,Z1835⟩,⟨Z2694,(R (R Z7100 u74 74) u104 104),Z2694,Z2694⟩⟩,⟨⟨(R Z379 u24 24),Z3830,(R Z7801 u104 104),(R Z379 u24 24)⟩,⟨Z1274,Z4831,Z1274,Z1274⟩,⟨(R u48 (R u38 Z2044 38) 48),(R (R Z6747 u68 68) u74 74),(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨Z2896,(R (R Z7206 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z660 79),Z4122,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1442 u90 90),Z5193,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2230,(R (R (R Z6865 u46 46) u68 68) u104 104),Z2230,Z2230⟩,⟨(R Z3092 u64 64),(R (R Z7311 u24 24) u88 88),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4328,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1645,(R Z5334 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2542 49),Z6991,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3342,(R (R Z7523 u24 24) u88 88),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z926,(R Z4400 u90 90),Z926,Z926⟩,⟨Z1752,Z5415,Z1752,Z1752⟩,⟨Z2593,(R Z7021 u104 104),Z2593,Z2593⟩⟩,⟨⟨(R u38 Z251 38),Z3675,(R Z7724 u108 108),(R u38 Z251 38)⟩,⟨Z1094,Z4704,Z1094,Z1094⟩,⟨(R Z1918 u102 102),Z5740,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u62 Z2755 62),(R Z7135 u74 74),(R u62 Z2755 62),(R u62 Z2755 62)⟩⟩,⟨⟨Z476,Z3877,Z476,Z476⟩,⟨Z1304,Z4886,Z1304,Z1304⟩,⟨Z2109,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2109,Z2109⟩,⟨(R u113 Z2955 113),Z7236,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z726 15),Z4172,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1500,(R Z5227 u90 90),Z1500,Z1500⟩,⟨Z2326,Z6904,Z2326,Z2326⟩,⟨(R u63 Z3137 63),(R Z7391 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R (R (R Z7562 u24 24) u46 46) u88 88),(R u1 Z40 1)⟩,⟨Z974,Z4458,Z974,Z974⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨Z2645,(R Z7047 u74 74),Z2645,Z2645⟩⟩,⟨⟨(R Z297 u102 102),Z3725,(R Z7748 u104 104),(R Z297 u102 102)⟩,⟨(R Z1123 u88 88),Z4774,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R (R Z6373 u24 24) u88 88) u104 104),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z7162 u74 74),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3978,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1377,Z5082,Z1377,Z1377⟩,⟨Z2144,(R (R (R (R Z6802 u24 24) u46 46) u68 68) u88 88),Z2144,Z2144⟩,⟨(R Z3012 u126 126),Z7257,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z749 79),Z4210,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1517,Z5262,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6939 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z7488,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R (R Z7614 u46 46) u104 104),(R u65 Z126 65)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4514,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1823,(R Z5543 u90 90),Z1823,Z1823⟩,⟨Z2679,(R (R (R Z7084 u24 24) u74 74) u88 88),Z2679,Z2679⟩⟩,⟨⟨(R u79 Z343 79),Z3771,Z7768,(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z4806,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2029,(R (R (R (R Z6734 u24 24) u68 68) u74 74) u88 88),Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R Z7181 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4012,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1412,Z5136,Z1412,Z1412⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6839 u68 68),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u127 Z3051 127),(R Z7286 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4282,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5304,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z194,Z3633,Z7695,Z194⟩,⟨Z1058,Z4568,Z1058,Z1058⟩,⟨Z1839,Z5606,Z1839,Z1839⟩,⟨Z2700,(R Z7105 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3847,(R (R (R Z7823 u46 46) u104 104) u108 108),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1285 u90 90),Z4847,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u48 Z2048 48),(R Z6751 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7210 u24 24) u88 88) u108 108),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z694 u46 46),Z4130,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1464,Z5198,Z1464,Z1464⟩,⟨(R Z2238 u108 108),(R (R Z6875 u68 68) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3099,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z877,Z4343,Z877,Z877⟩,⟨(R Z1656 u88 88),Z5349,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2546 49),Z6995,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R (R (R Z7527 u24 24) u46 46) u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u65 Z27 65)⟩,⟨Z948,(R Z4413 u90 90),Z948,Z948⟩,⟨(R Z1759 u102 102),(R Z5429 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2606 49),(R Z7028 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z261,Z3683,(R Z7729 u46 46),Z261⟩,⟨(R Z1100 u24 24),Z4753,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1923,Z5772,Z1923,Z1923⟩,⟨(R u62 (R u38 Z2767 38) 62),(R Z7143 u74 74),(R u62 (R u38 Z2767 38) 62),(R u62 (R u38 Z2767 38) 62)⟩⟩,⟨⟨(R Z482 u12 12),Z3881,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1308,Z5057,Z1308,Z1308⟩,⟨Z2116,(R (R Z6789 u46 46) u68 68),Z2116,Z2116⟩,⟨Z2965,(R Z7243 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z732 15),Z4184,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u62 Z1504 62),(R Z5232 u90 90),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2342,(R Z6910 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,(R (R Z7566 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z984,Z4472,Z984,Z984⟩,⟨Z1798,(R Z5514 u90 90),Z1798,Z1798⟩,⟨Z2661,(R Z7052 u74 74),Z2661,Z2661⟩⟩,⟨⟨(R u15 Z302 15),Z3739,(R Z7752 u104 104),(R u15 Z302 15)⟩,⟨Z1127,Z4781,Z1127,Z1127⟩,⟨Z1978,(R (R Z6713 u68 68) u74 74),Z1978,Z1978⟩,⟨(R u63 Z2811 63),(R (R Z7166 u74 74) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3986,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,Z5091,Z1390,Z1390⟩,⟨Z2151,(R Z6807 u68 68),Z2151,Z2151⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z7267 u108 108),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z753 79),Z4216,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1528,Z5269,Z1528,Z1528⟩,⟨(R u48 (R (R Z2476 u46 46) u47 47) 48),(R (R Z6946 u24 24) u88 88),(R u48 (R (R Z2476 u46 46) u47 47) 48),(R u48 (R (R Z2476 u46 46) u47 47) 48)⟩,⟨(R u127 Z3249 127),(R (R Z7492 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z7631,(R u65 Z130 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4528,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1827,(R Z5549 u90 90),Z1827,Z1827⟩,⟨Z2684,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),Z2684,Z2684⟩⟩,⟨⟨Z353,Z3794,(R Z7779 u104 104),Z353⟩,⟨Z1238,(R Z4815 u90 90),Z1238,Z1238⟩,⟨(R u48 Z2035 48),(R (R Z6738 u68 68) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2855,(R (R Z7188 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z645 79),Z4026,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1427,Z5142,Z1427,Z1427⟩,⟨Z2191,(R Z6846 u68 68),Z2191,Z2191⟩,⟨(R u127 Z3062 127),Z7291,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z811,Z4302,Z811,Z811⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5324,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6975 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R (R Z7514 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3642,Z7702,(R u65 Z221 65)⟩,⟨Z1070,Z4584,Z1070,Z1070⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5656,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u49 Z2719 49),(R Z7116 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R (R Z7829 u46 46) u104 104),(R u1 Z415 1)⟩,⟨Z1291,Z4853,Z1291,Z1291⟩,⟨Z2084,(R Z6755 u68 68),Z2084,Z2084⟩,⟨(R u49 Z2914 49),(R (R Z7214 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z706,Z4140,Z706,Z706⟩,⟨Z1478,Z5205,Z1478,Z1478⟩,⟨(R u48 Z2247 48),(R Z6882 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3112,(R (R Z7319 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z887,Z4358,Z887,Z887⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5366,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z7000,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R (R Z7538 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z913,(R Z4376 u90 90),Z913,Z913⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5380,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2571 113),(R Z7009 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,(R (R Z7713 u104 104) u108 108),(R u65 Z233 65)⟩,⟨Z1081,Z4652,Z1081,Z1081⟩,⟨(R u38 Z1873 38),Z5690,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2738 113),(R Z7126 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R (R Z7845 u46 46) u108 108),(R u65 Z446 65)⟩,⟨Z1297,Z4865,Z1297,Z1297⟩,⟨Z2093,(R Z6761 u68 68),Z2093,Z2093⟩,⟨(R u49 Z2932 49),Z7224,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z717,Z4148,Z717,Z717⟩,⟨Z1490,Z5215,Z1490,Z1490⟩,⟨(R u48 Z2259 48),(R Z6895 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3122 u108 108),Z7343,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R (R Z7555 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z965,Z4426,Z965,Z965⟩,⟨Z1770,Z5458,Z1770,Z1770⟩,⟨(R u113 Z2623 113),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z281,Z3701,Z7738,Z281⟩,⟨Z1110,Z4761,Z1110,Z1110⟩,⟨(R u38 Z1931 38),Z5844,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 (R u38 Z2773 38) 62),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u62 (R u38 Z2773 38) 62),(R u62 (R u38 Z2773 38) 62)⟩⟩,⟨⟨(R u15 Z524 15),Z3895,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1364,Z5070,Z1364,Z1364⟩,⟨Z2133,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2133,Z2133⟩,⟨(R u62 Z2978 62),Z7249,(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4199 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u62 Z1510 62),Z5245,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2381,Z6916,Z2381,Z2381⟩,⟨(R u62 Z3195 62),(R (R Z7408 u24 24) u88 88),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩⟩,⟨⟨⟨Z88,Z3553,Z7578,Z88⟩,⟨(R Z992 u24 24),Z4490,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1815,(R Z5524 u90 90),Z1815,Z1815⟩,⟨Z2668,(R Z7066 u74 74),Z2668,Z2668⟩⟩,⟨⟨(R u15 Z320 15),Z3761,(R (R Z7759 u46 46) u108 108),(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),Z4789,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2002 u47 47),(R (R Z6727 u46 46) u68 68),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z2824 63),(R Z7172 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),Z3998,(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108)⟩,⟨Z1396,(R Z5105 u90 90),Z1396,Z1396⟩,⟨Z2167,(R Z6830 u68 68),Z2167,Z2167⟩,⟨(R u63 Z3025 63),(R Z7275 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4258 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5290,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2515 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z160,Z3615,Z7688,Z160⟩,⟨Z1045,Z4542,Z1045,Z1045⟩,⟨Z1832,(R Z5569 u90 90),Z1832,Z1832⟩,⟨Z2691,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2691,Z2691⟩⟩,⟨⟨(R Z376 u24 24),Z3826,(R Z7797 u104 104),(R Z376 u24 24)⟩,⟨Z1259,(R Z4821 u90 90),Z1259,Z1259⟩,⟨Z2040,(R (R (R Z6744 u46 46) u68 68) u74 74),Z2040,Z2040⟩,⟨(R (R Z2884 u24 24) u64 64),(R (R Z7203 u24 24) u88 88),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨(R u79 Z657 79),Z4040,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1438,Z5155,Z1438,Z1438⟩,⟨(R Z2214 u47 47),(R Z6854 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3086,(R (R Z7308 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4318,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5330 u90 90),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2539 113),Z6986,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3326,(R (R Z7519 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R (R Z7543 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z922,(R Z4392 u90 90),Z922,Z922⟩,⟨(R u38 Z1724 38),Z5401,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2575 113),(R Z7016 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z244,Z3668,(R Z7717 u104 104),Z244⟩,⟨Z1085,Z4676,Z1085,Z1085⟩,⟨Z1886,Z5714,Z1886,Z1886⟩,⟨(R u113 Z2745 113),(R (R Z7132 u74 74) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,Z7852,(R u65 Z452 65)⟩,⟨Z1301,Z4881,Z1301,Z1301⟩,⟨Z2105,(R Z6768 u68 68),Z2105,Z2105⟩,⟨(R u113 Z2947 113),Z7230,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z721,Z4164,Z721,Z721⟩,⟨Z1496,(R Z5223 u90 90),Z1496,Z1496⟩,⟨(R (R Z2317 u46 46) u47 47),Z6901,(R (R Z2317 u46 46) u47 47),(R (R Z2317 u46 46) u47 47)⟩,⟨(R u63 (R u62 Z3126 62) 63),(R Z7357 u108 108),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3510,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u1 Z37 1)⟩,⟨Z970,Z4448,Z970,Z970⟩,⟨Z1784,Z5481,Z1784,Z1784⟩,⟨(R u113 Z2634 113),(R Z7044 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z294,Z3710,Z7742,Z294⟩,⟨Z1120,(R Z4770 u90 90),Z1120,Z1120⟩,⟨(R u38 Z1940 38),(R (R Z6177 u24 24) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2801 u126 126),(R (R Z7158 u74 74) u108 108),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3930,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1371,Z5077,Z1371,Z1371⟩,⟨Z2138,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),Z2138,Z2138⟩,⟨Z2989,Z7254,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z746 79),Z4206,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1514,Z5258,Z1514,Z1514⟩,⟨(R (R (R Z2398 u102 102) u112 112) u126 126),Z6931,(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R (R Z2398 u102 102) u112 112) u126 126)⟩,⟨(R (R u62 (R Z3201 u46 46) 62) u64 64),(R Z7468 u104 104),(R (R u62 (R Z3201 u46 46) 62) u64 64),(R (R u62 (R Z3201 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,Z7586,(R u1 Z92 1)⟩,⟨Z1000,Z4502,Z1000,Z1000⟩,⟨Z1820,(R Z5532 u90 90),Z1820,Z1820⟩,⟨Z2672,(R Z7080 u74 74),Z2672,Z2672⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R Z7764 u46 46),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),Z4800,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2025 u104 104),(R (R Z6731 u68 68) u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),Z7176,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4006,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1405,Z5117,Z1405,Z1405⟩,⟨(R Z2183 u108 108),(R Z6836 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3045 127),Z7282,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4266,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5296,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R (R (R Z6955 u24 24) u46 46) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3619,(R Z7692 u108 108),(R Z165 u12 12)⟩,⟨Z1052,Z4560,Z1052,Z1052⟩,⟨Z1836,(R Z5584 u90 90),Z1836,Z1836⟩,⟨Z2695,(R Z7101 u74 74),Z2695,Z2695⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3831,Z7806,(R (R Z400 u68 68) u88 88)⟩,⟨Z1280,Z4836,Z1280,Z1280⟩,⟨(R u48 (R u38 Z2045 38) 48),(R Z6748 u68 68),(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R Z2906 u104 104),(R (R Z7207 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,⟨Z1447,(R Z5194 u90 90),Z1447,Z1447⟩,⟨Z2231,(R (R Z6866 u68 68) u104 104),Z2231,Z2231⟩,⟨(R Z3093 u64 64),(R (R Z7312 u24 24) u88 88),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨Z864,Z4330,Z864,Z864⟩,⟨(R Z1653 u88 88),(R Z5337 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2543 49),Z6992,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3345,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u65 Z24 65)⟩,⟨Z927,(R Z4402 u90 90),Z927,Z927⟩,⟨Z1753,(R Z5419 u90 90),Z1753,Z1753⟩,⟨(R u49 Z2595 49),Z7025,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3677,(R Z7726 u108 108),(R u38 Z256 38)⟩,⟨Z1095,Z4724,Z1095,Z1095⟩,⟨(R Z1919 u102 102),Z5744,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2756 38),(R Z7136 u74 74),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z478,Z3878,Z478,Z478⟩,⟨Z1305,Z4887,Z1305,Z1305⟩,⟨Z2110,(R Z6780 u68 68),Z2110,Z2110⟩,⟨(R u113 Z2956 113),Z7238,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z728 15),Z4178,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1501,(R Z5228 u90 90),Z1501,Z1501⟩,⟨Z2327,Z6905,Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z7393 u46 46),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R (R (R Z7563 u24 24) u46 46) u88 88),(R u1 Z41 1)⟩,⟨Z978,Z4460,Z978,Z978⟩,⟨Z1789,Z5496,Z1789,Z1789⟩,⟨Z2647,(R (R Z7048 u74 74) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R Z298 u102 102),Z3726,(R (R Z7749 u104 104) u108 108),(R Z298 u102 102)⟩,⟨(R Z1124 u88 88),Z4776,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R (R u38 Z1948 38) u46 46),(R (R (R Z6374 u24 24) u88 88) u104 104),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R (R Z7163 u46 46) u74 74) u108 108),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),Z3980,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,Z5083,Z1382,Z1382⟩,⟨Z2145,(R (R (R Z6803 u24 24) u68 68) u88 88),Z2145,Z2145⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z7260 u108 108),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z750 79),Z4211,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u62 Z1518 62),Z5263,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6940,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R Z7617 u104 104),(R u65 Z127 65)⟩,⟨(R Z1018 u88 88),Z4516,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1824,(R Z5544 u90 90),Z1824,Z1824⟩,⟨Z2680,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u79 Z344 79),Z3773,Z7774,(R u79 Z344 79)⟩,⟨Z1181,Z4810,Z1181,Z1181⟩,⟨(R u48 (R u38 Z2032 38) 48),(R (R Z6735 u68 68) u74 74),(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R u127 Z2849 127),Z7185,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4018,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1415 u12 12),Z5138,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2187 u74 74),(R (R Z6841 u68 68) u104 104),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u127 Z3056 127),(R Z7288 u46 46),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4284,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5310,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6959,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3637,Z7696,(R u1 Z200 1)⟩,⟨Z1059,Z4572,Z1059,Z1059⟩,⟨Z1844,Z5635,Z1844,Z1844⟩,⟨(R u49 Z2701 49),(R Z7106 u74 74),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3848,(R (R Z7824 u104 104) u108 108),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R Z1286 u90 90),Z4849,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2049,(R Z6752 u68 68),Z2049,Z2049⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7211 u24 24) u46 46) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4134 u90 90),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1469,Z5200,Z1469,Z1469⟩,⟨(R Z2240 u108 108),(R (R Z6876 u68 68) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3101,(R (R (R Z7316 u24 24) u46 46) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z878,Z4344,Z878,Z878⟩,⟨(R Z1657 u88 88),Z5352,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2547 49),(R Z6996 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R (R Z7528 u24 24) u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u65 Z28 65)⟩,⟨Z950,(R Z4414 u90 90),Z950,Z950⟩,⟨(R Z1760 u102 102),Z5436,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2608 49),(R Z7031 u46 46),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3684,Z7732,(R u38 Z262 38)⟩,⟨(R Z1102 u24 24),(R Z4754 u90 90),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u38 Z1925 38),Z5777,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 Z2768 62),(R (R Z7147 u74 74) u108 108),(R u62 Z2768 62),(R u62 Z2768 62)⟩⟩,⟨⟨(R Z483 u12 12),Z3882,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1310,(R Z5059 u90 90),Z1310,Z1310⟩,⟨Z2119,(R Z6790 u68 68),Z2119,Z2119⟩,⟨(R u62 Z2971 62),(R Z7244 u46 46),(R u62 Z2971 62),(R u62 Z2971 62)⟩⟩,⟨⟨(R u15 Z735 15),Z4190,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1505,(R Z5233 u90 90),Z1505,Z1505⟩,⟨Z2343,Z6911,Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,Z7568,(R u65 Z67 65)⟩,⟨Z985,Z4476,Z985,Z985⟩,⟨Z1799,(R Z5515 u90 90),Z1799,Z1799⟩,⟨Z2664,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u15 Z305 15),Z3756,(R Z7754 u108 108),(R u15 Z305 15)⟩,⟨(R Z1128 u88 88),Z4782,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z1989,(R Z6714 u68 68),Z1989,Z1989⟩,⟨(R u63 Z2814 63),(R (R Z7168 u46 46) u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3988,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,Z5095,Z1392,Z1392⟩,⟨Z2152,(R Z6816 u68 68),Z2152,Z2152⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z7268 u46 46),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z754 79),Z4228,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1529,Z5270,Z1529,Z1529⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R Z6947 u24 24) u88 88),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,⟨(R u127 Z3250 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3593,Z7632,(R Z139 u68 68)⟩,⟨(R (R Z1022 u68 68) u88 88),Z4530,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z1828,(R Z5559 u90 90),Z1828,Z1828⟩,⟨Z2685,(R (R (R Z7089 u24 24) u74 74) u88 88),Z2685,Z2685⟩⟩,⟨⟨Z354,Z3797,(R Z7788 u108 108),Z354⟩,⟨Z1239,(R Z4816 u90 90),Z1239,Z1239⟩,⟨Z2036,(R (R Z6739 u68 68) u74 74),Z2036,Z2036⟩,⟨Z2859,Z7190,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z646 79),Z4028,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u76 Z1428 76),Z5143,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2197,(R (R Z6849 u68 68) u104 104),Z2197,Z2197⟩,⟨(R u127 Z3063 127),Z7292,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4304,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1606,Z5325,Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6981,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3644,Z7704,(R u65 Z225 65)⟩,⟨Z1072,Z4624,Z1072,Z1072⟩,⟨(R (R Z1868 u68 68) u108 108),Z5658,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2727 113),(R Z7118 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3860,(R (R Z7833 u46 46) u108 108),(R u1 Z420 1)⟩,⟨Z1293,Z4856,Z1293,Z1293⟩,⟨Z2086,(R Z6756 u68 68),Z2086,Z2086⟩,⟨(R u49 Z2920 49),Z7216,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z707,Z4142,Z707,Z707⟩,⟨Z1479,Z5206,Z1479,Z1479⟩,⟨(R u48 Z2248 48),(R Z6883 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,Z7321,Z3115,Z3115⟩⟩,⟨⟨Z888,Z4362,Z888,Z888⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5370,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z7001,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31322 ok31322)
