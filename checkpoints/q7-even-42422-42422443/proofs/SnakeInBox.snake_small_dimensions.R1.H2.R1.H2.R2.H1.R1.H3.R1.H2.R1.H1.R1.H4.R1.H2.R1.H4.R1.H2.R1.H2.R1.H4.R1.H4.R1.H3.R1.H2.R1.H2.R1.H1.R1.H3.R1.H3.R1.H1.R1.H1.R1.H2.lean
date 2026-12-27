import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s18593 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94564442800156) (lf 155653) (lf 155653)) (node (lf 59926403964941) (lf 74769206706184) (lf 59926403964941) (lf 59926403964941)) (node (lf 70925010280529) (lf 1044953867785797712) (lf 70925010280529) (lf 70925010280529)) (lf 3359031)) (node (node (lf 24740957888523) (lf 783720897994670124) (lf 24740957888523) (lf 24740957888523)) (node (lf 103916399648939) (lf 1098979471933243404) (lf 103916399648939) (lf 103916399648939)) (lf 128108541542568) (lf 3506545)) (node (node (lf 10134659209) (lf 13825212494) (lf 10134659209) (lf 10134659209)) (node (lf 1459221259480481796) (lf 134148203872292) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7718199347) (lf 94568939716652)) (node (node (lf 1368227) (lf 14966489108) (lf 1368227) (lf 1368227)) (node (lf 62128917192783) (lf 13556645962) (lf 62128917192783) (lf 62128917192783)) (lf 1958079) (lf 6346436645261274316816))) (node (node (node (lf 7158066364012550996100) (lf 6443040796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 108860778528776) (lf 131403384971431) (lf 131403384971431)) (lf 1990891) (lf 3293509)) (node (node (lf 13892706439) (lf 837764093523214380) (lf 13892706439) (lf 13892706439)) (node (lf 33539064438813) (lf 111060607123476) (lf 33539064438813) (lf 33539064438813)) (lf 1941613) (lf 3539325)) (node (node (lf 972878685320429716) (lf 100063611781174) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 57729259987013) (lf 8560118003799113007142) (lf 57729259987013) (lf 57729259987013)) (lf 16443654372) (lf 1335386)) (node (node (lf 8486285992611741450374) (lf 1004410480183771174) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1777875) (lf 7748515314347014651954) (lf 1777875) (lf 1777875)) (lf 3219847) (lf 774698306785083408))) (node (node (node (lf 4764803079) (lf 774711502937882664) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376418857106) (lf 891787498379329544) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15906709733) (lf 3440975)) (node (node (lf 1543675923) (lf 94566053838892) (lf 1543675923) (lf 1543675923)) (node (lf 516151) (lf 11945787428) (lf 516151) (lf 516151)) (lf 7449927759) (lf 92369915805724)) (node (node (lf 221199) (lf 113255738097736) (lf 221199) (lf 221199)) (node (lf 57729796874249) (lf 107764085456946) (lf 57729796874249) (lf 57729796874249)) (lf 113643491687329514818043960) (lf 105564055797824)) (node (node (lf 101716168335497) (lf 14094426194) (lf 101716168335497) (lf 101716168335497)) (node (lf 2007189) (lf 945857082321141816) (lf 2007189) (lf 2007189)) (lf 3522833) (lf 9664692240))) (node (node (node (lf 11342520455) (lf 963862685005971496) (lf 11342520455) (lf 11342520455)) (node (lf 66524816023607) (lf 12616957964) (lf 66524816023607) (lf 66524816023607)) (lf 16577781959) (lf 3440993)) (node (node (lf 151734014066692) (lf 12482838586) (lf 151734014066692) (lf 151734014066692)) (node (lf 1153027620231151776) (lf 1098979471933243428) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 13577380161132323242064) (lf 92369916264488)) (node (node (lf 8191210140627507527822) (lf 105012487553032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1941707) (lf 12617121852) (lf 1941707) (lf 1941707)) (lf 1056887) (lf 117660831187030)) (node (node (lf 102815948431499) (lf 1004421477313478724) (lf 102815948431499) (lf 102815948431499)) (node (lf 1777753) (lf 9002983988851651575868) (lf 1777753) (lf 1777753)) (lf 3227941) (lf 8855364976076177129488)))) (node (node (node (node (lf 1106053) (lf 589852) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 846751500762972168) (lf 59927477723149) (lf 59927477723149)) (lf 106390194929471083827036192) (lf 3506491)) (node (node (lf 9887652997285959254020) (lf 105564659515436) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 138001394393243) (lf 134148203872268) (lf 138001394393243) (lf 138001394393243)) (lf 7315742763) (lf 3309941)) (node (node (lf 14564139159) (lf 14362280022) (lf 14564139159) (lf 14564139159)) (node (lf 98531217785703672605851654) (lf 97867675353126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443662515) (lf 11678277678)) (node (node (lf 88255274378863047984037892) (lf 1062972117538930708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750363153) (lf 14496235600) (lf 53331750363153) (lf 53331750363153)) (lf 8658067553) (lf 756683907067609104))) (node (node (node (lf 4630585349) (lf 8322285596) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 7231952413996934955016) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1990819) (lf 3227975)) (node (node (lf 44531361898509) (lf 864785694508711980) (lf 44531361898509) (lf 44531361898509)) (node (lf 68723839311917) (lf 127553281785876) (lf 68723839311917) (lf 68723839311917)) (lf 13429734148749317144620) (lf 3539327)) (node (node (lf 1269787) (lf 864793389479493690) (lf 1269787) (lf 1269787)) (node (lf 44535120453641) (lf 103365502009386) (lf 44535120453641) (lf 44535120453641)) (lf 7986667575) (lf 16107462768)) (node (node (lf 31338833174565) (lf 1062972119015325738) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728709) (lf 9002857885863061717048) (lf 1728709) (lf 1728709)) (lf 3350935) (lf 783705504831881232))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 1044909887320621064) (lf 65424633258023) (lf 65424633258023)) (lf 15906676933) (lf 3211601)) (node (node (lf 5570453523) (lf 11677728814) (lf 5570453523) (lf 5570453523)) (node (lf 1564855) (lf 13288128548) (lf 1564855) (lf 1564855)) (lf 16175194343) (lf 102265520603164)) (node (node (lf 1319063) (lf 113258019799112) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 103366441533496) (lf 1663051) (lf 1663051)) (lf 8389615675) (lf 117660831105096)) (node (node (lf 101166412513416) (lf 15570821224) (lf 101166412513416) (lf 101166412513416)) (node (lf 48934106587207) (lf 1098979471933440056) (lf 48934106587207) (lf 48934106587207)) (lf 3326229) (lf 864770298124697616))) (node (node (node (lf 756683911430455428) (lf 92367030386728) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1405189058732695606) (lf 655372) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1908841) (lf 3539297)) (node (node (lf 1220741) (lf 12885491776) (lf 1220741) (lf 1220741)) (node (lf 581699) (lf 1098986069003108388) (lf 581699) (lf 581699)) (lf 141303419347177) (lf 13087637548)) (node (node (lf 6509830173) (lf 1004410478170505224) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 129754989428796) (lf 44535523139655) (lf 44535523139655)) (lf 2105595) (lf 10939531354)) (node (node (lf 129205167022219) (lf 1004418178912763974) (lf 129205167022219) (lf 129205167022219)) (node (lf 66526963769417) (lf 8560181070686570725444) (lf 66526963769417) (lf 66526963769417)) (lf 3326247) (lf 1080943082923098128)))) (node (node (node (node (lf 1597573) (lf 1015836) (lf 1597573) (lf 1597573)) (node (lf 129754989961386) (lf 1044909887320260616) (lf 129754989961386) (lf 129754989961386)) (lf 1925349) (lf 3440961)) (node (node (lf 5301985295) (lf 11543461932) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029098) (lf 9932406804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15906726091) (lf 3424633)) (node (node (lf 14563844233) (lf 983136) (lf 14563844233) (lf 14563844233)) (node (lf 118211393151111) (lf 11140726822) (lf 118211393151111) (lf 118211393151111)) (lf 16846315699) (lf 12483584058)) (node (node (lf 30239724216359) (lf 1826852) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026216531) (lf 118761349382226) (lf 63228026216531) (lf 63228026216531)) (lf 8658034753) (lf 8855193839290336739344))) (node (node (node (lf 2483200005) (lf 94569274638376) (lf 2483200005) (lf 2483200005)) (node (lf 11289920813158002606098) (lf 7305757404690416893960) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7047258181) (lf 3424585)) (node (node (lf 10035389081661512728584) (lf 1080958476085690412) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 105565801365676) (lf 8560262109091584475156) (lf 105565801365676) (lf 105565801365676)) (lf 16175177957) (lf 774708755769425936)) (node (node (lf 12550627475) (lf 963875879145504832) (lf 12550627475) (lf 12550627475)) (node (lf 48933703852101) (lf 127554758180906) (lf 48933703852101) (lf 48933703852101)) (lf 16577781943) (lf 1335420)) (node (node (lf 57728185999399) (lf 14966784056) (lf 57728185999399) (lf 57728185999399)) (node (lf 1777861) (lf 7453376419664914595896) (lf 1777861) (lf 1777861)) (lf 3178765) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 11275075624) (lf 11208417415) (lf 11208417415)) (node (lf 135801968418983) (lf 294924) (lf 135801968418983) (lf 135801968418983)) (lf 7986798631) (lf 3424599)) (node (node (lf 14161191059) (lf 95663954657326) (lf 14161191059) (lf 14161191059)) (node (lf 11806492703664705601592) (lf 15570108452) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040943791) (lf 10939531292)) (node (node (lf 1269911) (lf 131948912312392) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 115461069619256) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16846250171) (lf 13087211592)) (node (node (lf 127555698237576) (lf 16376127604) (lf 127555698237576) (lf 127555698237576)) (node (lf 119311441748167) (lf 7305793462074738245692) (lf 119311441748167) (lf 119311441748167)) (lf 3490077) (lf 963849490866438160))) (node (node (node (lf 2885902347) (lf 963862685677174824) (lf 2885902347) (lf 2885902347)) (node (lf 12953526441) (lf 15838576652) (lf 12953526441) (lf 12953526441)) (lf 66527500509225) (lf 3211625)) (node (node (lf 1237127) (lf 12885917760) (lf 1237127) (lf 1237127)) (node (lf 1630403) (lf 111056043720740) (lf 1630403) (lf 1630403)) (lf 140753663541480) (lf 107213927022636)) (node (node (lf 1319057) (lf 1099000913752653832) (lf 1319057) (lf 1319057)) (node (lf 1071978770998051014) (lf 13153992772) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105535) (lf 13087211616)) (node (node (lf 8633913990596238000266) (lf 1098987173548294214) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12765696389844703002650) (lf 9003056050843736145988) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309867) (lf 819747494782369820)))) (node (node (node (node (lf 1597575) (lf 105557948629020) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 6936741458422261956616) (lf 1433647) (lf 1433647)) (lf 1925351) (lf 3178821)) (node (node (lf 13892722831) (lf 11543740460) (lf 13892722831) (lf 13892722831)) (node (lf 1548349) (lf 101165002326036) (lf 1548349) (lf 1548349)) (lf 16846250187) (lf 3187075)) (node (node (lf 14564139169) (lf 864791188845625398) (lf 14564139169) (lf 14564139169)) (node (lf 1035945575395639430) (lf 129753513033766) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727597867123) (lf 1335368)) (node (node (lf 127005875314855) (lf 122609640030244) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430134419) (lf 134154915053656) (lf 14430134419) (lf 14430134419)) (lf 17248952513) (lf 7084324422609508073488))) (node (node (node (lf 13221568645) (lf 7600833269868454576168) (lf 13221568645) (lf 13221568645)) (node (lf 133603213598867) (lf 7305793433487435923464) (lf 133603213598867) (lf 133603213598867)) (lf 7315693605) (lf 3244363)) (node (node (lf 10738606222) (lf 963864884700430380) (lf 10738606222) (lf 10738606222)) (node (lf 12685099180) (lf 91264834125860) (lf 12685099180) (lf 12685099180)) (lf 1080994218402152620) (lf 927831143100301328)) (node (node (lf 33537050976269) (lf 927847082797678656) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166948361) (lf 972870983906623530) (lf 48933166948361) (lf 48933166948361)) (lf 66528306077753) (lf 927843788759089210)) (node (node (lf 57727112224777) (lf 14966898758) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564237461) (lf 7748542339243313807416) (lf 14564237461) (lf 14564237461)) (lf 3375377) (lf 9664413712))) (node (node (node (lf 40134926016521) (lf 819747495990444072) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651826838) (lf 11140382732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638257863) (lf 3539291)) (node (node (lf 7748434236364146507923) (lf 12214403126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557171361) (lf 909828284765110308) (lf 106115557171361) (lf 106115557171361)) (lf 8855513644349823500462) (lf 11275624488)) (node (node (lf 1564823) (lf 113256140849230) (lf 1564823) (lf 1564823)) (node (lf 129206509461643) (lf 134152767569976) (lf 129206509461643) (lf 129206509461643)) (lf 14020102025499227553852) (lf 113262784675918)) (node (node (lf 90068884478223274941366282) (lf 1004421476508172344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8191327264458147414166) (lf 891816085681651772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490079) (lf 79172890853392))) (node (node (node (lf 11476885643) (lf 1080956277599633448) (lf 11476885643) (lf 11476885643)) (node (lf 32439015923739) (lf 101160438923276) (lf 32439015923739) (lf 32439015923739)) (lf 132506789388457) (lf 3285391)) (node (node (lf 14429642899) (lf 786504) (lf 14429642899) (lf 14429642899)) (node (lf 1459221259681833026) (lf 115454224498724) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 7852679219) (lf 107213927170092)) (node (node (lf 303139) (lf 122608700391436) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 134153572876356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023663) (lf 774698303697944592)) (node (node (lf 24741897609229) (lf 129757338239056) (lf 24741897609229) (lf 24741897609229)) (node (lf 778327) (lf 8560262136579375169606) (lf 778327) (lf 778327)) (lf 3506479) (lf 92367030124572))))) (node (node (node (node (node (lf 155655) (lf 94566053412892) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 765686706262343688) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332287299617) (lf 1098997064119550032) (lf 53332287299617) (lf 53332287299617)) (lf 3277113)) (node (node (lf 24740957921293) (lf 783720899605282860) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916399648923) (lf 115454224498700) (lf 103916399648923) (lf 103916399648923)) (lf 131957033582760) (lf 3539313)) (node (node (lf 12416376981) (lf 131955220676686) (lf 12416376981) (lf 12416376981)) (node (lf 1630279) (lf 1044953867785797668) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 107213927415852)) (node (node (lf 1400995) (lf 1004403881905946644) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 118760812511306) (lf 53331750412305) (lf 53331750412305)) (lf 9445859000902036996286) (lf 92368640737296))) (node (node (node (lf 872488965) (lf 131948912115740) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 9127460872) (lf 131403384971407) (lf 131403384971407)) (lf 1925315) (lf 3342661)) (node (node (lf 13892968591) (lf 837764096744439852) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860077) (lf 9932767252) (lf 68723570860077) (lf 68723570860077)) (lf 68727060930667) (lf 3359103)) (node (node (lf 972878684649324680) (lf 927841585239539766) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 40136939708425) (lf 8707691956389057855526) (lf 40136939708425) (lf 40136939708425)) (lf 8121147479) (lf 1597530)) (node (node (lf 8486322021408760414342) (lf 1062972118746890278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564352197) (lf 8560262125584258891826) (lf 14564352197) (lf 14564352197)) (lf 3285391) (lf 774698307187736592))) (node (node (node (lf 4765048839) (lf 95668786282536) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 7969885227341442498568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16443580645) (lf 3457359)) (node (node (lf 1812111379) (lf 94566322274348) (lf 1812111379) (lf 1812111379)) (node (lf 516143) (lf 12348489764) (lf 516143) (lf 516143)) (lf 7449927727) (lf 94568939094044)) (node (node (lf 188431) (lf 113256140750920) (lf 188431) (lf 188431)) (node (lf 57730333745161) (lf 11946033202) (lf 57730333745161) (lf 57730333745161)) (lf 113643749955258445145505848) (lf 113260637044808)) (node (node (lf 128105521160359) (lf 14966997074) (lf 128105521160359) (lf 128105521160359)) (node (lf 16443285653) (lf 972878680488017976) (lf 16443285653) (lf 16443285653)) (lf 3178773) (lf 819734301850910736))) (node (node (node (lf 9731907717) (lf 92365017120808) (lf 9731907717) (lf 9731907717)) (node (lf 66524279136297) (lf 13153894412) (lf 66524279136297) (lf 66524279136297)) (lf 16577781927) (lf 3473761)) (node (node (lf 1243008891726479364) (lf 131953878499386) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1153027620231119008) (lf 972880879511109668) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13577380161132323209296) (lf 92369916493864)) (node (node (lf 1318945) (lf 12818907144) (lf 1318945) (lf 1318945)) (node (lf 1941701) (lf 115461338054716) (lf 1941701) (lf 1941701)) (lf 1056879) (lf 117658683899990)) (node (node (lf 129205167038635) (lf 1062972120760156228) (lf 129205167038635) (lf 129205167038635)) (node (lf 53332287348809) (lf 9003056046445689634876) (lf 53332287348809) (lf 53332287348809)) (lf 3260709) (lf 927820696129224720)))) (node (node (node (node (lf 1138821) (lf 786460) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059404) (lf 747672307484622856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 876647) (lf 3350935)) (node (node (lf 1171471) (lf 11543314476) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 1044953867785797644) (lf 102816351084699) (lf 102816351084699)) (lf 7181262891) (lf 3342709)) (node (node (lf 10805747849) (lf 786522) (lf 10805747849) (lf 10805747849)) (node (lf 98531217821732469624815622) (lf 101166210285606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577880275) (lf 13087653934)) (node (node (lf 10773348921001831055364) (lf 122606686879780) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843385361) (lf 15570108496) (lf 62127843385361) (lf 62127843385361)) (lf 8658067521) (lf 7600815242275805528080))) (node (node (node (lf 1409392645) (lf 131949449314332) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 7305739390291907379208) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8929278100447367282850) (lf 3260743)) (node (node (lf 44531361882121) (lf 927836086473392172) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723839311901) (lf 7969840197942238478356) (lf 68723839311901) (lf 68723839311901)) (lf 13429788191944845590572) (lf 92369916026920)) (node (node (lf 3959660571) (lf 864793391090106426) (lf 3959660571) (lf 3959660571)) (node (lf 57730333745223) (lf 107763548586026) (lf 57730333745223) (lf 57730333745223)) (lf 16577880279) (lf 16107724912)) (node (node (lf 22542605918217) (lf 12819251250) (lf 22542605918217) (lf 22542605918217)) (node (lf 2007251) (lf 7305793459875714990136) (lf 2007251) (lf 2007251)) (lf 3211529) (lf 7600842263873569800208))) (node (node (node (lf 13355786375) (lf 11274879016) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407757334) (lf 8560262102494514708488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274567) (lf 3162451)) (node (node (lf 10134659219) (lf 11677925422) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 655396) (lf 1564847) (lf 1564847)) (lf 16175194319) (lf 105564055535644)) (node (node (lf 1319055) (lf 117654187327560) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 107764488110136) (lf 58829979639883) (lf 58829979639883)) (lf 8255332443) (lf 10939531336)) (node (node (lf 127555698237606) (lf 15571083368) (lf 127555698237606) (lf 127555698237606)) (node (lf 48934106587159) (lf 8707809059874974351416) (lf 48934106587159) (lf 48934106587159)) (lf 3375389) (lf 7600923328666862616592))) (node (node (node (lf 1138699) (lf 92367298822184) (lf 1138699) (lf 1138699)) (node (lf 106115288719529) (lf 14093533196) (lf 106115288719529) (lf 106115288719529)) (lf 66528037642313) (lf 3162467)) (node (node (lf 1237015) (lf 12885688384) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 909835981346619428) (lf 614467) (lf 614467)) (lf 1153054011731837160) (lf 878301994438541356)) (node (node (lf 4362346513) (lf 1004411577682149384) (lf 4362346513) (lf 4362346513)) (node (lf 100948774286038799349235726) (lf 134153036005436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2105591) (lf 10939760730)) (node (node (lf 6862972516324592599178) (lf 972886383981690950) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1549304248956297288) (lf 972885277557784644) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3424553) (lf 79172891050000)))) (node (node (node (node (lf 1138823) (lf 102259413696540) (lf 1138823) (lf 1138823)) (node (lf 15839109290) (lf 91268592222216) (lf 15839109290) (lf 15839109290)) (lf 1990885) (lf 3506497)) (node (node (lf 9731956875) (lf 11543511084) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029082) (lf 81369229459476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906726059) (lf 3449251)) (node (node (lf 14564139157) (lf 1015904) (lf 14564139157) (lf 14564139157)) (node (lf 1035945575865442498) (lf 115459861659686) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16309182643) (lf 13087752250)) (node (node (lf 88859811120682653817520134) (lf 122608700391460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63227757748243) (lf 127557442535506) (lf 63227757748243) (lf 63227757748243)) (lf 8657969249) (lf 756683910288834576))) (node (node (node (lf 4630683653) (lf 6715389554328785485864) (lf 4630683653) (lf 4630683653)) (node (lf 11289920815357025861650) (lf 846751502105542664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7047258149) (lf 3457353)) (node (node (lf 87970662170760) (lf 94566053642284) (lf 87970662170760) (lf 87970662170760)) (node (lf 105565801365676) (lf 11140382756) (lf 105565801365676) (lf 105565801365676)) (lf 132507057823917) (lf 10939924496)) (node (node (lf 12550627467) (lf 105559559307328) (lf 12550627467) (lf 12550627467)) (node (lf 57729796874309) (lf 129753781469226) (lf 57729796874309) (lf 57729796874309)) (lf 16577650871) (lf 1597564)) (node (node (lf 57727112241161) (lf 13154902084) (lf 57727112241161) (lf 57727112241161)) (node (lf 2007257) (lf 891813886658396216) (lf 2007257) (lf 2007257)) (lf 3244301) (lf 9664266256))) (node (node (node (lf 13355901063) (lf 131952670539816) (lf 13355901063) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 97859890610188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6912794663) (lf 3277145)) (node (node (lf 12013723795) (lf 95665565270062) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288241696) (lf 15838576676) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040911055) (lf 10939760668)) (node (node (lf 1269903) (lf 8053850184) (lf 1269903) (lf 1269903)) (node (lf 15772278987) (lf 118759604551736) (lf 15772278987) (lf 15772278987)) (lf 138004951548090) (lf 10939760712)) (node (node (lf 1400875) (lf 16376389748) (lf 1400875) (lf 1400875)) (node (lf 135804250415303) (lf 882808886426894396) (lf 135804250415303) (lf 135804250415303)) (lf 3522845) (lf 79170877587472))) (node (node (node (lf 5033517067) (lf 963862687287787560) (lf 5033517067) (lf 5033517067)) (node (lf 105565532897448) (lf 16375513100) (lf 105565532897448) (lf 105565532897448)) (lf 108807456308923179341512744) (lf 3178861)) (node (node (lf 1499287) (lf 13825065032) (lf 1499287) (lf 1499287)) (node (lf 1663171) (lf 945866977925742628) (lf 1663171) (lf 1663171)) (lf 140753663525096) (lf 927848737165393964)) (node (node (lf 1581217) (lf 14965571596) (lf 1581217) (lf 1581217)) (node (lf 999912930287337614) (lf 115461874925636) (lf 999912930287337614) (lf 999912930287337614)) (lf 2056439) (lf 10939760736)) (node (node (lf 8633913991695749628042) (lf 1099000917913403462) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12765696389844702937114) (lf 972886377069412422) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326251) (lf 864783491727163420)))) (node (node (node (node (lf 1204363) (lf 105559559241756) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 101164197019656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1990887) (lf 3195205)) (node (node (lf 11745222795) (lf 7084369473998944649260) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026797) (lf 103364025614356) (lf 35738222026797) (lf 35738222026797)) (lf 16846250155) (lf 3219847)) (node (node (lf 14564139145) (lf 927841584031531062) (lf 14564139145) (lf 14564139145)) (node (lf 8486466157489704943750) (lf 134151559610406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727597867109) (lf 1597512)) (node (node (lf 127005875364007) (lf 122610042732580) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309182611) (lf 129757942218856) (lf 16309182611) (lf 16309182611)) (lf 17248944320) (lf 774698305577123856))) (node (node (node (lf 107762072748165) (lf 7895981175048344272936) (lf 107762072748165) (lf 107762072748165)) (node (lf 837769598262853778) (lf 882780299124572168) (lf 837769598262853778) (lf 837769598262853778)) (lf 7852564549) (lf 3293515)) (node (node (lf 87970662170760) (lf 8855401020266358947884) (lf 87970662170760) (lf 87970662170760)) (node (lf 12886450348) (lf 1044926379994693668) (lf 12886450348) (lf 12886450348)) (lf 7584211047) (lf 89619862126608)) (node (node (lf 10478020867438799962132) (lf 105561438552128) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 57729259970569) (lf 1044928579018293290) (lf 57729259970569) (lf 57729259970569)) (lf 66528305946681) (lf 102265520914490)) (node (node (lf 57728185999369) (lf 14966931530) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443449493) (lf 7969903268128231079992) (lf 16443449493) (lf 16443449493)) (lf 3408145) (lf 9664462864))) (node (node (node (lf 79791760605864921497911300) (lf 864783492264230952) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653868811560468630) (lf 828753594659684364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638257831) (lf 3318163)) (node (node (lf 1220629) (lf 12214599734) (lf 1220629) (lf 1220629)) (node (lf 141300197728441) (lf 972878680487821348) (lf 141300197728441) (lf 141300197728441)) (lf 1974385) (lf 13087604776)) (node (node (lf 1826967) (lf 1080977167783559246) (lf 1826967) (lf 1826967)) (node (lf 1053955576127045770) (lf 107764756545596) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 14020088513050675347516) (lf 1080977171206242382)) (node (node (lf 90068884532266470469812234) (lf 1062972119954849848) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9076798002144061571222) (lf 1044938474622943292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522847) (lf 79173159288848))) (node (node (node (lf 13624369291) (lf 92367299215400) (lf 13624369291) (lf 13624369291)) (node (lf 67623924949035) (lf 945857082320945164) (lf 67623924949035) (lf 67623924949035)) (lf 131957033582820) (lf 3375473)) (node (node (lf 12282159239) (lf 16107044936) (lf 12282159239) (lf 12282159239)) (node (lf 1459205866317692932) (lf 118753162035236) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 7986896979) (lf 94568939520044)) (node (node (lf 319523) (lf 14965932044) (lf 319523) (lf 319523)) (node (lf 53331750412361) (lf 13288210502) (lf 53331750412361) (lf 53331750412361)) (lf 2023647) (lf 9663905808)) (node (node (lf 59926403964965) (lf 134155384815696) (lf 59926403964965) (lf 59926403964965)) (node (lf 778319) (lf 9003056051943247773766) (lf 778319) (lf 778319)) (lf 3522863) (lf 92367298560028))))) (node (node (node (node (node (lf 155659) (lf 12482723868) (lf 155659) (lf 155659)) (node (lf 59927477723173) (lf 9126903816) (lf 59927477723173) (lf 59927477723173)) (node (lf 12987084341976450662432) (lf 1099005860212703312) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3326265)) (node (node (lf 80999653353768227677749252) (lf 100067101294636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916399583387) (lf 118753162035212) (lf 103916399583387) (lf 103916399583387)) (lf 131957033566376) (lf 3178869)) (node (node (lf 12416376969) (lf 13825409102) (lf 12416376969) (lf 12416376969)) (node (lf 47834058006599) (lf 1099005860212703268) (lf 47834058006599) (lf 47834058006599)) (lf 16846332147) (lf 94568939749420)) (node (node (lf 1466531) (lf 1004411578487455764) (lf 1466531) (lf 1466531)) (node (lf 62127843434513) (lf 127556905664586) (lf 62127843434513) (lf 62127843434513)) (lf 8658067577) (lf 6715371526736136437776))) (node (node (node (lf 1409359877) (lf 8053653532) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 118756383326216) (lf 855780147877691534) (lf 855780147877691534)) (lf 1925283) (lf 3162439)) (node (node (lf 7600842263877932630150) (lf 864785691287486508) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860061) (lf 115458653700116) (lf 68723570860061) (lf 68723570860061)) (lf 68727060930661) (lf 3383707)) (node (node (lf 972878685320429704) (lf 100063611977782) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 48933703852103) (lf 972868784883367974) (lf 48933703852103) (lf 48933703852103)) (lf 8121147447) (lf 1335392)) (node (node (lf 8486322024707295297670) (lf 12819185706) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443449555) (lf 7969840217733447778360) (lf 16443449555) (lf 16443449555)) (lf 3293443) (lf 774698308798349328))) (node (node (node (lf 9597689991) (lf 100066832859176) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 8560181037701221892104) (lf 1499191) (lf 1499191)) (lf 15638241477) (lf 3490127)) (node (node (lf 3422724115) (lf 1080958476622889004) (lf 3422724115) (lf 3422724115)) (node (lf 1581247) (lf 12616957988) (lf 1581247) (lf 1581247)) (lf 7449731119) (lf 1335324)) (node (node (lf 86441664369572614215221262) (lf 1080977167783411784) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99135754527527676485877828) (lf 115460666966066) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 113643749955257345633878072) (lf 113262784528456)) (node (node (lf 128104447402121) (lf 14497079384) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098997070428668052) (lf 1044936275599687736) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3277077) (lf 7600878292670588829712))) (node (node (node (lf 11342520453) (lf 92365419773992) (lf 11342520453) (lf 11342520453)) (node (lf 66524816023593) (lf 13288128524) (lf 66524816023593) (lf 66524816023593)) (lf 15503777959) (lf 3490145)) (node (node (lf 151734483853316) (lf 12483231802) (lf 151734483853316) (lf 151734483853316)) (node (lf 1597507) (lf 1044938474622779428) (lf 1597507) (lf 1597507)) (lf 13577380161132188991568) (lf 107213659013160)) (node (node (lf 2214830097) (lf 14966390792) (lf 2214830097) (lf 2214830097)) (node (lf 15839346884) (lf 118759872987196) (lf 15839346884) (lf 15839346884)) (lf 1007727) (lf 117660831383638)) (node (node (lf 129204227498123) (lf 1099000917779185732) (lf 129204227498123) (lf 129204227498123)) (node (lf 66526963769431) (lf 891820483728162884) (lf 66526963769431) (lf 66526963769431)) (lf 3309861) (lf 927820696397660176)))) (node (node (node (node (lf 1204357) (lf 16107044892) (lf 1204357) (lf 1204357)) (node (lf 130304812884139) (lf 9127100424) (lf 130304812884139) (lf 130304812884139)) (lf 106994141370981130044981282) (lf 3375425)) (node (node (lf 3154255887) (lf 113261241024556) (lf 3154255887) (lf 3154255887)) (node (lf 138001260109995) (lf 1098997064119549964) (lf 138001260109995) (lf 138001260109995)) (lf 16040960235) (lf 3252619)) (node (node (lf 12416458901) (lf 983130) (lf 12416458901) (lf 12416458901)) (node (lf 98531217821735768159698950) (lf 103365233573926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577880243) (lf 12215148598)) (node (node (lf 10773348923200854310916) (lf 122606955348004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192721) (lf 15838576720) (lf 62128917192721) (lf 62128917192721)) (lf 8658034801) (lf 7895963147455695224848))) (node (node (node (lf 2483134469) (lf 8322482204) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 8560117987306438590472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7315726437) (lf 3293511)) (node (node (lf 10035172900632860393480) (lf 963864884029227052) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723570745373) (lf 8560181044298291658772) (lf 68723570745373) (lf 68723570745373)) (lf 16175177963) (lf 1597475)) (node (node (lf 6107144219) (lf 102262903668794) (lf 6107144219) (lf 6107144219)) (node (lf 48933166964745) (lf 11409162282) (lf 48933166964745) (lf 48933166964745)) (lf 16577880247) (lf 983075)) (node (node (lf 57727112241189) (lf 14966734898) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728661) (lf 882806687403638840) (lf 1728661) (lf 1728661)) (lf 3293449) (lf 783705506442493968))) (node (node (node (lf 11208351879) (lf 113260972589096) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 9932275724) (lf 101717107957927) (lf 101717107957927)) (lf 7047274535) (lf 3277139)) (node (node (lf 10403094675) (lf 927837185985019950) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 14093533220) (lf 1581121) (lf 1581121)) (lf 16175194287) (lf 113260637044764)) (node (node (lf 1564833) (lf 6443188296) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 108863999754296) (lf 50033081278475) (lf 50033081278475)) (lf 8255135803) (lf 13087014984)) (node (node (lf 127554691580040) (lf 15839256684) (lf 127554691580040) (lf 127554691580040)) (node (lf 103367511432038939215151174) (lf 8707836081472738623544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391773) (lf 864770299735310352))) (node (node (node (lf 2885787659) (lf 927833888658145320) (lf 2885787659) (lf 2885787659)) (node (lf 12953526455) (lf 14496235532) (lf 12953526455) (lf 12953526455)) (lf 66528037642281) (lf 3309923)) (node (node (lf 5838921751) (lf 131954281152576) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 108857020432420) (lf 680003) (lf 680003)) (lf 132507124990184) (lf 837764099630121004)) (node (node (lf 6509830161) (lf 122604673957896) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 108864805060676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105583) (lf 131952334995552)) (node (node (lf 8633913991695816810658) (lf 1004421477447696454) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1777879) (lf 1044942872669454404) (lf 1777879) (lf 1777879)) (lf 3506473) (lf 79173159485456)))) (node (node (node (node (lf 1204359) (lf 102261024309276) (lf 1204359) (lf 1204359)) (node (lf 129754989961386) (lf 6789149491433807593480) (lf 129754989961386) (lf 129754989961386)) (lf 1876163) (lf 3522881)) (node (node (lf 9731956871) (lf 131952938975276) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150619963546) (lf 91269397528596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040943819) (lf 3473785)) (node (node (lf 12416458889) (lf 16107110512) (lf 12416458889) (lf 12416458889)) (node (lf 963883583311200390) (lf 118758396592166) (lf 963883583311200390) (lf 963883583311200390)) (lf 9224480056519836713138) (lf 12886237248)) (node (node (lf 100617059377319) (lf 122608834625572) (lf 100617059377319) (lf 100617059377319)) (node (lf 12470512451469747699730) (lf 127557845188696) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8657969217) (lf 94567664025616))) (node (node (node (lf 4630814725) (lf 7084324435803647606824) (lf 4630814725) (lf 4630814725)) (node (lf 102816619585683) (lf 7969840191345168711688) (lf 102816619585683) (lf 102816619585683)) (lf 7852630117) (lf 3162443)) (node (node (lf 87970662170760) (lf 94566322077740) (lf 87970662170760) (lf 87970662170760)) (node (lf 12886450362) (lf 828753594659684388) (lf 12886450362) (lf 12886450362)) (lf 16175177901) (lf 13087408144)) (node (node (lf 102264984453258) (lf 105561169920064) (lf 102264984453258) (lf 102264984453258)) (node (lf 44535120437257) (lf 134151828045866) (lf 44535120437257) (lf 44535120437257)) (lf 1112522164304265398) (lf 100066497658934)) (node (node (lf 31338833158153) (lf 14966882372) (lf 31338833158153) (lf 31338833158153)) (node (lf 1777813) (lf 8707755016679445807160) (lf 1777813) (lf 1777813)) (lf 3293453) (lf 113259361976336))) (node (node (node (lf 13356032135) (lf 11275272232) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 101158828146700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040927463) (lf 3359067)) (node (node (lf 12013756563) (lf 927837187193028654) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705601568) (lf 16375513124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040911023) (lf 774711505823563816)) (node (node (lf 1826971) (lf 8322285640) (lf 1826971) (lf 1826971)) (node (lf 13893197963) (lf 127555697705016) (lf 13893197963) (lf 13893197963)) (lf 68727329366077) (lf 13087244360)) (node (node (lf 32438747504683) (lf 1004411580500721714) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311441649815) (lf 7969876248729490063420) (lf 119311441649815) (lf 119311441649815)) (lf 3359007) (lf 79171280240656))) (node (node (node (lf 11476787339) (lf 1080956277062631464) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 882806686598234124) (lf 1531963) (lf 1531963)) (lf 108807751456828358694338600) (lf 3244397)) (node (node (lf 1761431) (lf 14362001480) (lf 1761431) (lf 1761431)) (node (lf 1728707) (lf 972888576092618788) (lf 1728707) (lf 1728707)) (lf 7986913395) (lf 963877534184423468)) (node (node (lf 12953329809) (lf 1564684) (lf 12953329809) (lf 12953329809)) (node (lf 1071978770998050958) (lf 118760409858116) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2056431) (lf 131952335061104)) (node (node (lf 1417261) (lf 122609640030288) (lf 1417261) (lf 1417261)) (node (lf 794719) (lf 1044943972181082182) (lf 794719) (lf 794719)) (lf 3391789) (lf 92363808899100)))) (node (node (node (node (lf 1597579) (lf 105561169854492) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 103363220307976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892547) (lf 3227973)) (node (node (lf 13892706443) (lf 819749695013699628) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026781) (lf 107762072190996) (lf 35738222026781) (lf 35738222026781)) (lf 15772246187) (lf 3391869)) (node (node (lf 828750302433935496) (lf 963870381587365942) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 44535120453701) (lf 7453313359374526644262) (lf 44535120453701) (lf 44535120453701)) (lf 1675405039932162148) (lf 13826023502)) (node (node (lf 6715398561535624495238) (lf 129757338239012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605092909203) (lf 134155988795496) (lf 133605092909203) (lf 133605092909203)) (lf 3162371) (lf 7600833256674315042832))) (node (node (node (lf 1105927) (lf 774711501327269928) (lf 1105927) (lf 1105927)) (node (lf 1089973376620322978) (lf 7969876220142187741192) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7852564517) (lf 3342667)) (node (node (lf 10738606216) (lf 963864886311043116) (lf 10738606216) (lf 10738606216)) (node (lf 532543) (lf 11408850980) (lf 532543) (lf 532543)) (lf 7584211023) (lf 1080953530431176720)) (node (node (lf 10478020867438799962124) (lf 105561438748736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 57730333810761) (lf 101167015591986) (lf 57730333810761) (lf 57730333810761)) (lf 66527500640313) (lf 1080966176089964602)) (node (node (lf 10920940896786378440712) (lf 1564752) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 2007237) (lf 8560199078488010473528) (lf 2007237) (lf 2007237)) (lf 3457297) (lf 131951059927056))) (node (node (node (lf 9740205152082650513412) (lf 864783495753891880) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1515577) (lf 11408850956) (lf 1515577) (lf 1515577)) (lf 16040911047) (lf 3375457)) (node (node (lf 1243008891726479364) (lf 12214796342) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 869299194305118368) (lf 1044936275599491108) (lf 869299194305118368) (lf 869299194305118368)) (lf 62129722695761) (lf 92369916067880)) (node (node (lf 1564815) (lf 113257751511118) (lf 1564815) (lf 1564815)) (node (lf 1663173) (lf 108864268189756) (lf 1663173) (lf 1663173)) (lf 14020102025498824900668) (lf 113260637421646)) (node (node (lf 102816082665643) (lf 1004411581708681284) (lf 102816082665643) (lf 102816082665643)) (node (lf 9076798002144061472918) (lf 7969939299124273365052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178789) (lf 927820694115958800))) (node (node (node (lf 13624500363) (lf 95669054717996) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550665754) (lf 972878680487821324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1080992019110461608) (lf 3457393)) (node (node (lf 14429642887) (lf 983112) (lf 14429642887) (lf 14429642887)) (node (lf 11953940559313576148996) (lf 127550328799268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986896947) (lf 107213927219244)) (node (node (lf 352291) (lf 122605478903828) (lf 352291) (lf 352291)) (node (lf 62127843434569) (lf 118760544075846) (lf 62127843434569) (lf 62127843434569)) (lf 2023615) (lf 79169669267472)) (node (node (lf 33538124898317) (lf 1062972121699680338) (lf 33538124898317) (lf 33538124898317)) (node (lf 1827031) (lf 1044950569250865232) (lf 1827031) (lf 1827031)) (lf 3162419) (lf 11543085084))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12885426204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 828737101985054728) (lf 59926403915789) (lf 59926403915789)) (node (lf 12987084341976450596896) (lf 1099008059235991632) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3359035)) (node (node (lf 9887652990688889487364) (lf 102266124582956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 138001394393259) (lf 127550328799244) (lf 138001394393259) (lf 138001394393259)) (lf 7315742795) (lf 3277173)) (node (node (lf 14563860617) (lf 14362083414) (lf 14563860617) (lf 14563860617)) (node (lf 98531217821735768226848834) (lf 93469628776486) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16443662547) (lf 107213927448620)) (node (node (lf 10773096719422698307588) (lf 122605479264276) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 62128917192777) (lf 14093533264) (lf 62128917192777) (lf 62128917192777)) (lf 8658067569) (lf 7084306408210998558736))) (node (node (node (lf 2483101701) (lf 8322088988) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 127552476479496) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990851) (lf 3211591)) (node (node (lf 1187857) (lf 864785692898099244) (lf 1187857) (lf 1187857)) (node (lf 35738221912093) (lf 118757188632596) (lf 35738221912093) (lf 35738221912093)) (lf 68727060930605) (lf 3506559)) (node (node (lf 972878685320413320) (lf 864793387868880954) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 57729796874311) (lf 101166478721066) (lf 57729796874311) (lf 57729796874311)) (lf 7986798647) (lf 1597536)) (node (node (lf 1384489) (lf 14966669354) (lf 1384489) (lf 1384489)) (node (lf 14564352149) (lf 8560136028093227171896) (lf 14564352149) (lf 14564352149)) (lf 3318163) (lf 774698309066784784))) (node (node (node (lf 10134560903) (lf 102265856147496) (lf 10134560903) (lf 10134560903)) (node (lf 30239992635415) (lf 972852292208951304) (lf 30239992635415) (lf 30239992635415)) (lf 16443613413) (lf 3539279)) (node (node (lf 5570207763) (lf 94566322470956) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 13153894436) (lf 1564859) (lf 1564859)) (lf 16175194347) (lf 1597468)) (node (node (lf 1319067) (lf 113257751363656) (lf 1319067) (lf 1319067)) (node (lf 99135754527527676485877768) (lf 127555295051826) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8389615707) (lf 117658683621448)) (node (node (lf 128105521160329) (lf 14967046232) (lf 128105521160329) (lf 128105521160329)) (node (lf 1761367) (lf 1062950674377605176) (lf 1761367) (lf 1761367)) (lf 3293461) (lf 819734303461523472))) (node (node (node (lf 11342585993) (lf 1080956277062434856) (lf 11342585993) (lf 11342585993)) (node (lf 1405158271937331240) (lf 13556596748) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 9076870068535266164902) (lf 3514795)) (node (node (lf 1220755) (lf 12483264570) (lf 1220755) (lf 1220755)) (node (lf 565315) (lf 1044942872669356068) (lf 565315) (lf 565315)) (lf 132507192107241) (lf 11544059948)) (node (node (lf 4362346525) (lf 1004403881100640264) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 127555966140476) (lf 1695823) (lf 1695823)) (lf 115457138689183988937637950) (lf 117660831416406)) (node (node (lf 102816082649227) (lf 122608834707526) (lf 102816082649227) (lf 102816082649227)) (node (lf 66526426882121) (lf 7969885260326791331908) (lf 66526426882121) (lf 66526426882121)) (lf 3326245) (lf 79171280388112)))) (node (node (node (node (lf 1335429) (lf 983068) (lf 1335429) (lf 1335429)) (node (lf 12617883818) (lf 828737101985251336) (lf 12617883818) (lf 12617883818)) (lf 1892581) (lf 3408193)) (node (node (lf 5301739535) (lf 117659287601196) (lf 5301739535) (lf 5301739535)) (node (lf 7010609527555859234970) (lf 1099005860212703244) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16846266603) (lf 3375481)) (node (node (lf 12416360585) (lf 16107044960) (lf 12416360585) (lf 12416360585)) (node (lf 127008023109831) (lf 107763280150566) (lf 127008023109831) (lf 127008023109831)) (lf 16846315731) (lf 13087719478)) (node (node (lf 1368103) (lf 1564708) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540187664) (lf 16375513168) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8658034785) (lf 756683908678221840))) (node (node (node (lf 4630618117) (lf 6420241649148895789096) (lf 4630618117) (lf 4630618117)) (node (lf 63225878470707) (lf 7231970428395444469768) (lf 63225878470707) (lf 63225878470707)) (lf 7852597349) (lf 3342663)) (node (node (lf 10035389081661512728588) (lf 94564443029548) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 106115557187757) (lf 1044916484390387732) (lf 106115557187757) (lf 106115557187757)) (lf 15906726061) (lf 756694357259911184)) (node (node (lf 3959644179) (lf 927847081589669952) (lf 3959644179) (lf 3959644179)) (node (lf 57729259986953) (lf 118758665027626) (lf 57729259986953) (lf 57729259986953)) (lf 16577781975) (lf 983107)) (node (node (lf 31338833174537) (lf 12819300408) (lf 31338833174537) (lf 31338833174537)) (node (lf 14161584277) (lf 8560172056890246201400) (lf 14161584277) (lf 14161584277)) (lf 3326217) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669479) (lf 882786895388639244) (lf 135802102669479) (lf 135802102669479)) (lf 7986798663) (lf 3342675)) (node (node (lf 12013707411) (lf 963865983540854830) (lf 12013707411) (lf 12013707411)) (node (lf 11806208975238779568160) (lf 14496235556) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16040943823) (lf 10939482140)) (node (node (lf 1826977) (lf 8322236488) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 12348686392) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846315707) (lf 10939727944)) (node (node (lf 1044936279962468488) (lf 15839518828) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 103367511432038939215052822) (lf 9003074058645175894072) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3473693) (lf 927820693310603280))) (node (node (node (lf 5033271307) (lf 8855364989270316662824) (lf 5033271307) (lf 5033271307)) (node (lf 12416639145) (lf 15570108428) (lf 12416639145) (lf 12416639145)) (lf 62129453998121) (lf 3342691)) (node (node (lf 1237139) (lf 12885884992) (lf 1237139) (lf 1237139)) (node (lf 1614019) (lf 1044943972181000228) (lf 1614019) (lf 1614019)) (lf 140753663541484) (lf 94568939323436)) (node (node (lf 6510092321) (lf 1062972116733624328) (lf 6510092321) (lf 6510092321)) (node (lf 100949364644900102929432590) (lf 111063828348996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105567) (lf 10939727968)) (node (node (lf 8633859947400709554314) (lf 1062972120894373958) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 67626072694859) (lf 1098986069003206724) (lf 67626072694859) (lf 67626072694859)) (lf 3162411) (lf 11274616860)))) (node (node (node (node (lf 1335431) (lf 102262634922012) (lf 1335431) (lf 1335431)) (node (lf 15839232173) (lf 8560036922513145774088) (lf 15839232173) (lf 15839232173)) (lf 1876131) (lf 3547567)) (node (node (lf 11745239183) (lf 11543707692) (lf 11745239183) (lf 11745239183)) (node (lf 9224227823600260169882) (lf 747678907372978196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943787) (lf 3539321)) (node (node (lf 14563942537) (lf 1015928) (lf 14563942537) (lf 14563942537)) (node (lf 1035941177349128326) (lf 127554489745446) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007157) (lf 13087801408)) (node (node (lf 100616656707719) (lf 122609103093796) (lf 100616656707719) (lf 100616656707719)) (node (lf 16309215443) (lf 129756868477016) (lf 16309215443) (lf 16309215443)) (lf 8657838145) (lf 6715389541134645952528))) (node (node (node (lf 10000343173) (lf 774711499716657192) (lf 10000343173) (lf 10000343173)) (node (lf 133603213631667) (lf 8560136001704948105224) (lf 133603213631667) (lf 133603213631667)) (lf 7315693637) (lf 3195211)) (node (node (lf 9731948680) (lf 927836087681400876) (lf 9731948680) (lf 9731948680)) (node (lf 105565801365676) (lf 909818389160312868) (lf 105565801365676) (lf 105565801365676)) (lf 15906676909) (lf 837759150552727568)) (node (node (lf 18143888187405) (lf 105561438355520) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 7305739408983605051434) (lf 57730333745221) (lf 57730333745221)) (lf 66528306077785) (lf 1080963977066709046)) (node (node (lf 57728185999397) (lf 13289119814) (lf 57728185999397) (lf 57728185999397)) (node (lf 16443449541) (lf 909828285167910968) (lf 16443449541) (lf 16443449541)) (lf 3326221) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 11275305000) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 5369004044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577798375) (lf 3490139)) (node (node (lf 14161436819) (lf 105565330604086) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705568800) (lf 891813885987192868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040714415) (lf 878296496611885096)) (node (node (lf 1237135) (lf 131949449314376) (lf 1237135) (lf 1237135)) (node (lf 15772246155) (lf 129754720993336) (lf 15772246155) (lf 15772246155)) (lf 14020102025499227619388) (lf 113260637192270)) (node (node (lf 58827831894059) (lf 972882535221231672) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061571270) (lf 8560172059089269456956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408159) (lf 1080943082922901520))) (node (node (node (lf 13624270987) (lf 92367030583336) (lf 13624270987) (lf 13624270987)) (node (lf 33539064487979) (lf 891813885987192844) (lf 33539064487979) (lf 33539064487979)) (lf 132506789404841) (lf 3342701)) (node (node (lf 12282159251) (lf 737352) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 1098989367538040868) (lf 1613893) (lf 1613893)) (lf 7852679251) (lf 94568939470892)) (node (node (lf 1335331) (lf 1826828) (lf 1335331) (lf 1335331)) (node (lf 1071978770998018190) (lf 127556503011396) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2056415) (lf 131952335093872)) (node (node (lf 33538124898341) (lf 122610042732624) (lf 33538124898341) (lf 33538124898341)) (node (lf 778331) (lf 8560235114981610897478) (lf 778331) (lf 778331)) (lf 3359023) (lf 1080956277062172700)))) (node (node (node (node (lf 1597587) (lf 113254932742172) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 107761266884616) (lf 96218744414351) (lf 96218744414351)) (lf 1892515) (lf 3260741)) (node (node (lf 11745222791) (lf 819749698234925100) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311931) (lf 108861583835156) (lf 68723839311931) (lf 68723839311931)) (lf 9224444023324234301610) (lf 3416479)) (node (node (lf 972865490509791368) (lf 100062001168438) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 48933166964805) (lf 828753596270444582) (lf 48933166964805) (lf 48933166964805)) (lf 1675407238955417700) (lf 14362894422)) (node (node (lf 8486322024707362447522) (lf 12819152934) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1089988771729391762) (lf 134156257230956) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3187075) (lf 7895981161854204739600))) (node (node (node (lf 2617319431) (lf 8855211866882985787432) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177395601554) (lf 8560172030501967134728) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6778560549) (lf 3359055)) (node (node (lf 1204243) (lf 1080958476085837868) (lf 1204243) (lf 1204243)) (node (lf 516155) (lf 93463857414180) (lf 516155) (lf 516155)) (lf 7584210991) (lf 89619862355984)) (node (node (lf 270359) (lf 963883575726948424) (lf 270359) (lf 270359)) (node (lf 48933703852041) (lf 103366038880306) (lf 48933703852041) (lf 48933703852041)) (lf 113643749955258445950812216) (lf 927847087293972544)) (node (node (lf 10920940896786378424328) (lf 1826896) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1613973) (lf 9002920936257845018680) (lf 1613973) (lf 1613973)) (lf 3490065) (lf 9664659472))) (node (node (node (lf 9731907719) (lf 927833887450136616) (lf 9731907719) (lf 9731907719)) (node (lf 35737953558569) (lf 12348489740) (lf 35737953558569) (lf 35737953558569)) (lf 16040911015) (lf 3408225)) (node (node (lf 151734483853330) (lf 105565599039546) (lf 151734483853330) (lf 151734483853330)) (node (lf 1153027620231151800) (lf 1062950674377408548) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13577312605488510992464) (lf 927848736896958504)) (node (node (lf 1826959) (lf 113258019946574) (lf 1826959) (lf 1826959)) (node (lf 15906463941) (lf 111063291478076) (lf 15906463941) (lf 15906463941)) (lf 1056891) (lf 117658683703382)) (node (node (lf 96218878664843) (lf 1004418178778546244) (lf 96218878664843) (lf 96218878664843)) (node (lf 9076798001593970114710) (lf 8560262131081817030716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195173) (lf 927820694518611984))) (node (node (node (lf 909820593553129611) (lf 7084333445201925619756) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 94905178124558541550600218) (lf 1044936275599491084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1080992019110461608) (lf 3482023)) (node (node (lf 14429905047) (lf 1015880) (lf 14429905047) (lf 14429905047)) (node (lf 11953940559313576148996) (lf 129749620490276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8255332403) (lf 1080958479508570156)) (node (node (lf 417827) (lf 12819005460) (lf 417827) (lf 417827)) (node (lf 44535523123217) (lf 127556637229126) (lf 44535523123217) (lf 44535523123217)) (lf 1958111) (lf 79171279880208)) (node (node (lf 59927477723179) (lf 1062972122102333528) (lf 59927477723179) (lf 59927477723179)) (node (lf 1827023) (lf 1098993765584617552) (lf 1827023) (lf 1827023)) (lf 3309875) (lf 94562832187420))))))
set_option maxRecDepth 524288 in
private def p18593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc321b6c3fb06d9175630b85d48c2b185c30a45fb8c2e17ea2e0c6170b81051633381448ba3199c2e846458cce1912305c6670cad16fe33385be8bcf182c2f345b78c1616da2d7c60b0b5d001e32d80068b6b196c2da467d8cfe19f2321c67f0c8518ce33f86328ca31a4c32846318d2618c233cc69f0d3917d634f85f48cd71a9433545a58d4a169232ac6a50ca918fe352863e8c0f1a9430346018d4a1802337c6790d0d194e33c86528c0719e430146398d1a18e22d9c68d0b65192634d8648881b1a64206459d8d321672325c6990c95159e35485668cdb1a9c2b3466b8d46159a206c66b0819176e337840c8bb319b420641458bb205122eac5db028916962ea8144800f1694003459d8b3a001a13ec2bf04f909fe15f827e87e30fdc1f843cd87f20f321e7c3f9079d0dae1fd836a86df0fec1b7435185d60d42202c3f5080932f60b78cbc994706046514c9787fa325a495c183125531d62328c7498fb05b463e4c5b8b2e316a649c48b192532060ba8c8098f3144c63c4c3985ce30e22e2c4390b8931461748c50821b0b2c08642278596089a116c2cb04590de61ff837883d7060c0f541ef830607ba0f6c18303d90d6e179835a86e70ffc1b9437187fe0dc21bbc3ff06ed0956164825484b30b2412c425b8592096a14bc2c7052d0a461638290851f0b1c14741a38302068a0cfc181033d06960c081a483e3060c0f8423b830a08ea11fc185047d0e7e17a839e833b06040ce431985e20c621efc3fd07bd0f761fe83dc87b70ff41ed42538592094a12bc2c904ad090e0c28242847b061411e4241830a09020f9c18303e50c6e178831a862f0bc418b431385e20c4a18ac2f106290f5e1fe83d687b30ff41ec42df858a0b7a16ec2c505b932fe1788cbe993b060c64e4c3387fa30ca62bc18518ad30f61648c3c99a313342784ccf817601340d04229833a068c22f82288baf175c0a24c85990a0bfa666c0c71145171e32d85c701c1332e20d85208bd71a4c2f54c27984e08c2664c1710175331e28e82ff0c421a22662c0c51145330e0b982e0998332243444cbf80aa119418d409b813e026c01042ff85ce0bfa65ec3f50b2e101265dc2cb012e043265cc4410901174e30b85d2995305bc6544cb782e20472204c3f5081132d622d848099671324263842a99630b240798252995f1984348c6930d2132b622d847c91470b9c01980e1190a0bfa40bc8a3103a205c14d880299570ff460a8ca30a5e0f72654c3f50b2e101462e82d492570bcc24e842a914724ac454829d11450a4e1638292994f1224036840d03b219bc2f9c60b0be532960a7815b0239328e02481a29943118c22f8582993f0774148423182fe08c2495c2a1054e24aa104c20914a116b632d85ac984703cc12c45f785e2116418b45a98302116c0cf44fd984617da228c08d0439064e22884fd049210340c985a90cdd0a561638294993b127403e81f084570b2c11544d5844e1354268842a993705f403681da9933161c2ab4c9781ea0f6a60fc2eb0916307c6494c91805e324264ac14702a2047a649c17d00e6076a648c4370601188632d8620991f051c0a88124991b031c0188c35191730b40704c898cb6171a643c4470a41321631185c98c16172260ac4651829320e25f82c3011a086a640c097017131fe2c582d298fb0fd42c9838d080d31ee0ba82e085fb0b9c21b82fc8bfb13e406280e10462049e2e180bd8d3217f205bc0bd029602da05ac0990169048e0918149024d31e606b839e8b5716ac30d4c5b857a316a63bc2f1009e028c18d4c75849a3052639c60d18e31a942fb4c6f8cbe173634f85cc98db05cc635c0f5024931a65658b110356288a0d0c181034130560c08c1485c70b141714c67828202ba632c17501790fce09683f298c712fc2714c61897e064410e437587fe028c1ba4c5f87ea05bc62d840718bb184c332c6670cc9316e0b782d698b30b1c2a884c70b05315e28980d7047d315604b81750165310e2068c430955314e219818a98a3114c021830a989f177c2d5c69b0b55313626684ee989719d42f04c4983720622623c59f0c3131162068c438ce61a6433545c582f200b4103818c8b4705cc09040dd8c3e168c2e280dc98830a140b046758d1a19d261fc5550a3d30f629980ff04ad18d631a86990c3130ee31a86990bb90406085810102c130e621d8033060130de27484e70b05038e06380e2986b10f40c64c338a6603fc1ed4c3182d2051420285d50d4a1972617c0e3185b178c615c6790b8930a626584ee89e7052c0a4822b0af20962086c4cd0455040e086810302c113b6276856d09e5033624384aa819703340658160984f17f434c868486eb135c1ba4c25859608a22f4c3ff06e916a62d485e88c5b196c3164c238d4a19ea312c6990c69167e2cf86248bdf1a642f74c218c4e18da338c0f502c118162d486048c9b168c32645a18b4219c2313c5a10c4d307e1a785a70be118ee31a86990ce5089616582248b4f169c31d4c1d8cc616f633f85bc983703e407e802081f703ec07b802081df03c4077802085c30b141704c19811a02c260bc4ef088213c260ac05503450b5615e82d4815b020c0564c1394ba081c5994c1194a22b4c1008abc831305e40c44c0f96d213745b34c0d84de03cc09142fb85ce0bea605c1ff040a2af2604c16f05a5) (ReplayFast.packedGroup 6 0x225a486c2d5027a17443094905811e02ba472c4bd011e31fa44bc29511c90856407821511de04ec5b082ab122d19f65b08acb040629a210ac215027624542a6c59919850fce2658d1a842b203c09d87bf042a225c5b082ad122d0d262ba8c24842b085446589110276164c4078c7d0cba198c32a867d0692241425e8d2d09c10d261ba84d701460d24612890d11ca15341f94215827624442c9821518f934ee2cc8c7a9a3f04ac1528d1e9a73017c0104d31897e0234323863f0b8217ec33d8d309a6f12fc046865d0cc631c42de867d1a63320c69880ae8cef16dc33b4d358a56160a286c50d0b0534ce2cc82e08437131410d4d318402138223ac4750b42177a697c6130cca10222d3c5a70bb134b625082169a57154414a4215897e19743318c710cfa320c27081d309420852694c2ab0b160b52318c631068d349e04680ae9a4b16242034d23998607742b4856d052a054c6124d218cc619f42de865d18e2023425f8c6308a206cc0584d1f8a9209fa68ec49303d919c61fe86709a3716642784d1985aa156433c860e9a2f18cc3314d0d8ca20f3a66cc59319b231f2268c225045613440f84cf7887e00d417c818b18df179c31145b998e216e247ec15702391cbe07d82588bdb02441b741bf895601742d786768277245c40781bf122204ec44b82bb0bda2454396c5990c0f05cc68645ed99fe0a64253858902d233dc203452782d20e340418c7d18de198c0a085bd015d04ee09d81bf0977019c05b413b8976203c48b891102d21efc09d88ef053223f41c48ce889870f8c182852901da0f3a09dc91503ea16240b482990e5e1cb42cc82af11ca04ec2f688fc857f12d4276413b8a9204ac15f858902d20fd432e865f0c0e173433c827f04fa04ec09e85590aae1a94036848909f2031425486730bde02f420681d90462149c261866a8977203c48b891102d212ec67f829919d223ba68ac09700ce332264cc38d19d112ee0df84bb0f7e019c63244bb855e23942a4812b057e16240b483f505321cbc3968c7d0cba197c30385cd0cf209fc13e813b0ab23264352848909f2031425d86850a39344e0798256897702f420682310a4e12ec3354ce5897a3392688c2d519e202ba11cc54f026208e414b4c2583ba30922ebc5cd0bad343613882e28ac7174c35041bf8ac624440df88ef1a1705bc14c8ce88ac706fc15d82b51222158c6854ced8296055c08f456385322444477816f19da18346388563096a084c0e981dd1196319c670c1710171319e04580990436131448241bf9a1a245c4078c670f7e244448b8d0d101e05a42c484070ac616640df8ce1112e1974638817519e6241464088cb0122131410d81f914d1343e02481a09a1b2444683cd071a171efc684c38911f9341e488817519e63416482837b11f933f666c840698cf24440b685890532101c32f86630b9a16f4633808319f9319e633813c9a07116c0d04d0188b20dc2637c16918dd33fe1c388fc8ac7245448b85870532203c2b1891102d2101c6748cf711de129c67ecce1112d33ee34084e299f3046c1714563922a23f41c3891089cb15e41ee44df89ca158c26f4cf78cbe198c33c867d0ab215942704cf58b2a0b52679c099017133c62df861299df025c6124ced8b2e0b52637cc7d18de04f2675c09711b933a62cb82d519cf31742034ce5811e0db264fc44309011a0e30a86828d3b32ac03441bf901e23f448b81bf11de0aec2c5816705320b5430986650d3906fe0df8c9e9863101c484c6650d0123762668c2490ab135c61241bf901e06fc47782bb0532059c12e89170b160b4c309866511fa1a7648885ed9862101a0dfc80f122205a448b858904da237416c825d11fa06fc1f0811b080a19843288a0d07c20fb41d88909158e14a40768323079d06fe0b489170b12237447e8855159e0f8c48480f519ca283434e8ab30322232c67381bf0bda19942038331070e2b1c48a83631899339e42a846f066e0cac48a8ac71592043401c804b012e01a2672cacf00ae0ce408f83bf158d30c61c3837b1861338e22284590901338632f86790cba181c14c82af11ca04ac2a4827f0ab2074c25082128b9f16f42e74cdf8a8e0fc266ec1570249336e2028cd98ab2335e33c865e99ab31f460e80b098a706cc56845f38996314c2f445db8be6176a669c0e7024132ae022804702c1001e00385d8994f110423e4c9f82e60b8a646c1450cd931fe05784e10b821a0a62fc43b198d314e4868349186b151c1f94c31920a245425a8c2898472b1c21d8ad4983f29bc5cd82011661302633e84e08d53133411346a781ae144c12046a58aae10d42ac46a382fa329a34fc3f5186108a60c082288bfb0b24611419382f6064a26ac2cb09a905fe0bf85fc8d3b0604655469b857a317a056c16501591a660398c1e84130814104445185861142349c2cb193d1a3615e8c7e8d0f05e4646467f8b3213ba1f9c3f707e513ce0a684f28ccf00c461a465b82f2314a0c3c179030d0b5e15e82d684370b0c10d41db82fa076a0ecc17d03b1101e1fa8406860f0ba4183430b85d20c2a125c2c104950876161821c869f0bac1a7418b82f2062a0c6c179031908ce0bf82328caf0af460442d3857a0b4a168c2bd05a10b3e15e82ce8c2f00cc17d42f985ce0be2180c2e706010e56176839486130ba4184430d85d2)) (q (ReplayFast.packedGroup 6 0xffc020803f134727bc65f89a29b7b124c0f8496d85fe0cec190833313ce36cc4b64dbb82de165c16b8c5d197926861fe83ff089a112c4d08cbf13b936e624984b89b1b10fc6c64db78086114c1844db5995e150a6d9c3fd07fe3682610cc210c4536c61ff8daf80fa12741ad40dd8056031c17680dd1921185e615861f0c2d36b61fe8c789b570ff41ff8313062a1064009835a989700d46254da9835616aa10dc0910435369e2c9838d18fa369648484e29b470f9c1f4890698f30bd463c4da180960c5268cc58b0a8e34626cfc181039536761378258824f031427c80e1024e08ca407c80f08e5178603784870bc1366e2498d9c9ae3080c6cd4c45988a35c26cec28103e1366e09c8c2f031936660f784190341365e1b3838e9b2b046408481609b2701bc243834e819b112c19780cc987f30fc09c86891912038a64dc4890402326a6c8c24d0345363e126823e8c9f30843274c8b99161712691c5331a45363601a818c93d7179431089b3806a10fc180499f9366263c4cf843f13d5267e4c789b3087e00d44cf82c9058a062c0d38272921b059c4864d8b933e06326c4c489095535de14f88888d2f185434b4d6d887600cc6b68623060135b60628c218b920382254c489095127ae610803513d53086610803c9897267c0c44c3f89ee30fa610c1a9135d27ae0c5899f9ada179233bc207031107ae62584a8819b0104066403d933e35dc01e81eb136d00f601e898f133e069c0dc8c2083d700f44f581eb0cee263c21981890bbe16844de844b09ba36224f5c9eb13993626193847293d70d8c0f58677131e00f4219818d0cee263c01e8433133e35dc2f2862113d626ca610cd1112c527ae17f8321136d07ae0f5898e8cef263c0168974819b0da4184403d807a2722044c0890cee03324b0cc21069d17c62f885b51ac907ae4cf81f503d626940fc89748c5b031c070403d8592267c16585a9038a05640a681c3023a0b244cf82cb0b5207144b18961131e10f4164899f059616a40d380270316263c01389eb133e0b24165845b034a00f42d481a71aee17942d6862d136527c6242895293d7267c16482cb077205342d481c50386056409249618592267c16585a9038605640a681c51ad226cc4cf82c9059616a40e28963133e35dc4b08323067227ac1dd89f092c3263c21f82c9133e0b2c2d481c512c2116c0d2803d034e16ba4b0c03500522582649c217041e124c0f9462d80ba0c8c4db45d98c5a17622edc48b0bb6324a6b9c5ef03b507ae16382c9059607b46b981ea9b0f187c27c866f0a39361629c813a9b07108429045af8b5e0bfa6c0c06d010d35fe24e807d03e516be31185af00b935f6245834e9ad710bc6b54d7b872a35e6326862a88eb10cc23a865a9ad713e46b54d7785920b2c6bac46500aa06926b9c419002606922f0c5dd0bca178431285b50cea0d3c0438385095135c626e84a89adf012c18c435180e6122c1a84d6d8c420c026b5c5370a39090e16382c901ae144c1214d1d858e0b2c68e423189f20314118826319830384660851c9ad30ee40924d67853a239a6b2c06d011116ce2d985e0900b201c402829f1021358e29b813a86170cbc2258041061535860638d609abf00c46af450188b20c62064c50101920e526b0c031087a357e645818a9abb06346adc51d0bff19bc2f142318462171c2ff4d5989f21472688c2c905962546024819c928b12fc27047d782d634423e7c7d70f9e250c1c287d48f9f0e341c087ce8faf1f5c4a2838312a1355e40488ff054a238217cc03505f231bc0c4451183060604113450d8a2214322acc5490ab1061e01881869aab052c2f44d538ad615e42754d5182e60b72627c05d189e062a2d5c03f005201742d582fa9a9f024c04a80209a73018c69c4cf199e20b5a6a6c12b0a9209f26a5c53104b524160b68383120935260b683890811351e0da8ad09a8b10fc17f4d4394362d540dc8ac29a7b34b469e8d3f0a7a3506537820715a134fe52f8207158534f65cd853d16ad34b65678b97040e29b2691c0ff07bd34362a38c669a13148c29f4d0789ae028c1bb4d0583f2263a4aecac514c207e45944947871a254a3f5c49303dd1f8e24287eb12ba0dfc4a94485890a1f8c1bd87d8890b0e241c189468907120c207848499ff023c0b2838319fb3494674cc1d015d23962c9816d11c9336607380e90041309626b8c2499af08940ab825a99a7151c2ac46438c86198a64ec0ff07b931fe07a83dc98cf162467e4c25814608aa604c375193a215248bc917024a048c07480ee922f018403280ef19a6008248acd0d0c81244613582e30ad615b448a45638ac604f22b2c4a7071a162463e8cd90cc6159460445a7832a089c112857912210db61b7836d0896169c1a84915832a08ac488c15704b123be23280550631225e1578d2290ab028c42a480f8b42186a3dfc037195600822f9ccd7080904ee407889711de059c48b8d290c26182c3df813b1222309448a8d05013217ca612ccff02750f2e305812d0a8e05141e583f0912f2444683813a8f7f225c3df48cb8b9a04f244bc13b1a12244210ac16f19d1074e04980b88277245c09d8153028e02e410a413b901e04ec0b489108277203c09d8d25122104ee10a865d0cd231c430a8d2911de3204465821502ea04ec05c8c7b16c2319c2b482a503a6) (q (ReplayFast.packedGroup 6 0x23b2169c59105a50cbe1978a3506820c9c5214a3594960ca45fc432f948e2fcc1978c00919f233c19b8343145d233e5eb8339146d22f65ef8bd5067628d23f4c7e9148e2fac1918bf28ee311146e7476588ba0c4a2b0c8bd0ac102ce0a480b28ea314246f2474d8306084a3a4c7510e9a1d941f287488ea31d443b8476587d21d323b0c3e907ca233a3a8c76507c61d423a6c76107ce1d32498c3e907ca24c2471c5750af2109c28a839b00412036406829d11c532862c085750afe15b46504d418b0215fc11082231a8131062c0857f1bc217cc6204ded8012002c0524deb8f1e0dec3c54de981aa0a0c11d4de7809e0c5a439c87707c621ca320c2330c81328665081a48d3f0f94076869e9bcb13cc1e24de382a60a5a6ebc1491bad1a7e096869e9bc3125c0f644d18026027c2684cd7830606040c28cd68ddf1bc4377842a8c870dec18284090c8617b26efc3891b8d377626484cb0af2151407a83ed117a0f74659836f802e0c5a048c09106f60dba6edc181039137660b683830811136620d842109b1375e0ab80b88f4f32f43d34397872e0f6a6eac3a9192d374e24684b884ab06040c282549ba3115423e4dcf88aa11ea617c4d3185d15161f68544922322f421540fd87b60f5c07e8316917b0bd417883d689e7061417a8513085509ae1358911032a13ca381c8af070222aa380c7010e0610aa37ec6fb0dfa10aa45cc8b911820f8c45e48b987d20f9c45c4dcd88d611c441f4dcb8a260f126e4c183030232622b0cc1b07b915161cb8c968a8315142b0854097fb1a1c5fe4dc78f3a0dec3cd45f380ea07ba1b7c0ed06dd14a62f9855886df0c14294836e90030aac4004ccf9a1e333a6e2c58f0811370e25884ec99cf03fc12d4a87950e14e4544491580960dca1b7c91506dd32f61558cbc8caf165c67386569b83164c2044d419a8205826dac5810afe15e412d828b02c1360607f82588c0300d40c5424b8c02092a669c381107906260168d810b6606222b1c12d0ac6334a6d6c317013e08926d5c05103453676353825a9b1704cc15c4d718a4a163c6744d4d80aa06822a1c56d0c0d0b4e16986970a8535060a98d410449351e0e384829a5309c42414641823604141ee46318c62190268bc8391a5220da34acd17081118ce2a186330d293506142807909a134a6182883a879f0c141e740b382ae02ca65eccbd18ba195a684c17505c533a61f48db50811037609c80dc998f14942a14cbf818e1672657c04b0bed327665784089933025c1124c91992220fa119c04b062d02f605e8232901f203c17f485d90ba0ab43f94c91908211ac41b4c8b805a322a2edc2eb0bb51a8e10086a2859f05ac1674c73805a35c261fc435187d0be621f82f898c335045cd48e5870a2392613c16d184d19de0168676989f00c40c54527855a149a624c16d19312fd61618c6088e710fc23941d9840207625f4c59905c52f9e0798d9c97cb0a946a64a4982ce34a2522c1691a4927e61738c908ccf05e433346578b2e195a4acc14702a602e24a0c43f13f10766036848903b11f9e1aa809d06e51f862998c9c8fbb115422b85828fa71f744a687d3070625023e7c7e10f9d1f763ee838906fe25623eec7e706f61f7251ec41d082a11ea4adc05306291fa63f4833506522f9a3f4ca43063a28f23f0c7e10fd20dfc1c5895a8fd31f843ef837d0fd11f861c4838706f61f82520c45d062d28fe0278160947706ec6a3493992720dfc499492392460dfc48f4451971228940558a6c859f0b3c6398450947328e451d8a49065e291251dca39148228ec1938a3e947328e45248be5148928e65208a3897cb29241a08be4948b29145f64a49866a0cec1918bf4948b0d041948be894832914524832114812916199831d1489258e01e81ab12c531161ff809902c126861f289a0985f133c2154c27811a0e346748c7c8d37165c34d49ff811e0e1425e836e93f300d46c549ef8132276e0ba80b8935312f46d349a3825a05a409e49a18b1e34224c4c6690c2a316a4b7c3c9019125b6284852092cf00c4617818a917f031427c8c271ad522ee08989808bff17fc0c545df806203822d0c1c1194513ae01f8c4e88e700d417f440d86560c844f043918b3e3142035cdad1385016e4c8840d139601ac4b683911312016c1fe83ff089a112c4d1405b89d636c44b3802d08e625bc65f81b9189217942d6805b015627e2239c3ff086636c44b384eb005a22ec0c485e50bbe16d42d08d8108e6029c26d87cf13f122ee0db810f13b513ae6d589ef065e0cac4b7811113fd0e464c0896d081a36c40358967139615fc2b784eb04260e441d689c2872305e421983911b5626e21c8c489089626fc17683fd09ba311445d8391117d25b62068db1134d259e10381f9135101ae2068db100d607e44d3406b805a272c219806b0c4625b44d0406b881a0ffc248835b002601ac005802d139610cc2db85e7010e062462480a7034e06dc4b38981021e25924b3c06912cd2686206835f136910364c08991198e00b44e5843302f226ec4e782071342121c1d683bf078210324d0c677189206dc4d08964998f272c1e083b506c600b44da89d3138e0cdc1d689c3086614dc27b8cc69343043c4d845dd86d236da206c2eb0bba1794310830113be27944d084f7081931262198c489b7f10cc0c44cbf87fa) (ReplayFast.packedGroup 6 0xe4e2f88c9a8617078c2a8829685db0104176859f0b3a0e4c1854e4584320762721c41b082611ea720c2711aa138fe09582a5027938f6265831106ed30860198c2099f305cc67c4d3587fa34d271dc41b08261202341c3850d05330627b80c71981034601b80d09c73162c096890c8d3f163c34f4e378b320b7a71ac383148938966ff8ca6998f166468444df871a137c63e44fd871a13f250ac1a90356286a508ca1116151a3e21c868e919f15e446782588b6710c450a4085805a06342d980848d1f00b41038e2488fb107c20b847c845b060c116424b8fc235346c041eb887207ac33b413f87d2163c23882630322331c674868f027e092a719c25f03222c2a718c2e30b32120a0bdc15f029e0ffc05c87ce800f05ec003493f87fa0ffc71645ff86d20c941e4893e8a3f10f42ff851e8b4709c42d14e2f9a9a028c70e4e2d88b20c4a715c17505b938a6221847a9c4f11646b74dcf8996373a1fbc3f707ea242a712c5e10b89388e26585e89c4302641bb4e1f813233820edcdcf08f611641bb412f88ae14ac21540d181a20082038c5ef00e2076c097859c8caf05bc32b4e1d80aa119418b4e1b8a5e0f7270cc419082212026bbc50d0479357621e8d5c8a17143c285858299e314ac2c1850f07bd14162fb84591bce015408645038a0a140c2c14c63838632d261bc165055a020c09e49d982d60b5615482d493af27644eb8160936326c44d78c3697eb05ac67880b08b1b164c6bb44fd88da16340468c6309fa2fd26bbc16d071a1022150c2a1144a2e5419d8b7485430a841a18337143d24666bb81b1923206dc0d88ab29c2f046c4094e1588c2160a709ce0909051d96477822b09ae1d9204dc5110042026c024822a9c2311ac429422d830208b2707c16b05a915060b585409c1b1a1c5c34e0b809e0dc2704c1c908b611ea703c92708b211ea1b7c41f06dd38164458e0391d20aa447f43cf8a460f9c1e74e018836379a6ffc40f083212e26f9c069008a012c1bb4d7796aa37cc561404f8632013c2f44887910e35dc44c4dfd809601a22b1c165055a020c2b14c9d8b1a0e1c64e4d9d81fe1f846198d4d1b39303e6078b609a5f16440b78c5b07d234ba6fdc5750ad213ba072c0f304b5037e072800101bd2e8622c847e91db031c0628ba0902b205447642218442233a6fcc95512660aac4104df794de07e45984c3f805630fa1cbc52b072d17b626285ec8cef10e433b45458a5615126c0c5331b0135362328d4c87970fdc1e545c7818e171a190cb5516960c845a64919962e06a4568485990b221c66fb826304ca2462430c87110c137de490825f126937d60d48d169be706b45854c13925a14ec29e8b9c9823304455d8c1303f229c26f8c1ad16312ce622a844508fd18460de85eb8bd61842520c04b14812c960828160950b2bec5928a851672300421981ad031137be5658a0f16e135f65678b95035a2c52467c04903410e461c88618907f233c41f4cd394de06b452c4925924a2d9a618cacb171606b45884925958a06b4586486984be0994492445f88be067a270c5931862138242cc85b10d2098442c4b219642286a637cc030e071c0c4584c03914a1a6c4574b9f906a21041308832957730440fd8c12945b031464548cf99a620e245ec8cf11791a0e67a86831805285e0398d7c940707dc50140078086001a50ac43b1609284e1328263113528460da8a12941f36346378472941710f45cf41bb837628545088a0b0362283a50aca15036e06a450b4a15942a28b20ddcb21037606bc0da8aba96432c8455a81b315b92c860dc81ab1641068622f81a0942b06b450a4475835a11d26f0c02918bd308e611843d087e2de2629cc53144e37845064c539bde314c5594def837206ac58b4de5944e06dc5064de1837206b4509451f89ee147a493c92716e2378450f4927924e378418e8a20924f249c5114de186520cd45b647e99b4a1fa26e0ca25162a06ac5674da59b4a0cfc1988a1e9b4b288c19c8b7090e736945c443418682288c5c5833b16e10d0643983330682287a439ca27066a2dda430c86910ca0f94430487190e60f9c1f48870946f370451b8a2f066628ca6e0cdc106820cec5e94dc197ae0cd45ed4da5944a0cd45ba4c0b81de0492599c4390315249e1918b7a92132b2c1038a689027204c4848b7f063e2dda484c32b066e2db2409cb7d16ea0c845ca47ff90261ffa150ca2706722dda14ec29d103222941508926914322844848b77063a2dfa450cb7116f60c845c5481398162ccc0fb8ad28fff2ca45b481fb15890a763ff82a7053a22823ffc7ff0536204a2a0c5910a820b5a64ecdc108d63692601c59509c12426193833316d9137e48484de925b2d4c5ca8539173106260fc8188879b148c1e64815925a0a7c1558814925b24b414e88289793035c1e249a1888e25b2488c54507da2442497c58f07ca32744d0407f82a2055c03f80ee8f6b2f243da4697870624ba2a0c6970a812fe625a874c841f060c1074bc986f61eca466c38311992f165e2853717912f0e5e18c030a7230025eac16f0811292e0e881cb00c20692523c7b1027609843d742d38a4a09841694a4382da163c1c48ce88f831f04155877a8fcb0dec3f24a35873e0f123e3c9230f8d24a649c87cc8d2b078403f43478d2a0d1a476c81b12520a9449d480d901a)))) (q (q (ReplayFast.packedGroup 6 0x7fc0c281810306144435482250aea378c39e422d89ae06040c186a90eb507fe10a84d7053208b439c81ff041e1bb20ffc183049223940ff8205157d09260c181fd04062afa123c70909ae1d5c23e86e10ab61db425e83fb030a06040c18dc90a22089435d83850af215b42ba808b02a6335c14b87350e76091c3038740848f0b040c28181030616540b58b43165a2c4413c827b048e0924646455b8302060c354447d8e1206040c186a90e12135c6e4847d0ab60e1435e83830eb5156e20b841f034e060423f8c3088fb1c246e481a703021db41c2847d18610e1638484d7070a156c35d43858e12135c1c683850ead157662482150ab70e0435c422d830a060c147829102a615d4116451b82d61a0a26bc0a309ae08b228cca6903f22b2a27dc3891a5d130e0c1895c898310a420b8520884f16445fa41d3802205c405b81d31a71108e2ae855f0ab5107611a8296882b1e4c3c683e50f1d102622d81c5194510161e888ee87f3133446743cf887e10c456843cd970e2e3c551868715950dae01c806885eb1b8c35f80590ea50bce15288f085e305a40b381650f990bbe21d82fe81231314048401f8b2e007a108c4b50421098e50a8a10800f114c0638006849f02342eb8c36843300a42d741438c960322075c47104c6290a00fc98917a900765938ac303f62d5a008c7330dbe0044213801f0276161428c871f0e4e1c6c075870b1cf6007438e816f06f61024330865109861c3c0a1825d04ca093c36d41439cf61c74182801d02de1b7c2c2837b0812197431f86610ca20f3c0a1836b09861c3c10c83f905de1a9433584c1079a19a430a86910d5a07d4178868d125e33a427d829f0a3611c438985db0db607741378b3681d7146438f83f90dbe1c6c39382ef0432161435286c702d2190c202871d0cba19ac25f80eb0e550bbe2a3872284330bc417a85230a4a172a00ccb27158607e452f401180221ba415686c68023109c20a852105de0bd420e8219083a108c3758717082a004400c82ef05e60d9425c872d0b323424034441d8dd61c5c20e82ef05e228e438d441d882a1074240872d08f51bae36f8ca90e4d1b962c489d918ba3762350c067196d190e26286428a7f099465e451987da1a8227dc4fb0a3214fa36fc3e10d421d22341c4bd0d051b5e0a881208797085c10982af03e50af615e83cb0c26292235ac06f005a10fc0fc848b060235cc30c46a5857a0b0c00e870a8d4706d467b46a185e20bd473f463581062432300cacf165e07e453645cb8e1e348c38f45a7959e06a458a45a5887e18022b3c31d06d2395431a8d9284cf0b0415e82668ab310fc62542e59cee359a135c2610275093e0ca85a719620774120412b89422aea075c2f105e6241200ec0eb0e2e109c00f801d112e090404b8019082a0bbc20e82f50256148468a81a3045615b46848c550433046c08783c4803b0074396827100ce28f40e8401d843233bc04b822b003a05d400c841d034608be136812b05020b7210cc09702ea15b417082191a8215b46848175020a02ea10cc56d1a12025c1658019083a08942a182291b2204aa00ec175003a108c15c81f11cb20b82075c0eb0d8d051612781a281d71c5c35a8e7b01d6023c38e40eb84d6225c35a80eb084e007c120870f025705cc13680f31cbe095a075ce7b028a225c075812b0e2505161fa83fb0eb103ae122889702ca39ec00c841d0dca19a40a280eb01da086436b81a30dbd086638e8e350e4d051616085a5028a172c30487130e661a841608e7b04320b942a482a51c7e347c5f2822f0e3a04ec2c285250ab21a942b384c10d451b9616081650baa03ac076871f05e20bd41f683d88dbf006420a841d00221b94034848118a51b5e17882f50ece1be4303426b8d6a059473d8427082a108c20e82f105ea1b7c379870707f6023c36b826b0dd60b0437e8383148a197437885a501d603b430386f50df315ac1ef46f1825a1be236bc6b50dbe1c1c21384150846107437e86d71cf61bcc04781650706291433185bd0162016437846df8d6a39ec50187270106004400c80690dbe28143a28cff0ea91d16041805919fe1b9236fc6df1cfa1d12501c72d0d6a105421184b901061cac53884a70e65173e2e789a2940328245018a0098cf15246334e7f81ea0f6273ec059140932761f48c9c8ab30a942ac4e7b89ae0bc417980a306f1241626583708b7324142dc821a9cf330546124e77855620126b3cd67100939d60b9859904da0b8a5d7c20d05752b7656e8941175d39ce27784f11ce3116465c4e6f997a1fd2736c4610a6635ba318c6310bd939ae08d8d7c9cd309b4658413f8a4a04fa34ac1330d29399e1c0885e868f0fa423883469ccb0fb464b4c6782d2319a2a9c2890aa5398e1bd890e891f132c520448d891a123c2c14e519ca20b82730c4b7095e10aa72fc56b05c53976246849319dd360e2088d829cb7035c6194e47813a391a72cc56d19dd395e1cc83c49cab00bc17f4e4989263922729c20d0fd539460a5822a9c9f00bc726c431089a203a3c3cadd0a6e2b823c2c78704c21e1230bc61701c1392e2b5857909e1030606085de9c9336f40f680750455391e1ac85e89b8b315c5a14ce7812e08aa64dc169080d235e13188d6990b05b46e245f181e636aa2cecc8501bd08261048ad3040629c22a8c53319cd) (ReplayFast.packedGroup 6 0x36844b4434b806616721a2c3c918a10bb64c5899d132a264c4b98999133627e41e48390843b03146af421b864a17720dfc1bf13590806235846f0ff107fe6108c3883f727ac2d241d7806211d20dfcc79138506ce31983448327004c034417d876237520bbce17064104ae25684b1085502c603c81151649022604e80a109f901c6221896c8047008c0d3855b0179008e39886b301122fe40388089004607d40ff8367001e0a64394871502d633d4309860d0c1631c4641800f056a1b1413a8699186a1c82038c6d90e5a01c2044c6d901121cb439486e70d8a161c25385630e41022638a800f05321c9410a83890e3101c603880890e5102be0418cfc81131c940ff84bf0e32327409d407182da059436840238d66008c038838907061d0a038c0230d661d5c1bf874a804707fc095872502fa075c038816d011a164c25f86470c7e34c42fd85c10cba19ec641821d016202bc2c6894509c600fc0118489085a0d0c0d981be80e304ac0be81d70eba1c940b681ff097e33944ff819303f613840ff808906960d34175808d02ee31f42ae8c27135219740118041085a112c32a84ab188619cc2a5807105da0fc2044c34d02da02342c984bf190616e42fc8c710cca16fc33d8c9b016225142718023085a02220fdc72503ae05b4095859303fe34dc203419383ae04ac0be875d0e4a086c0ff808d097e17e410e89ff0086320c67280730b261a044a284e3085a0bac0c98d890c760d420c9c1ff097e164c34084e3085a11a424485f9043a0fd4161818502ee08040fd836d14a602f427f81930cd9086e0b685930cca101a0ebc6bf02fb1acc392816d025607fc0be84bf09c105f60be84a7094207fc046855d00ae12fc6d3846902da164c5228d2103021d342eb417d83fe12fc2c986cd02fa33ec0ff808d097e05b40be85f9043a320c25184a5094e164c1fa818108d2086c32385c1016202bc02b81b3007e075c0e686aa843707fc04684bf02fa17e410e8c8309461294253859307ea33944ff82eb0086086c0eb8c26843707fc046855c83af1824007829903fe0b0c0bb802303660e4c6b285490b6219b403881d682fb05b43328d248257086c359812b0e4a003c1fd817d055e1c420bec17d0e7d0fee685800e82571acc0ff812b0df61b4404181651a4e1da43b985bb025a173461b412b8d66003c14c818302da0fec36186cf0da604ac68643fb82da07fc1fd86f70106349c2de8663148a1daa1fdc6e702da003c14c81ff0106173c693421b84362fe4394421b801e09d415c417d83fe13141fd86c502ca1cc4007829905860aec15a871503ea09d42c58a490e42184c306860f0a8e3464305864518e219ac33c8557086a30d42f6821b089e13d40be45d7839a1b522e5c053147d16ce04187d68b5f01f424e81ee8b2b02840104575854e08522b3cd4d06ea38722afc04b06d515761c6816d19a90c262ec83088ab7107c20b848085130a2415a445d88ba38522a1c39b0a120362008c0111cc1034600880d0825f0044097409b8022026a294c0110e5d14960088c0a80ff004403f4519802230ba288c0111a71143e0088d4e89fb004466c44d780221efa26ac011122d133e0088cb28983004426a40fb802203ea077c01101dd12f60088c1a80430044010442b802210aa0eac50f073d02f605e818118a624640ea810f099d07560c08c531232043c54a40bd8302314c48c8e6b098207fc0c280bd0322075401881ad168e05fc5ce41d5830a2b4456088bf15a902f60ff81850302060c5598b1716122c1c58d803109f203146b58537097a1a140ea80bc899f2a440d68aa8898700c425ec4f91ab9125e24b874f0e960f943a34497892e0fa41f18762892f1dbc1f3875e84f315d4278416982d209e2131c41304c50b9621b856681d7149407542cd859a0b92117c173045d11f61558e38883b00c459942479a82091a048c3e301210e16098841c85eb258c4c7429f814238f213fc43f0b6509f62cc8c4c84f7133c72342798b1214a213bc42911c5098e20d8750849309746094247892e31020bec17d0bb506be1318ab3158606bc506422d8a322cb2107c0990bd107de52e81f714a1003e00784c3041d003e398820f001e0aa415686ca83af09f40eb827e841f083c37342118c72285a007c20f0dce105c212800f1a76083c25c81830ffd003e720800f04221c9400b86d90d6607fc394813b09fa1c32007c72503fe105c2128183001e12e43ff86d50e0a1ac437f858902da0e346908c7c802f06140c08e68801f10a420b8425083e09dc13c800f0daa0164377400f801e005c0348417083e091c11686dc848f092413b827900b2091c2614279801e005c0348417083e1abc116c481045909de39282490b12003c00b8069030a060c13c8277140209ec14781471a6509ee36480830d6d09e60ff8429082e109420f86b10dde02340b68389016216f43318d4907d21c0213bc1ff03060a8c0ea8a188493003c00b806905ea1c1435f81830da6020c50041d783ae064a123c6d5055a1b02108c183042108b60c08c5283ff1c2412381ff1b920e1411683830ab61af20ffc70903fe372435941ff88fa1b6438481ff0e2a150c28841ff848e029c38484d703fe09242ae81ff030a060c5a18277165909262ad8249053e1dda124c5110af2335c39b865704c21dd20ffc709048e)) (q (ReplayFast.packedGroup 6 0xb3e0de83b10f9e1cb465781bd038e0b3c3e784770046071422283fd09d724a4523826b12450ff65f3856b0a5a112c21542cf96a62a645a683af064a2d441e48e7f129506f6222846900ae05f402280490b3e0ff42ab87cf059e0ee408d838108062a6442c84e3037a21a449444038b3233e2167c55707fa05f402280490b3e111423480570f9e13ac087810b08060e0427482e3059d13ae657817d008e0f7c1fe8aa7153e0ea41ae8aa50bfe2a82201c7cf02fa0114024859f088a11a402b810f0702120422a84ef0b320b3e167840309c6131e2d38b528897131c22543df888a13ac24083a308ae0f7a1fec17d0092011c6578aa302220ebc08784eb15962dec5888b89170e0ff45a745b18276047c5c4459f821a2ce4115459d8fa21f541f287d887c71e6c3cf879d0f460c141f18bf28b271ed43dd458d9116224c1bd888c8b0f2a245808c0717fe031c64543818bfa115c240437d8702161c1be8e628b0f0e044818387120115ee24c835a880715ec1788403125205ac3bf457b8aee0b5e16784e3037a24a42bd87c703220b5a2bdc8d506fe1eb216bc58b04be184416b41bd87120dec3d587c5037a1f2a167c2cf098a15ec2bf81bd0b071e241c1885e8aff1f0c1c1891a837b097c0c881bc8af723343d444c58d2e1f22167cdf910ca1f5448f894311a224e40c884c504be0b3a2bbc5770af6257c1bf87ec8af70e243f245778fb625241c1895487fb0f241fe456f9c3207ba2b0c11f0275001e17480068aaf017c0be400789ee10d4037802b090e001a1a2caf515e22bcc57b8ab715d60c941e480c709ee35ec1a2417d80720dac23a841f08ae11540b8848302760d8c1d483bf076205f408f8d2d0cfe155c10b8557056a084c6eb82810a8d047e6d1811e8aaf04ec285854b91321ff444488930a7e20c22a4c13300410e0647d88f3070223e22a3c0b912b20364287450d82e2375c090450b917222cc45683e5115d140e09984ff8262008227cc15d01710a7640a829d07d2205a253c44509ea00e425344f589963742275ce1b08e9138e6f5837f071221b2270c8a114820d0207bc0f701b1135e0a588fc897f0b24079814e868f163c0b68059068d12ae0b88097029d06f60de85eb18b5129e7108df2894b1294253878910ca388473344a7870e0df43c78e2110d9129643388750f220dec710886e894704bc2b0448d9256124c1b24475888a120222ec4411741113e14086a6887f0144026814e8677035c2898d8e82b70cec0ad440d863a11aa205c28b029d0ffe21f8cc487fb06a442740e385960b24071803c87eb132c2f483750be50fc603c814e846310f40188d5904621a2c2f38c4e8727211409d82611091010602085ca86db010422e40b1808202c21a7c0411aed0d36020848c867f01046ca4307808233c217ec0410a150bee020850285db010434e410180820402173c0410fb90b96020850c837f010426b417b808232aa0b0c04118b1040e02081028197010406541558082160a0a7c04102c101ae51d8de480b701042e5831680830ffc020814f05ee26fc0358977005e016c65781bf02f612844be8995075a0ed418e82e505fa265c17686191b6205542f78e45131905ee0df899d02f60ed417381bf07fe0104035897700b632bc0a789bf005e0d844ca899b06da265c17d83c900de0da430c859f0c4a0c1c205834e837f01ac4c083b505ce271c0a78977128207d40fc82070782269c4e7806b12ee016c0a7802f05ee01042bb857b0882124c25c81bf13a614ec08789b085cf0ffc020806b12ee016c65789bf029e0c7419889ec82f72604035c14f006601ac063817b0c2d01ae03589d30756270a035c2e700d626b40a7817b08d50b9e0a7843b199a05ee0a78033137e01041fe83ff063a0cc46d089ed076627cc61c8d6d0c4627542e48c790c5a27a20afc4f7000d055602481c51a05053e4da83630afe15bc277817b136a05544fb814f075227d20aac3b11369053e1fa89b513f613dc4bd80411b66279c1e483bf130e031c015814f0729021609c82030109047e47c83e511e9038e48f819111a102061f2876103222472020c04104ba0e4a020c991023e05544b2833f12ee044c1a6815f02260b9c0138179127e26e402083a11a8a283c30c8623040e17244c083f101c627f40408cbe87e30e841b089bb138601bc65f434d85ee0cec19189cb07660e8449f83f113d207fc4c2433f823e055445d8965023e0cfc1b189b4867f0cfc1d88978867f0cfc1d889e2867f0ec42e285e51912009c1d0862d13bd038e07189fc82bf056c4e5411f823e271a0adc1b919ed047e0af811f067d053e063864e823f056c0a7834d023e25a21a6c2f7063e0d320a1c1430b850db64cc83ad12f9057e0af833e837f0ff44e9840d09f213dc0df433f87fa23d447c83e50275047e1df811e82bf0d0c196833f139624fc4f3415582b6053c1b6815f02b6053c0aa8983089e0ed44eb41ab804e06ac275446b887633121c9c15b029e0e4c652444f82b6053c1f0812483ff031c0ff444b895a13ba206c9b518be274a203c27105750d361a689cb127e25ac19c89dc869b0cdc1a643fb840e0be21fac3bd1369032619680c887e325c44f2832313e50e4e1da812487230edc090436d81b604721a8c1c5196903261e483451af203221a6c40d07fa0ffc4f089dd0686) (q (ReplayFast.packedGroup 6 0x5d62e1836303ea375c2e1817112b2161c255830d02ea12b46e183fd19c2024c0b88cf300c6017c6eb89591c96346c2cc8d090806132408786010c82125c28784cf0a86098c13b45cd99a629422e5cb7b16e20c7c5c441a995962c440d48b4e82eb07d42e18dd707fa32040ba830d09d212ec27380b71ce6172c2b9840318fe158430045cb8b8612ec274816309f11726198832516d9170665d85c08b87170c276431b8ff21fc413087f280a7014c07a831a8b8b00d422681ad01b5140e02f8503056d122e03d835a80e7122c039836912c21772077c5c50001032e0778021019604822e2cce3094d170e0fa85a7182212ec2e08c810575170670c85f319c116f65ad833914390246427884510862144048884c881725d44e68207131d03fe16480ff081630f21c9c3930276099446b45bb958a2d9c0dc8a1c83ab07541e2413180f207c40f78131099a026a0fec4ab0be507de4ae81f7040607f455e45b98b72080c568833d159d16e6537833d14d916d65ca833316e9161e0fa8d1d0b0d169e1048ac514c2081c5b4459f97122b3c5ba8b7d063a33da2c3c9a51a0a25d22b7c0331521155e19e8b768a73095c29c856b0af2305a21cc4391415153e07e81570bd114e61a282568a6305cc5f44529868a344a27cc2e719710d46172835087370e6c28a44eb87320f6226ac42b0472143a24fc2fb05fa0f1224dce5b18790f8e22c8e1a82c30b1c0aa816107c5126624f812e890f153c14b430d8fd60c3468e8093029d12165d6853917dd07b624d81ec88eb111c6c184b8850f0bec64341ed850e07b222ac3550bd109e62b4827888a72a2c29c8a8c8897010418c443f887e067221ac04106291076430885b10d639bc43243fd83ea0aea1f1c54f08550f7e69a852f08550dee2c2856286db29f429b8a7e86a30bf406c434d86da0c5a1a2c5310a5a10aa194c49902a9089e72482268647124c215430d850a01e46de417982f20c34518831d145d0c36194833517a1029603a80a485d716bc1b242d785ae0bac5f1853b17bd0bae29c853d17c10ba6041881885af2ea45d3853717490516231814484a3063c01e82e504a20d34215426b92520dec3e5426790ba0a9c15487fa843711041a8417997b228cc1918bd28203070468740db8862203a061c7eb016301d405840c1871223aa054c117020e053a037c0cf0041011e02289148003011c054872d00010016442826b11110006080844b0002001402383630152019c0118477195e11141fe80c109de15e403740c18ad601be060806e8087010c0bc406f87520ec41ae806f1cca036a060c2bb0412030c5b040a986c6112c0808caf018202a40dec9091719061e63f850a82fb37fc23d4163829a13e209ec4770255011e1b18557008d02a61ae806e808f00140be8013089601142cf856f195e011c1ef8001015230445bd8b111bea2b2a054c00502fa004c22580450b3e15bc657804707be02a460880db808606f2054c0c100721114225800104ba05f400983e3080602a2061c7cf04ba38dc05440c18f9e0c342ab40a989d6291c1c484850afe09842624005995e0ea41d88e7f01b60404225800106c60bac1de83a907620d7418682170532069c0fa8caf02c6019c39685770fa600141a28acd0bfe2b22002c3f70062061c2f285e3191216d4301862d0182038406f8267000a030c1788cdf0cb2174c2ea813d0152021a0b1c21b17062b3c3478b9681b70bac0be82e90002097401c817d0026112c1b1874d05d60ec423a84570a5201142cf8455008e005408080db08d2015c33f8511024215dc0b182d687c7008c07d825906120f262b5857909dd0bae1ae836303ea112c0808caf00df0ef41d483b1079200ac2c38e0d068a2bfc55c8aed15f20bac037430981e60c221e6c14b09a90f2652b8a890d0e2a0a186c0670f9d0c2612c845708f50ba602f87ce8437299c5348a6d14d617fc532415f818a2d12000c001038e04540af817d002a004c22283630902120c22a84ef0ae205ec10d8134859f2d945368b99172e30fc5c8421b84260a1410b415f995e00040e3817d008e0f7c22580450b3e004c08080db0ade057c08d83bd06c60ea460881bd079a010e10d80431155086e6ef837f116d06f61f181799b8e1e8a0afc001038e155a000ccaf0002069c0be804707be0ec42b08b5280030d740004043870622ba003c43d189d0006167844b020232bc1b183a90762001c0008bb115ae29dc3478bb48003000456c8b1d17762ee421e81bc80030ba41b48001090e10d40af8a5514b629f453d81790086114c19284f70611000656f8bcb179a2c8c21e84f70792010c22980010619057e1b48d930c7a18dc2f38627083a2ad410d8ada800f2c7c5db8a7917662f1c0038bc080df01bc243843502bd0b3e1ae82ce8897116c0e28474859f0b3c5a743959a7e2d5a167c101077a0d8c5708bcf15022efc0188439040e178433b41bd89ee0f24192800118a104060de806702010006317862b0bce19340004101837a071c0d38caf02022b2c5a78b7b15460ee41e183af17122e3c5c3853b087a0f2427b851d0d0a1a2c32585e700030e54000818a82030b3c1d88445037a071401187cf08ee0ff43968485038e32bc2d3844b0856151408045a78ad631fc080c3bf0b4d01de03d80770201169e5538a9907ca0fa449882611239) (ReplayFast.packedGroup 6 0x33e0918483035e116c2f88125029605cc65c864f0ab638641e486650a72033c31b850b030e092c074856700aa178446e4665890606bc22d8cb9079217c40928173196a11143278c150fd2061c43883948cc716e444446378b4e18dc158464f8c9e2d4a330c3770142340a32ecacb144606d45a74259868a0962230cd810626256c23082588acb219c3c488650aca21aa32cc7d50106208232bc3bf06c919562228cac8ca30da44a1436d86da2a02327ca25036a2b3a326c0b50f6519266198c1507ae0f642318daa863f0ce418f8a2a89ff020c4d1429181a609020f3c2910526079c27f45ff884217fa0ebc53703ad191e54b8aaf035a2a4a322c249027503562078cca817b02f436c40d381a603520b4c84702d22142321c283056918fe41b88b308da22c2315c2130c56085a31ec229193118ee09d863b109611b447d463b88e2384231ccac9159a25bc560463798220a042d345b5958a0be45ad45578aae16d2305c60b08e512562d782af1afd0bee26c82fa8653125419446358f06214c1c688508c1307d430445ed8bda00cc0178a4c8c6710641e5416990ae05a43f7462f835a2c6a316cd7d107e2a12315c1dd0569155e315855716e118ae1988627866e2e2a312c2ad054e23c230ac0cf1791139625d82408987308c261430789ca0c1a01ac0350c29186e73c8d06891b1064208848c8c2f372c51a4615805a00c452744c3898625041808ad51b0e2b02301c33d0c0518466f88ad28c1b143c4ed460b988e36da304c5af1821180e1928b7e8bff104c25c45b38b662dda100c201105611c43fb4249849224b45aa853716b107e656a8b3514e62de40fc8a0e8bf72fac5078afa8bf314641bb45ed94c600ac54e420394de2b441018b668bd72b145078b5a8bc301f401045b3961e06b456342299a2201244a880970451152e5678a6d04062d92260c2a70b650d1e1c48346827b152c09e42638842098a127c24f0981129e253800089570b2c255412b8256152e2a58022849f3724011416582ca093a160c2a70c69081e160869e83d7081c0f545338a6636722eecda510e5176e5a58a0f1585075e22681d68bb31624454448d884212322ebc00d05d9170642c801d0bae20da261cb7916822b1c2618a9c86b717045a742ab86b60d920c9c00b0325095648988eb0556202a07dc25704aa03ea0f9c21303e612ee1098281042d0f7e1968baa816b12ec05a41e585fa0f6a0b7c1e50425035606a814e816b02dc0b780ef016a0f7c10985cb86ca387c6d745c981ea31fc2be83068b872d541998b4a8b1b0cdc5a342f385e6237a25ec4bd07b50a7614e8c9681030fa4040419191a60644490454b97f202d226ac8130db90f7e25a80b482eb202447482ab11fd05be15f80b482ab22cc4528261113902d605a84d500ce376c6648093012a13f426b414587be055205ac0b509aa070405b40b5816a05d43968145106102d60b8825d02ea152c26a81c704de02d4234813b1126222c444816f110a16346b8454b89aa019c0e644d5828a05d441842a59132152c4444169854a05a214bc4d5030a0a5a24cc499114d05160a280b6898f22bc00f88a4864f133422f429d8ae60f7a0a2c145053a0f846638175034e0c9a14ec4c701e605140d3829d1a220604031805f02e2170c6758097095601e406545c3834e0a740b88063098e03cc0a281210302343c20784190a52033c2878959097d131e0d3829d02e2017c2e18145198e05d40d1825f098e118c083818716a505160ba829d020a131c73a805f034e05140b885c3030e0c9a2e1ccf31c39131e0d38d1100c6017c0d1819d083233ac09884aa853b069c0ba8cbb053a03bc26385790992132c24785c9198e17f42e1831d0bad17260ba811b0c820c74285850396ea283c56744c78a06131c2e1c29d1c3e331c65d81750b92175c12f85c30351172608381a7053a0e0412c84410791170e0d385c2898f140c263829d00be387c2fb81a71c32156c0ba850b030e15ac60b812e8a0705d408d829d034e05c402f8cf30bee03bc18e888a853b05d414e85790992132c48c86410a1639aa14ec9190a06346c14e45038ae213c214ec11b02ea35f428585c9023635f4082806300be05c420f852f07b60e642878021029e04cc281829d124917260b88175023635f42858cf31c96190218ec5cb0b922df418e8b748baf22744408e331149175654881ad152903de1d083b501ed174e56285cf92822d6a2e1c0ef195e17065a5831d169916e6132813a8b13200c15588c68a970aac3fe4543803e230224cc80111850b462c882d0871f15cc24c43278a9604ea0c3c3e1030d097e50988a904be227a10dc3e107ca092c41d41fd96522d845868b5d00e62d7a0bac0b70b8605d40fb84bb03ea086c19385c302ea07dc24985871a7607d433e8dd712b2380c0fe85b8864f170c0ba81f7097607d4193821b84361702193c1750b862d8426d80a716ce150c5ae8589064e2b14239861b0c920e3c1b4836116bd150e0ba8b6703ea07dc2e1849312b2375c5b0858709b6029c2a1833d16ca07f60fe80a88a872d9c5b08ac50a8616261b18b5a8a8711cc2e2861b161a19246cb8e1c89d7201c1548810892f375c2a344678b12336a1fec343144105d60ba80b680d701ac6a1430d87c231ac4304307860e386c21542778a5e119a07cc0f909d5))))) (q (q (q (ReplayFast.packedGroup 6 0x46c08a8105021e058c0fa80d3041a062408684b7041a07e401182b5058e0a0c176814f001a37b41e282630022315a0fcc263049d04360248069001a04320c4c81303f104366c7841b1b21034e11c80ab0236058c0fa80d3102607d40ba81de81a7046c0878049021a034c034841b0311077e49285b481a7046c08780491b22204c21a409b80be018c688819d0442087c06981df013508e613880ab00ce02ac0b18e170156008c21f8447034e07d4030806512da321c332820d056a08e42a48486887f02ac0b1825d02ee02ac0fa810f023609bc2fd843484ff149c13f8ae9085e2b9a17ccb7705f22b420b1c0ab0236058a1c5c38b0f7a0e24487438b87160e1c3dd43158a0e02ac08781f5087e16cc1e7831512823334566443f83ea126221ac4350a05058e055843f020a045425b84af19c225640b1809905f60dbc267839903a51156010858308a910fe055804b087e321c06a8545063110fe1f881f5015612bc25b810f1bde140c21a843f1bfa00341e286170f9e0c3c279443f84de17ea1f8c55707e110d621a813b0a6e2de45078ad4886b2ddc5548b9d08d62d1a0fcc5030bda07e426185370cd10fc65c4862716e10bee622843485b30bec6434225834235d2055c0ab044a0b6218aca9112822a7216cc341015508962208e06834321540d0409f8eca027c05183148343089470e840f1b5904be0978c7e8157068469480aa8313003451a40ab8156120c0d040ab83420b640fa81a10386062410682b504ea069c1b08c230cda196432780ab15662b1c2d58a0c85b3110406a847a8313069c0fa866481570be405581888343068463281a104e209b426f82d9041a0b1433987cf0b2a21546298d4d087e117c1f846738342137c1578299094223fc47c880918ce238226fc1a118ca068425087b31c8223e447d863b09bd19b659582f9157919ae63b822a8cd32b445078b76815702ac50f466582ea16d22f5c1750bd5198e0e6826f1ae90d161a280e48ab723fc47488f9197a20220d0c0b70ab502861b9837101420682112c8551c3a093c70082248cb3294417c8a628c9f2b2c5b88a69165a1ad45c0455b84ba156a2fdc9a118ae0f122f8cacb171606e451142f38c760bca28dc8f30f6623a428d88fa85e72b945078bd6859b0b3417988048b2b1e24433838d10c900460088595073d170631d85a98ac230022cac30f0fc1160e04e85948acb01341bb42778a3209da072c0e504e509de18782768ab723e447d87b311d20e3434d454b8f660e3447c452784fe10f42198bf08a4b30cc13944cf81ea0f6c0a2c56b0ae615e40a244c5847a13641a744998c6a21842fd43358ae615e42be81448637198c41841cf9aa617f20ddc8210706207a06dc0db066a0d0206dc335057e0cd405a802309da12c425683e5066a036c19a81cf0a6202d426d81bb063629645318a6f0b8a2942174c2e909310c6e0d7855b01060c6a244c53b0a7a2a3a174c2e912760ab440d42e985520a9c41440af82da02ba10ac2e9042a1962078c0f1106d11be42d886b10ca1e2441b86e510bd118609d88eb04c2236a1fdcb5716962b0c1fd8a5e808301040a7805b013a0082226ca6116c202ac50e43e5868a17f219ac531066a17f4296845702560f2219ac1c907260cd45618b4b143636a4585425584aa0e241f243f182a60dda03ac07507e1107609d88d904c223a2169c16b05a5105626784ee818303043d842e985d21f221c0c83d003e20d20adca2315962e2c0ad8b70866b2d2c19a8a1a81b72c8426d838101b50f963e087b0866b0cd45a743df906e20f41c4878087032d2c5858e4f16a9036e06d8a7e863f1e6400f87a2861b131449941ed89c607b206dca0714ea00a452d844d01b50bae41882eb10ad036e53f80db14e90bae15687ee83cb0f8c215812f03c90b9e2228cb4853b0c7c1ef8a2884cf32d41c0404f809e38b212fcbbd0a6e2efa0d7c25f173d068e23788c481e31e2404187f4819f3874230401d803a033c418401d81e2007406782bb04ce068c16b813a834703c409182bb001e068c00e80cf1b06111c4d08c87078614a42a288bd07261072078c0cf106206bc29881a31bfe354414c8173024a03c4636801d019e0c342b28319065d092e0f484fc8347068c00e85e1019e33244188d3d10ee1fe443c87930a4e21ea10dc1730a4907b62c1886483470074276410d81ea1f8470d81a2803b120c08685e1019e02d446e801d0496193c4308600803b02d42f880cf003a0e4c20a401d803a139c274844101ea31ac1f1814d016a008c09581eb895a0a7200ec483021a178406784db11ba0074608883d1082086c5978b97159e07ac536401d8be2043406781ed003907ae24481ea803b007441e8841106a20cc41d826107ca2d4a00ec393003907b608685e111ba16a42f880f507c6170424084450bb904360868482835f1784664410d8bc2033c05a81af088232e468e84e9196a115c22c82e7021a31fc0f688610a96193a0d7c0cf035e0bac4308d2d10610bae05a85f1019e30f431b883d108220dc3c083e908a106be2f080b5035e03d41f18481088a0f241ee8c15021a0baa20acb531436297c5a780ab082906be2f880cf035e193e41e884110761e041f28450853b0bf414e45f182e638c22f0c14b19b9156e3c28792819f033c03545398b7223a20d7c3930729) (ReplayFast.packedGroup 6 0xdf457e8b3b150e2f6c557806d0109018e241863b15b9017e5548b7714de2e6c5c980dd16cd005e05b806700be01e402e8171016a005c05c8ce102ae024c04c8063024213f420f8181082e0dbc23f891909a9018e04c809702ae1284033806302e202d41f083ed0906024405e81850a1e08d41918168817b094c12b8463199d024605a8483041a08a404840b9816e005c03c80b919c2017c0b88157012604843a684fc8173005c05b806712b201e40b88107095602e425f8093017a34242b585fd0c66333a05ec0b700c625640b880b9097e005c3a6850f12b202dc03182af01ed02e64ac80b7020e12ac00b805d017202ee073836481730fb402e8ce102ba024c04c80a9816a0d94155859b0832108429a8328802f005c15d80b700c6017c03c81711a1202e46eb85690126048427e82b90306107c21284170505005e15d82c5016e019c031805f00ae256403c805d02e202d405383e107da041c05482fb090612ac62280931a1215ac2b4856d002e067405d87eb1232129411680b30179005e04980170bfa143c6cc8385057102ee088819d09060d941d983a11232182405d408181020642073c495042502f64178839106e345c31840b3992218fc6e681a280f3017405a80790022084c02e85ca80f302f405980b7016a01e4694826d023601740b88cc308ea03546c185690ada169c2d08ce712b202e44f78de70be6204c14a8d5703bd02f603c82db016602d4162805d02e202e464089ef01260b646c182aa816701e405b80b51a52019c05e8079016e043c02e811b016a34a403380630c1a27bc72b863b06fa16a203cc0b700ce02d424182bb016e0414087811b04ba01740b880b501660b2403c8959188a0fc423a85a718dd01e6164800f00ce017405a83c504fe01e463c863b0ac22ac45ef8a8b17462c0c0628c72816704cc05b405d816a02cc033830700ba05c41d8833501ce0ebc05c81d3013206040928919068a39fc4304091923202421a2c63b06fa300219ac3b100ba1432191c37d036d0c5644a8893070e222a092cda1046614bc73240b382e20174059812507720472175c58905520a9c416405d80ba043c05b416788722b4c2168ad08287289c1968b7e80bb017408d80b6827f21f44428893027e222a05dcc911a2e0c52048c091109501760b8805d19da02ea02ec16704da050c05a8067060e0ea4031805f077a0d8c640819d001e330c30685a7042e15ac00d850b00ba35f4175405d8a1601720b3c067075214940a1825d06c6085c0b880b90b4e022c0b3431597f62fdc556868715dd06863238afd17fa30120a1c0b500ce0c1c1d4805f020a05c40d083c71cca30cc73f856b0ae615f41a68c451bd218ec5c98ad1168e050c5544307888a0c1a0d0c1a1062a019c05e43158752018c0b884968343018c0d0826d055f06140b882b50c8608d428784be8343019c02f810502e202d46f484ab033a04cc16282db188a13141578281016a029c1b18c110a1618b2099c06704e501e6033806302e20e643f0850f0a2219c40998079034214ca183cba1094d050e06381430bbd03660ab80d90b050b1e163877885e70f3c563843316ed0b866fb8ad08037006c1cc84bc832b065461242df8c4a13aa0b3c891111e226416a87fd02ce222216ac8891b76224a163c7970f421e8c3cf82070f490b0e1568466843f087c1f241b797162b2c0db8b4e84a312d4008421f84a214a2052c21f014901765f08bdd15c61a1c55540038b5a000c02e42bd849e244214bc58b05a90a462c3840a80f701ec2bd406f830a01ba144c18306450a0e0a9829682cb0b0c0b242638af20e3a061cd1d018509460c2825082ef05dc51c416782ce0af212fc2df05ba15b46aa401f90fe007c441410182022e2212acdb50521093e2b5833484772f0c5e2853b0a7a301211cc48517d9088612f8bba83f305742c085e883cf17a41b984d30631075e1c5854b11f506ae024836a831309540ba417f8386070413783750cc605fa050c3751a9a02820bfc37106e60134650416382fe2d0a086cb8f14462b2c588843d035504065518b8f15962e2c0eb8b1081a70d8c00840c981120dda055cb5d161a2d8c59f80c91439026e5b3853716d500460558d470156043c082811501a6018c00889a1190e10a42838546802302ac08d8163102602ac11c80d3002209b4162811b022a0414087816303ea026c10682db055e18f421a8de9047a0d3c62284d88137017c03181f5001e31ec2b5856918fe0404114809b033a079c6ab82f281a708e4055801104da0b1408d810502c6008c06982db021a111c6c18c8701aa0c1c2d0881306290436055811b02c6204c0558239022a0044162826d01a60abc086811b021e07d421a410d9bd2175c11d40d3815608e40b1811b00220454170856b18fe09b406988130203212c2b08d7c81a701240ce8d070f9e1702008c0ab04720044086818901a6111c4b68273190e14b407240d3841a04140c0822901a604020c4c0ab0236058c0fa88130bd50436008844704720434257896d0046111c0a7c34504e504360a7810d015600440c4810181aa04020c4c20d0532128442a851a829f02ac08d8163102504360fa85ea802302ac08d8163102602ac08d8011021e07d438c84350c2a074a069c20d012e397425588550512122c15a83850d2a1442008c2390156)) (q (ReplayFast.packedGroup 6 0x2843e7400d802a003403440038062001c6af80030bc902962f280310b8d006e006801a809b01340524095896602520a5c1f50c6d013e22c804e827b13c401d84ee826323e4479837d0706193205dc07503dd01e603c832e80bb0174276872d00ba166427784c9189a15340988481088a02ea098c05d0e5a166409e8131189a022a09ec13b1cea221405a87950e5a20c444580eb112504c671d8599016a008c222841480bb12d4396813102760124201859900ba39cc25080b5027a0d8c493413d91fe1ecc404888b06f623da098cd1b00bb139c0988e750e5a0c9c265859909b604f45888b8b15960d8c02e85c516e104f605a81ec826339d43968327099613242bc85310262100c6be86410ac104c62cc8e750e5a314c19384f081db0f4c04f40dd859a174a054ce0903a1022e304836480bf017c2c785911265017e4a98597126900b626985e906e20c3c22c820f06ea106c207836701ba04f402f811b021e055c04581a7005a142c0fb85a3057500b63008a6d172a2e0c5678b2f005a285c61d8dbe8117046c087855f0152148451a405f86ea037409e84d30bd2055c0458371061e1164232820f039610642078465083e09642af83651bfe136c09d805f01da08b2096c7b301062022076c3f701da052c46c88f51012081c47b40ed9192236c48581311016241c489812d01da05920a5c3890f6e1ebc3dc82070ef5017e44982c711160e2402f40dd89a617a40ab814b02a60dc4187845908ca083c0fc841f0836106420781f502f209640b082ed0abe02a401b812101ba346c1d9839f0c7604ec0eb8afd0342156411c40dd88b211940fa8919072603720bcc4d306e20c3c08d820f08b2034c276817881a712d4069417983ae16c20b0c46508b2072a09ec4d3083216bc2f985e8826f0124653405d89e2132c270403b80920ed41b1803b027a0d8427384e9016a008c02e85e903f2054c0ab83510b05017625a80b500ba161c02189bc80bb02d402484e909ce12d409e8137095a0d841b1844105ca004c23b80b50046181c030805d0a5605840f8810b056607dc226879480bb01840278085057605e402e4137834e0d841b184a10bee0f841d983a1030a1f4c02182910bda308c172818b158e2a745b78b6d14c62de45b988ed06d2147c1f78967010604dc16187de831707ec5648a9115aa1034560418596e207ec56541838b260dfc1c489008077019401d403f8882099a00bcb0d143a00fc50e8b6916b6005c21b821882fb15545ab416d87b614942b58cc2828b05640a68d688263243c05a87ba825f11040be410b821623c444c829b11cd042e44382a30552237a05ec0a9047d02ae04f8d0681030d243494049896a0d8c273804908ee042c1b0804f009202f40e387e909ce13a40408477088204bc14482e505fa070c0d3859f04e238145d780aa825f042c02480bd038e11dc27380b506c20d8c02787e902da142c20381f68217012404084e909ce110405a802303d604f205ec4b506c2012404084e909ce110405a8023027a12b417e80bd028a060c1eb40bd89ce01241b080bd08ee013c1b1831d0e5a021415d841d169102f6024847709d2139c22080b5004602f4256821e817b09bc024c4b5009101ee0a581570241012605e808109d2139c22080b5004612b4071812f015201240c2803702e20c72024c0b5025e064c0548081095a038c27380230316043c01b810b09fa06fc29881711be6381415d8049026201ec0fe418b816a04bc0548081095a038c05e84e909ce11040118185893e04ac22c85c9050e0752097ce3b0256116c05a8023095a02f473887e90102038c2b98441030a061c097812b08b602d425088610b3a062c4a9894d12aa16142b18820831731a405a84a108020e0c1b08905103e1f4c2b18948830b11446e0878882db1144300879a81c713a427c40bd896a02d40b68e7101c6114417b844108d2007412e8185196a37041af87890f1a1e3c3c9890509c6163c05e878a830b02d473884410046386409740e3816a110401184ad1ce204bc2b04081937a061427489c5007a056416482cb09ce32e473983e3136e2184192808101c5061625a813d02b2271414883970a15060e22c804f0a9e07920c0c33919ed009e21e8027036a062a064c023019105c60078dfc82db157c25341699b1a30b406f4035806a0c020aac7951116016441841438f0e14f429d8b04827f05b460c4133810a0b5a07bcc250a0900d601a856e81cf084c10b81e1056903765a585591585002e009800b00d3003c03440d996ea250456740bd87ce148c18281b2817335d42b281a4816722c43cd838d115d02a6006801500d1029e0a980d881330ec41b2409785d624f4156881c812b1124008409389ba22c2048c543115101e60a1832b07f9019e10087f5104a11b4411406382aa131a02fc13b027e20c202eca9b158a2d6c1ff8b3e802f16f45b2400f80ba05c405a8079002e003c67081570126025404b809909fa32dc35081210a220fb46d08063017a31e411a805f19261fac0fb89a100cd017e10b84831142017c2d3863e80c702d4670815700f2005c0078095012613f43508171024232dc04c83ed1b4238ac04b815d00ba254404880a703ea0e4c03140a789061fac0fb88a1123202cc17c40919c5602a2042c2df0549019e05a8483014e09fc09d863b00c6) (q (ReplayFast.packedGroup 6 0x24ac24e8074800b0ec4002407583e61452002c479076601940308117020e00ec002821300ea02d401180211bf60f240e2847701ce30941098365091a24ac0f9839a81cf045c083803b000a084c03a848d0555001601d83c9038a2f9c002408b969607ec561400588d200ec1f081c701ce001414c872d016a04ec04588890f2a0b4c442408b876200ec0e280b50202309404540058e5a02d42d3813b11121e5400288990a8205f45a440e7876203ea028c05108f2318c01d81a701ce0efc1fd40e78206014401d80b50046017420e888b032e039c27e410380a211e4631803b016a008c0fa83950b4e304402e814b083a0ac429481970495014623b8479038a02d4011805109fa040c1df87e8820702d401188ef1c3a09ec15e4051838a11e4631805100aa040c5a9829d075e0f642b04103816a065c0e2805d08c2291c22883e9027504060c1813081f7069c0c240eb92822d2a071c43b0601037e0dd877c80df01bc07d40d7808602d438140af85e208542ba89370f922914057865f0282232a048c9550faa208449988af0b1613040a082c0811b0aa40334063866e10c417f40598076035a00fc1af00c60c7c1c0801f012201640468427113603ac4534077845a366c0de402d805a35bc482403d807a01da03ac03d00e9035e01e80e2808300f402040cb807a032a063c03d089502f601e828680b700f402d40b3807a0cfa058c03d05d9024e01e8670810f00f41724073807a05ea036c03d0205019e033826b0619019e1868389125100d62d385d28057166409e4011806a00440158ad1183e019c4a085b280cf004401a802b183e069c6298919023635f401c817100ce30c4007860309da02ca033c02b006a084a015c03500222cc458b81a718a6246408d8d7d00562ddc01c817116fe30c4192807306be2e12015c01115a200d41708940802304ec6298057034e246408d8d7d02ba00d42e680930b660bcc015800f004614dc06b844712da360c0a7805d002100ae19b802b05fe187433a861f0ca6188c2db86190bde019c0368c110c2207642548087011a11b42ae83ea81270d8c01a82130c2230446298919023635f461884ed067a024a033cb07035a2af201ac03d02ba17340158c531232046c6be803501ae02c403380c701be394c10681011b7a09d405e81270b1a16ca06fcc531232046c6be815d006a035c6b18ad1173628b45a340d795aa18bc5ce40c78b9a05744928139018e085c2d387fc818f02f42e6815d124a04e401a8c531232046c6be85b304fe0d2c06f833718562e7456882030bc6199a05ec1a718a6246408d8d7d001e00e40b8836b06be30c402386030261019e2e6815d034e314c48c811b1afa019c4928139017a00f400780b1022a008c06b86a7051605ec0108039028a202205ec105023605b42b04067807a314c48c80b1089e0a04033820d1b79019e0ae85cd005600d46298919023635f40b380bd00ce2e745c98c610d0d019e0d68b1b00ce2c4a05ecad115aa2b34033c537198100d6063803d017a00d44928c53123202c40ae80670fd6173409c82090ff9019e01a821715a200d4492815d034e173409c84b500cd031e01e80c7017a00d44928c53123202c40d6812503ea08143f58b9a824b00d449283bd02ba16cc0b481390b99031e01e80bd006a24946298919016205745598b17006210cc096818d0bca322409280c707562c4a096c1f5040a1fac58c412582ba177c5594081859a020404240bd806a24940ae81a7123206c41de85b305e604b42078447017a04ec092827301ca15442b985791aa619ac115817702a6228c14980c5101a11b45a340bd825a104c20781a718a6246401a8925001e06c40af826d0179057e1de8105022a046c139815f075605b43358177059a0774702415f807a088c12a412d92da24640d3800f004604946c1814e824b3094007805d032100d662981b1006a30940924035807a057409685cd005608340fa8919034e314c058811b1afa041408783bd075616cc1798d83079607cc139803502ca1864311864b0bce063431c412d807a246462980b1025a360c0f7412d98a630940d88125877a0eac0928177020204b40ae83bd075616cc1798ccd02be228a0c8c7cf186104b648c8509050208f413682b4820317346128c531232046c087812d032208340804191834e314c00787b302ba2464082811509a2222c1238e4906d6020c0b3834b0b6504b600781dd025a222a080c101031f13b41be415d98a6246408785d51551056602e8272829b132c6838660817700f405d404f8996013c48241458682046c1f84011802211d2040c1dd051e054c040411d887a000a01ec03d13a20ef44cf40a5838e03ba01ec1451382090c01e80a5029a271408e89af031e15f4162811b039a03920a2c03d131e02944e481ad028a35844bf40a5931e05144bf843d014905364c7814512fe10f40a689c9014b056400380a51382090c10e89aa82b3267c0d380ef05e905364c7814512fe00c401e81ad0cb6178c052866f138235ac12189aa828b0efc4cf411d933e09740c889c9029a03bc0a2811c829b267c222803d031e16040ae85710392000409e81da823b09744cf8159029a03bc08e4191933e06741e18190833b064412e899f02b205341c841919b0a27420c5c06100ca00820bcc24f09790596736825a82c3) (ReplayFast.packedGroup 6 0x11240d584af07ca0e4a044c4b5001e022403880770606003c29c813b0b721ec41a388ea8113120c0448077114214e2044c00f00e101de1b1811b03ea03ac56140718c6a001a034c2650031018e15380830415014e5338a6f00a6299202dc7cf0029012e31a83f303d9011e04282bb002a011c0008363031d011e1ae83630762195c54d83bd0752169c10b8029181e13b4167809b118900a601c8047005201a201bc0470067009403f85e903ce0e5c28c403186be03240004027812e38141f482e88013012c004401781ea005c1ee4025811201ea00ac027171e0ef45658033004e2e3c2218025002a2dc45518031019a0c72019c02507e200545b88aa3159600cc1ff8b42806700540988acb16e200945c48aa300662e2c03186230bce00dc0138b8f0a12016c008865a80b707040068d8e806f056c0128015154617745b88027171e2b2c018c3ff00e22d0a013c01515460094565843d004e2dc4018803700b6177403b8c6880b700dc018802716e22b2c21e80151546009402d83f1002201de2358ccd16860cec5c3405b806e069c0138b71002a2a8c02d8def08d62d0c0fa800f032601dc33e405b806e069c0138b711596009418e8459128204dc0de4037804e0612018c027030a2d3c5658025171214ec0138b7101c2288c09881a9081209144d986230c0a16e41344027804a2e240138031014a358c5c54031804e2b2c21e8015154600c40128b890a2e2d3c322853b01de11141188cc1000a0714184812c804f00540128123004a2e2400a8aa31596288c0138b8b088a145c01b810d065a016a01bc025171200545518acb004e2e2c018845b038619540248037048a09340b14037833e09f413940278686000a00ac015004e00945c48b8b1ac62e3a013c3c315960054013802507e233dc5b840278be2043c0db4015875a2e1c5658025171203145a783c1171e13dc21e853b004e147451186890d1600dc00780150c42179c5b884730b4a0c740d38dfc81c30ce435140c5821e288c5658025171203140d38181077e2dc2062c3bf075a2e1c1e08b8f09ee043c5118acb004a2e245b885dd030237846348649023d02fe22c810a804f10f429d8d5b004d016e0668b7a802b003c0778001002a00a600280c8804b00a41d180fb000f001c55183a70051001e0148121144600940038c2b01c203145a18513017e038c565802902420e8c02d40e387a20e7a02dcb71124e33dc62b8c69049a1972003c029000e0e945c740079596187c2f181211446009401480070be231a41738b7105de10144934029824200a45c783b702b600a45c783bb076e2a8c02d8126805304840148acb01c60ee45518007034e17c41738c6881c700a428b80e3024a2a8a071c12114462b2c013813280530ec42f286210242288c5b8802901c504ce0898b4e8243046c1d88b7102420bdc098c1b7030904b66e28b86824f0484493812508862dc40938aca824b04945c3412799ee069c65a8c68819b11640664125971e07fc5b8412196e2046c56581850352116c08581bd128100f601e84fc822b00440b085f0821711040664103928e255a07ec445019903e620c84110199039e3ec87db0faa1f2429f877c812f025c2ec40dd826604ea06cc44103a103463d38798819b1204002847a819311143b88d0108f5026627a8370802b0ee40118445000200f41a98dcf002a389c0644075969e0cc42ed406d801e008a02dc4591c52001464f4053819a0da41088628809f089c14680e4808b135c1dc80da8083067c008403b800a13b201ac1470dad000e21781b90005008600281cc8037124c11781f0802f003c01180f518d6325c090804b03260342004c04506f1001600281a70012005c5ba81fb159d005e00b801b00420d747114021800a002405a81011711006e0048005008233b200bc005016a008c0e38001002e0082004c477003600d41898009000a014c01d83c907520f6a01ac0090036005c002847908ee00d41ae804e806b02d401182bd053e09ec1a984fd19da388a00bc477000a00ec05a80231ade00040308065091e005c22a402189961f9c1e683768037001401d8561079231fa004c72d08f211dc002803b0ac200240308065016a008c6ee82bd002e00841ab816f00360c5c63f826303d20adc0858034803702d40118454802f02d401180f9003608cc2b58c2880131584396847908ee001401d81a70012303409181c3192a02d401182bd1b06005c1e281f518ae0c2c15a80dc802f0aec042801680a30ad425d82ba801300242b08041800a00ec69683bf01b1005601b84a302f2012c0684009813201d400480130bee02747114009875a01d423b803b000a026402d83db0ad630a418b8015001201446578de708f202d4011824f04c607240d38041028e01b2020c0b50046010409a81e3050a34cc04283bf002d016e0a8814902ae388c02d409988f211dc05a802300ea0af404c801306b217da04cc477016a008c01d800509fa0c441d683c901f901d600283ad1cfd001601d83b1076a00141f081a700ea249c04c80e7099630a41bb859909ae09742ad40e7816a06146d782131822010a03ac47700760ec46fd83c907660e8400283e108f2039c2658c290b320fb4027850111de19ac00980db04ba040c03a8212820716bc60882d481cf11dc1f68312810f021c27240758b5e)))) (q (q (ReplayFast.packedGroup 6 0x7600d80031c3a072a00dc013003a006c0098007000a00d200ec3ed11dd006e00e80050035007605f8013000600746a680db07720d7c26b8e22803b004c00180ed013e30941ea830f182a095c15f8c09046e04aa009c4b5006601240018e37002603742a28c868027000c25a8013003a36841b0802c803302340214013802623bc0174013800600dc0678049096a06540098033016a008c00c8c33187a126c28980410856124471181531a560902020c003009238dc22380dc806f00cc25a802f08ca23bc70e8d75044a028c2498e23181201f40248e4b04f2325c05a8023000612c409584f3073a0a4c0c58c8e806b000c0e5403380920afc01f402f800601240e540278c560aea00dc00303a1004e24985af0be6388a001c02b096a006c01380850576004c015800509b6069c00a8b5b16ce2984001802f066607047268b0c8037006c02380128037006c015c00f0175006620d81990031009e1388013802a0d8400940178afe247a009c0c5004e004c007825d0942392c01981ed0022159c0158cd10b321f8c03380170236041403b83dd006a16740b580971c0a34643e9403596fa2e0c6dd86508057031402e80c5002600ac06180168057003c01980130056010a019c027018a12b4009800f099602841fa8d1b00220f7c015c2bb03ed009e00984830092046c00b4013812a003c12884b506be1f3c31a80a100260042010c4450199006e25a8017802e006c64a83e102a604a4001805d04ba003c1b08e2306c6009c1a08020804f03e471d80590aa6009a010c02108de035c02f806701ce36ec1608820804338140488c03015e1a6c40c401b8036008402e802b1c0a0aec2dd402b8042006c001800f005602cc2f88011028a38bc1af89050fc6010c026847105c100ae00182a106be00442b380788043000c02e8021001e1fd442d886b01e211f4431402180360d8c0a2401b80ba0aec0134003800a005c02e800f002a06240158003002a00140078341004204041af801a805700ac2b6826f001e008c22380d51b060af404080ab01720082015c00f005602f42658080805700cc25a8034800700ac5b58a1d16ce2a6c0018ac4806b017404282bb000a0d8c51b4033834e005c02e8175096a0aec5b58a1d1536047456240178226012400b83bf054100ae25a82ba802f12d402e82bb02ea003c22687b28027117404c400980ba00240698009001e37fc070827104da016c025861b0081002601b80170012132c015400982e60b8c2b582dd002e00d40388037002600cc6e984b9092200246dc88550bfe042c6cf806500de17e40658d6f1b16024a037c07b013a01bc525401780e200dc4f7817305c615ac2b6801700e60ddc0a985e100f603a405840739ade323c063407180e601c425a80d509061912039c01300e301746ff4037801e01c2019c449088e1104258800f0065004e01a8013006a35440398d9f041a12dc25a835f007200dc1be835f00fe168c1e180e280e712d401a8031002600d606c86070b3202a2009c01300ba37fc23a810b0c8900ce1f880d0802712d40098361001e00d403d8173012601cc0f3805a8027003c1b080c9096a09441e084b7002603a40118d51041a00dc02d401381d202dc01180330026086a019ce13016e00cc3e780e3847604ea019c0b7004603a412f820d0065034600a824902061f62064c36101a2003c08780e104e2017406440e1809204ba068c3ad06c2003c02e81731bfe0b8c2b5856d1cca382c02d40c9822a012a062c00f03ad02ee0eb801481372b0c0628b0a804b00942fc404b8096005204bc8b51c0624dc2c888b51c1e184c2e88955104e13fc4a7408182020052027c027042e12d4013c04f0092169c0028027158a2d941e4818719c6173a013c04904ba02d400a8043185216640138080809f0464084804f01f202ec0fb800500ba046c05a808502aa2872040c7fd05d238141c480d080ab222409d8795112613ec445404f80aa013c024809680ab013c0248055000a341c6128ce318ea0202027c055009d025e2d380c880ab1334002859904fa025c728404f899a001402a85a703ee016404b809b009d0156070845901ee01541f6831881c3005405a8d070085032605a8043002902062d380810ba503165a68b4b06b6182a04dc4570215011e1388046812f110465a4077802206ac0a2407180ba016a01fc05d0575007e002814c8033107c00c401b82fe028200cc40f04ed001e08d800f0112001c00c81ab00e1001e044800f023600641af855f03562414003891903d900661f68089007e003c0c981110036046c03b83b307c2025c04d83210b86027c3f58019003d026e5a58b59153209fc2358ccd167a315c5a84097807e006c1c94089800e32e422c844100d20d8404c4069801e040201fc11b007e003c01181070036046c04484ad096209640d5852900ee064c0038097033611943f588a100d20d84050406983da019c4f880690085025e007812b1a1e08dc60481008113003c08d808900e32464038408980ee37fc08d800f0326045c687805b10aa028c6de80ff0155006e03b83e10236017467c800f1c4a15ac6ff819300b602242fe8d0f00362152044c00f00ba016c02b8ca3123230943c1813b108621444258389190a307409f40778236045c03b8be9001e075c0034077801e008c08d80770112) (ReplayFast.packedGroup 4 0x7e01f800e802f0174009800701f2000c00b8c25003e0d941aa802503e6039200fc00702b2003c0798013000603f40288d4a801f004c00380030b4e085c0278e370636003a00ec0690029006e2dc801e800b2d2c50d80290762005409d835d003a001400d401d96a600040a1801d0d1e0882014c00516ad007e474801f0029009600183c8804701142f0401d86da12242294005800600aa000c03901de02940e2844500020014612806101f200847218031005200b41aa8609003a00941d1802303e60c5400a402980520002012c06d0049003e0078054805b01b401e402380da029a00fc00f0181007603685f880370ef41b240198006073a00bc015016a0402009c00309d9002600f8482800f00ec001c01300060d844824003800e000c0248015016a008c25687e3096209244b680170a52002200bc0070092004c1b188a0801302d400a84b5000e012400187e30492145c004801900ce15dc250801704c20b4430786790845001e25a801b002a004c1b08905005a001c05a8003003900b600d801500260d8c45083e1016a12841b0890501be010c2bb82ad0e5a019c17882971952184c30789430faa16fc2fa808f010602b40298062803b01ac0f6401b800a022200cc0190aed004e00980050039004e00980070036000c1b18e1d01b5)) (q (ReplayFast.packedGroup 2 0x17400b801b00320e4a00dc01700ae001417b808b0023004400d801f000e0174006801700060004005c39301e617f465883f90ad6021a000c001000e03e4005801700062d4c1f68e2705560d9c04d401b803e015c0fa80170036001417b80748037017400d40218046036c07e802109920ddc00e4017802e) (q (ReplayFast.packedGroup 1 0x1c6a680090039000e00180268003004c00b8021002e001c02b80110032002c0028001002a0cc4425400b803e001c02e800d002e000c0054019800e) (ReplayFast.packedGroup 0 0xa80c500ba003c00180010026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18593 : (runProg 6 (evenMask 217) (s18593,get4 s18593 0) p18593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h76 h82 h88 h90 h100 h102 h104 h106 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18593 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5084 u78 78) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1086,(R (R Z6714 u70 70) u82 82),Z1086,Z1086⟩,⟨Z2471,(R Z7824 u104 104),Z2471,Z2471⟩,Z3572⟩,⟨⟨Z255,(R Z5317 u100 100),Z255,Z255⟩,⟨Z1478,(R Z6981 u70 70),Z1478,Z1478⟩,(R (R Z2697 u100 100) u124 124),Z3831⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7277 u82 82) u104 104),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u49 Z2932 49),(R Z4306 u124 124)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6116 u24 24) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2038,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2038,Z2038⟩,(R u127 Z3261 127),Z4768⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5153 u78 78) u100 100) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,(R (R Z6797 u24 24) u88 88),Z1168,Z1168⟩,(R u113 Z2534 113),Z3639⟩,⟨⟨(R u79 Z344 79),(R Z5353 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1508,(R (R Z7087 u24 24) u88 88),Z1508,Z1508⟩,Z2753,Z3879⟩,⟨⟨(R u76 Z614 76),(R (R Z5615 u100 100) u124 124),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1821,Z7340,Z1821,Z1821⟩,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z4402 u26 26) u90 90) u109 109)⟩,⟨⟨Z966,Z6256,Z966,Z966⟩,⟨(R u110 (R u106 Z2163 106) 110),Z7591,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3320,(R Z4794 u109 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5206 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1286 u90 90),(R Z6849 u104 104),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2568 113),Z3683⟩,⟨⟨(R u1 Z408 1),(R (R Z5413 u112 112) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2823 63),(R Z4122 u78 78)⟩,⟨⟨(R u15 Z732 15),(R (R Z5763 u100 100) u109 109),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1837,(R (R Z7491 u24 24) u88 88),Z1837,Z1837⟩,Z3095,(R Z4538 u112 112)⟩,⟨⟨Z1004,(R (R Z6378 u24 24) u88 88),Z1004,Z1004⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z7667 u104 104),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3399,(R (R (R Z4825 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5271 u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1401,(R (R (R Z6948 u24 24) u70 70) u88 88),Z1401,Z1401⟩,(R u113 Z2634 113),Z3760⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z5522 u26 26) u90 90) u100 100),(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R Z1656 u88 88),(R Z7237 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R Z2883 u24 24),(R Z4238 u112 112)⟩,⟨⟨(R u79 Z757 79),(R Z5962 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,(R u63 Z3233 63),(R Z4680 u112 112)⟩,⟨⟨Z1057,Z6552,Z1057,Z1057⟩,⟨Z2242,Z7726,Z2242,Z2242⟩,Z3491,Z4880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5105 u26 26) u78 78) u90 90) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,(R Z6720 u70 70),Z1096,Z1096⟩,Z2479,Z3595⟩,⟨⟨(R Z272 u38 38),(R (R Z5329 u26 26) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1483,(R (R Z7021 u70 70) u104 104),Z1483,Z1483⟩,(R u49 Z2707 49),Z3848⟩,⟨⟨(R u76 Z601 76),(R (R (R Z5575 u26 26) u90 90) u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1788,(R (R Z7307 u24 24) u88 88),Z1788,Z1788⟩,(R u113 Z2947 113),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z887,Z6164,Z887,Z887⟩,⟨Z2048,(R (R (R Z7547 u24 24) u88 88) u104 104),Z2048,Z2048⟩,(R u63 Z3267 63),(R Z4774 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1179 u88 88),Z6819,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2538 113),Z3645⟩,⟨⟨Z357,(R Z5371 u124 124),Z357,Z357⟩,⟨Z1515,(R (R Z7092 u24 24) u88 88),Z1515,Z1515⟩,(R Z2776 u38 38),Z3886⟩,⟨⟨Z618,(R Z5659 u112 112),Z618,Z618⟩,⟨Z1825,(R (R Z7400 u24 24) u88 88),Z1825,Z1825⟩,(R u63 Z3037 63),(R (R Z4410 u26 26) u90 90)⟩,⟨⟨Z972,Z6344,Z972,Z972⟩,⟨(R u110 (R u106 Z2167 106) 110),Z7642,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3328,(R Z4803 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5224 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R Z6866 u104 104),Z1356,Z1356⟩,(R u113 Z2573 113),Z3690⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2837 127),(R Z4142 u78 78)⟩,⟨⟨(R u79 Z743 79),(R (R Z5767 u100 100) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z7501 u24 24) u88 88),Z1871,Z1871⟩,(R u63 Z3128 63),(R Z4568 u100 100)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z6390 u24 24) u88 88),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2191,(R Z7672 u104 104),Z2191,Z2191⟩,Z3420,(R Z4849 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5275 u100 100) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1417 u12 12) u26 26),(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,Z2647,Z3764⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R (R Z5532 u26 26) u90 90) u100 100),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7256 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2896,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R u15 Z762 15),Z5992,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,(R (R Z7520 u24 24) u88 88),Z1978,Z1978⟩,(R u127 Z3248 127),(R (R Z4694 u109 109) u112 112)⟩,⟨⟨Z1069,Z6580,Z1069,Z1069⟩,⟨Z2259,Z7738,Z2259,Z2259⟩,Z3506,(R Z4898 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5114 u26 26) u78 78) u90 90) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z6761 u82 82),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R u113 Z2526 113),Z3616⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5335 u26 26) u90 90) u109 109),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1495,(R (R (R Z7039 u24 24) u82 82) u88 88),Z1495,Z1495⟩,(R u113 Z2732 113),Z3860⟩,⟨⟨(R u76 Z606 76),(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1809,(R (R (R Z7313 u24 24) u88 88) u104 104),Z1809,Z1809⟩,(R u113 Z2956 113),(R (R Z4374 u26 26) u90 90)⟩,⟨⟨Z922,(R (R (R Z6180 u24 24) u82 82) u88 88),Z922,Z922⟩,⟨Z2095,(R (R Z7552 u24 24) u88 88),Z2095,Z2095⟩,(R u63 Z3271 63),Z4781⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5194 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1259 u26 26),Z6830,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2544 49),Z3654⟩,⟨⟨(R Z378 u24 24),(R Z5379 u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1547 u78 78) u90 90),Z7164,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,(R u102 Z2791 102),Z3986⟩,⟨⟨(R u79 Z656 79),(R Z5711 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1829,(R (R Z7408 u24 24) u88 88),Z1829,Z1829⟩,(R u127 Z3062 127),(R (R (R Z4418 u26 26) u90 90) u126 126)⟩,⟨⟨Z979,(R (R Z6356 u24 24) u88 88),Z979,Z979⟩,⟨(R u110 (R u106 Z2173 106) 110),Z7652,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3372,(R (R Z4815 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z1382,Z1382⟩,(R u49 Z2609 49),Z3719⟩,⟨⟨(R u65 Z441 65),(R (R Z5469 u100 100) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1628 u24 24),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z2847 127),(R (R Z4174 u78 78) u112 112)⟩,⟨⟨(R u79 Z747 79),(R (R Z5783 u100 100) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),(R (R Z7506 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3165 127),(R (R Z4584 u100 100) u124 124)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z6398 u24 24) u88 88),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2217,Z7688,Z2217,Z2217⟩,Z3456,(R Z4862 u100 100)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5299 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u76 Z1437 76),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u76 Z1437 76),(R u76 Z1437 76)⟩,Z2667,Z3794⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z5541 u26 26) u90 90) u126 126),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7265 u82 82) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2910 u88 88) u104 104),(R Z4276 u100 100)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6028,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2024 u104 104),(R (R (R Z7524 u24 24) u88 88) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3252 127),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨Z1074,Z6598,Z1074,Z1074⟩,⟨(R Z2318 u46 46),Z7767,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3524,(R Z5060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5138 u78 78) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,Z6782,Z1129,Z1129⟩,(R u113 Z2530 113),Z3632⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5339 u26 26) u90 90) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1500,(R (R Z7083 u24 24) u88 88),Z1500,Z1500⟩,(R u113 Z2743 113),Z3866⟩,⟨⟨(R u76 Z610 76),(R Z5598 u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1815 u100 100),(R (R Z7318 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2966,(R (R (R Z4382 u26 26) u90 90) u100 100)⟩,⟨⟨Z952,(R Z6212 u82 82),Z952,Z952⟩,⟨(R u106 Z2113 106),(R (R Z7560 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3299 127),Z4788⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5200,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1280,Z6839,Z1280,Z1280⟩,(R u49 Z2548 49),Z3665⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z5404 u112 112),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R Z7181 u82 82) u104 104),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,(R Z2801 u126 126),Z4018⟩,⟨⟨Z688,(R Z5728 u112 112),Z688,Z688⟩,⟨Z1833,(R Z7469 u104 104),Z1833,Z1833⟩,Z3086,Z4482⟩,⟨⟨Z986,(R (R Z6368 u24 24) u88 88),Z986,Z986⟩,⟨(R u106 Z2177 106),Z7661,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3392,(R (R (R Z4821 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨Z160,(R Z5237 u100 100),Z160,Z160⟩,⟨Z1392,(R (R (R Z6918 u24 24) u70 70) u88 88),Z1392,Z1392⟩,(R u113 Z2623 113),Z3741⟩,⟨⟨Z455,(R (R (R Z5511 u26 26) u90 90) u100 100),Z455,Z455⟩,⟨Z1644,(R Z7230 u82 82),Z1644,Z1644⟩,Z2855,(R (R Z4198 u26 26) u90 90)⟩,⟨⟨(R u79 Z752 79),(R (R Z5828 u109 109) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1913,(R (R Z7511 u24 24) u88 88),Z1913,Z1913⟩,(R Z3201 u46 46),(R Z4636 u112 112)⟩,⟨⟨Z1046,Z6476,Z1046,Z1046⟩,⟨Z2237,(R Z7698 u104 104),Z2237,Z2237⟩,Z3465,(R (R Z4866 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5310 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1464,(R (R Z6975 u70 70) u104 104),Z1464,Z1464⟩,Z2686,Z3823⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5547 u26 26) u90 90) u100 100) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z7272 u82 82) u104 104),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u49 Z2921 49),(R Z4296 u109 109)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6064 u70 70),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R (R Z7530 u24 24) u88 88),Z2029,Z2029⟩,(R u127 Z3257 127),(R Z4752 u78 78)⟩,⟨⟨Z1082,(R Z6648 u104 104),Z1082,Z1082⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7788,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3542,(R (R Z5071 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5086 u78 78) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1093,(R Z6716 u70 70),Z1093,Z1093⟩,⟨Z2472,(R Z7826 u104 104),Z2472,Z2472⟩,Z3585⟩,⟨⟨Z261,(R Z5323 u112 112),Z261,Z261⟩,⟨Z1479,(R (R Z7016 u70 70) u104 104),Z1479,Z1479⟩,(R (R Z2698 u100 100) u124 124),Z3832⟩,⟨⟨(R u76 Z594 76),(R (R Z5563 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1765,(R Z7284 u82 82),Z1765,Z1765⟩,(R u113 Z2940 113),(R Z4308 u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6124,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,(R (R Z7541 u24 24) u88 88),Z2039,Z2039⟩,(R u127 Z3263 127),(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5154 u78 78) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1171,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1171,Z1171⟩,(R u113 Z2535 113),Z3641⟩,⟨⟨(R u79 Z346 79),(R Z5361 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1509,(R (R (R Z7088 u24 24) u88 88) u104 104),Z1509,Z1509⟩,Z2755,Z3880⟩,⟨⟨(R u76 Z615 76),(R Z5628 u112 112),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1822,Z7341,Z1822,Z1822⟩,(R u63 Z3024 63),(R (R (R Z4404 u26 26) u90 90) u109 109)⟩,⟨⟨Z967,Z6288,Z967,Z967⟩,⟨(R u106 Z2164 106),Z7624,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3324,(R Z4795 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5208 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,Z6851,Z1287,Z1287⟩,(R u113 Z2569 113),Z3684⟩,⟨⟨(R u1 Z411 1),(R (R Z5414 u112 112) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2824 63),(R Z4126 u78 78)⟩,⟨⟨(R u15 Z735 15),(R (R Z5764 u100 100) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1838,(R (R (R Z7494 u24 24) u88 88) u104 104),Z1838,Z1838⟩,Z3096,(R Z4558 u100 100)⟩,⟨⟨Z1005,(R (R Z6380 u24 24) u88 88),Z1005,Z1005⟩,⟨(R u106 Z2182 106),(R Z7668 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3412,(R Z4828 u100 100)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5272 u100 100) u109 109),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1403,(R (R (R Z6949 u24 24) u70 70) u88 88),Z1403,Z1403⟩,(R u113 Z2635 113),Z3761⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5529 u26 26) u90 90),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1657 u88 88),(R Z7243 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R Z2884 u24 24),(R Z4250 u126 126)⟩,⟨⟨Z758,(R (R Z5974 u24 24) u88 88),Z758,Z758⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z7516 u24 24) u88 88),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,(R u63 Z3234 63),(R Z4686 u124 124)⟩,⟨⟨Z1058,Z6564,Z1058,Z1058⟩,⟨Z2247,Z7731,Z2247,Z2247⟩,Z3493,(R Z4881 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5111 u26 26) u78 78) u90 90) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1100 u24 24),(R Z6748 u82 82),(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u49 Z2514 49),Z3613⟩,⟨⟨Z300,(R (R (R Z5330 u26 26) u90 90) u100 100),Z300,Z300⟩,⟨Z1490,(R Z7028 u70 70),Z1490,Z1490⟩,(R u49 Z2719 49),Z3849⟩,⟨⟨(R u76 Z602 76),(R (R (R (R Z5577 u26 26) u90 90) u109 109) u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1789,(R (R Z7308 u24 24) u88 88),Z1789,Z1789⟩,(R u113 Z2952 113),(R (R Z4316 u26 26) u90 90)⟩,⟨⟨(R Z888 u26 26),(R Z6172 u82 82),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2049,(R (R (R Z7549 u24 24) u88 88) u104 104),Z2049,Z2049⟩,(R u63 Z3268 63),Z4776⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5190 u78 78) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1180 u88 88),Z6820,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2540 113),Z3647⟩,⟨⟨Z366,(R Z5374 u100 100),Z366,Z366⟩,⟨Z1516,Z7123,Z1516,Z1516⟩,(R Z2778 u38 38),Z3907⟩,⟨⟨(R u15 Z621 15),(R Z5661 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1826,(R (R Z7401 u24 24) u88 88),Z1826,Z1826⟩,(R u127 Z3056 127),(R (R Z4412 u26 26) u90 90)⟩,⟨⟨Z973,(R (R Z6350 u24 24) u88 88),Z973,Z973⟩,⟨(R u110 (R u106 Z2168 106) 110),Z7643,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,Z3352,Z4805⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1366,Z6875,Z1366,Z1366⟩,(R u49 Z2597 49),Z3697⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5429 u26 26) u90 90) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2840 127),(R Z4146 u78 78)⟩,⟨⟨(R u79 Z744 79),(R (R Z5775 u100 100) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,(R (R Z7502 u24 24) u88 88),Z1885,Z1885⟩,(R u63 Z3136 63),(R (R Z4574 u100 100) u112 112)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z6392 u24 24) u88 88),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2193,Z7676,Z2193,Z2193⟩,Z3451,Z4851⟩⟩,⟨⟨⟨Z194,(R (R Z5276 u100 100) u126 126),Z194,Z194⟩,⟨Z1425,(R (R (R Z6953 u24 24) u70 70) u88 88),Z1425,Z1425⟩,Z2664,Z3765⟩,⟨⟨Z512,(R (R (R Z5538 u26 26) u90 90) u112 112),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7257 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2907 u88 88),Z4264⟩,⟨⟨(R u15 Z766 15),Z5996,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1999,(R (R Z7521 u24 24) u88 88),Z1999,Z1999⟩,(R u127 Z3249 127),(R (R Z4706 u109 109) u126 126)⟩,⟨⟨Z1070,Z6582,Z1070,Z1070⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z7749 u104 104),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3510,(R (R Z4899 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5128 u78 78) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z6765 u24 24) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,(R u113 Z2527 113),Z3618⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5336 u26 26) u90 90) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1496,(R (R Z7046 u82 82) u104 104),Z1496,Z1496⟩,(R u113 Z2733 113),Z3861⟩,⟨⟨(R u76 Z607 76),(R (R (R (R Z5583 u26 26) u90 90) u112 112) u126 126),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1812 u100 100),(R (R Z7314 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2958 113),(R (R Z4376 u26 26) u90 90)⟩,⟨⟨Z941,(R Z6196 u82 82),Z941,Z941⟩,⟨Z2099,(R (R Z7554 u24 24) u88 88),Z2099,Z2099⟩,(R u63 Z3272 63),(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5195,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1260 u26 26),(R Z6832 u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2545 49),Z3656⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5380 u100 100) u124 124),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,Z2792,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R u79 Z658 79),(R (R Z5713 u100 100) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1830,(R (R Z7409 u24 24) u88 88),Z1830,Z1830⟩,(R u127 Z3063 127),(R (R (R Z4420 u26 26) u90 90) u126 126)⟩,⟨⟨Z980,(R (R Z6362 u24 24) u88 88),Z980,Z980⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z7653 u104 104),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,Z3375,(R (R (R Z4816 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5232 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1388,(R (R Z6904 u70 70) u82 82),Z1388,Z1388⟩,(R u49 Z2610 49),Z3729⟩,⟨⟨(R u65 Z446 65),(R (R Z5471 u100 100) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1629,(R (R (R Z7213 u24 24) u82 82) u88 88),Z1629,Z1629⟩,(R u127 Z2849 127),(R (R Z4186 u78 78) u126 126)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5784 u100 100) u112 112) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1900 102),(R (R Z7507 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z3175 u109 109) u126 126),(R (R Z4586 u100 100) u126 126)⟩,⟨⟨Z1023,(R (R Z6400 u24 24) u88 88),Z1023,Z1023⟩,⟨Z2223,(R Z7690 u104 104),Z2223,Z2223⟩,Z3458,(R (R Z4863 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5301 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R (R Z6958 u24 24) u70 70) u88 88),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,Z2670,Z3810⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7266 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2911 u88 88) u104 104),Z4284⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z6036 u70 70) u82 82),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2025 u104 104),(R (R Z7525 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3253 127),(R (R Z4718 u112 112) u126 126)⟩,⟨⟨Z1075,Z6600,Z1075,Z1075⟩,⟨(R Z2319 u46 46),(R Z7777 u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3525,(R Z5062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5144 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R (R Z6794 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2531 113),Z3633⟩,⟨⟨(R u79 Z340 79),Z5341,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1502,(R (R Z7084 u24 24) u88 88),Z1502,Z1502⟩,(R u113 Z2744 113),Z3868⟩,⟨⟨(R u76 Z611 76),(R Z5609 u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1817,(R (R Z7319 u24 24) u88 88),Z1817,Z1817⟩,Z2976,(R (R (R Z4384 u26 26) u90 90) u100 100)⟩,⟨⟨Z961,(R Z6216 u82 82),Z961,Z961⟩,⟨(R u106 Z2119 106),(R (R Z7564 u24 24) u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R (R (R Z3316 u112 112) u124 124) u126 126),(R Z4789 u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z5202,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1282 u90 90),(R Z6841 u104 104),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 Z2549 49),Z3668⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5405,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),(R Z7185 u82 82),(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,(R u63 Z2811 63),(R Z4034 u112 112)⟩,⟨⟨(R Z694 u46 46),(R (R Z5749 u112 112) u126 126),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1834,(R Z7471 u104 104),Z1834,Z1834⟩,Z3087,(R Z4498 u112 112)⟩,⟨⟨Z990,(R (R Z6372 u24 24) u88 88),Z990,Z990⟩,⟨(R u106 Z2178 106),Z7662,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3393,(R (R (R Z4822 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5258 u100 100),Z164,Z164⟩,⟨Z1393,(R Z6920 u70 70),Z1393,Z1393⟩,(R u113 Z2624 113),Z3756⟩,⟨⟨Z459,(R (R (R Z5517 u26 26) u90 90) u112 112),Z459,Z459⟩,⟨Z1645,(R Z7233 u82 82),Z1645,Z1645⟩,Z2859,(R (R Z4200 u26 26) u90 90)⟩,⟨⟨(R u79 Z753 79),(R Z5832 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1923 u109 109),(R (R Z7512 u24 24) u88 88),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R Z3202 u46 46),Z4638⟩,⟨⟨Z1048,Z6488,Z1048,Z1048⟩,⟨Z2238,(R Z7715 u104 104),Z2238,Z2238⟩,Z3467,(R (R Z4867 u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5312 u124 124) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1465,(R Z6976 u70 70),Z1465,Z1465⟩,(R (R Z2694 u100 100) u124 124),Z3826⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z7273 u82 82) u104 104),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u49 Z2926 49),(R Z4298 u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6076 u70 70) u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2035,(R (R (R Z7532 u24 24) u88 88) u104 104),Z2035,Z2035⟩,(R u127 Z3258 127),(R (R (R Z4754 u26 26) u78 78) u90 90)⟩,⟨⟨Z1083,(R Z6652 u104 104),Z1083,Z1083⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7795,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3543,(R (R Z5072 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5103 u26 26) u78 78) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1094,(R (R (R Z6717 u24 24) u70 70) u88 88),Z1094,Z1094⟩,⟨(R Z2477 u46 46),(R Z7831 u104 104),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3587⟩,⟨⟨Z268,(R (R Z5327 u26 26) u90 90),Z268,Z268⟩,⟨Z1481,(R (R Z7017 u70 70) u104 104),Z1481,Z1481⟩,(R (R Z2699 u100 100) u124 124),Z3842⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5564 u26 26) u90 90) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1770,(R Z7291 u82 82),Z1770,Z1770⟩,(R u113 Z2943 113),(R Z4310 u126 126)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6136,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2040,(R (R Z7543 u24 24) u88 88),Z2040,Z2040⟩,(R u63 Z3265 63),Z4771⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5155 u78 78) u100 100) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1176 u88 88),(R (R Z6801 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2536 113),Z3642⟩,⟨⟨Z349,(R Z5363 u100 100),Z349,Z349⟩,⟨Z1510,(R (R Z7089 u24 24) u88 88),Z1510,Z1510⟩,Z2764,Z3881⟩,⟨⟨(R u76 Z616 76),(R (R Z5648 u112 112) u124 124),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1823,(R Z7378 u104 104),Z1823,Z1823⟩,(R u63 Z3025 63),(R (R (R Z4406 u26 26) u90 90) u112 112)⟩,⟨⟨Z969,(R (R Z6294 u24 24) u88 88),Z969,Z969⟩,⟨(R u106 Z2165 106),Z7638,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3325,(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5222 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,Z6853,Z1341,Z1341⟩,(R u113 Z2570 113),Z3686⟩,⟨⟨(R u1 Z414 1),(R Z5415 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z2826 63),(R (R (R Z4134 u26 26) u78 78) u90 90)⟩,⟨⟨(R u15 Z741 15),(R Z5765 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1839,(R (R Z7495 u24 24) u88 88),Z1839,Z1839⟩,Z3097,(R Z4560 u100 100)⟩,⟨⟨Z1006,(R (R Z6382 u24 24) u88 88),Z1006,Z1006⟩,⟨(R u106 Z2186 106),(R Z7670 u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3417,Z4830⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5273 u100 100) u112 112),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1412,(R (R (R Z6950 u24 24) u70 70) u88 88),Z1412,Z1412⟩,(R u113 Z2636 113),Z3762⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z5530 u26 26) u90 90) u124 124),(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1659,(R Z7245 u82 82),Z1659,Z1659⟩,(R Z2885 u24 24),(R Z4252 u126 126)⟩,⟨⟨(R u15 Z760 15),(R (R Z5976 u24 24) u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R Z7517 u24 24) u88 88),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,(R u63 Z3238 63),(R Z4688 u124 124)⟩,⟨⟨Z1059,Z6568,Z1059,Z1059⟩,⟨Z2248,(R Z7734 u104 104),Z2248,Z2248⟩,Z3495,(R Z4882 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5112 u26 26) u78 78) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,(R (R (R Z6750 u24 24) u82 82) u88 88),Z1111,Z1111⟩,(R u49 Z2524 49),Z3614⟩,⟨⟨(R u15 Z308 15),(R (R Z5332 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1491,(R Z7030 u70 70),Z1491,Z1491⟩,(R u113 Z2727 113),Z3854⟩,⟨⟨(R u76 Z603 76),(R (R (R (R Z5579 u26 26) u90 90) u109 109) u124 124),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1791,(R (R Z7309 u24 24) u88 88),Z1791,Z1791⟩,(R u113 Z2953 113),(R (R Z4370 u26 26) u90 90)⟩,⟨⟨(R Z889 u26 26),(R Z6176 u82 82),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2050,(R (R (R Z7550 u24 24) u88 88) u104 104),Z2050,Z2050⟩,(R u63 Z3269 63),Z4778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5192 u78 78) u124 124) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,Z6826,Z1181,Z1181⟩,(R u49 Z2542 49),Z3649⟩,⟨⟨(R Z374 u24 24),(R Z5376 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1520,Z7142,Z1520,Z1520⟩,(R u102 Z2782 102),(R (R Z3918 u26 26) u90 90)⟩,⟨⟨(R u15 Z622 15),(R (R Z5704 u112 112) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1827,(R (R (R Z7404 u24 24) u88 88) u104 104),Z1827,Z1827⟩,(R u127 Z3057 127),(R (R (R Z4413 u26 26) u90 90) u124 124)⟩,⟨⟨Z974,(R (R Z6352 u24 24) u88 88),Z974,Z974⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z7645 u104 104),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3357,(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5227 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1369,(R (R (R Z6887 u24 24) u70 70) u88 88),Z1369,Z1369⟩,(R u49 Z2598 49),Z3703⟩,⟨⟨(R u65 Z437 65),(R Z5465 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1606,(R (R (R Z7209 u24 24) u82 82) u88 88),Z1606,Z1606⟩,(R u127 Z2841 127),(R Z4158 u78 78)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5779 u100 100) u109 109) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,(R (R Z7503 u24 24) u88 88),Z1886,Z1886⟩,(R u63 Z3140 63),(R (R Z4576 u100 100) u112 112)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z6394 u24 24) u88 88),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2210,Z7680,Z2210,Z2210⟩,Z3452,(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5288 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u76 Z1426 76),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2665,Z3773⟩,⟨⟨(R u15 Z531 15),(R (R Z5539 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7258 u82 82) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2908 u88 88) u104 104),Z4266⟩,⟨⟨(R u15 Z767 15),(R Z6004 u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,(R (R Z7522 u24 24) u88 88),Z2001,Z2001⟩,(R u127 Z3250 127),(R Z4710 u112 112)⟩,⟨⟨Z1071,Z6584,Z1071,Z1071⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z7751 u104 104),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,Z3514,(R (R Z4900 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5134 u78 78) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1126 u70 70) u88 88),Z6767,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,(R u113 Z2528 113),Z3619⟩,⟨⟨(R u79 Z331 79),(R (R Z5337 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1497,(R (R Z7054 u24 24) u88 88),Z1497,Z1497⟩,(R u113 Z2738 113),Z3862⟩,⟨⟨(R u76 Z608 76),(R (R (R Z5584 u26 26) u90 90) u124 124),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1813 u100 100),(R (R Z7315 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2961,(R (R Z4378 u26 26) u90 90)⟩,⟨⟨Z948,(R Z6200 u82 82),Z948,Z948⟩,⟨(R Z2107 u42 42),(R (R Z7558 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3273 63),(R (R Z4785 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5197,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1273,Z6834,Z1273,Z1273⟩,(R u49 Z2546 49),Z3661⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5381 u100 100) u126 126),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R Z7176 u82 82),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,(R u102 Z2795 102),(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R (R Z5715 u100 100) u124 124),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨Z1831,(R (R Z7410 u24 24) u88 88),Z1831,Z1831⟩,(R Z3068 u124 124),(R Z4454 u112 112)⟩,⟨⟨Z984,(R (R Z6364 u24 24) u88 88),Z984,Z984⟩,⟨(R u110 (R u106 Z2175 106) 110),Z7658,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3378,(R (R Z4818 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5233 u26 26) u90 90) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1389,(R (R Z6905 u70 70) u82 82),Z1389,Z1389⟩,(R u113 Z2621 113),Z3733⟩,⟨⟨(R u65 Z449 65),(R Z5484 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1630 u24 24),(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z2850 127),Z4190⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5785 u100 100) u112 112) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1901 102),(R (R Z7509 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3195,(R (R Z4588 u100 100) u126 126)⟩,⟨⟨Z1025,Z6416,Z1025,Z1025⟩,⟨Z2224,Z7692,Z2224,Z2224⟩,Z3460,(R (R Z4864 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5307 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,(R Z6972 u70 70),Z1447,Z1447⟩,Z2671,Z3813⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7267 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2914 49),Z4292⟩,⟨⟨(R u79 Z792 79),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2027 u104 104),(R (R Z7526 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3254 127),(R Z4722 u124 124)⟩,⟨⟨Z1076,(R Z6632 u104 104),Z1076,Z1076⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7779 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3528,(R (R Z5063 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5146 u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R (R Z6795 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2532 113),Z3635⟩,⟨⟨(R u79 Z341 79),(R Z5342 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1503,(R (R Z7085 u24 24) u88 88),Z1503,Z1503⟩,(R u113 Z2745 113),Z3874⟩,⟨⟨(R u76 Z612 76),(R Z5611 u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1819,Z7335,Z1819,Z1819⟩,(R (R Z2989 u26 26) u42 42),(R (R Z4392 u26 26) u90 90)⟩,⟨⟨Z964,(R Z6228 u82 82),Z964,Z964⟩,⟨Z2125,(R (R Z7565 u24 24) u88 88),Z2125,Z2125⟩,Z3317,Z4791⟩⟩,⟨⟨⟨Z88,(R Z5204 u112 112),Z88,Z88⟩,⟨(R Z1283 u90 90),Z6843,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2550 49),Z3670⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z5406 u124 124),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2814 63),Z4038⟩,⟨⟨(R Z695 u46 46),(R (R Z5752 u124 124) u126 126),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1835,(R (R Z7489 u24 24) u88 88),Z1835,Z1835⟩,Z3091,Z4502⟩,⟨⟨(R Z995 u24 24),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z7664,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,Z3395,(R (R Z4823 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5267 u126 126),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1394,(R (R (R Z6932 u24 24) u70 70) u88 88),Z1394,Z1394⟩,(R u113 Z2632 113),Z3758⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R (R Z5519 u26 26) u90 90) u124 124),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1653 u88 88),(R Z7235 u82 82),(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2871,(R Z4214 u100 100)⟩,⟨⟨(R u79 Z754 79),(R (R Z5833 u112 112) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z7513 u24 24) u88 88),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R Z3203 u46 46),(R Z4646 u126 126)⟩,⟨⟨Z1051,Z6536,Z1051,Z1051⟩,⟨Z2240,Z7718,Z2240,Z2240⟩,Z3488,(R Z4878 u109 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5313 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1470,(R Z6977 u70 70),Z1470,Z1470⟩,(R Z2695 u124 124),Z3829⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1735 u38 38),(R (R Z7275 u82 82) u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u49 Z2927 49),(R Z4300 u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6104 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2036,(R (R Z7534 u24 24) u88 88),Z2036,Z2036⟩,(R u127 Z3259 127),(R (R Z4758 u78 78) u100 100)⟩,⟨⟨Z1084,Z6668,Z1084,Z1084⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7820 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3553,(R (R (R Z5074 u26 26) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5104 u26 26) u78 78) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R Z6719 u70 70),Z1095,Z1095⟩,⟨(R Z2478 u46 46),(R Z7832 u104 104),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3589⟩,⟨⟨(R Z270 u38 38),(R (R Z5328 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1482,(R (R Z7019 u70 70) u104 104),Z1482,Z1482⟩,(R u49 Z2706 49),Z3847⟩,⟨⟨(R u76 Z600 76),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1786,(R (R Z7293 u24 24) u88 88),Z1786,Z1786⟩,(R u113 Z2946 113),(R Z4312 u126 126)⟩,⟨⟨(R Z885 u26 26),(R Z6144 u104 104),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2047,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2047,Z2047⟩,(R u63 Z3266 63),Z4773⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5156 u78 78) u100 100) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1177 u88 88),(R (R Z6803 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2537 113),Z3644⟩,⟨⟨Z353,(R Z5369 u112 112),Z353,Z353⟩,⟨Z1514,(R (R Z7090 u24 24) u88 88),Z1514,Z1514⟩,Z2768,Z3885⟩,⟨⟨(R u76 Z617 76),(R Z5653 u100 100),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1824,(R (R Z7399 u24 24) u88 88),Z1824,Z1824⟩,(R u63 Z3036 63),(R (R (R Z4408 u26 26) u90 90) u112 112)⟩,⟨⟨Z970,(R (R Z6296 u24 24) u88 88),Z970,Z970⟩,⟨(R u106 Z2166 106),Z7640,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3326,(R Z4798 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5223 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,(R Z6864 u104 104),Z1355,Z1355⟩,(R u113 Z2572 113),Z3688⟩,⟨⟨(R u1 Z415 1),(R (R Z5417 u124 124) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2834 127),(R (R (R Z4136 u26 26) u78 78) u90 90)⟩,⟨⟨(R u79 Z742 79),(R (R Z5766 u100 100) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1843,(R (R Z7498 u24 24) u88 88),Z1843,Z1843⟩,(R u63 Z3127 63),(R Z4566 u100 100)⟩,⟨⟨Z1016,(R (R Z6384 u24 24) u88 88),Z1016,Z1016⟩,⟨Z2189,(R Z7671 u104 104),Z2189,Z2189⟩,Z3418,(R Z4834 u112 112)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5274 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R (R Z6951 u24 24) u70 70) u88 88),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,Z2645,Z3763⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R (R (R Z5531 u26 26) u90 90) u126 126),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7254 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2886,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R u15 Z761 15),Z5984,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R (R Z7519 u24 24) u88 88),Z1977,Z1977⟩,(R u63 Z3247 63),(R Z4692 u126 126)⟩,⟨⟨Z1063,(R Z6576 u104 104),Z1063,Z1063⟩,⟨Z2250,Z7736,Z2250,Z2250⟩,Z3496,(R (R Z4894 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5113 u26 26) u78 78) u90 90) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z6752 u82 82),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,(R u113 Z2525 113),Z3615⟩,⟨⟨(R u15 Z309 15),(R (R Z5334 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1494,(R Z7035 u70 70),Z1494,Z1494⟩,(R u113 Z2731 113),Z3858⟩,⟨⟨(R u76 Z605 76),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1808,(R (R Z7310 u24 24) u88 88),Z1808,Z1808⟩,(R u113 Z2955 113),(R (R Z4372 u26 26) u90 90)⟩,⟨⟨Z917,(R (R (R Z6178 u24 24) u82 82) u88 88),Z917,Z917⟩,⟨(R Z2053 u38 38),(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u63 Z3270 63),(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5193,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1248,Z6829,Z1248,Z1248⟩,(R u49 Z2543 49),Z3651⟩,⟨⟨(R Z377 u24 24),(R (R Z5378 u100 100) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1528,(R Z7155 u104 104),Z1528,Z1528⟩,(R u102 Z2789 102),Z3982⟩,⟨⟨(R u15 Z630 15),(R Z5709 u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1828,(R (R Z7406 u24 24) u88 88),Z1828,Z1828⟩,(R u127 Z3061 127),(R (R (R Z4415 u26 26) u90 90) u124 124)⟩,⟨⟨Z978,(R (R Z6354 u24 24) u88 88),Z978,Z978⟩,⟨(R u106 Z2171 106),Z7649,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3359,(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5229 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1376,(R Z6891 u70 70),Z1376,Z1376⟩,(R u49 Z2608 49),Z3706⟩,⟨⟨(R u65 Z440 65),(R Z5467 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1627 u24 24),(R (R (R Z7210 u24 24) u82 82) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z2846 127),(R (R Z4170 u78 78) u109 109)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5782 u100 100) u109 109) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3163 127),(R (R Z4582 u100 100) u124 124)⟩,⟨⟨(R Z1021 u88 88),(R (R Z6396 u24 24) u88 88),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2214,Z7687,Z2214,Z2214⟩,Z3455,(R Z4860 u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5289,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u76 Z1428 76),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u76 Z1428 76),(R u76 Z1428 76)⟩,Z2666,Z3774⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z5540 u26 26) u90 90) u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7262 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2909 u88 88) u104 104),(R Z4274 u100 100)⟩,⟨⟨(R u15 Z768 15),Z6024,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2002,(R (R Z7523 u24 24) u88 88),Z2002,Z2002⟩,(R u127 Z3251 127),(R (R Z4714 u112 112) u124 124)⟩,⟨⟨Z1072,Z6596,Z1072,Z1072⟩,⟨Z2312,(R Z7753 u104 104),Z2312,Z2312⟩,Z3517,(R (R (R Z5059 u26 26) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5136 u78 78) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z6776,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,(R u113 Z2529 113),Z3620⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1499,(R Z7061 u104 104),Z1499,Z1499⟩,(R u113 Z2739 113),Z3864⟩,⟨⟨(R u76 Z609 76),(R (R (R (R Z5586 u26 26) u90 90) u124 124) u126 126),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1814 u100 100),(R (R Z7317 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2965,(R (R Z4380 u26 26) u90 90)⟩,⟨⟨Z951,(R Z6204 u82 82),Z951,Z951⟩,⟨(R u106 Z2112 106),(R (R Z7559 u24 24) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3274 63),Z4786⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5198 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1274,Z6836,Z1274,Z1274⟩,(R u49 Z2547 49),Z3663⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R Z5393 u112 112),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R (R Z1550 u78 78) u126 126),(R Z7180 u82 82),(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,(R u102 Z2798 102),Z4002⟩,⟨⟨Z682,(R (R Z5716 u100 100) u126 126),Z682,Z682⟩,⟨Z1832,Z7425,Z1832,Z1832⟩,Z3085,Z4458⟩,⟨⟨Z985,(R (R Z6366 u24 24) u88 88),Z985,Z985⟩,⟨(R u106 Z2176 106),(R Z7660 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3380,(R (R Z4820 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5234 u26 26) u90 90) u126 126),Z141,Z141⟩,⟨Z1390,(R (R (R Z6910 u70 70) u82 82) u104 104),Z1390,Z1390⟩,(R u113 Z2622 113),Z3739⟩,⟨⟨(R u65 Z452 65),(R (R Z5510 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1631 u24 24),(R Z7229 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z2852 127),Z4192⟩,⟨⟨(R u79 Z751 79),(R (R Z5786 u100 100) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1907 102),(R (R Z7510 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R Z3200 u46 46),(R Z4634 u112 112)⟩,⟨⟨Z1038,Z6474,Z1038,Z1038⟩,⟨Z2236,Z7694,Z2236,Z2236⟩,Z3462,(R Z4865 u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5308 u112 112) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1452,(R Z6973 u70 70),Z1452,Z1452⟩,Z2680,Z3817⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5546 u26 26) u90 90) u100 100) u109 109),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,(R Z7271 u82 82),Z1712,Z1712⟩,(R u49 Z2920 49),(R Z4294 u109 109)⟩,⟨⟨Z811,(R (R (R Z6048 u24 24) u70 70) u88 88),Z811,Z811⟩,⟨(R Z2028 u104 104),(R (R Z7528 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3255 127),(R Z4726 u126 126)⟩,⟨⟨Z1081,(R Z6636 u104 104),Z1081,Z1081⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7784,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3536,(R Z5070 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5149 u78 78) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R (R Z6796 u24 24) u88 88),Z1167,Z1167⟩,(R u113 Z2533 113),Z3637⟩,⟨⟨(R u79 Z343 79),(R Z5350 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1504,(R (R Z7086 u24 24) u88 88),Z1504,Z1504⟩,Z2750,Z3875⟩,⟨⟨(R u76 Z613 76),(R (R Z5613 u100 100) u112 112),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1820,(R Z7336 u104 104),Z1820,Z1820⟩,(R (R Z2990 u26 26) u42 42),(R (R Z4400 u26 26) u90 90)⟩,⟨⟨Z965,(R (R Z6238 u24 24) u88 88),Z965,Z965⟩,⟨(R Z2135 u109 109),(R (R Z7566 u24 24) u88 88),(R Z2135 u109 109),(R Z2135 u109 109)⟩,Z3318,Z4793⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5205,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1285 u90 90),Z6845,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2551 49),Z3680⟩,⟨⟨Z406,(R Z5409 u109 109),Z406,Z406⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7195 u82 82) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2815 63),(R Z4046 u126 126)⟩,⟨⟨(R u15 Z727 15),(R Z5762 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1836,(R (R Z7490 u24 24) u88 88),Z1836,Z1836⟩,Z3094,Z4522⟩,⟨⟨(R Z996 u24 24),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z7666,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3397,(R (R (R Z4824 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5269 u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1399,(R (R (R Z6947 u24 24) u70 70) u88 88),Z1399,Z1399⟩,(R u113 Z2633 113),Z3759⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R (R Z5521 u26 26) u90 90),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R Z1654 u88 88),(R Z7236 u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2882 u24 24),Z4224⟩,⟨⟨(R u79 Z755 79),(R (R Z5834 u112 112) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1956 102),(R (R Z7514 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u63 Z3232 63),(R Z4678 u112 112)⟩,⟨⟨Z1052,Z6548,Z1052,Z1052⟩,⟨Z2241,Z7724,Z2241,Z2241⟩,Z3489,(R Z4879 u112 112)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5316,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1471,(R Z6979 u70 70),Z1471,Z1471⟩,(R Z2696 u100 100),Z3830⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5550 u26 26) u90 90) u100 100) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u42 42),(R (R Z7276 u82 82) u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2930 49),Z4302⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6114 u24 24) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2037,(R (R Z7536 u24 24) u88 88),Z2037,Z2037⟩,(R u127 Z3260 127),(R (R Z4764 u78 78) u112 112)⟩,⟨⟨Z1085,Z6684,Z1085,Z1085⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7822 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3560,(R (R Z5078 u78 78) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18593 ok18593)
