import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30336 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 7748515297854340235284) (lf 90117)) (node (lf 990878240020267148) (lf 981886984287633466) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 7379508371979579588652) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1004418177973239864) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13745036271623) (lf 3162451) (lf 11141021734) (lf 13745036271623)) (node (lf 100617059360903) (lf 102264245534736) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695889) (lf 1008926169741606996) (lf 1695889) (lf 1695889)) (node (lf 7986913395) (lf 1044943978019749958) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745239183) (lf 3391869) (lf 14497136710) (lf 11745239183)) (node (lf 102816619602099) (lf 131948912050200) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626206978123) (lf 891789698409218060) (lf 67626206978123) (lf 67626206978123)) (node (lf 136904835801273) (lf 7748299118475156291592) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 810733704834072708) (lf 1008895937198424092) (lf 1044953874899468370) (lf 810733704834072708)) (node (lf 136351858475188) (lf 11677630510) (lf 136351858475188) (lf 136351858475188)) (node (lf 843877) (lf 945846088077295652) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 8560280116893024223240) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3506479) (lf 91270471270436) (lf 1204363)) (node (lf 1564827) (lf 1080973874818842696) (lf 1564827) (lf 1564827)) (node (lf 119310502125705) (lf 8265123224305089069100) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 14966931530) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3244381) (lf 8560181056392919564330) (lf 2885787659)) (node (lf 129204361732267) (lf 1008885487811166224) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618231379) (lf 666607518017028104) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867109) (lf 111057922941002) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731940489) (lf 734172510832263184) (lf 127558113624156) (lf 9731940489)) (node (lf 64324987412517) (lf 10469507100) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 1004393986301149204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 8560054936911655288840) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619751945) (lf 548928) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004372998078618) (lf 117659958689846) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892515) (lf 1004410480183771174) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 7305676342096147333132) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 127554355527716) (lf 4630814725)) (node (lf 6509830161) (lf 136352529055828) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 900818887158333492) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211051) (lf 1826924) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944059559947) (lf 3342691) (lf 118759202127922) (lf 15944059559947)) (node (lf 95119232770189) (lf 13422362648) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135158293) (lf 891817738707189768) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 127557845188703) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 945863681672626244) (lf 12013707411)) (node (lf 1499191) (lf 927827290380304412) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441811996) (lf 1004413777510744084) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14020102025499227553884) (lf 14496628744) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361555) (lf 15033172035) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 16643981376) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 882798991828877354) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 891789699281633292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 990910676283916324) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 1117024662070427760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832672909) (lf 138546787287104) (lf 14832672909) (lf 14832672909)) (node (lf 8855513644349823500462) (lf 990899676537126980) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246853) (lf 3506545) (lf 8560181064089500958776) (lf 10537246853)) (node (lf 16174669997) (lf 837768490630152216) (lf 16174669997) (lf 16174669997)) (node (lf 8191327264458147414166) (lf 1004384090159480844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 127556167565416) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 123158389325848) (lf 990910678565617734) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 9298275991627431346204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 860280998322323492) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 891787500258377736) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10477894764999764770828) (lf 107214598045750) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026930679425286276) (lf 16643981396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 882810542271004722) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 93468420816916) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 8117459186528457113620) (lf 155655)) (node (lf 270351) (lf 1080966176089964602) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 927836086473326636) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 105015709368376) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 101166478721066) (lf 79791760533807327459983364)) (node (lf 1035927981531652258) (lf 117657408552976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16175079631) (lf 1135043453861691476) (lf 16175079631) (lf 16175079631)) (node (lf 7986896947) (lf 122608834936902) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 3539325) (lf 120959835799626) (lf 11745222791)) (node (lf 133603213615283) (lf 1008919572671741976) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825607806998102042) (lf 118756651819020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121531562716496056) (lf 90169080578056) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1677910023) (lf 11544059948) (lf 990907374527807570) (lf 1677910023)) (node (lf 32439015923739) (lf 12080119860) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 990896932388569124) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 1044909888126124040) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3326259) (lf 97867541135396) (lf 1597587)) (node (lf 1826967) (lf 963883583041880142) (lf 1826967) (lf 1826967)) (node (lf 128107668906181) (lf 819754092523339828) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764498567338) (lf 1769663) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5033385995) (lf 3375457) (lf 7231952437086679138354) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 1134986279256752144) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020455122562727954) (lf 1004392885984198664) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329300565) (lf 122610043732050) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1187977) (lf 878301992559493136) (lf 15570206824) (lf 1187977)) (node (lf 64325255864341) (lf 117658213859356) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 860288693830090772) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 972875385174114312) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428896601853558792) (lf 13422362691) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 532543) (lf 138550679928886) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 990883183862710310) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 107761535320076) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 972885282657959972) (lf 13221568645)) (node (lf 123156108116112) (lf 1008923977362178134) (lf 123156108116112) (lf 123156108116112)) (node (lf 14698504331) (lf 1080962874132299828) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 1826932) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 3342697) (lf 14497022008) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 15033171992) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 118756383383560) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 14497079412) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1597464) (lf 118760410087492) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1134992876326354972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 122610043224084) (lf 16980353243) (lf 16980353243)) (node (lf 17181942010) (lf 9127755784) (lf 17181942010) (lf 17181942010))) (node (node (lf 12550627475) (lf 16644595832) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 119860189937736) (lf 1614019) (lf 1614019)) (node (lf 127558718357668) (lf 1004418177033715754) (lf 127558718357668) (lf 127558718357668)) (node (lf 3293453) (lf 990910674673303564) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 990882085760368676) (lf 4765048839)) (node (lf 125906229502117) (lf 702640708586242064) (lf 125906229502117) (lf 125906229502117)) (node (lf 43435743043599) (lf 1135030259721961536) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323242088) (lf 107764958199876) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3277173) (lf 1044953873154637880) (lf 1171471)) (node (lf 16107552940) (lf 981883680853491736) (lf 16107552940) (lf 16107552940)) (node (lf 123709622509769) (lf 747674510333100044) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872528070710259515496) (lf 6272523563778688778248) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 83417800140907063963435012) (lf 10469269532) (lf 990900777458040902) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 109962706092076) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 1004400584444756004) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 8117477194329896861704) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875768844) (lf 981891933365026870) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98530627489893313900199942) (lf 138552827412566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 1004418177570586674) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 7231952420594004721684) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 945837293393559572) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 113260637044800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857281671176) (lf 1116987273641459756) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1117024664621465800) (lf 13154902084) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 900799099506311300) (lf 3539287) (lf 111062083518506) (lf 900799099506311300)) (node (lf 1400875) (lf 136349106503696) (lf 1400875) (lf 1400875)) (node (lf 1646737) (lf 9298240000213807661152) (lf 1646737) (lf 1646737)) (node (lf 16577880243) (lf 945866978798223434) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 3441023) (lf 14497235026) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 1008926169741606936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139035) (lf 1044940126306500620) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615723) (lf 8117306057544056471560) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 12080930868) (lf 127557845221480) (lf 12282159251)) (node (lf 11585104751532957909018) (lf 123157382692916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892581) (lf 1044925280483532836) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 7748299120674179547148) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 101166076067876) (lf 1409359877)) (node (lf 2214830105) (lf 1117005970372755534) (lf 2214830105) (lf 2214830105)) (node (lf 128107668906121) (lf 837768491032854580) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930661) (lf 14764728412) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476770955) (lf 3490145) (lf 111062620389426) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 10469212184) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 1004403881100640264) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582258228) (lf 115461539594322) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1812111379) (lf 900809545336029200) (lf 972886384317087812) (lf 1812111379)) (node (lf 101716973740197) (lf 138548935098396) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605853) (lf 9932890132) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 7305739390291907379208) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946378259) (lf 13825065027) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 131953878499386) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 122606687453222) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 127552744914956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 972886382169604132) (lf 11074183301)) (node (lf 352291) (lf 1008926176385433690) (lf 352291) (lf 352291)) (node (lf 1810635) (lf 100061195796534) (lf 1810635) (lf 1810635)) (node (lf 16175194343) (lf 909834889686761540) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652997286160605188) (lf 3342701) (lf 12348981304) (lf 9887652997286160605188)) (node (lf 11142328850567594819598) (lf 810742494416699416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 1044940126038065160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 120959097733212) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 13086752792) (lf 1044942873474957380) (lf 1220629)) (node (lf 135802102669491) (lf 981870486714220572) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101304989) (lf 1044916484390510612) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 8117450172732132589576) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 1080958479508570156) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 138551887888456) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 105014769844266) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 990868891620835340) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 101166210285606) (lf 13355786375)) (node (lf 1026919682161262724) (lf 79170474541072) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040714443) (lf 8855446071655795523656) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200706664) (lf 122608700784708) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301739535) (lf 3375481) (lf 111063828348996) (lf 5301739535)) (node (lf 16107536528) (lf 1135006070465789976) (lf 16107536528) (lf 16107536528)) (node (lf 1117015867454570696) (lf 860288693293219852) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710259417144) (lf 7748263089678137262088) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83418980840616371454885892) (lf 837759151358033948) (lf 990910678834053194) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 119858310889516) (lf 35737953542169) (lf 35737953542169)) (node (lf 12987084341976450695200) (lf 14966620196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 8117513223126915891208) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 1135014320695902262) (lf 88521223348365) (lf 88521223348365)) (node (lf 118210990497927) (lf 131956428636256) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 122607492759602) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 108861583835156) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 118757188861972) (lf 1138823)) (node (lf 1564833) (lf 109964249694280) (lf 1564833) (lf 1564833)) (node (lf 14564270279) (lf 9298059827641410191404) (lf 14564270279) (lf 14564270279)) (node (lf 7315742795) (lf 13288333382) (lf 7315742795) (lf 7315742795))) (node (node (lf 109960827576452) (lf 3473755) (lf 11409391658) (lf 109960827576452)) (node (lf 90068884478223274941366282) (lf 8264916043329066860560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079625) (lf 14967046207) (lf 16175079625) (lf 16175079625)) (node (lf 1126035163082014898) (lf 990902975072010314) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1224996691971784712) (lf 89620667195420) (lf 14765719644) (lf 1224996691971784712)) (node (lf 31339638579237) (lf 94568469331996) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407790235) (lf 122604942688268) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 91268592222216) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 12483584058) (lf 127551134335080) (lf 14429905047)) (node (lf 138001260109979) (lf 12214337590) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 105014367256612) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 7305649320498383061004) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 828752499174735908) (lf 2483134469)) (node (lf 2214797329) (lf 119859854393428) (lf 2214797329) (lf 2214797329)) (node (lf 58829174300683) (lf 1008905279020466228) (lf 58829174300683) (lf 58829174300683)) (node (lf 13429788193594314407980) (lf 15571083368) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624369291) (lf 3195235) (lf 11946262578) (lf 13624369291)) (node (lf 59926403964941) (lf 11677319192) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 14966390792) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 122609640308818) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 963877532305375248) (lf 7748542345840383574084) (lf 3422773267)) (node (lf 101167217918116) (lf 810733700471226396) (lf 101167217918116) (lf 101167217918116)) (node (lf 68725718556701) (lf 891817739512496148) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492573) (lf 107761266884616) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3959644179) (lf 14631067738) (lf 3959644179) (lf 3959644179)) (node (lf 1441222253865320504) (lf 14362001472) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315693637) (lf 11409023018) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 972885281047347212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3293509) (lf 972888581192892452) (lf 1105927)) (node (lf 1400995) (lf 1080987068958376032) (lf 1400995) (lf 1400995)) (node (lf 14832722061) (lf 981886979388473402) (lf 14832722061) (lf 14832722061)) (node (lf 16040943791) (lf 1004418178778546244) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293082253) (lf 3408241) (lf 8117450199120411656248) (lf 95118293082253)) (node (lf 11745419407) (lf 1008900880973791256) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748119) (lf 122604674187272) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 122610311397468) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 117658683621400) (lf 972892981521170502) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 8265123215508996046876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 105013293514772) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 7453376393276635529224) (lf 1007727) (lf 1007727))) (node (node (lf 51129237069845) (lf 1008913530592428078) (lf 51129237069845) (lf 51129237069845)) (node (lf 97926681115941660810297348) (lf 138552290541646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 11945893938) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 972867689397911572) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3440975) (lf 14496874534) (lf 13355901063)) (node (lf 10846928735012479320070) (lf 702640712344371216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8781650092016033906830) (lf 1135020364117213262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 122610043633734) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301723143) (lf 3539321) (lf 127556503011396) (lf 5301723143)) (node (lf 63225878437907) (lf 109955995140120) (lf 63225878437907) (lf 63225878437907)) (node (lf 1117015867454570696) (lf 14966423564) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775325369) (lf 630578721870413832) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 810733704834072708) (lf 927848736091652124) (lf 990902976481296458) (lf 810733704834072708)) (node (lf 136901614297269) (lf 138550008840236) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709890961569) (lf 891802892548751396) (lf 123709890961569) (lf 123709890961569)) (node (lf 2023615) (lf 990910674404868104) (lf 2023615) (lf 2023615))) (node (node (lf 720662262378037388) (lf 927848738104918074) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7896134315035445444742) (lf 138554572243056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757368004680) (lf 1004410481391730744) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473695) (lf 120956211920916) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 972885281584218132) (lf 155653)) (node (lf 990879889489035404) (lf 981891933633462330) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729259987013) (lf 8264952087519248678956) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 118760075100216) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13745036271621) (lf 3227987) (lf 972888581327110182) (lf 13745036271621)) (node (lf 127005875364007) (lf 9664200720) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101190345) (lf 1135026961187029076) (lf 15101190345) (lf 15101190345)) (node (lf 8255348851) (lf 1044943972181205062) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892722831) (lf 3416479) (lf 120959567364166) (lf 13892722831)) (node (lf 100617462112403) (lf 136347495432216) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398212635) (lf 909832137485139980) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315186392) (lf 6272631650169745866760) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 98966516703364) (lf 1008913529384468508) (lf 118761349546066) (lf 98966516703364)) (node (lf 16644513974) (lf 123156980039726) (lf 16644513974) (lf 16644513974)) (node (lf 876645) (lf 1004418176631062564) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 990866692060708872) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3162419) (lf 972868789983297572) (lf 1335435)) (node (lf 1826971) (lf 1117002671837872200) (lf 1826971) (lf 1826971)) (node (lf 14564270277) (lf 9298140892434703007788) (lf 14564270277) (lf 14564270277)) (node (lf 16846250187) (lf 14094426194) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3277149) (lf 891806191956049962) (lf 5033271307)) (node (lf 102815948431499) (lf 8265042144118633463824) (lf 102815948431499) (lf 102815948431499)) (node (lf 63227757748243) (lf 1004384089891045384) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867093) (lf 122609103372362) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940489) (lf 10939924496) (lf 14764834908) (lf 9731940489)) (node (lf 64324987412501) (lf 109961632350236) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 860280997248581652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 765686710691774472) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 1597504) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998013082) (lf 123157516910646) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 909818390569893926) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281824) (lf 97865930522636) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 11006738468) (lf 9463472261)) (node (lf 6510092321) (lf 138551552344148) (lf 6510092321) (lf 6510092321)) (node (lf 14698537163) (lf 8265042163909842763828) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 950335) (lf 7584211047) (lf 7584211047))) (node (node (lf 24740957888523) (lf 3178857) (lf 107764488110136) (lf 24740957888523)) (node (lf 11611185293) (lf 13825064984) (lf 11611185293) (lf 11611185293)) (node (lf 64327672045637) (lf 909832137216704520) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896983) (lf 14496399455) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 990910678431400004) (lf 14161191059)) (node (lf 31339772796967) (lf 85767544635420) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 945860935041040404) (lf 15101305051) (lf 15101305051)) (node (lf 14020088513050675347548) (lf 120955406614536) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10537361547) (lf 15033983072) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 16912449600) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1004410480452206634) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 972892977628856332) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 1044953871812460580) (lf 2617368583)) (node (lf 10773348927598900822020) (lf 1135039058432458864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120959836651660) (lf 1008926169741606976) (lf 120959836651660) (lf 120959836651660)) (node (lf 1974385) (lf 1004423676336767044) (lf 1974385) (lf 1974385))) (node (node (lf 11610988677) (lf 3539313) (lf 891813889074315320) (lf 11610988677)) (node (lf 16174669969) (lf 98960341893144) (lf 16174669969) (lf 16174669969)) (node (lf 9076798002144061571222) (lf 860277698176778252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295481) (lf 12818743404) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46730922074117) (lf 131954482479128) (lf 1044953874094161990) (lf 46730922074117)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 765702102982148132) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 891787500795248648) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875818004) (lf 900827140072210486) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 16912449620) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1004410480989077554) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 97866467393556) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 972888580119150612) (lf 155659)) (node (lf 221207) (lf 1080971125435793466) (lf 221207) (lf 221207)) (node (lf 1477237857281687620) (lf 94563637657644) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1117024664621465828) (lf 105015709433912) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9740205138888510980100) (lf 3408215) (lf 972878685990748202) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 119856431841296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174932113) (lf 8265123247394833252438) (lf 16174932113) (lf 16174932113)) (node (lf 8255332403) (lf 108864469893190) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 3359103) (lf 127556905664586) (lf 13892968591)) (node (lf 133602945163411) (lf 119852807913496) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 122610043158540) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302006923448) (lf 7231862342004387381256) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3691192343) (lf 13087637548) (lf 1044950570056351826) (lf 3691192343)) (node (lf 67623924949035) (lf 109963242962996) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 990882084351082532) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 74774576201736) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7231925407792333471780) (lf 7158066364012550996100)) (node (lf 1564815) (lf 981897981551394894) (lf 1564815) (lf 1564815)) (node (lf 15638143177) (lf 819754093865517108) (lf 15638143177) (lf 15638143177)) (node (lf 68727060930667) (lf 1769567) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033517067) (lf 3408225) (lf 7305739413381651562546) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 8265123208911926280208) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410953375891) (lf 860280996443275272) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329169461) (lf 990907379560972370) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1319057) (lf 837759150552727568) (lf 950380) (lf 1319057)) (node (lf 64324987297813) (lf 119857237147676) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555816989) (lf 1004403881905946644) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 801715508247674888) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 13423370312) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516155) (lf 12482773050) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 1004423674323501094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 111060070252556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 8560172045895129923620) (lf 10000375941)) (node (lf 1335331) (lf 1080981571400237142) (lf 1335331) (lf 1335331)) (node (lf 15772246155) (lf 1135006070466052148) (lf 15772246155) (lf 15772246155)) (node (lf 7449731119) (lf 891820491177246788) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652990688889487364) (lf 3178861) (lf 120958627840056) (lf 9887652990688889487364)) (node (lf 61026049810471) (lf 16107044888) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544200348022960848916) (lf 122610043125768) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 14967046260) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 107214597963800) (lf 8560280149878373056580) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 8043681221830785957916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 990896931314827284) (lf 14832853149) (lf 14832853149)) (node (lf 140754468946140) (lf 7453367386077380771848) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698111123) (lf 16912769148) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 123158724870216) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 122610043404330) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 1044953870201847820) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 1044925280752042020) (lf 9597689991)) (node (lf 810742502000967812) (lf 9663873040) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12322920488879339945998) (lf 1135039055815114816) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 107759388057668) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973579) (lf 3309941) (lf 118759604715576) (lf 1140973579)) (node (lf 131953073684624) (lf 1008905279020367896) (lf 131953073684624) (lf 131953073684624)) (node (lf 136904298930391) (lf 1004393985764278284) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445950943288) (lf 76974940848136) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980732527781374738436) (lf 10940022812) (lf 1044943972449714246) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 113261241024556) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 860288694903832612) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 8560199052099731406856) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 1008913531129298998) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 123159932829786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 122610043469874) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 7748461254658811691028) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 990910675210174484) (lf 1204357)) (node (lf 1319067) (lf 123156241842240) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 1135001672419377196) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621449416) (lf 13154115652) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 900799099506311300) (lf 3359067) (lf 14496907306) (lf 900799099506311300)) (node (lf 32438747504683) (lf 138548129792016) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974497) (lf 9298276029010826690656) (lf 1974497) (lf 1974497)) (node (lf 16846315731) (lf 118760812568650) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143082815497) (lf 3506559) (lf 120960372670546) (lf 18143082815497)) (node (lf 8929061900174174208146) (lf 1080987063388209176) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855819) (lf 105012756578316) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 8560027915313891016712) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 13087703092) (lf 127557845287016) (lf 14429642899)) (node (lf 11585104751532957843482) (lf 131953475846196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925349) (lf 105014367191076) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 8117234002149041668108) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 7231952429390097743908) (lf 2483101701)) (node (lf 2214830097) (lf 1135020368882270286) (lf 2214830097) (lf 2214830097)) (node (lf 8560262138234951729288) (lf 900818886352961588) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930605) (lf 14967079004) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3514795) (lf 14496972850) (lf 13624254603)) (node (lf 1417261) (lf 85766202163224) (lf 1417261) (lf 1417261)) (node (lf 1089990970752647314) (lf 9127321608) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434528969722038816768052) (lf 115455969452114) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422724115) (lf 900827137522073616) (lf 8560181070686570725444) (lf 3422724115)) (node (lf 101716973740181) (lf 6641602571436743295004) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057749) (lf 14966489108) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732084829) (lf 972878683709046792) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1946378251) (lf 13826023502) (lf 1946378251) (lf 1946378251)) (node (lf 1564855) (lf 13422362688) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 122606687518758) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 9396125708) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 8560181053094384680996) (lf 13221666949)) (node (lf 417827) (lf 1080983770423492698) (lf 417827) (lf 417827)) (node (lf 1663117) (lf 1008906378532094006) (lf 1663117) (lf 1663117)) (node (lf 16175194319) (lf 909834883244310596) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293049483) (lf 3211631) (lf 7305793459875714990136) (lf 95118293049483)) (node (lf 11745452199) (lf 94562295316504) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248573974) (lf 1044909887320743944) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 120953527591004) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 109964249595928) (lf 107759925035076) (lf 15944596496403)) (node (lf 101717107859607) (lf 1008892084881096732) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 105013293449236) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 8560172030501967134728) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 878301994572759086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910847266882) (lf 13825114190) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7986798631) (lf 122606955888682) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 1044912086612508684) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 972878685722312742) (lf 11208351879)) (node (lf 1368103) (lf 1008885487810838544) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 9298167929425630068808) (lf 16040714439) (lf 16040714439)) (node (lf 16175194345) (lf 909835989198389318) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239499) (lf 3424633) (lf 115461874925636) (lf 3154239499)) (node (lf 1466419) (lf 100059853537304) (lf 1466419) (lf 1466419)) (node (lf 123159866687688) (lf 1004403881369075724) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872528070710125199416) (lf 972854494452875272) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 83418980840616371656237060) (lf 878304192388087836) (lf 1044953874362597450) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 123156845821996) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695200) (lf 882810541331480612) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 8560235080896750436360) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 102265520652346) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 136354475212896) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820872) (lf 122607492825138) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 111060607123476) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 8560280123490093989908) (lf 1204359)) (node (lf 1826977) (lf 963880284506996808) (lf 1826977) (lf 1826977)) (node (lf 15638012103) (lf 8265069181109560524844) (lf 15638012103) (lf 15638012103)) (node (lf 7315742763) (lf 14966898758) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3490139) (lf 11409457194) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 810727102059282448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16175079569) (lf 860264503768612872) (lf 16175079569) (lf 16175079569)) (node (lf 68727597867123) (lf 1044946177043005514) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971768328) (lf 1335363) (lf 15571026024) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 95667980976156) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 860277698713649172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 93467615510536) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 13087752250) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260044443) (lf 109963377180726) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 122606553301028) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 972867688861040652) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 107763145932836) (lf 4630618117)) (node (lf 4362346521) (lf 123156241842260) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 1080962874132135988) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788191944845590572) (lf 884799) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624500363) (lf 3228003) (lf 11946328114) (lf 13624500363)) (node (lf 59926403915789) (lf 12080021528) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995624981) (lf 882810539452432392) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147507) (lf 120960775348316) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570453523) (lf 981891930814890000) (lf 972892981386952772) (lf 5570453523)) (node (lf 101167217918100) (lf 8264952078723155656732) (lf 101167217918100) (lf 101167217918100)) (node (lf 12839492374438441861204) (lf 1004411578487455764) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329366109) (lf 108860778528776) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107127827) (lf 14631329882) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705568800) (lf 14630469696) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693605) (lf 12819185706) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 8560172032700990390284) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 972892979239469092) (lf 1006706695)) (node (lf 1466531) (lf 1117015863829921888) (lf 1466531) (lf 1466531)) (node (lf 1810629) (lf 8265123232001670463546) (lf 1810629) (lf 1810629)) (node (lf 16040911055) (lf 118760409915460) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279629) (lf 3441009) (lf 8560172056890246201400) (lf 10537279629)) (node (lf 16040452263) (lf 1080958476085461016) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 105012488208392) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 127556167499880) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509587) (lf 117660831105048) (lf 8117513257211776352326) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 9298140883638609985564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 122605479559188) (lf 794719) (lf 794719)) (node (lf 1007679) (lf 7748524298456525225992) (lf 1007679) (lf 1007679))) (node (node (lf 18143888187405) (lf 1116999921649516590) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565910645915652) (lf 14362001492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 12819251250) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 8117306064141126238228) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 120957419880486) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 94567664025616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695945) (lf 8265105228598277226574) (lf 1695945) (lf 1695945)) (node (lf 1974505) (lf 990900782491205702) (lf 1974505) (lf 1974505))) (node (node (lf 5301985295) (lf 3187075) (lf 13154222148) (lf 5301985295)) (node (lf 92487031319406406334308386) (lf 113254932676632) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 136354476007624) (lf 882810539720867852) (lf 136354476007624) (lf 136354476007624)) (node (lf 141303956185305) (lf 630578722407284744) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85771907383428) (lf 89620667334684) (lf 1044946172009840714) (lf 85771907383428)) (node (lf 12416630964) (lf 100067235512366) (lf 12416630964) (lf 12416630964)) (node (lf 17248821465) (lf 909832139095752740) (lf 17248821465) (lf 17248821465)) (node (lf 1958111) (lf 1044953869933412360) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 102265520816186) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486430125394151096454) (lf 138555109113976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 891817741928415288) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 127553281785876) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 8117450179329202356244) (lf 548869)) (node (lf 270363) (lf 1008908582051905594) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 118759604609080) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 40133852274697) (lf 3277139) (lf 118758396756006) (lf 40133852274697)) (node (lf 127005875298439) (lf 109960827043856) (lf 127005875298439) (lf 127005875298439)) (node (lf 16174932169) (lf 1080987063388209236) (lf 16174932169) (lf 16174932169)) (node (lf 7852679251) (lf 108864469827654) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 3441021) (lf 127556637229126) (lf 11745222795)) (node (lf 133602945179827) (lf 138546787123224) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961242) (lf 945860934504169484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186360) (lf 6567779555349635563528) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 1080953531236483100) (lf 118761349611602) (lf 1237015)) (node (lf 16644513972) (lf 136351119769646) (lf 16644513972) (lf 16644513972)) (node (lf 942181) (lf 118758262431780) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 990866692597579784) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3277107) (lf 93469494558756) (lf 1597579)) (node (lf 1237135) (lf 1135017070347386952) (lf 1237135) (lf 1237135)) (node (lf 15638012101) (lf 9298167914032467279916) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 14093639762) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3342685) (lf 1044928579286925354) (lf 2885804043)) (node (lf 102816082649227) (lf 981863889644453904) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 860277697908342792) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 111063493148746) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715085) (lf 13087408144) (lf 14764900444) (lf 10805715085)) (node (lf 31339638464533) (lf 113260167282716) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 1004396185324437524) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 6789203534629336137736) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330320810210796666888) (lf 13422362659) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227823600260169882) (lf 131953610063926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 1004418176765280294) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 101164465455116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 11006804004) (lf 10000343173)) (node (lf 10805813393) (lf 981902379597906006) (lf 10805813393) (lf 10805813393)) (node (lf 15772278987) (lf 8265069185507607035956) (lf 15772278987) (lf 15772278987)) (node (lf 7584211023) (lf 1564788) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944059559941) (lf 3211625) (lf 108863999754296) (lf 15944059559941)) (node (lf 95119165653132) (lf 688152) (lf 95119165653132) (lf 95119165653132)) (node (lf 51132995510293) (lf 909801897895477256) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 14967046252) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 1135014318145765392) (lf 1044953873959944260) (lf 12013723795)) (node (lf 30239992635415) (lf 1008892084880932892) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218715) (lf 1004418175557320724) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025498824900700) (lf 127552476479496) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12550643867) (lf 16107462768) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 113263120072776) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 891817740988891178) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 8117513225325939146764) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 118758262538276) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 1135039060579942512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695823) (lf 1135026961187029056) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 1044942878508122180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11611119757) (lf 3178869) (lf 8117513249515194957880) (lf 11611119757)) (node (lf 16174653585) (lf 98961684070424) (lf 16174653585) (lf 16174653585)) (node (lf 9076798002144061472918) (lf 738667311078342668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122665) (lf 5460866824533992112136) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46732801155093) (lf 136352529055768) (lf 118760544305222) (lf 46732801155093)) (node (lf 35737953558581) (lf 102266124582956) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 1004396186398179364) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 7748542312855034740744) (lf 2105591) (lf 2105591))) (node (node (lf 10478164982626875817996) (lf 927848737836482614) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834058006599) (lf 123159664394326) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 891817741525762098) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 972875385979420692) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 972892978165727252) (lf 77978150488493595035746308)) (node (lf 221199) (lf 1116999922454822970) (lf 221199) (lf 221199)) (node (lf 1477220814650114056) (lf 1008900880973955116) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1080992019110461640) (lf 122607895478328) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9740205143286557491204) (lf 3424599) (lf 107763548586026) (lf 9740205143286557491204)) (node (lf 1035927981061849222) (lf 123154966773776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1843401) (lf 9298167939321234718810) (lf 1843401) (lf 1843401)) (node (lf 7718199347) (lf 122608835002438) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 13556875338) (lf 7600842263877932630150)) (node (lf 6863008549520194945170) (lf 123151745450008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 990896930777956364) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058409375531192) (lf 7305649318299359805448) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5838675991) (lf 11678277678) (lf 1044956074325377116) (lf 5838675991)) (node (lf 67623924883483) (lf 113261777895476) (lf 67623924883483) (lf 67623924883483)) (node (lf 942115) (lf 1004423674189283364) (lf 942115) (lf 942115)) (node (lf 8658034785) (lf 6051198665889813790732) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3359031) (lf 7305712384087305895972) (lf 1089541)) (node (lf 1826959) (lf 1008919579315667022) (lf 1826959) (lf 1826959)) (node (lf 14564270217) (lf 8264961099116549947444) (lf 14564270217) (lf 14564270217)) (node (lf 62129722712109) (lf 1827032) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9597722763) (lf 3440993) (lf 107764085456946) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 9298140877041540218896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089990970954113218) (lf 860285394489851912) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389332) (lf 990907373118521426) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1204243) (lf 878304191582781456) (lf 7453376426261984362564) (lf 1204243)) (node (lf 11363716797751741530132) (lf 123155772080156) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718605909) (lf 9932627988) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298289549712696230074) (lf 101164197019656) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345582600) (lf 13825064995) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516151) (lf 109963645616186) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1044957720237375526) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 14496661516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 882795694166409252) (lf 11074117765)) (node (lf 303139) (lf 1117010368419266646) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 8855446060660679245876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 891820484734795844) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887652997286160605194) (lf 3244397) (lf 127555697705016) (lf 9887652997286160605194)) (node (lf 61026049777679) (lf 16643981336) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 990896930509520904) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 1044956072647655516) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 107214866432024) (lf 990899677946413124) (lf 14161436819)) (node (lf 101717107957927) (lf 8265042150715703230492) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 990873288258060308) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980590812) (lf 7748515291257270468616) (lf 16980590812) (lf 16980590812))) (node (node (lf 12550627467) (lf 16913031292) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 131954818023496) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1004423674591936554) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 118756651925516) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 90167738990628) (lf 10134560903)) (node (lf 1026919682631049378) (lf 810727101253746704) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12322920488879339913230) (lf 981894675970031688) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723052) (lf 122608700719172) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973575) (lf 3342709) (lf 990893080876646456) (lf 1140973575)) (node (lf 131953073684624) (lf 1080962874132037656) (lf 131953073684624) (lf 131953073684624)) (node (lf 136903762043081) (lf 860280996711710732) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872528070710259515448) (lf 7231754255613330292744) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83418980840616371656237074) (lf 10469531676) (lf 1044943972986585158) (lf 83418980840616371656237074)) (node (lf 66524816023607) (lf 11543412780) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585337444088922204) (lf 1004403882979688484) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 909801899304763400) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 1080971125167358006) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 131956025983066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 990896933328093234) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 828743703081713684) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1044953870738718740) (lf 1335429)) (node (lf 1319063) (lf 131952334995520) (lf 1319063) (lf 1319063)) (node (lf 119310502125765) (lf 8043681230626878980140) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 14966882372) (lf 1925227) (lf 1925227))) (node (node (lf 109960357789828) (lf 3391835) (lf 120957688315946) (lf 109960357789828)) (node (lf 32438747488267) (lf 774698305040252944) (lf 32438747488267) (lf 32438747488267)) (node (lf 1843345) (lf 105012756471820) (lf 1843345) (lf 1843345)) (node (lf 16846315699) (lf 122610043666506) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224988445433233416) (lf 3539327) (lf 127557442535506) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 1117015860944044056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 76973062479884) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 738665112927502344) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 12215148598) (lf 14496465004) (lf 12282159239)) (node (lf 102816351084699) (lf 136351522422836) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 90167202013220) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 90169349013516) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 7305739405685070168100) (lf 4630585349)) (node (lf 4362346525) (lf 117660831105108) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 927840484519837748) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 15570108479) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3539297) (lf 120958225186866) (lf 11476787339)) (node (lf 24741897609229) (lf 1008892084880637976) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 12818907144) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 122609640243282) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570207763) (lf 927848735286345744) (lf 891820485607211076) (lf 5570207763)) (node (lf 99517816152213) (lf 8043555121041219354652) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332555767837) (lf 882786897200971796) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732019293) (lf 8560117987306438590472) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959660571) (lf 1597524) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 13825065024) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 860285396771553322) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 9396191244) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 891802893421166628) (lf 13221798021)) (node (lf 1351843) (lf 1117012567442522202) (lf 1351843) (lf 1351843)) (node (lf 14832722117) (lf 1116992771199598646) (lf 14832722117) (lf 14832722117)) (node (lf 16175194287) (lf 1004413780731969604) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246859) (lf 3285391) (lf 7748515317645549535288) (lf 10537246859)) (node (lf 11745452175) (lf 900814488306286616) (lf 11745452175) (lf 11745452175)) (node (lf 119311441748167) (lf 105012488142856) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 120954064437311) (lf 16577880279) (lf 16577880279))) (node (node (lf 29138736029715) (lf 113262784528408) (lf 972888583474593862) (lf 29138736029715)) (node (lf 135802102669479) (lf 1080949679992766492) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 81371108990996) (lf 16980353181) (lf 16980353181)) (node (lf 1056879) (lf 882780301003620360) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 107214061338670) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 123159127523406) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6912794663) (lf 105014769909802) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 90169885884436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 107763280150566) (lf 13355835527)) (node (lf 56628540203047) (lf 85771570872336) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893165199) (lf 981897974504915022) (lf 13893165199) (lf 13893165199)) (node (lf 1974511) (lf 909835982755938374) (lf 1974511) (lf 1974511))) (node (node (lf 5301723147) (lf 3449251) (lf 14497120324) (lf 5301723147)) (node (lf 32439284441139) (lf 1008906378532012056) (lf 32439284441139) (lf 32439284441139)) (node (lf 136354476007638) (lf 12818939916) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775456473) (lf 8117197971152999383048) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 99516339626131) (lf 89620667170844) (lf 118760812675146) (lf 99516339626131)) (node (lf 66524279119897) (lf 131952938975276) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585337444088922144) (lf 1004410480049553444) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 945830695786921992) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 900827140340645946) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023044231) (lf 138553498501216) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196226605860044900) (lf 12819300408) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 115458653700116) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 990873289667346452) (lf 1335431)) (node (lf 1269911) (lf 981894683016511560) (lf 1269911) (lf 1269911)) (node (lf 13490512009) (lf 1008900880974118956) (lf 13490512009) (lf 13490512009)) (node (lf 7181262891) (lf 13557555274) (lf 7181262891) (lf 7181262891))) (node (node (lf 1006739467) (lf 3539291) (lf 7305793452179133595690) (lf 1006739467)) (node (lf 102816082665643) (lf 810727103401459728) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080987069697294480) (lf 630578720997998600) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 66528306159669) (lf 1044946171204460618) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9731956877) (lf 136352529055779) (lf 1769580) (lf 9731956877)) (node (lf 64325255864371) (lf 98966515908636) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 738671709124853780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 7231889363602151653384) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 524323) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 113261912113206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 12819152934) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 972868788372684812) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 14496858148) (lf 2483200005)) (node (lf 6509830169) (lf 123158389325908) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 1116991671687970868) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314358828) (lf 1564780) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7453250302387237781643) (lf 3260771) (lf 972885283597484082) (lf 7453250302387237781643)) (node (lf 11611234469) (lf 12214255640) (lf 11611234469) (lf 11611234469)) (node (lf 64327135158341) (lf 882780300131205128) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147495) (lf 122610312216668) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1008895936393117712) (lf 8117513256112264724548) (lf 10134659219)) (node (lf 99517749035156) (lf 8855247889082935050268) (lf 99517749035156) (lf 99517749035156)) (node (lf 12839366271999406669852) (lf 909832138022010900) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419804) (lf 111059801817096) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644171) (lf 15033172003) (lf 3959644171) (lf 3959644171)) (node (lf 1441222253865320480) (lf 15033172032) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564549) (lf 14966669354) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 972886380558991372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 8117513238520078680100) (lf 1543577607)) (node (lf 1351717) (lf 1117015865977405536) (lf 1351717) (lf 1351717)) (node (lf 1613965) (lf 1008916274136809536) (lf 1613965) (lf 1613965)) (node (lf 16040911023) (lf 122610043617348) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611021453) (lf 3457393) (lf 882806689819557944) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 1116987273641295896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 860268902083624972) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 127550597431391) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496389) (lf 119859854393368) (lf 8560235114981610897478) (lf 15944596496389)) (node (lf 9076653869361651925142) (lf 8855446047466539712540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 747687704472633380) (lf 778331) (lf 778331)) (node (lf 974959) (lf 972886380290555912) (lf 974959) (lf 974959))) (node (node (lf 51129505521685) (lf 1008913530995081268) (lf 51129505521685) (lf 51129505521685)) (node (lf 15369576645) (lf 15033172052) (lf 15369576645) (lf 15369576645)) (node (lf 15638257831) (lf 11946156082) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 738671710534139924) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 127554489745446) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 98965710602256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1843407) (lf 8265123242996786741326) (lf 1843407) (lf 1843407)) (node (lf 2105585) (lf 990900776048754758) (lf 2105585) (lf 2105585))) (node (node (lf 9731956875) (lf 3219847) (lf 13154287684) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 5637668888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 882782499154460684) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 6051198663690790535176) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 98966516703378) (lf 107212853379100) (lf 111058459918410) (lf 98966516703378)) (node (lf 136351858475188) (lf 11677466670) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101272225) (lf 909817291058266148) (lf 15101272225) (lf 15101272225)) (node (lf 1958079) (lf 118756383490056) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489084564) (lf 107214866645050) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466154191170060422) (lf 6715425585324827770924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028488) (lf 1004411580903374904) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 9932996628) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 882786898610257940) (lf 90119)) (node (lf 270359) (lf 1008913531397734458) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 900814488306450476) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 122610043519032) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9739988966106397196292) (lf 3424597) (lf 97867943788586) (lf 9739988966106397196292)) (node (lf 819750800901554310) (lf 9664364560) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893181585) (lf 1135030259721961556) (lf 13893181585) (lf 13893181585)) (node (lf 7852679219) (lf 108858899685446) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 3506557) (lf 13288505414) (lf 13892706443)) (node (lf 102816485367955) (lf 1008916274136809496) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357895706) (lf 945832893937762316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315055288) (lf 6789140484234552836104) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1677910035) (lf 1116999920441557020) (lf 8560280157574954451026) (lf 1677910035)) (node (lf 1531963) (lf 100067638165556) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 122610043355172) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 1044909887589253128) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3309875) (lf 7305676355290286866468) (lf 1335443)) (node (lf 1564823) (lf 113262784577614) (lf 1564823) (lf 1564823)) (node (lf 13490495625) (lf 9150593962542034059310) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 14966997074) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033287691) (lf 3318163) (lf 101167015591986) (lf 5033287691)) (node (lf 129205167055019) (lf 1008885487811330064) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438002440724053245970) (lf 738665112055087112) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 122609103437898) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187981) (lf 878297594512916496) (lf 15570141288) (lf 1187981)) (node (lf 64325255864357) (lf 10469670940) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555817045) (lf 1004400583371014164) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 97865662087176) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 13423108168) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 122610043371558) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 972878683977482252) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 7305793448880598712356) (lf 11074084997)) (node (lf 15100813469) (lf 1008923975214694486) (lf 15100813469) (lf 15100813469)) (node (lf 13893197963) (lf 1008905279020630068) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 950367) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 3309929) (lf 115461069619256) (lf 24740957921293)) (node (lf 1433647) (lf 14362001432) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 945860934235734024) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798679) (lf 14496464959) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1335320) (lf 118760410021956) (lf 14161207443)) (node (lf 65424633258023) (lf 1080949679992602652) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890977949) (lf 118757188689940) (lf 123709890977949) (lf 123709890977949)) (node (lf 140754468946140) (lf 9127690248) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698127515) (lf 16107724912) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 13422461000) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 909832139498405930) (lf 15369543845) (lf 15369543845)) (node (lf 3260685) (lf 945832895347048460) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617434119) (lf 3375433) (lf 118758262603812) (lf 2617434119)) (node (lf 99517413499013) (lf 1135043458626453624) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028197556295) (lf 1117015860944044096) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926084186217) (lf 1044942872669577284) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6346382602072256233604) (lf 3228021) (lf 945857084602859576) (lf 6346382602072256233604)) (node (lf 11678351504) (lf 963869282075574296) (lf 11678351504) (lf 11678351504)) (node (lf 9076798001593970114710) (lf 1004392886252634124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 6051162634893771505672) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 138551552344088) (lf 8560280150977884684358) (lf 46732801187861)) (node (lf 31339772813337) (lf 11543248940) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 860285396368900132) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 972888579313844232) (lf 2105583) (lf 2105583))) (node (node (lf 10478164980977407000588) (lf 107214598209590) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821735768226848834) (lf 131955757547606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 909832140035276850) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 101165002326036) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 8117513229723985657876) (lf 1106053)) (node (lf 188431) (lf 109962102112320) (lf 188431) (lf 188431)) (node (lf 1477237857281687560) (lf 1080958476085624876) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1117020816129425608) (lf 13153894463) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 79174032212100) (lf 3490135) (lf 108863060230186) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 131951059927056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974473) (lf 9298276025712291807322) (lf 1974473) (lf 1974473)) (node (lf 16577880275) (lf 945866985240674378) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 3408255) (lf 13556940874) (lf 1187857)) (node (lf 8929061901273753084066) (lf 138546787287064) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 990868890211549196) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 972867688592605192) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 13087653934) (lf 120960775520348) (lf 5838921751)) (node (lf 11585104751532957909034) (lf 12080283700) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 106994141370981130044981282) (lf 1044940127917113380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 81373255860236) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3424567) (lf 972875387053162532) (lf 872488965)) (node (lf 8191210140627507527822) (lf 1080977173353726030) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012041) (lf 9150404814656219037748) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478765) (lf 14764703807) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10403029131) (lf 3473761) (lf 108863597101106) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 9298167898639304491024) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 981902380672499858) (lf 860288693024784392) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389300) (lf 1004423677276291154) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1543675923) (lf 89619861864464) (lf 7748524331441874059332) (lf 1543675923)) (node (lf 11363716797751741415444) (lf 131951865233436) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 51133398294557) (lf 12819005460) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 7231952413996934955016) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 13825761358) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 123157785346106) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 91266713640998) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 120955675049996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 882795694703280164) (lf 13221601413)) (node (lf 319523) (lf 1008926174237950042) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 9298167918430513791028) (lf 1663173) (lf 1663173)) (node (lf 16175194347) (lf 1004411581708681284) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997285959254020) (lf 3260781) (lf 12348915768) (lf 9887652997285959254020)) (node (lf 11142328850567594852366) (lf 16912449560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003799) (lf 990866691188293640) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130791) (lf 1044956066809110620) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 10939269144) (lf 1044942872938086468) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 9298059818845317169180) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980386013) (lf 1044940126843371540) (lf 16980386013) (lf 16980386013)) (node (lf 17181941980) (lf 972885280778911752) (lf 17181941980) (lf 17181941980))) (node (node (lf 14698111115) (lf 107213927120940) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 136352864600136) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1044940128319766570) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 118756651991052) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 97867675353126) (lf 11208302727)) (node (lf 1026915284114751620) (lf 79169132363792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 8265123239698251857992) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723048) (lf 107764958265412) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154255887) (lf 3252619) (lf 108864805060676) (lf 3154255887)) (node (lf 16107552912) (lf 1116991671687872536) (lf 16107552912) (lf 16107552912)) (node (lf 136904298930377) (lf 860285394758287372) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164280) (lf 7305541231908302716936) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83418980840614172431630340) (lf 13087506460) (lf 108859436662854) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 117659287601196) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401457348640) (lf 12819136548) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 972892977360420872) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 1116999922186387510) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 138553095848026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243913) (lf 105015306715186) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490077) (lf 107762072190996) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 118757188796436) (lf 1597573)) (node (lf 1319055) (lf 927851487487967304) (lf 1319055) (lf 1319055)) (node (lf 128106595147973) (lf 8265042159511796252716) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 13289119814) (lf 7449976939) (lf 7449976939))) (node (node (lf 109960827576454) (lf 3440987) (lf 127554758180906) (lf 109960827576454)) (node (lf 58827831894059) (lf 774698306382430224) (lf 58827831894059) (lf 58827831894059)) (node (lf 1974417) (lf 107764958093380) (lf 1974417) (lf 1974417)) (node (lf 16309182643) (lf 990902981514461258) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784716) (lf 89619861889040) (lf 14093811794) (lf 1224996691971784716)) (node (lf 1482805) (lf 1135030259721961496) (lf 1482805) (lf 1482805)) (node (lf 138003407855771) (lf 105012756643852) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332411) (lf 738665113464373256) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642887) (lf 13087719478) (lf 1044956067614490716) (lf 14429642887)) (node (lf 138001260109995) (lf 138550545711156) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 122606553235492) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 7231862344203410636812) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 972878685588095012) (lf 1409392645)) (node (lf 6509830173) (lf 119857706909780) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 98961684168756) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429734148749317144620) (lf 15570821224) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476885643) (lf 3162467) (lf 127555295051826) (lf 11476885643)) (node (lf 59926403964965) (lf 11543085080) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995625029) (lf 9127583752) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187076642734132) (lf 115461539659858) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422740499) (lf 107212048072720) (lf 891820486144081988) (lf 3422740499)) (node (lf 101716973625493) (lf 810733699129049116) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057693) (lf 1004410478975811604) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558125) (lf 828737106011947016) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 14362894422) (lf 6107144219) (lf 6107144219)) (node (lf 1441187619047669792) (lf 688192) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852630117) (lf 1004403883382341674) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 7305793435686459179020) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 891802893958037540) (lf 7231862348606289805445)) (node (lf 1368227) (lf 1080987066810892384) (lf 1368227) (lf 1368227)) (node (lf 13624713357) (lf 900822184887844922) (lf 13624713357) (lf 13624713357)) (node (lf 16040943823) (lf 945863680263340100) (lf 16040943823) (lf 16040943823))) (node (node (lf 11610988683) (lf 3375473) (lf 972885284000137272) (lf 11610988683)) (node (lf 16040452267) (lf 927836086473162776) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415315) (lf 74774039224328) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 120959097798748) (lf 16577880247) (lf 16577880247))) (node (node (lf 46730922074131) (lf 13086916632) (lf 8560199086184591867974) (lf 46730922074131)) (node (lf 135801968320663) (lf 1134992876326518812) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520860) (lf 122605479493652) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 882780301540491272) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 963877534318641198) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 136353267253326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 122606955954218) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 7748371182666264117268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 111061815083046) (lf 11208417415)) (node (lf 56628540137479) (lf 6641530507245635469328) (lf 56628540137479) (lf 56628540137479)) (node (lf 16040714383) (lf 1008919572671791182) (lf 16040714383) (lf 16040714383)) (node (lf 17248952553) (lf 118760544133190) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154239495) (lf 3506553) (lf 120959433146436) (lf 3154239495)) (node (lf 63225878470707) (lf 1116992771199516696) (lf 63225878470707) (lf 63225878470707)) (node (lf 136354006221000) (lf 9396019212) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775456441) (lf 8559919828922833928200) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99516339626117) (lf 927831143905607708) (lf 118760812740682) (lf 99516339626117)) (node (lf 66524816023577) (lf 136350985551916) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101305049) (lf 891817740586237988) (lf 15101305049) (lf 15101305049)) (node (lf 2023647) (lf 945830696323792904) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 927843788759089210) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 136355548954736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160193960349040712) (lf 14966784056) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440927) (lf 14496727060) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 1044916485195890708) (lf 1597575)) (node (lf 1269903) (lf 1008916280780783688) (lf 1269903) (lf 1269903)) (node (lf 128107668906183) (lf 1080958476085788716) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 13556768842) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812045835) (lf 3178845) (lf 8560172049193664806954) (lf 1812045835)) (node (lf 96218878664843) (lf 8264952072126085890064) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 860268901815189512) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 111063493083210) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1187983) (lf 107212047581200) (lf 1769588) (lf 1187983)) (node (lf 29140480991253) (lf 100066027552796) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 1004392886789505044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 7305676339897124077576) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759301641) (lf 1335360) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004372998078634) (lf 12214501430) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 14966636582) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 93467883945996) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 120957285662756) (lf 4630683653)) (node (lf 4362346513) (lf 131954482479188) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 1135006070465888308) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 884831) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3309923) (lf 972886383109128242) (lf 1155085)) (node (lf 11611234445) (lf 524312) (lf 11611234445) (lf 11611234445)) (node (lf 46734814781461) (lf 1004410478170505224) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 127557845901416) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1008913528579162128) (lf 8560235113882099269700) (lf 10403094675)) (node (lf 101167217803412) (lf 900805692213428252) (lf 101167217803412) (lf 101167217803412)) (node (lf 12839492372788973043740) (lf 909808494965243924) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025499227619420) (lf 115457848393736) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107389979) (lf 15033720928) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 16107044928) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 882810541734133802) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 8560181039900245147660) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 945846089486581796) (lf 2617319431)) (node (lf 10773348927599370608674) (lf 1135030264486920288) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1810573) (lf 1135020364117164096) (lf 1810573) (lf 1810573)) (node (lf 16040714415) (lf 990899682979577924) (lf 16040714415) (lf 16040714415))) (node (node (lf 95118293049477) (lf 3482023) (lf 972886383511781432) (lf 95118293049477)) (node (lf 11745468561) (lf 819754091852234776) (lf 11745468561) (lf 11745468561)) (node (lf 9076798002144061571270) (lf 666609717040283660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 127551134302271) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 123156241842200) (lf 945864781184254022) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 9298167905236374257692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 1004393987374891044) (lf 778327) (lf 778327)) (node (lf 974943) (lf 8117459179931387346952) (lf 974943) (lf 974943))) (node (node (lf 51129237020685) (lf 878304194132918326) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369543813) (lf 16107044948) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 14966734898) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 91269397528596) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3539279) (lf 11140956198) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 100065222246416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1974479) (lf 1008923970718318676) (lf 1974479) (lf 1974479)) (node (lf 1990771) (lf 1004423676470984774) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 3375485) (lf 111063962566726) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 123151745286168) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 891817738975625228) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956054201) (lf 81372987424776) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 98966046916740) (lf 981874339434151964) (lf 990910679370924114) (lf 98966046916740)) (node (lf 136351858475188) (lf 113261375242286) (lf 136351858475188) (lf 136351858475188)) (node (lf 9445746397716005191840) (lf 945860936114782244) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445859000902036996286) (lf 118756383555592) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990879889489084556) (lf 963877535123947578) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489704943750) (lf 810742495222071340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 1004413779926663224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 9933062164) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p30336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d415652d78fb223aa96ac5e50bba1c12969c07b0bce0ffa082c109020a00aa1ecc3c107b14b4600b859704dd4b3e2cf801f05154b362ad87950ae14b2e3ca853502c24ad492192c2a5934b2426084bd20054b2680684c922754b1e5d98ac106d62e6a258c3cf09614b1612a85dd2386003c14652c3846a4b060da81e291171e342af92bb0942224c44a890d120622a44458571040e134295fc237116a078c3f8c84f0fe14af6121929ca57706fc38c84a10a094ae6390839e8aeb156c2ba46518bba183a327c6510c9e16aa95bc8ad11e723d447952b58ab608dc29a8570a5674acc55f836d15794ace1bb836f17314ac64a492af86ee268a956c5dd0c154aae77f8eeb03be3d0a954c06f008a023a930c2d3055546262e39260a03b40748a684bf23114a9e3b2876d0e8d4a961e0803f02de498c1ec44b18d2e12c25d3cba715994a8e3cc8748a543356c75c84bf1ce1445e7ff9117097e43f2258c14d09614a7e219846f07fd4a762ad87950ae248ec1de529b80960afc04c43a187620e8294cc04700de023a40cc61b0142163c14c88c1108220625d3cbc106d62e9a94bc14309654a5600b801f011d4a4e022817b2523006c047528f8ace158c27a528d862a00ac15281cd07454a2e3b3874aa51301bc14652878aca159c25652858bca17843bf42fd84a60bf2941c3cf028612c2940c721074149fe1e784b0a4fb231c3dfc8a70f7d49ee0228094a4f3095c2ee82888d1303bc16845d38ba61a241a3858f04fa1ee44605277848a15548b143a387620e8a935c3b10e420e8a8b1c1c503fd30f631380bb055d30be2d985f88cbb197432c85aa87ab0f041ea429b84a2028414d4af395e64514203913098530ae49354af3881210148b14aef881216cc1ec447188e2113256fcaf315be2bbc6148377185d2bbe1b5836f18792b7e5798aef15be0db4571527580a205e2939c76d0ec61c2a938c7850e7d49be01d926d8b720f6a935c5b90c360f0412880a100760a6c40983da90b3229c42c52698b8e015413847d9914e1f62933c6790ce61dfa135c04d04d549961e081df23de48b4931c85b0fb721043ed526180aa09ba7c2cf711f0a12f47a8525f8b36167439651a78bce469a92ec647075e03bc16748d99202240c46c525b8f120eea92cc55b0f2215ca92bd23f0f2e1dfa92ac3cb0ad2159c1ff52538dee1bf43bf525181560a62411c8fb1045493e12a833700a209c2826d04d0b7e16ec8a9504da09a16dc827524d829a12d21a4c3ad0691492e3de8852a3370ea48cd5249806a0f5a923c3cb00ea042c1ff430b805646ac185835ca48b210c40dc90d1035490e455924192061fa28e9c66f23a621da91fc71d0e3616aa145c2570515469e12b91a6a47b191c337523b909622c645988b0a473171491bc2c3246b0134137523380964734015523187621ca4327877ea45f15941d8872b0efd080e34b814d0621080610082130405486e2c7921b0c7548b619184c9026605c2915c5b504c548a62ea806907d9489e1309225811620043dec8fd0f791c3612687ff10a2230c13183d90d4e17e2384c70d0eca1c22911c8cd10054886444890d0fb9487e39d863aa43b1e9c428521b919623ec45b52198e76131c35a5217849a00e415d8264a42b186431b521383aa05c2908c61b057218da907c129011d4836091808ea417039c0f581f1045d48261eb863b240f2154466c8ef119947ee33182ea902747ec4095205856e09823dac8590f6a201c1305203808647ca3d8c7b111d21ad2900c6dd03320d728ffc129012547f63ff826090d721ac8fdc8fb10a147e600c8011012547de43588fb0ffd47d600c801123e7048c04851f183ee05ea8f7c5bd007e13241ed51ed898204d40b851eb8b7e0cac13251e98dba066427151e7846e08442b887f3121a22a23ebc8d50fad4796108889512061fd28f1c18d0d7e06ac8f0c6f123bf1f8c45988f6886310c404b41838b8a09b20bec183002605f204cc0b101cd025e04c800f012d477621586090c7b1bd437d877e8c7317741a980770519160e31e85830c71476e8e68178a3b3186431d43e1879210a41f051d782f200848e6812501cd473609f813d045d20462fc880ba39a202a3a7c5690cbe11e23a6c74d0ec61d3a3dcc7b91021218e4538862a3ab1d84337890b23a7243446b485d91f621aa3d3c7a710b947460a0817ea39f21748e6c8fb1185472e47d8812910b1ec444248c58bf21eae3d588c4a393050c0bd51c7804205ea412c7b11049217e3d5885ea38b095419b826aa387171413751c187920f828dfc41b0c1946f640a8816a37718ec43588fb119546e63c2866ea36f19ec306487384aa09aa40ac7b510e5203640688fd102909be12a826ea36b0f2420c83e0a36723ec40551b1828606028d7c8af0fa3237c3e851ad8326065c01551ab832a064401551a981de04628d3c07b0519315641a890d11fd0ef61d483bc960702d416a82b095ef0ccc0a0831095e72bdc581837506d22bca581caf718aa0d9c5814af786e60d941b88af6a34b085410e81fea347085c10f81fea33f130c25b90e69ebb100c2048f5c84c30934130519da33a467c82291a1863242ea8cfc31d064e40a28ced031214e0c848684f8d8096060277ed19d1dfa00bc0198f8c9dfb467477e80391dc946760188037007a3b9a8cdc2430775) (ReplayFast.packedGroup 6 0x4bca9b8c7210f36153c3a5536f836a1c541c9536d8f124dae1de874126d32354422536790fa22fa9b2c88d09a54d8e0428118a6c305440d2530ba61619b29afc241010a4d762ba92ed03554d6e404885aa6b3021408d9357a35e15d29aac81b0f994d4e1508628a6a30eec98481aaa69f46ac1af534d81f611b29a5c2350a6e4a72291c72b0a454d26365818f09a54c663229318a68f03c423684070cdd4d160779343877a4c8c08b5341a4821fd299fc7410fe31fc4484533d8bba0a2a99dc78907794ce60e38520a66f191423553358bce0ff2999c1b70a624cc63898506a65f110c290532d8b760aec90b932ba44618ea98dc23726354c7698e846aa653074439585208fcb05840f147558eea1392338c1a50fca2272335c6710eaa19aa993c235264b1e4c1de53238fa6212a990c79507794c7e0238270a63b10d4231531ba4b2490c0f2531981e211aa98bc7d102314c563c88645261619ba989c8dd0cdd4c4632283e508d9238e42688e2a61f1e94428530d808e49b2985d3010ae94c263f1884aa60f0f94207530589421412981d2f3260322c447052ff90ee1f3297ec129012d4bee32582d0a5f3221442b52f191024bc297bc7130a094b9e979874125c3235445552bba4b24ac68d78118a53f21643fc528d80a249b62e28270a4cb1edc454526180d601b4117525b8f661fe2928c211117d492600c808ea45b16f4970522b81e20462913c04710e5487e3c392198a6e4bca905c83f116948260a68697062547ae007801b0301479e12d928c8e1b16f438651d78096475a8d4c04b24152e9e1e6929e9033094440c4471879a11c2185c3b306152bbe2ad91e693930f04904488b8d7e222a2e9c24f0ba5245601992268ae31e342b849138b6e4862488c5b7243d243e1d892e6921b157495d490b806a2bba481d2b11391240612b92608d130ebc34448fda5662e9a47dc3a924b523d61e0926c91df0f0492448e9807e499246fc61d24a122ce01e91ea914f0934915489b807e48b2167c3af059d0a661288298909f08fc8d443e787860f9a1f6c3c307d90d2e1d6834a84fb093c13e427b849e09ea13cc24f04f109fe127827e85a30ebc168443f878a10fa1c7c3ab071d098e126826284bf093412f4265849a099217fc25305fd0bee12982fa87770ea41dd43b987520ee21dbc3a9076d0f5e1e083d687a70f041e943db87820f6a253c3c7094d0fa61e183e887d70f0c1f543ef87860fba252c3c70949141e2ae850688d7158423547f3909e1fca426c84f109920fe427883e9067213c41947e5909e1f92108c8b304211fbe45987ee90fb22cc43e48419166226a3e9c8b30fa51f8e45987e2801b21040064809908220223e5c8410f951f0642087c09053210441447b3914e1eca3e4c8a70f91237646f88dc90f7237c43d481f91be207a443c8f5110d20ae47a882a911b23d4446486991ea21a246ac903120122564818894906f240c41b48bb921a22ea3dbc90d0f6d224e4868892911324344444877921a21da41ac90d106920b6486882c91a7235447448a391aa228a450c8ef114121be477886e8f8b23bc3e2464d91fa19323fec8fb0ff91e9647d87a4910323ec4404761922a1d82460c90f0ec122fe4898760917b24443b048bb92161d82326c8d30c99163e45e858e917322ec2c748b79172163a3fec8b70b1d1fee460858e8ff322fc2c742118ff608423fbc7f904211fce3fe82108fd31fdc10847b78fe60842006c7b700191ece3d9800c8f5f1ebc00647ad8f5a00323d4c7a900191e963d2800c8ae708dc2ad85731156240c3f481b503c6240438a873f1152243441a832307214bd6237844c87230eac1c8439387560e4a284c55d0a1114162ae850489a3157c26844d38abe134a236c56108d910f61e2843c88830f14220443b878a10ea254c3c709514bce2ad85708adb156c2b6456f8ab615ba96cc25925b14b3612192cca5730ec495c528b8ede4a2a944c25725114a061d89280a4ef036c93b5297879e4a5a135c25504d549661209258a3371e548cd524d8d2e49328f7c3c123dd485e2dd9216830709540c15229878648a21f0c5c307c1471602891c485bb0ed416e427184aa09c2136c25504d911e62b484788553096415442ad84b20ab2155c2590555146e2b2851a889b0f342264af784b62bda1adc3b306b50d7e1d9835e86c30ecc1b044ad879e12b21d2c3b107490e7e1d8839e873b0ec41ce428d84ae0a32144c25705110a3e12b828e855f09641574b0384b22c0a186c25b06190c4612d8310896b0f3c25a44af879e12ba143c257050d0ff61e583fc89cf159c27344e58ace1392271c56709c50d661d9835886bb0ecc1ae431584b60c52187c25b061d0c4e12d83128563096415843ff87960ffa1fdc3cb07f50fde1e583f687f30f2c1fc44b3879e12ca26fc56709bd13862b384e08aff158c2bf45238aca148a28fc5650a3d14762b2851c8a43159429052d387964b4a943c3cf250d30f612c8c3ca4d3095493451e98ace47a2101c25b040548061d992008c73095c31c4179808a4a440bc52f191ca1aca977c1a725db22b43efc8f50fbd1fd63fa8210a5d700fc1ec52e982e2498c1ec488f9166223a417c8f5105d4b9e14e839ca5cb07140fc52e3850e0a24007859104e14b8635992df87b24b7642c88eaa5b704cc95252d985aa)) (q (ReplayFast.packedGroup 6 0x48dc1eb885b0f960acc33182ef021e52a467a54999b3a0ed41d9828707620a242cd8019056236ec1da8d9d07660a242e59487285e33042d983d710a61eac2f986df293236741da83b30512164491b94d91a5e493c6fa54d984a236741da83b3050e01646f083d710b60f046ed8133001a028467883b3070552c61d883b51b3a0ecc144859b050e006415885cb0b66521ca178cc107ae214c3d5885b0f963584a6b86630be61b7ca5854d7876a0ba417782b3021e0374a548ce29d0352146ce94870812101474054d584c64d6c1eb54d3808200d465254d18b460ac2a67c135299b519c75b54cb8142028c6df949d1ca153261938262a98f133493f54c5806a216c42987c10f5602341b78c2e9027204c1eb549987664acaa40c3b3076a5202660c40308123302a40d49907660ed4143800f04dd0aae1d883b3076a0aaca4082a8a98720bc3f454c1867e52ec19c54bfa85e3672a5ec13b0f4952ee1d883b32973050418a54b7824652d6022842d012152ce8ef81a6a9630ecc47e83831ad550d646986b2970f50d45c352db89924b6aa57c061011932be66d86e7195d52b6007943b803605fa902d42f19690df61d9837c9bcb201c40087bf0f56022ca1d85f69bc30ec41d983b5050e006c18a859d051136d6a4383b3076a37846f28d671bde0a1ca56859b00820ec41da801900de0ac46568db529464812a56c3b3076a0a22a55c3b107660ed4187830d0b3a006c14754a98142032aa53d42f19755296a178caaa947101c40394a190b223baa4fc0330b9e101c03083b510b6214c3e088090f56022c13085f7021e0acc8fd549d87620ed4a4dc62701760ac2a4cc591051122de45b85f8a92f186c3fe5485a90a3672a4ac3b311f9524e30e843ea92333fc69c81df1cf54e162da9385114d523e2df832104c552362b080fb0421522e42f87a8a91316fc770548787660ed42f3807b051d3afe7018ec90dce3afaa42c3b3076a49e2a41c6070e0552062cd8019051d4fbe05193ef019d51fe9cc81e2a8fb028c40387c9019d51ee2e783e6a8f3135403883fca8ef02ac30e8440a8eb028c067547389aa51c62bb84f2a8df173c3fe546d80e247caa35c80511a61abaa34c3b30dbe0e0aa33c3b1076651960a6869706290f8602983e0a8c7514c0655461876a50daa2fc8d70cdd517609082e6a8b70ec41da944ea8b30aac1548593002209baa2bc12705cd515605080cea8a71f14401545183ee3e32a27c0b10551513636f837ea897101c2e7806107d9512620185cf185d511e26a9282a88b135420f94438bb60ff2a20c68d0276129aa1fc2650d66234c402543187620ecc187830d0b2a004c138437da8620df2a1ec6870d6550ee0879394a8730ed409494378cf60bbaa1acabb06d62e22a19c3b306f550c63b583b30ef20dec382542f87660ed40378286a85b0eac38a88baa6871e4c11f93428d231a54348542b8e2a1d02a14c0fb2711509e06d824503fd509602f8035011a492c1ea5423847a069c3ef88ad0ae950860e8872b0a3d4f0e3c393c281ff1e7c38340fd81fa03fc015541f8f3e505a991d323077550760da87150721506e36d8360a8331e1c29492f2a82f091c2bf541584824e5aa09c2410ae95046149936ea81f14dc0f244d1831a1afc268540d905e20e2a05c8090ff5502656786331595501e29b8be2906720cc45a5405a35600ac181835ca8071914336540191ba1fb2919c0b104b248ca9ffc5310a5e321a9f8c36f27e14ff61b7818b0d820d2a9fdc5f117e12cd6294853716694fe63198744a7ef066427353f183164fc29fac1c103f1051e0a58147045d4fce0ff916303860aba9f8c78d26bb08f49ae53ef8a621102938c7130a5a49c29f6c23b0f120dc41dd53eb8762071411753e9838a0e8a9c8c08527214f9e29992bca7cb0c5c9e3919ca7c7014c0bf53e187264f7e41b8844a75f4ebc1eb532184864c829eec1c52501184e42183ba8c2318442c88612a43f03c4119921f235e045a3d7c1c50f5d4f6e14e83a2a7b3063c365821110620d223fbc7f7022d4d5e120935702314f5e02180e6a4cb156c0c692650ae94f5602f827ca7a702140d553d182be08c40f153cf846e487a9e6c7130e814eee9dd81e2a7970114048487b90f622ba9e4c0e522c54f1e0a0830ca78b066427253c3a5e64b86970873ea5cf1e1c9735365879e0f3428e4879a6ca21e29e0c7f310fd4efe0e5822ea77b4bfc08c47f18fe207929ddc7ef10794cfe0da8715267e07929dcc7df0fd14d069a081e2a4b7017c2e8925aa76f012c07345738a6e15ca9dac1b70a0922de3d588b6a6ff11b423585cf26fe11029d9c0cb27631f2c42d48178f66205a9d7c5f9275b1eac42953ab808a498401553a9a23e3fdc26490f4a74f498404753a5a5c24bca9d1c7df108e0eea997c71f265d4e860e3854703fd4e7e439826d0022164c156539d912a22aa9cdc3bd03ca4e663f7884aa72f03c408b53958cc60bba935d35b07b11ebe14e926a831306240c382fd104a1eba9c9c1c1038600aa9c8c18b03551fde3e887f6a71f1e6c390874aa71b050c0bf538b8daa1dfa9c4c64b08d51a46348877ea70f192c16753858bf24e0e3d58800a703212c4588574a6ff20543fc537d8076033a9bdc62505614de638f85450e95103e4568869081d4dde0778116a6eb1dd416e53738f0e) (ReplayFast.packedGroup 6 0xb94306436987660ec49e3831700820da4476880904c50da602083b307624f1c18b94bb0b2a19fc2ce94670e1a34446828d17097a1acc13186df100e21641b483d88e1b519c1d981410e1a01041d893c7062e32be64b82628e1b012c386804b097a130c8f88eaa8e1b3adc25b91f11dad0da6200860e85f3519c17980a9049e0ec41d985d11c220f04020836929764f1c33f83170666229c3ff8807100a20048d987fd10b2234c3d5870d19da32bc02f840904fa0be413d4ced99da0f5a657ccc719b632bc678c4bd0d651c366828d170e1a33c2676c4030bd633b469186e71d7e32ec6fd4d23815217442fa83db0d5e12f43158eb099db3a2c7648cbb80e252da386c4bd0dce1aca1b4ce1128ce32ec6a18cdd06d212f46ac436980820f0405485d107661c3464f805f0812242c428885b10a646cc40487ab04fa229c6178369062e1b7c1bf8d288e1b3564a338d4300820f0405485d1049e0ec41d983b50d0a33b418b830d061e008400d85a30562348c69c870d0ffa186c6a94d3980863672676c0430082229c403885907b21004201946d1a7132ee70880411976229c403885923de33b26dfc04328d936d6038809099db01044538ced2999367620091f299db201c42c8cc1897e0f6a65dce110082519c1d883b3076a0c5c195830d061e00842d182b11baa3adc25f8c9704c20adc7714c97900e21641ed47cf876a0bba17cc8010f56201c3df808b011a17e4077823903160dbc3608117069220bc3e740a99b3a0be4a5885b5240a00cc64b80a929560c5c453880710b23a0470840a9992e02a417c94b10b6a09746da8d9c994b0aec1304c9785f2481401980a9296216d422e844f08b6325c6f78cef1bce37b415d8619014609843ff8807100621743e488cd1949325e22d844f08ba0be49028033296209346ce948707620ecc1da946729560c5c45387ff100e21743e48ced29760c54096802100360a3c2cd82b1198232ec15d8c97078a028c3d980cf00c2524264bc2f908ba113c22d9467240a00cca588d9d29560c5c45387ff10ba0ec41d98ced062a00841da801b051e166c1588cc119760aeca5d88070f92371c74b8c971a7933b617c9205006652c46ce94ab062e229c40188cd0ffe2174a33845b089e11741d883b3076a167433f85a3051e00641588cc119760aec6768dc71d2e3a94681c61b122132ee7588e9f1da23744051861d197533b617c82bb1006233440387c90ffe21749028033296216d41268d9d290e0f1430c80a3088218ec3fe80cf0a62173c73d4cc19a2634146818d0d19da18640558cbb89fe110264bc1df28a9224620483d68fef097c155d2230c6d02a6054845d0fee0aac0548cbb05f252c42da8d9d290e113c22d826111221ffc403880319fe39cc73d885d0f92233464b4ca58882033c29891d891233674a1787f7055632ec17c94b10b6a09844488c9b1006233440387c90ffe2174054845b089e0aac65d82f9296216d46668cc3192f476430c93ee91230aac17c8cbb296216d413088010f561ffc3d385cf080e01842fc83ed0dbe133471480a9084613da3fbc2ab19760be4a5885b51b3a521c1da8e850b9e50bc66a840700c2379413042ab85f2367415982ab0fee224415a82bb1ba122466ce82b305560be467682b71a251fde22e80a88a07022c93e85f68153367405485030fee52046ce82b305560be415a94a48fef0be405485031b3a0acc15587f7296216d46e28e808fef33ec15a8dbe8a0702a465d82f9296216d41268d9d290e0e9c902807f04c21ffc40388010f4e1efc42c87ab1d02325c7258cfb194a53741e185cf295e532c1f6808b0bf208e40c687a5022204e409d87f311221342054ccbb1b3a3304a4294a729623674a438e4b0b9e325c05f82f90b6a0e9c203806104c21ffc40387a710ba1efc1f683eb295e022c11c818d01e2114c22f8e691ca2397c3fb86190a0602a42205485998232ec17c94b10b6a48143da8e80a40b48146ce4cc19b3a50bc65d8e111b3a0acc15582f9296216d4a438cc107ae371465582b719a937166ce82b305560be4a5885b5290e527c6e282b71c7932ee6ce942f05f200cc01c80411976117464d5481a85e326a740c2f900663a041eb4e9b8b7600cc1304ddb8c3618646e7949d1d350be66ce942f05f232d40178cf529b2376a6f0c5c7246d376ea5f82f929a611746b94d6180de52d2652ccbb00c2392a17cc3b1076a36741d982890b360a1c00c82b12932376c6b08059290a363ca438d771ae650bc652840708ba338c0508de11ace094c1e185cb1b2616bc30d82b905f2198c247863729be536a17cc253076a0bbca6b84910f860be4a6d4ddb9bb60ec41da8d9d07660a242cd828700320ac46dd4ddb9b3a50bca438ddb29625204a6eccbb080e392aa40cd9d08020ed41d982890b220a1c00791c09bb709446ce948105660ed41d982890b960a1c02c8de1290e52c4a6c94dd0cc6123c6ed94db1c7a385c67a85af0c360f0c050863729bf0be446554dd9b3a37841da82ef021e1244a6d8ddb04a20ed46ce83b30512172c1438059290e38f470b8cf50b5e186c1e180a129521f0c17cc7a505f21ff2a6dc3b1175953666ce82c3290152c6a428e36a933521471b8d9d285e521c1d883b3076a16cc6608287051200642cd82b1296252646dd8d9d29020ed41d982890b22))) (q (q (ReplayFast.packedGroup 6 0x97405f82c5299a3ad43b887690ac61594228874b1c662cd4612852b18452cd62b185650a622cd46104dd38b5a533471c8d25299a11442278dcd1ba600e42da8dc31be2201c42c83db096e50bc6e44df1807237c275ac2bb056a374a751c3db2762033a2f9c5f310a53a5642e8e689be316bc65248f782520114948817e9123102447745ad9c423a5469994f90b5a1864051942f08b638544488e390b5e158c2b288f710b621543e588cd019e18ec6d8c1d501f1365e2e8805f04f5224601d845b1c2916b67518eb50b5a00ec01c8e6d24d2365a2d6d43b19b236c47518eb501460f1471c85ad10a2216c3e5880928da365c0288891030207540674891825a05043d282531be116b6a1d8cd91d463ad4a178e390b5a22446cb45ad80a216b2448c5b5112247f22d6c27124d216b447b8e6c912336c405183c5049a16d43d2812d02fe014c4488e6ca87750ec751546d8b6a0982a1dc0451d6a50eca364eb581460f14a178eb51c720c5ca7d83370666365c6f8824d0072537409d87ff0f4a01646d8946d19b136c62b3856900c2017c74492d31b6153ee3b4877729f553f61148777066a0d7447e54f9a9f23902a7dc705251e3b12a62c409298953e674a845b05660aec71c85af1a6653e4a178d7100a2471470a8e271c9237dc47b8685097a1b9c42b88d30d660c5c43954f9807235c4a7c82b3231153e601d8e14a9c33ae43738e0091ef1da42b185670eee23dc1eb94e10e0523de1eb94e911ed53de1218795077648ec96648f79cba3b2c47b8ea8a9cf4ec41eb54df8ace15a4200840907f201c46514e959d2a34ca690c5670ad217442e78d2125a634eaa6cc5630ace13ca74ad4e729be3a54a17868b1d961dc43b485651d5212e427f874729b23b12a7acecb0dce381a74ac68b1d294f0621692fc88d74f0423554f1885a53c2a79c0f126ad393e2b385690ba2173c6d092d31c9d53c602294ef80de0252746c5670ad236cc9698e8ca9db050418954eb8642377aa74c5630ace100427c54e7817e118c3458ebc9cff159c2b485d10b9e36ac9698e7ea9cb158c2b394e3885a13caa70c40109e54c2e3c8930aa6034c0433654df817e118aa6ec5b5007209922f9c7ab0be537962e08de4913b51549d888f48dd31ba447988bc912f2edc1b58b9e8d17158c2b3868a907f1eb44378e688d17108c27940638d0e1f6c2de83c10646226c09986b50d6608c40db868b05fe0bf429885050316225c44e882f107e1fcc9fe806326dd536e97792f2a4ab01c492a54d98e76320aa6bc42323811ec63d888569a070ae468154d38b4612d2711ce2310b5533e2b1856516ae320c2958c86a99b15942b494cb8176189c22654bf8e762d5a07cc72f0aad03d607a80f90f4952ee2b38565278d52c62b385650ad20fdc1fc859b00321132a55c0410f6a0f6a96bd2d70d69529e3b887690e954e1e07d9386a94b08dca4fd49125e5527698983baa9331e4492c9491a60219baa43c7c50f594c4e9898848a90b4da439f548180de51b6022920ea8bb0d341bd543190b20f5aa17c5670aca4fba9fbc14124e94fbe0a184aea78f0f3c926539b8656098a9b5c07107f1154e3cd8553282d4cd65ab8b518a522d421d1c72b03a20e8a902c7890e264daa8f9c619192b16e464a468b8d161c5417f51f180f64cd28f1c55b0a661a8c2b892b70dd946ee9d685f69e4701a413d4ee18e02183a459c2bb11653b2615a8f229d7f176c1fd4eb782e21f5c3e34e8b8e3e146a740c59d051939ee169828a9ce7028c0654e6f89f61b442794e69814639a21f5c5cf080e01841f54e698c3210fa14dc61b05720a6a732c34d0519397e2e893d49ca3173c20385f89c970d341884e238fb605ba705c76d0eca1d226fdc6dd27ed379602082649bab028c30c91bb087d374601c80331dd90a8e15181cd0739371697c83da9b3b01042e083da9ae74cec3db88429ab308d49cd4d4f82761a342544d439a5e13247224d39a91a22fa694c5c1195f01046574c97992e0992691c409011933ee30d863a99b7213447c4c518f1e0eea031c24f014a018c00647b9885a025a1b4c7b910b50be617c83691add1f563d287d491ef12f41ed4369a8620cc46fa88f718a20da4a338e111a5e336c67a92391c6d336e18b86e719b61a147114cdb89921acc69188ea91ef0cc418b8c5106d2519c1da8e6f1ab2345c75b8e0b299e12fc91c82c31dc223dca2e8cda91ef068c47b4c5187620ecc19a93c691ef1024952436985f20da42d885bd1cca35cc91c8cfa86d30be473785b31b32345c91c8ee085f30be42e085bb1cd10be6708836905f223dc62894611dc20cac0208263100e348e42c91ee99db186c31b4cc78b3a16543074c9587b6481c31b4c51a8c2353a47bc36911ee049c66e48f7815223dc0878e1100820c941318807100a1f643df88d319da325462880a90082043c1928263100e1efc676812119b53146a3384c90242331c09a868502de1acc1d9836f06ee314264ac041064a098c40288d328ce0ecc68284bf1a2e1a1495986b291ef3844020836905f2519c0938c951a0a337468b832b04c61a142608135078e02a412783a70ffe201c40288810fb2234c25384a923da05bc35986b50d7e06343898531036e08c43c186f123c623dc02f884104221e94053850699db017c0d1808686d30be41b48e108e1b) (ReplayFast.packedGroup 6 0x4e2647886eca6ef006415647f78b761fda9b3c55f27b1499611e9264a6b308e49ac481985722062238c61f08e10c2e2d3830a939316e44e44ceb8a4e33aa356c5b70d59330601f8cc0a3c71e0c8f153478b72528a9a2c78527f14cee11b940ea66b08e49c8532f847e4d1264bc5c1192d30862958c20994b00e465248258b662092459c24d11654b8e01d83daa59b16e48ec52a1875e523294ec52b27fd4a2611f9376a4f7090494e527584aa4b8a2b8c55b0ae1349e2e08d26a3030ae48c0526f806651b26e8c0411ba1495611a933aa49b091c9d0520d8a924cba8fec3c124dd242e1e0890a91bf094446f51b5808e470a6d6c15116c110e621c8dac912316cc44851818142186c14c4ed98a4e4b3275ec04502fd3ae6038842124f53ad62d98eaf8082098a753c6dd27893a362eb85d90efd39ee2ee8e7a9d131b041a44e81853a0e8a73fd173231a13fc8c04e718b3e165c3044e6d80f20fe2731c61f089939662a584b29cab177c1fd4dff80ea08ba6f9c3790511378e2e8827a9b870ccc0fe4b438d220c4a081c569020608ba4adc23b034d25664ac895b0b552cde450888295fb2cdc5a18c3702be2bf25a1c16702c22b8a59bcab3166e05945a14db38c8a03c442588490fa621f446e93470231195e32b85aa9b5718cc3c2866c9b4f03c4322846c992f010464b4da581620aba6d0c7970e05357e2b293be9aaf1914a4c4c21836e3082675c90d273a15ba610c23703c9209e34382fc904b100c975468b8f224d5a30ed33516a510e62f584390ab23084675942f1b4a1a2c6d984bd097218746d0443988721a2e68f868b1b42100c2f588250b660f6442987ab1b4e4a3c36f94488d171a2c6d34825807e01045b08d5e8c3b11846d544399aae00f42da824d1bfe347c1e18d5b0ace15942b488271b4239c419584c11cb20f3c92684af250e378c09680210036167433f85a3089a395421c8cbf25120d0414582fd104a163c169861d1b85209e6ab803d0b6a37fc0a88d1f0ace15942648403254236cc1e7924d095e4a1c6f9812d0036167433f831f104e0bf41a0828c887316d412683c300c2098c3ff87a70f4a1ff421c83ea904f50c44134d579bfe17ac7318d571aea13246cd4d5782a2158c2b385651cda39fc26492a11b663b2c2578d57250d39fe2b185670aca368472c84af250e39746abc013003616742ca8d5704e139b611485670eee15947368da11cb20f3c92684af250e0d7400d8e809cdb13246908eca9cc737fc25f84c11ce137fe22d868b1bfd393e1f5886390c6201a6ffcebd098e3b2a6f8c7490aad375e2e3805529ad37362e380552369372e09492989b9300f49cd4db789821aca6cfc06f008648326c6d2551c3535961a68311003639926adc5cf0ba2347a6abc28d06f213d26a2c04729dd350601f83d910a2208c09982fd27fa4a92692c855119a18d2690c7690ac6159c3bb870509e9347e70d85670ad24b4c6cf4d1986664742670d1b30f753366025817e992702c41564c898f822192610cd570ab233846498e390ab233846448c2119b132265b08d1f049a34646ad8c891c7234842da83c50ff221646928d371a4f01041eb4d258ab211746704d198c32186c6a094cd1a49336622e8d369927114c6a04c898ace159434286871a8a4f1c6934b6196c2117c6444c8f88063972644c55919f12fbe12885af292d2d863b887690e962d847248e330e7639025b0cd330ab238cc3b4877719b247143828e390ac62d845f7942f191e3464a708c930a4e322268cc4ff1c7234642298ea69a331b9c25c8c88991f380422984ff1bfd2fbe2b28bee96c3158c10d82230aca346467981ff0dce324c647852b16c133661618cf8966b050419a83130b2a09c22d6c3712746069a2accd331c822cd42d694cd0ab235942288d8d19b2113c6ba4cd99ba6366a63ec5310a6e32022acce410b5a11442ac47c5a75a30ba2acc44f1c7216bca6685590f8a37346e183c1285e372425b926f10ae234c63e86850d5931f6a668dd68d5b1cec35647c5889e38e4a178c7d1ce238e4227942f18fa33642d78ed90f8a19fc75c84b70d1a30a46f9838702820cd41894cd99c7217442e78e8c8f8b00ec1e0861b0572094445c87fd24361f1442894550a7249ba63ec61b04a216bc63e83c11ba639fc75784bd0d0a4a7c9374c7d8c360ae412885af1cb2393c63e8e628ab3113c71c85af299a372ca1785591b8639647278e631ce2094415c861b18fb0f1c39d86852435156636f85af299a10d401d94e907ae216c42a87cb119a15646e68dd70dce36dc19b8c7d0566471263ec5650ad2244430a844d0136008406781d524e915666f88ed90c360ae4050803b0b5e158c2ac85650ad2272466c83d70e721cd435d885110b621548e587cb119a0a6c14c9455295218dc1d585310a6e03bc3328c7d26ce4e226f8c2b9007650bc36f8dd31d5e53a43428cd89b9753347658dcb1cba3af46e9c3c10986340c903926e99b3186c12885af07820f5c42888550ffa23342f68636966b16b471c8b350b6a533475a8cd900720984403885907ae113c7364cd9880252c4744840719b253947624d3b817e0b12611c05f12293086a6f84031a752cd66e985ad299a3ad401c8e390b6a2cd40ea8c20966b374c2d694cd1d6a00e471c85b5166a3086a2a87c9100e329259ac5ad299a)) (q (ReplayFast.packedGroup 6 0x1704020926a9fd33fa47f684bd1fd54a9609a84bf2549349e6f2935b1a4d56d619f834d067956ce25e922cab6300d491650e7ab62132425f90e6ab63437426090d4a93f214442e8440a14b1a1435a4f158f22527a774cee9056e3b9a77cc2b521493b2677c8ec91e2956be2d785b9228956b62dd85af20c54896019922504c5460e8a39195097a460aad5c03f099248b2995c2bb265556a634286aeab0b1a5cac255a78b724132821cf47224e410c87d803511224d6c4535571a57a2b4a55acab52ae156963c89490a6271e4c9899326ab4706d46ac54b386de52caad0c23b06ee55faab8d5792ae1567e7d882bb208156767d99099056a410a257c147095d566e2f8866e92bf08ec4af557f8f260eea3dac5c10f6920c6abf8377106156663c9866cab2f05040bd4fbf880a3efaacac2430f2a15d491d9320ab271d9c3ba8704ab23238c9925505856a541255ad579047608d455a558f853a4fa2ac6c3150679482e9e7920b26dd55d62028fb88ef71df43bd8621056255d405a822eab171a8c29993c28ddf1a949f68cdb0ddd56269048dfaaa5f01a413e47e58a721f9290cc7832431219e04285f10d7e0634433475f8ebe54ba62acc5526dd561e1218574ab0b053425955839e6e101486e550d80d25432ac0c40522c955fe418836d129555f686f90e90806435a9d2c537274955d605b9574aaf7057caa2491580c22452abcc243046e08f45595577a23643d42048f40aaeb18841584c6d8a5614d463655738bbe0fdaab7c5912add429e8688fe70646429a379d2ef0de555c657f8231168955be2c98660aadb16e49fc514da29a465c2019168aad717c47c09167080a452a057c0af015a08baab4c6210559559e55a816715d54a061809281043a0d72105c377041555961bb9552aab355643ee4c5598aa50aa62dc71318b54cee29581b715dd490e29b92432675082e0b0852f0415558e0c686bf06ea1a9a4f0d11d0aee448a4a8c161171d23c60268098906325441b789e08fc73a24418882d11621f8c4788571034e131c37654db8f0e536aaafc3e52abe15d2ab0c5d70c19557e43d934caabb00741fd555b8a6653daaacc1b70f6d555e24c84f6aaab16742d18660841708c410583baaaa7058411d853911f6082e423884b0fbe1fbc10554b383161b04a59555186e22e52910d22109a1553e1ae835b032a0a2aaa6c78702be14dcaa2554b8832139aa6dc23d02ca14cca6d5549838a0c041d0554784ae096c1ad52b7a56e1bbaaa2c23125e622b445587df2482082e10581a6aa87175c3055541a83a06d49dd46578cb6195a184c309074154fe3c186a30dd915be29a81610ade4bb697681a48d4f059435394b2aa7b012c0bd553b89c6137c0cb83faa5df0f3c1e584dea2af0c141ae502f864640ba829c23d02c24bbc95a504b80f20d823a9d053080a412a379d1ad09c91bbe37987530ddd3d667ac9157081244b2a9cc1c7096554de38a86a30e7d54d635386a517c55476272951d09bd54ce05a82acaa4f059459346cb847a062ca93418f81f6063c36555318d4a1a8c5c7546d906e1fd29d2d3a5285521e61bb946c8d970f943658878aa5f20bc1a4552daa5a0ddc1b98ad0aa5b2b4c1ba8bfeaa5705840f35529838e152c2905487a90e033aa59d4b30dd9549e977856eaa4b0c049004b5583320d8259ed52516aa2cf2a92c15f02c231225aac16516a9548e3b387752a454afe95f92f2a487490c9794c8980c2512c644808a8cd317c4334487990f211b2081c2450205548e2778702aa4314dca7b53c5847a4f12a8fc4e91d4d54760c984b2aa330634a8c47bd83163a223d4c7bd0f51546e290851b039649faa8cc3e50d7e134aa8bc7910ae93d3e3c8856c95e72bcc7a750478812101c8235515a39a066aa89c77d0ef61dd41b08395045d5446360836f0de14f163c893c50ae94d763ca935c97fb0dc41b58bfcaa1f1cc445d550d8baa0fbaa85c1d1039212caa84c03324de101c0309224a3bf06ac8ef86eca2d706641af4f879f0e453c202916a8f6b01043da4f238baa3c8a98ec8b110fa15b42ba852504124c72a83c23511f5225644a88448f6b1ed469355058072514ca54550380720004a29d45304c147de38085c88fe306dc3f893cc840b1c0430841e9a3ee11020f3c1e7040a07a20d6c76f0ece1d220d4c1ad040e06a2105c20b03c5540619584c9192d15ce3c38572a75b30bc9d683d2a9ff01dc14654fb95962efc1b58ba4a6a308ec9a854f980f60a2aa51c0772945478636091e12669202e2e88d97101617da7aecc3b281e31327a7cf7b1eba3d3aa77cf631f12100c7ab54e980f213741fe54e5810a3e12a70c6c103164942a6fc06f00da0d82a6ec78d29af08f42ba54b186e22d9a81ad033206a3c1aa51c3530519503e121940ea91b3c5c2029056a60f3c3c824840520a1219e1f2930709a622244335035880a40d2334c78b0cd151b611d940ea8930f94269543b82820c4289ac407081244d2a07c79527034e048cd53ff885a15dc24e40d18042039a066c14709690006068800101994fe601a93f8a7fb10bc04b53f98116492e92588ee8cd31b0433486f127b323cc46d53c5915e237433447d58faa05c2670c0350812017c6cb8ce101154efe12281f8a74301c41fd539b8d0e04cc17f51bba3760f5a1b4c89106d2365a9c8c133104d) (ReplayFast.packedGroup 6 0x1841e387a70f4a128ca2552d3acaa4b4ab40c2bd238959fe2e2924eacfb11bc03d567b8d1e12cab3cc67b0c2159de190832b1fc559d67ff831f217554d618b9534ace714d4a7b54c38316530c3de466986de19a2b38c1b503c91fc629887f0ab135624900566f821e0bbab36c4c325c559ae20493f884ef208c127868702661ff43d28277104d4e2e2b3938aacd31a4418a55e785b20a2a08dc24503f9045608a820902351bc63c58847109223cc46e95e70de1599e1d6818b0fe51cf683084c720cd1a8635086310e79599610e83a0acc71e240db85311ab14d0e0789342acc308fc9dec0f1277a369a9f0c6d706be0d8418283848a0f4bcc9ce8506a64f4c9c0da93e086131c94184565f9e3a1c24a98c48f09e55036a06834aa923191c3c894912bdd439e28684ac9fd3439c7f44b97aa622e5ab2ed5851bf5596e1998384a7471284268468d835208ec9d1413b82761a32af9c23b2be55456a8a822eacb3096412a82c4a7634ec400051998b7216cc2de9198ac7b166c2c9860aa26358f489856578b42166430555d984b25762b2ad1e9234d594e753935b22d559461da87a10caa1dfab27c6d306b959369c981f8a8af0b0ca2b564b85d2125c17356498b760aac65256478ba217dab22c3b107660ccc1864a73847608fc539418f8c96063a17ec5d1068617e446191b3104609f400482fcac8701448e1564184a202843d24f4f8c8a3d3aaeec0552bb958fe9d988eeac7b459425e915889531a1425453838b6a49bc9c18e509db357bc91d957e921b149c76c939d121958ee296890c834b02140d253b58a5e4ed2b1cc6d109bd5566aac81a6ac6f091406c81feac6b176c1fb41cb839e072ab19c73f26d23142b18c15f188d58be0e8872b07412426484884d077958b60f6817a8397072c01551e186de4782b15c0452391148e0e88522ac5315742ad8c80ac4f1c8c39385aaac4b014c8e04b378b7a2cda8e3c011238d588e2b0855b18ed51e616f935a9a1301441374d07809a039a680c4c31d75337e01d960f10d60f5a210cd0719be340464e859d1a121084a3c5621866a4742a62c43b298a5852b0fc79d0da21c0ab0ec01b02f5586ea238eb2914f0cac453560f8ac21574b07469d8d3a1ff266fcd0719be3404a238d08ac33130cb0ac55d0ab6585297cc1d523912cde25e83d925f212962ae855f0d0a129229dc55d0abe1a1425c853b166e129229dc55d0ab61cec25c853aac2f006c93f56138aba157c25e86852c2623d2b0ac73b0a75584e97c84a4887715842ae8619087551ee2b0855f28f558462e5860cac1f028c21e560d83be14f2b05c43d298b217444f509f901249ba346c68d05f9427630c8440a08f174402f8851298a180e8d993d482e703ec0b94093808e01bc04945e787661b4c3bf407b80f6179a2ffc6030bfe16aa78ec6d10e093c4e84e909f080e3c723a9cf13208e1d4a2f3c5e707f53c4e7898f0b08063c32b04c6d909c9581e348830ea87f16fca1f53bb836a4eec9b7468f8d261a3c3bf56058daa1dfc34984e6851b177414656038466031c0f256018e2614b439e55ff82ea05dc08252fb8f0e14cc355871525c34b842b64e0781f64bea701ce071c0608baafec84b1162504aafdd241108a0eda9c0c793270157e636786cd0b5557de1dd820f108e1f7c9e955f5847e0dac9d19334a64708fc99153d9a7b250a2991d323023157ce0c686bf0f1e0eec42387df111a23cc4ad84d109821bb29e9c23927a54c26984957eabdb1804af655f180a221caaf7c791282557b6302923eabd71e5c3a355e9883a36d2af3c75d0cdd57961bb919aabc71b44272453f898e47bca6a853eabc3013ca9dc5c3238154762c885952a765474259801b07f5577e1fb95732bb7178c3bf5535aa6a576aac1c59104e156068a495811efd438eac190e2abbb171c8e055db972a2f843558bfaabb3095c16e5375a6ea0d82acdc591238101d603a83f8a32f08fc1de518b847e1e4c6d983bca2f745ec8cb84ff231550a63c5959a82e7192ca14817305a1575e879911508123cfaaaec5a12ab957563229492aba70e14900538184864e02ad2c6030bfe48fa0b9c87d104105b60b9800302d952963c894a4ab3b1e443c38c6aa9f32fac5fa853116592cae29a8b2a9117149c44553f7866a4fda8abc6d722ad1ef61b787bca69b192c9a648a78066229a652c5bb194945ae36e916aa6b7179ca7c446b8ac211aa0c4c18b03114bb62aa874c9cab5694a8b447388e63952835d35b242d3f4e11e92ec9f3f3c0cace4ef9a0d63be47e94f039e063e5415b8f9e9e070aec78155d1a1ea4c0c81e46618bae19822a6d2970a9a4722a6ac8a110a94c0e2e0804129a9407e8c584bf203d4b7e2de803f09924b7c35b53018a6a14bc5f54f4f8f224c047a745e18bc20a22336c791260619b2ae7cb7d28522ed2ae6caf32b972ecc5e783771581238e471957eab9337ec27a55c78bae57162e2860cab874af45e555c1980e53dc60b55bf976656f6a7b8bcaab7714943a555b996ce2adc1bb8b76ab6f1714aa14f0385724092774cee905720aec78155998bbe11cc330549391c64c92935cbf7177e0ddc5654ef789860f6a777ceef08063bda8b6c409080a45b2834c80904c9238e4719598a0bb02aca494fed898612dc7bb4b2b8a4e2caa7edd05d1fb613048344feb9bca)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0445d86450c8e28a4b5889d68dc757bc4548241128622eca4c86e31db2268a354d5ef116a22a412083cb079e1aa44a188bb0d72139c0c287f301de03c448e49438c8a191c48ec9e52d62274a354c24113460db476c446b87960f3c35f86c12de511a68e78e50877f0efc52a846b14ba290429392bd13450efe1df96b3130d0efe520846b14ba5ad45338533079e0f342918a0d0e2a13f44a18a6113b65afc48e83bf07920f2c11b92b5036a22a445593c3274a490c41a887724821aa434f862b26de4b04b6b80a109f61304264847b085644fc89c912f146211a49bf494388d6219e24784fb2dad151624784fa88d7124c2468a41144639c42358a6710ce2954b5d89870a72151401483c9002e0f2c8a6817b2279219e2358a671ce2288c520801f07920f2c1e7852d12ca15148a6915b227a1254a5a94e5128511ae23e8a3108d615162bb96d688d715147388a2314c2276c00f801707960f3c24a846b012227bc6fd886688d72594511801f0792005c1e5849512860244042846b1ea23d7c2018f8088d712544a1823901e2062c1d6854514aa1574520938f141a06fc23587b709fe1f749b08f009eb716cc41285cf253d3a2649f89d90aba5bbc41687b71eb63a240df82f327ba281a7adc9832dde24fc0db89d90f6d3d6604891b692b3278c2f889ec92970f341e788bb285a1c4cb76459f8b4e165c2d2859f07960f3c35f86c112b237ec4a54a4d8f0e57f48cb464b8c96557a525ca5d12822584b6283cb079e125c247893f143e13e411c80851bf6477c1b789ea92830f2c1e786bf0d825b0a49cc955031a28a2433c3c907960f3c7ac893907ca219c5258f5b010a250452689429eb70f241e583cf12ca258c526c5f12ad613fc8ae4a4b87960f3c7af84ff1eb5219e49d8a5312ba219c52a49398b4e165c2d283c90b3e0f2c1e78959149a24e45258a45010a17c4b5b956a9eb3169c2cb85a50b3e0f347ac83e512b2293449c8a4b010a17c47b54f5987920f2c1e68f58adf30ddca8349d981e203bc4ec56c9879a0f3cb6449e587960f3c4f28dfb145124a61e583cf125106ee0dd92f693a70f2c1e789d31bf6275ab7bc3cb079e26dc6fd89969a73192c69c55e5abca268ab7ac0e504015bce5228dfb13d15bc63c49322addf0ea44d156ed94a2148c50356eb8f2619bab74c6450c8e276651696b113b15b9e0788936adcb5ac44ea569f836e5a7aa3fd47f232d5b8e2468a18adc308d40db81e2adbf1c4c3c4873ead57031c6ac500b84461dfa7e1c2bb2079290e1e483cf14865aac25d84c522753ee67e18fb894870f241e683cf2006402c806901309fe12dc5214eaf86c65b744814cf18b823aba476c5bd0d0e04ec41488ed19e15b76369835aadb707141ce54aba202100c88d540b849a16ec30c940b04c93a2e2e094aa94870f341e78a391d164d94b53851b1486084c3b1857f12f94cee3c3933aadb3198c232849cadaf5b5c09491b6adaf4a548db42ab806616ec1558260ad9b26dc1f289b2a36f5b342cb83c90b3e0f2cb6b91b715e55996180835b06b21db4b3256d7ad9a26aab6ac5b911dd276e323864514625ac44ed56d38b720ae431b920711dd492e925808cada31db43b18706ad9f1e5c38356cd891a0f2c1e484330cf6271c4e187912d9a561c4d156cd8f220f2c1e484330bd622bc46e866f0c8a11ec4d9552f8baa54ba964c3c9079e40669649149203212fc8c256cb8eda1d2208bc241022d47968f285048a8b1514745567789e639bc2735675acee59d2b64c95d0a462532b63c3cd079e27d42918a1cad8b0f2c1e7818b031a5b0e4f58dfb14915b06319942a925324a46fd8938a7b3537448f5167928224cc2f889350c8a0f2c1e7913307ca24e46fd8929126617c43c5891f27b25442899c3c907960f3c8b39133096e4572b5fd6bf14ba1e4453056bf8f161e3452c56bd84725382745c3cd079e3a2a985c645261525f64be85390a6e28f24bec97d0a66260ab5dc5472d4d5ae636884eb25dd5ade27f8f72ad6b0f341e7871f0a92146ab59c54b2d4d5ac632f83cb079a042c23c5187843a08540fe515b87920f3cb57513d87920f3c804901ba27a1304802500987960f3c80d840322b612fc804501ba30e12fc80d465387960f343298478ad5f45fc8a184bd231d5ab68919095056e40fab55c3c9079e45fc8a184bf20255aa66fd84f29e030f241e78f011ee213147a656a7838e4d9231fc3cb079a18fc3228479144d4d56a0a9355270d20ce1e583cd01de03c441956a587960f3c0c5818d24311d3e085874ead270c04b27521993ce37ec51a4833944e1d3c4ea47bd847a486441987bcaa4b56e4b4954f986f25492595cb2b29f15a8e3bf85132cf55a86591857317595a7e11b852b257d4b9e29b823725cd5a665be969917695a7605c844cad372df49a68bb4ad3321ec9a6569786e20d9c5cc4fe586ea2e227ecd0191fb20c847f25695864e447a39ec73d1fb15a4e5b98b67163254845bc568f83265a3ab48c7750ece1c2a8cac6d10dba0e0280bd017099246527e1cfc3097a3f3a9d9d1fd00764ecab47c6d109c540568c984c920295a3601f83d6ad1700ecb44c5b30ba246eab43c19907fd46f682e91bd11bd103e207951685fb1a1c18e82fcad0b2da4b41ca7b010a2ada5aac6dd16a91f1620487c51121595628595848947) (ReplayFast.packedGroup 6 0xefa309c23d0f1a1b040c587e285c713444a4820b047a0efc235846705c60f2c1e789fd12e6184cb5a85551406149c2b888ad0fbe240c0d38151148613d48c392a709cd13461df820b0f1a252423382e309a227f495a96b5115a280c446861320a60dbc9d186a88c272524171818b031a1aa2268c4670e420f3c1e68523077e082c3c6894908d60f2c4d183770c26414c0c296d709ea139c3b284d08c270efc4a48377041628e429594f689a31d24233420b934611ac105893f13b2252411c84672d6a29441718a070e425b141df89412dde28f43c783770d4e277426889832a9227ac744861289a31574268420b88d6119cb5a8a5112920b8c5038a3d077e49dc4c189a30f1e082a2cfc035249513460b0955888d7119c17183bf003e005c24a854f092612347388091271e27f44fa8a0b125a2534042876088cf20c42338a5f077e0f2c1e7859f092637ec4b3849514ca27c44a2878b091a235c5124467936a0b8c23386b90a72219c2688467092611ac37682e3077e0f2c1e78a530b3e19146fd96c913d219a445f44d1877e26d435184670a5a1342233c46b136a0efc351878310621bb42b082e307960f341e78a072dde25042918a512c0245bc47f894b08ce45f2235c831136a0b8c1e683cf0d7214b4b7686b9136a14b439a8539077e1a8c3c186ed0ac20b8c249848d1ce25b1c433846b14a619142f88edf0dd1219e1e683cf0a465aec4b946b9936a0efc351886709a31344389848d05c6007c1e4801707965b1c24984951ce202448a68577236d13464da83bf0d46219c45e84d10dda223c23387830ac20b8c1e583cd079e1cfc47f88bb0d721afc36086a90a4611ac2cf8dfb25de13a41df83cd079e124c2bb8e7112b245ea45fc48d2d8d22f676385771da9223e1e483cb079e44c42bb916890cf20c44e14833a59e266c1808eae906326d44e685331346240ca7b46ed93661bb4b6b847b09f51bb63768401136a0b8c1df83cd079e124c23e8a2f1ce228cc4fc85f10d46148c8c98a2b0aee45ea376c48d08fa285a268c3cd09a245e2371c72125450db6360836d0dd91aa61e583cf13fe37ec4ef463fa1ee12f488944d18aee45da171c63f07960f3c2cf84931bf612541718957123a5b8a171c63f05c612541e583cf0b3e37ecb5d83bf09a2268c38a88310d5208fc11d891e8d531a8c3c183bb2c66211c29688f308d654fa31fc63f05c70b8c4b7463f89a218fcb5386a9147a294429686e28d5326d41df84d10f061c54351853325c118fe29283bf09a21e0c3548833147a18fc4f348338a4a152c1df84d10dc6149438a86a30f064b82371c4d1077e1a8c35487830e2a0eac1e483cb079e250452889eb0aba06fc37193311066296423f8a2d10ce119c525913090cf1e0c38a83ab117623fca9b483392821e0cb7488bd11e654fc1b789608dc71a8c3c18715112623fc39f463f8dc6212c31f89a28dc722c42b646a987960f3c6fd84f52dad167e24a848d0b3d134626889cc8c7f0db48cd42e389a227340ea83ab077e0f2c1e683cf0e2a1e0c171852512fa14c429c8495092628e43718937147e4d9428d847d043a087c3b68a27106618fc2738561117e28d4246887d26222862171c6a905c6255a38cc57708c50b8e35486e3077e1e0c38a81b5075608c4b5282e30e3227543d48a2710ce1204077893690cf2bbc23e8a3c8f53158469c4719ad4a08c41df96b11346289cb7c85611096084416f96e685c71aa437183bf0f061c540da83ab139e1c644ea96b11346289cb7c96ab0ac2210c49b88bb020218fc1718a3e8e335a9411881b5282220f43f792a12c06289c24089368d530efc0ea80290792005c1e786a302f6445a268d6b509a1154e3d4808c89a3134424a84d1091a154c2cfc01f002e13dc7ac455389a20eac35487190aa6124c2468e710a9e06fc2ae83bf07960f3c6fd859f111e219c48ec3bf126e28fc4f3878b11af17c48f0488f944224cc4f1878b0c8a03c4b5e4867803e005c04884650756459c0788239010a1d844f6818b06de4ee499a476187920f2c1e785f12ad63d4c25b8f728b3f15741df89630b3e254c3c586450be247522a9c4d1092a1d8423e83bf12f224d42468553092613dc4aa8a17145e13343c585f123c227923b0c6a909a20efc00f83c907960f341e78761144e14bc2a78493091a28bc7388a170be255ac73f914b296a40223b0c47d09a11b8e1df83cb079e249a354c3bf0d52294c3c58a3909a20f2c1e784950a9e123423e893b1ce2287451585f122660f945228dfb13d247844ae46a98926134643389c72d7e134452889a32b0e22d4426824307791346b5f83ab077e0f2c1e7855d0e3206fc3548941147a5ba445f888f0dc627ac6fd8a49094213444b046e38aba5afcb7483bf128222ec46b87612dd2247424886e2923b24fc4ec89610472599a371d429143d1aa6b5f83bf0d521b8c240891d0c8a289c4458527134627941b694f6923b24744da49278d7e1b0490c491dad7e1c642ae83ab077e222c293856d115222ec36096f68dc71c642ae83ab077e24dc44589290d821b8c45d88a927b11b8e3228647126a5ac449346a9837e1c642ae83ab077e0904af788a90d521afc67586e28d5357bc454855d077e0f2c1e786a9146a37ec4f386c10dc722ec32286472dca289a354d5ef1152157429386a90dc6)) (q (ReplayFast.packedGroup 6 0xb9c50989390dd2095412c82e5125e0b1405f935508fe2842173c1d105d20b9c4df82432642212c3f7893904b20954812825b210e036c3978663058a426405f85bb0b062344404896b04be06d448142e984b6096406d92b913310b9e15981d18dd20b1c174899f137e4c84421881b270e24da06dc6e9058e22fc15982e701b60d1c0e889cb117e1ba4245849b0b2e0a4c4a189708b2f22fc06d81d11396096484c86331412261450a936f27be4952245c0db068e07444e588bf0dd21ce441d82930916165a41dc9710a6e281239cc9750a6e284a245c9cb01b6074424588be8b2f036c0e889cb117e0acc12c90990c66235c52b448b8dd21e244a48843103620d49c3847f13ee50444bb40db84b2095437488bf09160a4c1a389cb05660b1c7cf9099017e036c39c82ed091e11fc33d845d2aba425c846908f0806283c9978930891722fc37481d113960d1c15982c704aa09647cf80db05da124c502853313f50d1e45f82b30dd20b1c12a8259068e122c78180db05cd122e0e8848b13e60d1c4e591230aa2152c5028a0104864812245c347117e1ba412c829321321ba445f82b3058e0b9c12c8255117e036c781434792d607444e588bf0dd2122c4f98293036a0d1a245c8bf0dd2272c92a8843106a50440e88998868f504441e883b106a1fbc40f88ff2c060e944978a1509164e1c50841d18b2e096c12c839d038a07444e58347092a255429b8952868f096c12c839d038a0d1c05f899f13961e240d78d5912d50d1e1a388be8b2f22fc12d8259073a07141598255004600542cb495592fe14a44c049538a62293a45fc8bf13122506172894692731ba4163894705d122fe49c86e9058e0b9c17788bf133e272c4cc896b1282124c29b89be929b049c162494b838e152cb1b4949877a4c844af49478dd20b1c12a8259128b0b1406e82ee928714e44fd49418f1206d412a82591a76356249cc939139524fe24a849305dd24ee01d94549273262412d8259073a07140e88255133e26e44b58d3b2cc524de23f89ae926b124c1754933858e47ea374c6e9137e56544cf492d96aa13d21a3c25504b23e7a1a2c38b068a0d1c928492981e24c8a491c64511c5235e50a879514c628244e8825504b226147cf853711ad24764918a4f123a2602491c92312fe149c4bd49238a5614d451b491d8a5e28ea374c495131a124c2468923123a096c12a89a7138a26bc4cf89470dd20dc41b183391321249e24982f08dd308fc3c986e8924b2d5427b491f847e575248ec10b0cbe5762481c31f03c1235e05f95a2917f0394b2c48bda24a40fc19090b48ea3039492647458cf6182a1d2c7852d8107460e883a48cb3196416e401f803e1c24369837a8e871d143a8874291130f9443b888908da1d74a2442fb84fa162417d488f880a16f401a83432a5e50c4407486787420e743128c92909f1914014483395da18cc57848318b0e3492091d4b7024647d4036806b23511f8e6398b4d0a6231ba3f0c5d10b6a17e23c6c7750ece1c0a3b0c6cf0bd11cd63c4948507711bb600b87250e5217fa35cc321287d1aa629785390a6a32321d2c25b04b21cac1d240e997ba2c9c5db952117c5025627d8ea680531e4ca4e4025804a3ce420390f8804b10142018f44802f009424a8016804b03a44e14017802e268c3c986a9004a1ae4b5880291266285c0788095264500a635c96b1002e268c3c980e9004a00a449f8a2d047e1ba66d9957e80531ae4b58892500525ae400b89a30f26009411f957f108e36cc3ef893927a6255235cd395002d1a9e27384f28cd308ec984895a8ca716f41ec459781ce3e7a1e7c79128450f2e3c995f48793101c86940e9879e268a00bc3c9002e271c4cb8597124a0f2c4d58949004a062c9e982390fc21f4408c922b01d2194c4d94597893625240c5802513864d744d143cf804a503a1e4c3c90797123c4e343c9812a125c4e340958d72252200fc79d2905005e0148669002e0de41e583cf1bf6007c3548095236e1c044a489c7002e007c04a8993134600941e4849b0d4d0f264d1823b0b2e005c138802507920f2c37488470fbe1ae40d581a9031a286c3a9832b29dd1ae635c89aa8dd3268c11d8025076d1ae604289248d53268c01496d709de0094353d40f138519a64e380290da61e7433d87048b4b3cc42018f348123101420490e0804b252404884950049024633485a5236e0f2c1e796a9012119a624880248c273c7427987088b4b04a4012d295004a46da235c7970e090096012802909de13b423589a3133626dc4da89c3259624344b789bb2d4e149495e409193460dac4cb402593460094967836300520dac17796f7124a26ac4c78997099a021417182250ca626ccb66934d25fe213a012c01f002e024423596b113460dac4d996f7124a26ac1f280852cc2271c17080250b4a0f2c15792d113163c7c78682b71ec1169e18e88ec8ae33ba476444d188124282235c9a306d6265c4d18371132600a41b183012d2608741c38833121e4b4419c4467875206dc6b943cd848a036c8b143bf892a13ca171c6d306bd082e8079005097a4072014c3bf12924abc268896f136a0b8c23393dd05e61c841e783cd0a462524105823d077e184c01495490cd227a44258527116215c2014c46b0b4e00a400b83cb079e05fc18895c9259119a610589492bca) (ReplayFast.packedGroup 6 0xc5c660843919720af4913443992ba21442b28567135e266c9e3898516c2389c09a83c7062e1e941278439069a0b4c93a499b931e377a4c2c3170b8a26bc138800f133601340c1930d131649a44d189b51c4e32e470a8cf91c3626141e38135098216f403083d910a2590415e8dbc936b26bc4c58d32935f26bc6fb498f931e0c8c724498f85e6263a4d9c96108b638ca4c7c9af1bee34cc4c78d712cfe2d824d7c9af062e26cc7248329251a34ca4d9c9af16c20ca4724489d857222724d7cd71064e39224d5c32325b5269e8f78851104604cc34393910b7a47bc4bb885706de50d24d1c9a3007e00d465149a39a6e00c465f499f856e33ea09dc3430275266e2b385690bb60ffa4ccc12927f9265e2e08325195d26561b38c5293272b041b88bb292eb08b4114821b044625d24c8cccb080a39724c7d4eb1c9126362ee860c931759fc6d64989a9a611324c3c5670ad258d24c2ccb9080a386a4c1c341062112a684e800b095126062b38569083e58d24bec6850d0e25f46c1497f8d0e251a4bed4bb1ad125ee4048cf092f316cc01f83da92ef47bc01f8e2292eb380c66581a31a9125ce007961c92c31dc44b087692b7525c6823889092c325844b98971299d25ce2b185650d5225cc293852d16bd25ce2b285630d522d6c2998b5892e325842b1856512e22d445a949718ac6159463e455380ba154a4b7c48f05e125ae33f86850d0e4a1c6f449678e0213d24b2c701070925861118525043607fc0fe8961285e1594713845d08a638547108e41096e13fc641873b1c91258e55285331559258629294a692bf0634a11495d80be018468f495b8aa2507a4acc6ab0a721cfa377c3750ddd255e3c3935e92ab0044924495380864e9a4a7d35b1d4d11a6234944a92930c749789440894f04d425f84a6928f16f4261873b0f6223d24a1c3a306291b5636a819309c125063688706927b49bc3ff8801126f46cc3d58e5f068224da49cc7910cdd24dea2685f88237152c0e3811a926301e46ff492f8c0a18042d442ad8176189c15641d1aa920c0432481d092571c14490c42b09e5007e303801e923b411419190289237083c0d549198482562a48bc5291791141e0db82370a0d240e12092ba8dab137c75386d5062123fe2d085dd0bb601f401545fdab1201ec8b545fb80a64e322c0c5fd0b0217ea2efc5df2bb5005e00b96268397005c0e548d7802e593245fc017272520ee00b95ec8fcb005cad247ad802e57e23ccc0172bfd1d2e00b934e8bff005c2ff4657802e195a07ec01701f91d0e00b94048e73005c919465d802e197238bc0172755193e00b864e8d93005c8f346c5802e495a35cc017247d192600b91aa8b57005c8d6402b802e00aa2d4c0170b55165ea8393690e85009e34386b8802b009c00a817e8adf107c306449b8442402a164c2370591122e32396ea8723090c76c41e18b5207821c6c3792d250d1e3ca9586868b1a4c873430b8b7a59b217bc24314e50bd62b1965085d31e54ace42e782825912082c017058e1ba408240638aba018a172c3ad29c10b2e11b92be85931e1c9d24297846215ba0c4c25303110a5611887e484eb101c644424b8f1254da104c3ad26cd078636b830a83a31db41b041bf8a524cc206dc5b90c69001600292ed01b5001600280db01ef153c3a6403d8f364de2002c1bf132a096c12c80db2572266417282b303a2036c39786e904b609541258257052e0824837902105ee0bd401e864920fe16ec31d921b11a20014834403d84b6095c104906f05ea07441c486e9052e26fc0f0855b075e00f407b82d1104208440c5894e81ef095c37481d101f6095481082e50566036c3978259058a41fc2dd863b1196234442e880920ba379483b845720e900f612d8257041241bc17b81d107160e243748295052e26fc2ad83af0f2a4c8413a884b108603bc07b87ef11761b2483f825704aa40842dd82e5137e078415981d101b61cbc125921b007a246213ad321248a0b42104c1d10dd20a5c17289bf03c2156c15980db0e5e0ebc12d825504960b2c13a82092052267c3ca932110860b240da838d123222ec85c86c50b76486a164d321108620d4374827507221c5c12d825520520acc06d872f049642e42dd891b2435082637482c90596156c1d78389068a1e544cf41e1848608dc4ba41bf837e0b94509898104b6095c5aa8a470abe08d412c80db257228140da86e904aa0b1405f80dd127a03bc0f0884b232e0edc3c783632dba296a0f0c0db0dd20ebc12d82570fde08440f2818505cd06fe172825b04b2036c95c825503c206bc10482c5017e0374990884b0fa60ba44b88921037e50544bf920d12ed0ba60d7825b04b2036c95c81b5036e24ac5009415241a27da104c9f3036a25d20f0c2e50dd20ba407781e1128224ba0f0c6e905d203bc17281e1128224820f0c6e903a20ba4990884b0fde0b2407980f701de0824172803d84ae0954810825b20de0acc06d872f04960964162907f017e037430d85bb03c2245c31d8133007a23343d642e985ca096c12c80db25720954174897113e61e5416280bf128e35643cc834685d30ba4172434781b614943a5871f12390ba64cf87952af225ac2ad80db0dd20ebc12d825504ae0964990884b058a084405f81852b460b9e1b08525254d0b964c481d10dd20a4c17441d183a2))) (q (q (ReplayFast.packedGroup 6 0x1eb436249ef89ba0fe24f6c5b32375140e02f85d10a0527ae194904493d305040154125824a047411749e793ce27a4536816714d127a60b0816514ed279e5388a9d02be29e20a7c21f044a053a4f2c6452625278e2d584e68a3f072c28f49df803612d2304c14503351766171835f0bb218224eec7730a41276e2df8dc893b300e4a2989d889c316ac27049d9807239ca0f4c61903d1275e01b8eb7000127561ca82c493a71a4418849cb8a32113215ac9cb13a63f0415a90a293a70adc15d8fa093a319ccab0444d8c46113228bc5170935273e1cd82ae8ddb005c290458f87360ac227fc3b10dda158a278c0a309e112a62db8619078a13fc34288b90b1e21bc44284a8939b072c22480bc863f3f64195831f2181272e7cc90550572409a4e3c5370a522d2a4e2c1cd1387072401549bf9e82101488049bb8746561248ed675123a3f523cdc79b0a9e15fa3fac10505b904ee18e813a8e8301dc039822e814f04cc34383230b7a47bc4bb885110b6215c411885d0fb6234c9c882ff20ba226ca1e86b5031606d49b782310f0620f43f88211014e10f2032c5bd00761a1c1e18133099247bc4458323135e214442b8231245a075c41188d327220bfc35a818b0e2a1e0c3a08c5511aa590403287f4894f1a1425349b988b643ea4dbd16b096126d62de92ea93670c8c9c849af8992226c9318652935700840bf45698ad2268e0f5822e8417082c4d19011098640024d1c4b70972401a498c0b7045d097e2dd825e8437086c498499b84364e9a4a9c21b12a5177e10d85de8247086c091498f8436581a4c5c21b2d45261610d967a9303086ca8a463d843618f24bec21b2cd112be10d84ae92eb086cb02496b84362d0a057c21b015d1a3e10d868e92cf086caef45e78436179a4b0c21b1d1924ae10d92668d23086c348492184364faa39cc21b0e71051e10d81468e2f086c38b4825843649823bfc21b25091dde10d92528d8b086c3624771843648c23b4c21b23b915a610d91da8acf086c8e645658436475a2b1c21b0efd08be10d822e819b086c34780cc8ab3086c0f591da8873086c49883fa8007002c00180ca845304c40eb8170843724ac21c840104520f442b4856704364dac73c8c8f0eed10e610d8769125610742178e791c7210e475485590ac63b2a2acc9611c66156422f8d0a8ac708a425e85b3104a216c42b87db11a6248221cc769043624ac2178e39083a39e464c822900fe10e42b185670aca127ca1794bb1d9635246f5803f099220943b8868710a2216c42b95ab10461f6c46986e700c64e4444d93f1031608c46459221035524ae3b4842d0435248611484c9007e10e44b08e330ac615948f68db121491dde4cc8e388ee308a4a5d8ecb111637aa3b4d2fd043513c690b803928c511862ce85950c1908b62ea87fc845326cc10d85630ace538c72e421b8436158c11483630ed2159c3bb892b251d086e3b8822d043608a42308d7509e2263c673855902a22612230c98f0ee208b46738ca90452086c21c84610dbe1c0471c85591b3610244be84c92b6111869478228845b32e40198229043610e41168e391ab64a3ca6c84010dbe4e12116c701251d08a61148ccb0ee2361c019843912c238cc11685c108be0f5c685906b1d8908b64b0822d1c6508a666589611c6608a471c8409045b116c72e42299366259a111c2d30589086e11682290436088c23084011241118610d8229045a088c2308921a9b2380a230c21b0452118421c822d0ace088c2b28e03084637e4706928f0dbe26ba230c7711ada32c411682290ac6159c10d82231c0613d4695942f1c0200cc21c86df08c226041f08e0d1bfa37e434284052b651186019843912c238cc71c85591ab633cc9c28461081237e2445c5bd13551dc64b58771251a36b23b8c5630ace268c490898b12d610e43b887690ac6159c11187770aca1c1c5ca897515ca2ba45758ae71336222c7548ae129760e824d1c96b131610e43b487771c721c1469094f5172925ae4c585630ace268c4b584f512ea159c2b184f51d9635242b2833b278e3aa42608ac492d7268c4b5898b29f9268e3bb898b0ed21c1438385630ace24824b5c98b08721da42b185670eee15946588e0d134613cc27a84010dbe1c142148df9006a25ac69589afab5619fc34284ad1c0125ae21c942f066a38044b595b29347262c11682290436088c701499b8872159c2b28ae515d21284573498b9316263c4c24991858609aa4c7c96108be38ca4c3c42b0c21261610d822303f2258471987710ed2158c2b28df092cf10044c389911cf113c62b185670e0210a4278495d85761ed221cce49135e158c2b3843912ce38b221cc98f1bbe10e46b8832b1a66050418b89611c661564a288cf888af16cc66044399c9210e467c895d1b7a094422b495d862e0b0413544578aca159c4cd93c7130a2d8421c8cf91c82389c26081350d0a0f1c71c85b11ab6268c5f787fb10a226d465c803112ba242c0068e150156115c71049b58aca159c4cd93c7130a2d8471384c10d0a0f1c71c831724d24c7c70a85911eb6363221cc5650ace266c9e3898516c2389c2608685078e38e42d88d5b062e10e46de825113461ff442892691c2a47f472049a38c36390221cc317087249a470a44398aca159c4cd93c7130a2d84a668e21014600dc7138e390b62) (ReplayFast.packedGroup 6 0x1c2a105ca3b0416131c51e4365957a0d9455f4e0d8ef21dac3824e03889a118a621cb89281e2e42619cc43281e30ca5edcbdb1bf5145e28b8146969f4ca49044623829205145a7830e8c3f187c311444d889a398c2f34e01a9622ada6ffc24525c929a65348dff06ee55426ffcfe5178137f6a91879f0e1236f44bac5e706f51d563aa89749b07360c5df4df98eb24db251fca3f1785269e26489a69bef0e546f8d4d1062935ce1508d729bd7166c2c9860c9bd32ee4a8c8bb4888b1b6c36e86d7088a0ffa6efd01522891b160d685e90d8937260e28cf89b7b1db43b187028caf1dd43b786990cad36b661e962f299512de25b918496f72dec1b58ab8973b2b0c5ce836b1769366e5db940f17b936362da95029b0f43d4693903c9b0717c45e04d75a4be1dfa6b9c2830b5135c636b874a9adb004c948473da23e3fdc26391188be71cf46938d3287b316cc2f983d89ad32554022808f0e96596ca6f4d5b842a07e227fc79d09fd269e19189a68a0f14ac2834123885a048a233c23508cd235e00288d6935f00fc4d74229806e08a24cfc5bb133d0db63c7836c913b00ec44e4b3580a22cd2478c2c111e1073e34a81ce9ab300142d4477f84e61dfa031c82900c53526119947e9a7700d4b1f47a9875e1ea2233c55d08cd34e630d96d28b1b0eb4a6144a38b1a128a2d6c23b0b591a863c586a09a6f0aecb244743aa8e1d0a1eac03f1c460f52699d1432292131c8014d2b87464f1a52fc00514bd34960da93d09a432ef45c88371159119465dc83e51769183e328860e967f2be40af8b3e947b12ec51e914097c32f845db8377158930b65de8bf306ee2b224c9c99317152f6e34b950b24112bd61ac835f04b61b5a3a5d5470e9526564ca8bdb15d60d9457a4bdb86d60dc46164b9f829208ba44bc89715892e065ed8bd3173e063c5c040fd800a03f268fc79d0e0928fe51f8ace9a172f246854307860e0e72685cbf515922f745de9553165926164c28f4294bf193c52f47e58fca4a8a67cc0b7056133ce5dc8bb51732063c5be4a3ba03a28ec80d4c118b56135403e4985a24240fc9c19102828f051c4c24addaa5a2b74aa88c1099d713ec7144ce785e6507251bca370ac5332e028833510e5330660b940f180d32fe51c8314992f40f464b90f499730f8c9a64cb1a81e2b62657c17502ee00aa654cb6716ee2adc1bb8b6716ee2adc5b795f316d9328e6039595182d326613982890eff02a43bf4c93a6b6176c82583fc991f2d549ad8dfa991b0f14a05494f929e2d52645cbd1179614dc59141cb839614724eec22113b93226a038b26839b16740e685110056072492f4c7d843a02f43244c6d917e2602632c4b12031073e1cc8149062907360e781cd0e59318e50f822e98b32b045e88b9b17162f2c5e3818b29b52c2e5858b0d0a522c3a629c88d26912f265648bbd06d62e8a5d4c56702f52d8629a853316612d765fd8acf17862f8c5f48b5b86ee57ca4bac9752c1216a236cc6d90bd12d3e1d8822e938f410415b90968fc71f8c4e38c6d169d2d462938b5a969b422481882b7219d2d2e020968896870ae484b4af19e120adc78d4aef8c920e0a474cf551f1612f47ba406591d20192576c6250ac52ba65d9940f17952b9e5d99595179529c63ce87030ef229c2570cf031df12ab65fa8aa9ab2a2f0a4f7c21b13de08ba538c79d0e06587c5384aa58dba06641af833116a929e689590fb1ffa222c85c4a77a1f63d1c204912694e7433c15c908894e31db44b34a6f80f60fdc736941a94db2d5403d8ea694d32aec55f83731599299e1cb83388dab1d4c50682bb0da9299603e88be94c71a4419e438f8d2a0ce2149c293071d29465288c4c94c31b5c1b04977899225da52fc6290b511ca605b82ae8e4b1ca4392892e8ca31944a0d4a5d975e1c545fa4a5b8b8a48d252cc5bd0b82569c8364a579de655d47de47678eea1d9c3834a398762158c3b8c771147129563bc822709c9294e3b68a52851f4b5438286d3051d294e31486d694a32c4c0af8b5c949f17a42d44a1f8032287a26dc4db09f1292e347927e9493086c1fe4a478e820a1a522d51b09591b5636a8eef08123efa521cf7d228e10248c84a418da60de42354a3f86d62ea236acfb71f76101c776420384061b5251ec4c5041528ee10584c92039265661c899515fd28e639285a8946f4e2c36c85a8863f3f6418f902f20cd28d62d182ae946713ec78e84f2946350ac9e68c58945f14b46314a2d8a4e14cc632496392c6149c2948aa8945708f453744698dce11a2514c68f144f051c93f4a258992131c8a14a238bbe0fea36bc6db0dae16a2311c6230ac528867e994d692931a1c4a44a1f8042066a50ec69115ed286e37c86ff0ac527de7d889f71f51286600286b913f9285e79690c3080a431250ad0c922361b9c88f4a138dce43f2508ce11196a102471b4a0fa5ae05c2506cf87226a3d542018f6089a33c4c50684d11e3d283620184051e4127ee01289fb21dd0bf637385b105f9282e2f486b8941327f43b6846a90cf1c844fe42a98162219c1544a0787860f1487f4a05898644a2501cf411403068c7fb49ff8dba0664057874293fb1e5c3a441f58eda1d8c38241ef83ea07bc11746c98d2e053436449fba20a102479d49f9a1a20cac7f349f788123baa4fac4d5222927ce25c90f293e3)) (q (ReplayFast.packedGroup 6 0x24a2633ca8d010a2b2204cc48f09f6026258ad20707ad23261128c7c90632fd4a078bc286eb23241ba883115fd0dd61ba837118cd17a62f48a3894770144b1048c9972a30e41bb8aea90630dcc58a470b8eda17a22f9cbe3176e2f745268a868bcf2d9caca8b728adb0f5c41889ec89332edca7b8bdc81b7481c06d44858bce19ec2428b5105c215b49ad84992b99179e2428b5105c24d6c33d8663056655f48748f3321d6435c86f80352b5e179c81b934704c1179e15e82c31a7115b63ce969124e6179c64c4499890a19ec5a8843309130b849ad448591923b243ce867b0e161b44b4892730bce28ec5a8848509321224963896715e5121644b85f3147e1b443ce82e117921e1c299856d115221dc24292c715e611fc4b34485886612141f18b7b973a5a6c9a68b7a9d93232433d88fd091e572c579847f0bc523265a8867b0cc6074615990e903a23ccc875907321ae174416195af081217dc81b909f11913b1eb6e83649d8b1a3c2564ebda0560c748274eb79d6e0c9c18e8f049d6f3cac18c8f169d5f447c87a84bd22213aa68549033064243725c3c33929720cfa4dfc9bf21e90d961b28b869a73435c79990eb1f4e34e48454a5fa1861ed4818439f800a0ec451c876d14be1a441cf41d38036074a746ca85018e2c8a73fc6250e5939b65e68b778c662f425a8c099092a2d422f1c07b0bc52dae246861096a3249c04c4adb9fc23e3c15c8ffc95af1db43668a5e956f0fc403e4a038bb6292249cd06720c212e482d441196e6503c5b3409988221c2404c8b73156e2ddc43c8b66882317ac04c89390cf6280c1e88b6916e62adc5ba823d0f2215d456b88ad10d21044240968494072b6c2408adb024e19ec04c85eb15ae280a56dc67b05e12b5e5b98b7516d608f498a4a0395b22b6c56b87910c8a19bc98e88e0927302642f58b73156e08f433d8b752a2e22bc46e89390c8a11ec5b546dd8a2e08ba04cc6dd0e121b7404c90c91cfe389c6c39643223a280ca0445e3a2d60fdc73685e306bd290e9858b248dbb39fc36e8ea9021e3a345a891891d6e290c7468b5123123aa40878eb72b5e41e488d8f4121ea10247574eb79e6643a487590d720e6017cad7966a9d533a3473f8b5101320bac16386dd23123aa475b8a4394863af275bd5771d6d3af68c88f7d228e42142d98eae9d6f56bc88d90791e82365c407885911de43d2757d04711dd3aa679990e921ae0da48394e7f824e39fa5a8ce271d1a11745a883172aee5742746c0990c22124473fc09905e127fe32f8e8c8e873c8ca50880e813319ec38480988cab1b441fe40998132195436ec6d71d51195604c867b0caa123c331918903a255dcae541d19e6643a486b840920e643a47d3968b21ad026633d86552312125c0028e2916a201348648099091e592cae588fd15e60a048f886dd13fe1d0c06a824881331954864867b23122d4424780992b9a19d4b2588fd1cfe0b7204cd2350b26013424b80050162026415781d111f93aa67d6911d0572424a32ac6550dae40f488e82b721251956713845d0ca93a3608582dc8cab592c32a848f16a219ec86495cb11fa2bcc8b58e7f05ba3a342cd96651b493a3623f83f69d1329ac5488377150539fe8b58225248e1b6c1af46d785a6592a0e9c01903a61d021adc6d706b539ee73d82d326ed39e6240812b087139c6aa7927894e729cc7d24e2d953e54f48e3813f027a04949db4e01973e0c526fec39503a5367e029953a9b0f5b3c3cb96ca8d6f0bc435b964a920718cc63946b7823e0b72358c1271f3d161635b85850d6115962949419120622a4106889325ed047608e85649ad353b48ce4b5196c61c245a88a4e86cb5a5c1b24b9b85ae55a25c8d1a729fe578a427c84f18ed2d8e53490c896a3060c4b7c96f21910d9e1b38b8a953f0ed4b254a9b8bb618321b3cac106ce2e6a527cb912b2a2e224fcc1012a6526663ce82f092df5a5481e47b993f240c23c6cb9f06251e067008b628d533e9481882bb219d023e04792fd025225ba047c129011d1076354853316a1023e00f82bd008e4a64047806d00d61e041c1838506624dd420e4781803e011c047806b25320af43dc89990f1a0b7420ec097091e0bba00fc129012e25bc00f8129012e123c177841d07060e142138005133217246b48d9f149d007e0948999012e10b400f86d1083a390426f837b09ca087400289550de6011424782ef1b7a4f6ca32833c8be736f44fe401f9b0e0dec36981291ada3af404b842d13320d8c6fe801f0e061e042f983631b3517ce09482b3012e10b4213807f080211ec632831f0be6149454d8a9f1c5a03c46224d878252025c213842d062e0acc04b84011b0d398eacf91269cbb4fec5f94e27a23a3f0c7d64a4f9c4e0b14ada82d5149d367e6cf82ef05e235b44aa800500860afc324810527c2197416e4d6985de0bc41c18005255235a472e82a10dad293e32e82dd05421b5c5274e5d9ada2554002804525520ccc324810526e9392602281f303da266a505d28b141539062768ea69c7313b4af14e33981653dc60e4e2d953e2a6ca7b80f118692a7e54d93231872240c61d4a9b953653dc54f4e27860a0cf26adc21d1ab5388e1b182e3112d294e3ba8a529c430c4caaa896a9c3700fc9744b9f828a2e7a70ad0fb21fa1cec87b4a3d8ace05fa51dc7790ed6) (ReplayFast.packedGroup 6 0x8ba627c0050b923b222d3c3430b4d2e065c08bc68b1f503c627449b816e126c312858e9cbb0fe41fb800f2b052dc61fc83f7001e566a5b7ce5d1b052db630d900e96cb454c7c5840522dd24365b38b6d16e62dbc5b2890d16e13db6b2e92009ecb3db425e8f6494b32964826502ba18e434425e90c2a053125c3085027aade558217ecf191e923cb417e8f26a04b116c3a64c0b983a56546054bdb97b64802599cc0316664af45ff4a358902532a1cac0b7072a28d43c6501d946e139a80dc323225140568cc901522a216dc8a750158b5e16c48a95011a3e227ea807c5b70c76481c8f74c979df2325a805c0910ea60c9c7745009a3e20b744ff95728f6316f43d84cf399e62ba2557caaf171526260a580b90a2a2622803cae10ae2101c15a50058b6a16c42d7906c9bfb02dc6fe47278eee184228dd421187a0abc393851a8de317c43784cf3a00a503c679500597062f945d1818f17a93976a078e5ca00708bc5cf86d89dcb1994a8749d385ee274a550c2f71dca08e45504feb8a6214dc5f54f5b94720f220bcce4902f13c0e91783512c5d3b9617b89d315fd1d265b88b730a522de2385c7490e163b22515c03b1dc9080e753820293a70904515410d9fd6274a056c0ad02193b7e068953c9bff0f041e1912c98f7437419090a898c7156c2af856118f52aae5558edf17e9316e36988c893871c5462d42a3873a0a8c4e140b5856233e405a8c629bef2b7c6fa414f85ba053c3fa40ff89de03fa6b4c5b5127907e60fc80bc990735a419241cd8b4207322acc2210ab131d69f2832496c300145b04c59827e58b236cc0b71bed13c615d84f08cb7196c36c4c118cf63c0a4f4c0d91bfd272e05c89ca84b7096c4f440a78992029a031c03f00c50d9e1b38c5884ef0c8c13b4b59801e30420e6c59b039912a625c84a88ad3012c2b445598426156230ec3c31eb5107630e841d16b1190e4b1861d253a031c63a8c83243e3202320c6410c861ff27e8c8d30b091bb6376859525053f16192943b2339290e5968a43165d3d5e10e82251ead3e4e7c98fd109823f1245fc8bf03fd30167a190f720f60da48904b33980a2ccc29b8c029f1b03447c64f859fce432c0ef8fa49df704f42734cb1a33e4372464c8c906b9284e50990f8896b139425a4a6599622b4a1bfd5d306fd27ae8d191a514ca07fa3dcd0390f6a4372192c7b9064a27ac7ea4a378eca28da5c2cab9170a0ddc5be458d81de1632192c325064e3ffa777ceef1f093bc67768ef1097a3bea18dc31b214d400600980532b1902f60e180bc8bc3469c3a785e0954f404c8c784c122fd1bb69f781c70dd9258e4b18aa69ccb52ac87a4e4b8026392c2ce8e64924b24941bf4f87898e3e1a68dcd8903be346a36ec4d909ae1b727f6c5b327593fae1d8830c9e533ca485e8405217d2cae5958c889fcb130c6944fd9a1fa441c2028f489f6f3edc10047258e4a0e825b0c79903f12abe5e896a117952aae5b08c88954f2a9c557852d155531b60bb8c6c9fa71aac5e84fc3848e15449e44fc182fa4ea27dfc1ff22c633e27ddd03d1fd643d27dbc17f027e07fa5fdcbf517862fec43c8ace9f2b349c7ca4fa79eb225ca7d0c0d301be00aa376d28327de16743764f99898a130c7ff4f8789863fba0fcc21f042e07e27bacbe317ba2edc9a58b269ee726ac0bf864902820d821ccc34f06a20e6424d822e9ed70f8c6d345e1a6b60a1c2f0807308f116961ce821d0b4934ae695920892fb2e7c4be46038ba2180a36cc3f30db12dfe323864516fd143e28784ae9ec3416c25e90669ebf0ecc16c83531eb307cc0f6822e935700444d54f57817a16aa7aac5bf28d6099278fcf1f22311a5634a93e8873308bc1cc878c9ea719241b04d759aea0a2a7a6c48d178d3cd627784eb07f13cce4ff82ee9e631fd41774bd397a6462c5434f2f923a2e3a795c68f25053c867a190f70812448225bc4b72d5d281650290f88c7f18fc8924eef9fda3d3425c8f56896f12dc2618eee896f12dc8a44c8999122f7278fd11f098643d2789cbb5047a4c2a786cba315922fc45de818b0cd13c160e3851c96bf0ccca2e4a2f945e31a2496c92d07052d665af852d16b117969ad8289148e17842f2821d043e145c2734f0388560812780c4090f69298eaaa8a629df3447c8598321207928de3b687750ef228da311c62306213bbe25c913a937726eca324b15ab0a0cf231bcb150c6d3ba6a77916d226e101c8a84b97aa6a2e5c5ca4edf8a722cb2746ce8d16d13b6630d861921213b56b25867505b929365d98bd117962934542431b86360ca418e8fe286373ffc18d90ba8e57519439595849d9700fc01a8efe9d931ae43a44107843608bc21c8107005524c65d98c8b2b851696151839d043e23fa2c1c0b51261097e2c1922304bd034600980d0879305044b54091879202442d240db89861cec06d40998926026273fca0d09a20adc3a946558d9e19520fec1fd08be07e269cc08504824ac4a6b4c259826503c61240998cf602643ce965e99330e5c73f4ad78d9e2b5a578caf11e8d13fe3ce800509fe25aa64ac085157d0e3e1c78b8698fb45ac27940db81b623d2576ca83281e2a3254cd45b15da3692242ca95281e2a621e4d0db07923cba0e8c61b19290266247809911fa45ac27c8484813319ec04c848f0cc613ec0e84929810a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1e03995e68393072418346d9954215ac4e9414982921b626ffc3c51bfd39e602580e7134707c417c89a2823b0be408e40638992018a2b6c5af0ad92326aa388c89c4701548004015802a3dca31bc5b90c6d2d662488e78945f388c5f049cd803227323aaca550ea9007600e8b58917f001445f4725800a1c92516ca2d145d3f5e2f18ea69f8f08f49b94f9380a646c27c8cf931f223ffc25d8fc69f2312e42638f90986b3f6c61a8fdd0976417a61ac4b9098e3f5a4efc9fb15cd1f1626a89de890b4c2c61a435586aa12122cfc05f006a16e444884090ba22144b4493f90b3e1f148d98667047252cc72f4743880a1d0a802c2bd0dad1da615d8e8a8d731ae43b44f05881216cc78241e9814632940f48619057641e429890369e0b4fe40038d3a9dbf010caf44df788a21d3a68fc0612916512a658c4cd2881254e1008b1880eb47c44ff807520111c5e2d5901c8caf195c23c435984a652f2059c2c31dbe264419b82c305f207ac0f880b312a62d42059d239058602ccb254357832a0d62147c79d051d02ce4c8817503e207ac00282f901661c5c0f5899105860cdc02580b3000a07c417c817500561d0486b82f085eb0bd465890ec85eb0bd487284bd21b10bd68cf84b921a902ce002899103e20be40f58799045e07dc19a80b101665b6c17a92370b2616543a6872d208a3c1217ac0b1000a0b0c4c881f105f207ac3cc822f066a0cdc6fb82dd246e1644a7f920106ae0bc468f82f509e937de058800513221e6416182db1da924de428893710a52abe956963d06b51e864fd8aae8bef1e84a0b437da18642b418e90fc85f3049c3e7867b0cc60ed405f9457153e0acc22e8e1105f235bc6fb837d062e379404785f71c6d37de1d98e0d067237da2fbd0050152174440087ab0bee102465a4ddb9bb63b6a86ec953278238a276aced505e1432e86890cb0e76433a408c8111cbd3a8e01d8ea29387131428bc03f02e2498c1ed41478a2e051c830822f245e06641578da506f625f400881ff2386472419e473593861cd279bc5252dbe2fb2330c2d70cc13c4e24b8f13157d3c9679b83211e49284e50990c2a0d316f435a43998d220e6258ec325172925464a89527163925460af89509e272efc7898bbc943f19ec3bfc5c513190a66003805905320b1c14546db943e160a367c6cf0db60e02144c76d0eca1dfc14443518eca0d440864db78d0a36da6d8c83b141119c60c682310a5e41a40b08670819f485c40387c90ffe217401c86190146110499680cf09fa36c22a1c59d0b361e6c2bf85430e59436e161833104d53f468f783291fa2215a86bc09905c246224dac4c91369434e2ee828b001e17149368df3255924f619489768b7f16fc01994c885db17442da803300be24f42fc82b3118e0bb43df810f0115431e20c807aa18301bc90150bf883259f27c6c317123a047608e8f8ca17b0de4b274d73825a060254dc5c51535078612a826904ce0a7c0f08d72886304a42184de3858e378a854c2bd2311429e20095dc9dc317142ed841f1dc115668f5806b001e15640f88824a14b04a4a5a50a39efe45242049192a1431d041464a2b87ae23bc515509f883213ea849d49b08c5424695b94dc9e63191c72a42f785ee0eea47fc2bd1e6120ee002883a8dd71e3c37541c1843e070447f508f93560ac2846c5c31319422e23e94caa10b53541ed49eb800a27aa83fc5e31bf541ee0518f0ca0f300e4a3e8aa48bff17fc6de5077a4fe12da839c12916a141b64ff849ca07305dc02b4623843e071481c43998732188a6b2c5950b223592835c20115c62c62834c1b7260941862868146a0b7125c04b49578f0e416c4ab505d915e083c98b4a0f8d0e04cc507505b841e4d5a444c239010a1e3c1bb95f726451f36078922b11121f3282ac41b1d7d20ee41d89fc9d8f3b1c534504d8ece550a786c03b29ce4df2245d591091537f627989e38da2278a654c2b316a11abe2f686ae99132f247864aab955632225b7c09716a119de37e86770c212c562628d288a8f151ca0b498f8ac60d444c74aa58072098251bc67b130d26de4db89ba93170c8c9cd4193946e1d5426f8f570326262a1aac08514c90a261aa82888937125424b838309361204248836316de2c5455284f922352c561b1807b2099126e0938383092a12441b1833d06060c041a78351093637f4654874d0a922c526fec33d069e125408d8b149953125c5b78e632a49126e24a8497058a0b7c08f812b0ef608bc24d87a30e9a4bb42a48dfc962b0cf458a835120aa47a4654505589f6552c27a504d812a41325a1cb43224d32a67138ca8a0a72dbc5704f7b89f63dea826c49709f22dbc88d4c15ab82305460b504b9e9243f42049128982b30642948c1495d7022c93e8e508487090c575823b187103f612281ff02ea05dc07e502f94a60d82571cff71f5a077c88c4235846a08c45714243847a090c5714ae1a32240bc7e545718f2616b215ac34f072a08ba13ac2b515c209d42b8504997fe503c6014fc9a0c23f242789170a08b136451344db9436136a64cc6911932158a505c747254e282a4efc9df07fd40fe2e8827ca07b06b438540fd81fa3d625b7cb6f15cd3d867b09048a0731ca416e50378b764cac652502fa05e418a819c4912bb940c67b7950922b1177e2ef83fca05f13c48b94ec98936) (ReplayFast.packedGroup 6 0xd2a16ec5250e9a008c047800306621cec16e8f27215a42c485b80310c32102406d8b77201d0b7639d85250e9a008c80a8003062e094c343891311ca23ac4738859119a47bc87c90f1078a18648ec87fd0c6a198c2f78e6c85b7077c0c88fa91f6a3ecc4bf8fa284ab2cb4a078b20832744840ef8fb0804719ec0114191806e02da011c0230bb617148df414f81ba48d2011c5c5246e008c21295dc828f028c3ea40b7806200fc77640238cf6064437e86f70e020de401185c5029e02dc13792c5153e592c0078013020212440958deb2b8e1c9c11782dd0336051cb1c40b7829e12040a782df057a099c0c886fd0e020de405b83630b8a09542488deb2b8e33cc52a8192829f06443808379016e008c2f5833706c61b6417887cf05de02e425d860108f6053c85082db172209243bb96f5068a149480c850e829f064417780b7017212ec20087010dbe17140018255029e197433f831708f1053e0c882ef016e02e425d860105e20cc413387cf0dfa1bdc38085c5066e09543bb88ff029e005c01086f31d8912ee3bf906c87370bbc05c82dc839b599c47c951083231714956963d066209541c18a61032218442e292ad2b6e1244178826711fd0336231847b299502de5b580230662125424680b7073a02e615e82f0816f1dfcae385c50c1a1c0424a86fd05e21f3c1778727057a0b7410b85428047084c10e821f044207340088019004202dc05c81c30046470c231867b18220e6c1bc95e3051a033424684952b8e23fa066cc110cf603340d6855688f343d4ad5911e819b00641bc828d0dfa00448e1802106620cdc23c88ff019a053c24890191701073633d8221043e087410985c50bd60cc419b825506c60e6c38086f70dfa0734272861f0b4637ac51384630cae124424690190a4a1b64287439b843a1714198860b255a506c1c141cd844208742e2808f06620cdc12a836306f21eb438086fd0eaa12ec3bb85d30b5224bc2ee821d04aa1d540e6849509020e6c16f8cf28737273c35b41cd843e087403e82550eaa084c2d4839b0f3615fc0e6826705e10e6e10f821d00fa084c1108a2704aa127432b84510a321d34396839b138a099c76a45d3844217ac230868f0e461244246847b20325a7436c84630a4a143e5db94f7190a53dc42744bb8442087c10985c504aa1dbc2eb95c70b5211ec34c89890a1e118a25acaa7098e12ec8c244599a662894262918e853304a414c4429808e0e2e038920e853310046da8e648513123c82d422d8f62194a09cc40700c22baa001c33700063ff209bc5b70d6a4b748fe40ab857a30f2001c0030586023c00183371ffe0cc47f18687062e46247f78ecb128e4002001c00325fa0cdc001842d1fed019e21395dc80070cdc7c78fff06623f8c3438253015616dc09b8fe10c36000c7f78067021e04e430d91cb23020b1ca1b8ffb07163f7c2e887fd078a113c7f94067866e000c7f78f8f026e3f84050861b1dfe00bc7ff83311fc61a1c12980ab0b6e019c7fd84592396460416382891fbe08b47f884172bb908b61e1822c8513472c2e383371a5e0cc47f182550bba18e414c835924f2434c9ad8289267a37cc7fa860f0cf219cc495801b08521a3c00b84b488b3186c09cc8cb122204e2033d0a7005e1a1c12985b700ce3f7c1c587c329510e2e8e59181058e4d6c7f883c30b9e2fba033c61b005e017c2e8808b0f761ff41e189a908263fc2001c3371f1e04dc7f08eff005e3ffc1988fe30d0e02ac18b894700060e2c1c480a10b6e34b469882ff00ce34ea17fc40903cd019e0898111014216dc1e0861b005e1a1c12988ef13923c3431b88510e6e078c32091cb0fce460440d87b711761a2403385d2826f0cdc7c78eff005e3ffc1988fe30d0e02ac2db8317052204dc8548fef128e000c80282bd1fbe30f4a2c8ff3058e186405182ff021e044cb4189c927763c3217fcce103cd04e622d8ff8826f0cdc1c3800321523fba001c3371f1e3bfc0178fff06623f8c3438d2d1a6202ac2db831707a2251c001889123fa28ac7fd93a9080a3b847f8400390a2216c41187cb05fe002c09b800302724df40888113268102ae19b80ab03cf3fec6088ff681570cdc18b8fff01560cc47f182530d0e079c0478efe83cf40147ef85d121523fbc01a840903ce18ccb4443b98d6a4b7448541ef825225520f3c409006a1abc4f640ab866e2b6c05f82b31ffe16dc198831706c6462452d92351ff616442ca8fdb04a2186c6988d2d1fde3f8c69783c10d0e023c77f8ecb128e3fe4055890b10a2215c3fe85d11fbe528c18381ef11a6173434385b70d6a50f439b87310dc222ec3f3884303ce0ee459040ab9fde10241e0861b04a23ffc2db93a9097a3fd422c8ff301565b54428885d0ffa51dc21f85cf09fa11943e28ff0a003117c7fc4fdd8b6e130c39d86b49fb70cdc7f046af878216dc316889110a2215c3fe88d30d5d3cc602f966a948f0d4c5234903920631c211ec23d1e613f1e1bc82e29ee702842dc83c10c36076c0eb802f139218dc4778d3b0f0a214408891cb2302191c33788e1042204bc02e9640939b049c059480d901a09e2011c0231399007600c801c8ad30be42b44a1d85ce28721acc3c706b107a62dd81e88cc31884330455985f21562550c5b92429048e17c81228e730be439c49d38a663f1a1a8c77506a1)) (q (ReplayFast.packedGroup 6 0x196b46885711a6214442e8853007e1a1c4a380651c6210ec2288e1e80cb132434390690e6250f43c1882313661b04445818b135e08c44c581b50782016c7a2806503560e4c3ee82dd17dd016e4d7888b0462208c4c581b513661a1c0998253099200fc1e080650726186c3fe805b039a1734172405b80b602943d240658d820eb40c5813304a600fc1e08839107a20dc41788f3042223046a0951101ea17343328617059a1932031c0a70802008c063919900065a3442b88d310a2208c02e84c9007e0f441e0808f06620cdc18b8e3f217238ec7a38a79026626bc343898b287a08c40ce81d520d20e1c3c1813105b6018c84c82c111e236942c9814e80c70c5c1988003011e031c1e8805d014e100485c89af078200fc01191992d1a214471f8e3b1e8e04cc411898b066e29e4118819d0992215c469868720d250f43c1813105b6216c44089b300ca018c42e947708a64432098c1b528564cfc62a89072c82016c1084065935e13242538d4f0a624f343f8890500ca314a063c0c721f6031c05384232239031e06385250e9a017400184c7014e0cdc39d81311bc208045ab81df08463eb2098c05d018e1cec2db8003098e023c198831702620b6c0c88a0f215904c600180c7062e0cc40478023014e017439d85b7098e43e479c90ad0062094c3438a0f1226075447290f50922114c20c88f121de37fc76c946e818f031c6f0845f21ed031e0118003018e04c40c9845b21f104c60638131011e000c0a3819121ee3ea402e8331215a1a1c001813304a6023c79c85b1014e114487883c50c32028c92d907503b21fec2e790f5083243ba0a3c0a7066e108c22d8ae28263000c4dc80b6818f031c053842308b64462063c05d014e008c047800306620c5c80a81911e7242b487d90f921ee3ea412981330d0e43d4228841921e2281c87786190146173c09887fa80bb051c87e81710046051c80a8003066242ec099808f062e017416d89c280bb449418b800300460cc485d82530266031c0a3901502e2029c200968d10b6214442e91cb078200c4721912b1c8e3ed4228910f014639a43d2909d026203d402e805f00c206dc0ed87f3210221fc802934d2302426a0b8c0a7091e124416182f0828f37840a380031f6a077c22d9124828f000c0638031066242ec0998253014e0cdc18b8de11f6a108c209844f08b61cf4883910f140e01840a340c7811e3d22045c89110b61f0442891b30812174402f8d971cbe3fb4a12858d0115030e2049688816f3ecc0ef9122814f008c04780030662577480a80a7018602dc79c817121ee42b487d90fd21f2114412981330d0e43c41e280a30c32496c83a81d910ea1fec73485cf08ca031a0ecc13304a620a400689b300c20d048d390ee82e3577405380c321ee5774061845f1f5102de01b8031016e117c7a840c780f643ba061c003011e008c05380c30662577406341318fb61f2c0b4800d01020322063d12b217604cc129803f07824054063912508a2412c7da8f49221e5a34051885110b6003442e805f00c239a4840910708ca01ea063c45f2249030e1e080a70046577480a8003062e13248f7885110b6215c41187db11a6030c05f845f08a6031c12981330d0e226c4d9898b287a25dc8348e312242442489186c10dca08c430c9671068a1ff2063c3312169030e00191ef10b61f6c19880c311363e8c00184c923de216c3ed8317007e05c4005889b02da1f2c047833101923c9c0428bc68187000c8f7885711a6216c4288823099200fc1e080a70046577480a808f06620cdc18b80c32172094c0998687131650f44bb906905923d1c71e8fb314ee1b7c0ec849b13c22a8a061c317066e0cc4001808f00465774053813108a240541b180c31f46000c8f7885b0f96214442e84c9007e029c01195dd202a023c198831703ae076c6ee8f271bb242dc85884090146186484e81e5018e044480783b90e620f54952812f23c90ee601f83c102a626940ec41e581963cc415c81dda0de401484340c3a3de215c469885b10a2208c264803f0782094c09986871366262ca1e897720d20eb4360823103161cdc0ee862f0ffa079406182b904ee50349b741e5836a079467b8fb1068b1f9c16ec5cd2859077639b8231036a07740f28cf71f623eac3f38ee523e507761188715036a1f2c1e081dd018207640068cb71e7a3d1407692510cca47ca0eec1b5019652a4739809d26de387ca3641d9818202040064131a3de216c3e587db10a2208c01f83c108c642d4099889b131625dc95583871f5e448c0559095057252a40409640814f008caee9015011e000c1988337062e149405381d903220804231843503ba13141ed89c310b6215c099813502621f6c46988a3217605b485c873b1fba14fc2c285410d0614249ce94dc83bb14943a690fd21f61cec59841d9814e57742298023202a023c0018331066e076416e90fb217229dc4d741d9862e42ec82590fd02663e6470d40a78a4a1d34aee8023011e000c1988337062e07540ec81df03ba0b6c22980a7209643f4895910f007e3e6447a88510586049c42e8d07013642742988bd0814f008c80a808f00060cc418b8363098e0b747a390fb224e443471d90b91c7e29dc01883c12d1a222c053825302661a1cad58851033a03d41dc86e50dc246cc41187e90e661ea44d9882f1b2e) (ReplayFast.packedGroup 6 0x2ac40b38aba805b089c0168e0d03b233ac1da893e805b053c1e8802d018e49a2016c049005a3b8c17c8d17009e053c0f4845b1dad013e0a7844f1d4900b6024822d044e00b40478cd100663b6c6ed8087009e0982043c22707620ed415982bb056e3444a278dce809f08b440188cd044e053c31d873b08b63b32016c08f0092053c1d883b505f200b464d8087193e276c40188cd009d021e01c82e7195a523c40188cd029e0ec41da804f88b6335466681e91a06330ca4d8caa805b0be4024822d005a053c0198e29009e101ca34808701520c840658d53089e116c09840cb829e0b9c22d844f1bde33bc6f681e91bcd02a605485d104c61ffc402880111a61eac2fa80f3019607640a78773044247042ca845b089e1484098929704323a3c0f48eaa826308a466e40f3829e02a412783c70d0a56a435987fd097218ac22d8ed0819707640a78d531d0a3ac4b128595288d021e2038e29006602a402f85d1045a0d8c0ec814f0656229c3ff8807100a20048d987bf0f92234c3d58e5f1b2e36dc2fa8181010e06740d0821901963a140eb8eb08197191c19583a70576032c6c68131036603cc0b0881d10420844a1e875e843307640a78cff1a0a075e26a84f308fa2dc2098c2bb0261060633183b52cdd013e02480330152017c11683b5009e098c9128801021e1eac9ca9646809f0ecc18b832b06425134054805f0ba235a4019836303b20ec41da88110bf20bb446386630f7e140c405808d0472062c0d387dd0fbe20b441a884706920edc3ab829318ad01260a7845d19c636641138d8f0b6202a42e8814f049e364c1158d890e76113c6bd83c50c3212a46bf94671ace1a1c0c0921a805b075c6c981d7029e014c024804f005a0862116c2270b6a522210cc14f0152093c6898cd51aa63b8c02f89db0ffe113c74f83c501461e9409981351bde519c75841d783ae125c331814f00a6012402780110ee60ec43b58221076a124c23f845b089e1d1c290822d0432185430c861b0562371a10cc76b0ee61d1c10c822103f634dc64d8d0d1a2e33742638643055508b60a7804f0432014c11081fb19c6346c20e8d8883af075c24a87ce83af50cc11681d5076a0bbc0878317029e013c22d844f0e9a2aac0eb8ed0845b0d8c0a7804f00a60864110845b03f60952113d461092a089c0ec814f0b8651843868a9e844f38a411681d9044e1de42ed86a6845b08aca308497029e170c0ec91c1089e004c4ee8461096508ae22d814e8453352c0f48d3c83cb068c0ef816c83bb0f14051883e83b3053c2118e2883af3a5c6c484f11a19051e2e0803b04c2201c42c91fd100623343e487ff239654140a3893a839b20348c041b18b664eba0a7c14f153d060615d8d6e829f06c4159814f03020af40e68e111ade28443da41cd83020af41598e3d011e053c71b83b3076231d40a78e0d039a0cfc5ca8df50dce39120e6ce1100760ed41d8949b015217441d98c75008a07346b78e451c3a3a2c34f8c8c839b38441da83b1293600ec0e68d27139218646bd41cd9c22100420183b1076a04a48ff91f900e20ac46bb86152659060605f814f1c220b140c081cd011e3834a4a8e08839b011c71b82b31b7604a430d803b076a0bbc33186370802100c6da8e16830302fc1628e11029e060465a8e37007602a4139877d0456030c331839a83030acc0878cb51e0a38da0a7ce11015209cc3be822b036206040a78a9f05660af4714867b287210ac1cd95c5021e176c65a81d7039a36ea0ebc3b31c123a1420292c6839b16e40508d3b080a385a0a7c14f030235ac1d98365039a0604054827303ae07642158e2883b31184a6041d7892e02643038096839b053c0c094951ad506c617c8cf4829f0be467a9439196a053c0c0cc111c5105c60998168829f38f4708825d07620ed415d8ca5100e1f240a78171067e53042d182b1039a4df40ea91c682e30aec0548e8b194a201c3e4805f0b8201041e0824f0302350c0a88171022607349be87b30362075a0c0c7c9078202a41278011013600849be87b303aa056c0c08d2e83af0a446528803119a0aec12e83b107660ed415886150b4634dc31d87850a7231d4a6093bb1a9230c20e6c3b50762526c0518e1c82e309741d883b50196540c04d81d5056205f42d194c0829f097417c82c5153d051e119921123020a6c49d8cfb0a721e149609401247904de2ee8e70826352a4065809d059d03d618e943c816f1b9c72840a7840634aa052c0030305022e001926880cb02dc7fe40638856396a02dc5b70d0e00c411689b52b561cdc398885100b6214a02ec4c9007e0f043438133026e47f44bb85170e6e1cc442888570462075c41188d31366262ca1e818b26de1b0441c883d106e20bc10888c10696027430b82768047125c308849a80070d8c18b8003011e008c053840100ba031c8cc806300ca132401f83311bba42dc6ec80a50b161a0c34086850116149439d80db0e9a4b7c3c586651176124424688a9152657bc5fa408b9e4e42dc6ee84012d1a216c3e587db10a221748e5803f216a117c2288fa3216208a40518e6903ca4274089850501162264837881f200a381c8c09086814b0cc41b183170006023c01180a708020174063919900c6019485b968d10a2132401f8947216a42cc1e08451083242c485786190b9e18745f7824f03b9))) (q (q (ReplayFast.packedGroup 6 0x2f7411d93251096143e4588346895700ac255851e8a130a0455b45058c6619b2281c2df16a10f2e61b8a9d18922b941e58c2a896b12d45538fff0972403227fc47d07f5139624a892689b72f7c5db8bd3178d133e8c58b8c805b00b45234023805a008a25dc02d1c0112be0168a3c895300b45d4449b805a1b6a23cc02d0d7111de0168582889b00b48304439805a3e3207ec02d01f91076016898e882f00b42ef42b5805a0ad21ccc02d07311026016904487d700b426d4179805a05e21eac02d1eb50f260168726816b00b405a43b9805a1b721dac02d1e550ece0168c6c876300b47d343a7805a17921cac02d14c50e4e0168f58869700b44be4349805a0f22083c02d020d0d160168a4a867b00b43c64337805a2d62198c02d1c910bfe0168a0283a700b40e942f9805a2e7a176c02d1c410b9e01686c485bb00b44f742db805a2922168c02d14450b3e0168a1a859b00b44f842c9805a1d02092c02d02490b060168438843700b410d42b7805a266a155c02d13010a96016863c854700b42574293805a25aa057c02d015d09ee016868e84ef00b44b34273805a357a135c02d12c109560168690849b00b44124231805a1dda117c02d0acd08b60168562845700b41174229805a28a2113c4430e9d088601681eb195e07c410d421985e605440794213805a555434741e7805a160c15841d984724d8a0c0c1a3015105ce6c18bb282cf1db43b84103805a040c12c8363011e592c4b282d505a60e141bd86f70dfa1ddc5aa83610c4a087410a81950e7219ec17881670e4a58bc1528a030c92014c0b98481089905ce23184950a4a26fcadf416793560aba081d65b0302040c16b964a820700b4b2d818102820ccc1a881730cc21bf40b381d904260854177810302f90766016965b03020504199835102e6198431086fd02ce1c04acc84770406075c8018333295a18220c0c02d0dfa0ccc3bb83c90e4206020ebc34f069a544c3bd4181805a0ccc0a08351143a0f247818c9882e700b433984fe82cf00b414e82d70791057e0be815f0151053e2f89090828f1864a4f41318006359413840f3867a000c19d40a981e63f540548fef1ffa1174227845b1f1e3fcc0f48ff881e703cc0548fef08463fda079c0a92bba3fba061c5b91026237a054c0a91dfe4f047fb40a987a201fc0798fd50152100420284091fe23fdc7fd8ee1143e02640a740b789d61272054cffd0b7202dc7c788ef10aa233442d87cb10a221743d380a9006a34b469880c31fe618640518e691ce62a8496684411e1a03c432281130f0a14c40db871303c61f9c3f6887711261edc45d88dd1b4e4bdc267944b0cdd030e7fe85b9016e3e3c4778855119a216c3e588510f4e472c05480f31faa00d421a80c31fbe40147f09181242252a467d82c701de191c0b9878526b60b447f8881b07d6517a061c0c31ff603cc7ea805f1ffa16e405b8f8f11de216c3e080a9006a02340f38fe7140210ac5b482bd08a23ffc7f08dd31ff1030e7fe85b911de214c3d58851236603cc0618fd4816f3ff4b6a80f31faa02a47fe85b910a61eac05b40c38ba2411c72f8c2f1fce0d0436f8003070102de91c8ffb058601fc0278fff1fce2d4405b8ff108322da2054c0f31faa3ff42dc82b3015240147f08adb04a248e4027826b1ff63ffc7f383170dce030c42987ab0b0217e431985890d5d030eb6a8ffc81533f7c05480c302623fea061c035018504c67ef80a9056603cc7ea807f07a2029404c8b5108562f32054c05f056603cc7ea8ffd0b7202a433188ef10a246cc0988fe712e23fec7fb85c505d60b1c13d842b2c2104c602f82b3015202947fd8de305d503ce0798ffb1122214c3d5840926063ff409882b71fc20acc01a80a9028e3f7c16982eb0cc615b42c086a51ffd051e44888530f562144204824d0b720f045a585d10b3e1f84316869c826303cc7808ffa81e73fdc12e83d10cf63044215813101e63fe2098c0a91ffa15dc22f849d1f1e11942288ca51fe63a543ff40a99ffa043c09882b3028e3fbc2dc81671faa04a477f80a903023fc2054c02d02523bfc09882df02ce3f547fe81471fde16e41598497021e4d6c7ef8c23080210247fb812b023e25147fd89870bb637ac37d86f529d202a47644181880a24520b3c1471fde125c09481671dfd051e0a38ffb084a125c0a38ffb036657740c041b38b86176c20b860c830304c47ea81471ff604a477f80331ffa16ec15984971fe206048468fdf04c21ffc7fb91b3182254bc7f3833f06820d920c0c147084a3fea0a3d03302620acc0878fd502523bfc9378033100e113c3e48ff31ce6049c7c74131892e04c47f781291dfe051c0b3c14f024e3e3c7fe85b9021e059c69d8adb200a3f7c02f956c82cf043c7fe80072ad9053e2008409080a3fec54d8ff0828f00b40938f8f02523bfc08f812b02623fbc7fe8fd50576053c2008409080a0bfc7fd8ff11fee3f9c2ed94e9028e08bc192833f1fc20e545ff8ad115ba593c5fe414f9ffa049c7c78fd5026225747f741318262049c7c781291dfe00bc0878ffd092a113c22d8ff31ff208040518e7316321f0c42e909d0a5614bc60e4131824e3e3c7fe82bb20663f52079cfef1faa3ffc1928f871a51032e1b88c06818f08e498493d2815319d4acc4087800a0afc07182a2809f000c1354049958a) (ReplayFast.packedGroup 6 0x3b0ca5b842f2182048c2ac80711b5e0acc18b8e871bca218c18c43d39aa202cc6c840939c8e16f41f08063008a34546878c9d098614ecb0a83e7113e228c01f80410f4e215c67283d30802024c674831908410f861f08127008a17d21f0c063008a0fa40228e4707de0f8426181271a1d0f8601a83e11c8d104e2298e98849b16f412643ef808a049c68a43e9824e33f21f3ce470b7a011468a8d0f049b4214b0a4069887621ac47a4063808a117c67b40459c8e01142db824d00d200ecb0983db0ba6215c451961500c63a442288eac80c70934034803b1c8e01142db83db10a21e9c2e9855d0abe156c03183e708a234fc7498577190231fc2a584d50bc90f9e01d83e18b6e0f6c42b88a32c2a38c2031ce47008a018c1268069007616dc1ed885b101222cc42b88a32c2a21443d383e109ae0fa42288e7d1b1615b418c8ccf1a8a36a21f0c5b70ba6387a034c24d008a018c72383e707c2113c22d806902a25774209406987ce0f8422d844f1d320fbc0348e92882735f474c8d3f2c2a167c45943ef87c20f9c12680451c8e0fbc74884a511062284b0a845b1d310fbe22783e187ce394c12680451c8e15841f08e610e76585445188cf1a0637041f7908b007a110c63c43efac52110cb1143e187c20f9e1268e47008a018c709845b0ac239a443888a32c2a22142528ead07ce57746c543e78ac239a443a88090f9600e415d88b3242e51d46a6831703aa3e4a126c24d1c550f862288e52863315842af950c849b0c6471880631c8e0114126947108a216dc9e08e13196e387c01d961319be389420284d51c31093618c804500c6391caee824d0d56116c2b08d8b242e1ffc42e8e6907cd093603180451c8e16dc18c95dd0ac2116c2278d8b049a3a6218cce47008a16dc03185610e76130c25c84c7063201a472b95dd089e36041268e908633130c39d85b70ac2396caee844f1b0a09347494069808a391c39d85250b6e018c05f856100d20f84aee83ef1a3a113c18c43efabba158422796250b2a511c6bc824d1ce90f8672683e908c501a639d85250b6e384c22795dd0ac201a468e83199a7e093615d8dd480d357742b0855f1b3e58942c98595252e4ca41268d7d1b2239a46ea85cf10da0acc15c885f1ac60fbc48080691ab909362b080390576375474e83191b4653c46628e4f0c1901160318e470ac215742af80451cd63b0c126845b1da612e42638eb31aaa58942278d9f0b2a3a8476e9447014610f4743886d0b9e217c1f7944b00b2429466b424d9d860114735806307c23a1c2278ea1049a028c72385610aba11a421e8d5510e2014c44291c1094a1654b0d43e187c23b740228e6b08b63b4c2098e470ac215742af855b014611a421e8d5510e221b444288a310be129429e944b1d660754b158cd688d3028c2b0855d08d10f8676180451cd615842ae83e11aaa116c769844f1d42028c234d60b0bbd104e2278ea0849b116c76940459d86391c2de8063008a3a1c1268eb309aa0fa475085d3098651c476943e989aa11bc1fc8c63131215f410d424d9c8e16f425e85d3094a3a84442845110ae0c2c76940458076391c2de80451d6612f46e284a4808b0fa42028cd70252391c2de806308263b4c2bb846909923554b1593cb008a31640f9824c88d315742ad85d31902142c75044139c8e15742ad830b0986215c451853d03aa077cb158d5487d300ec72385bd00c615842ae855f0ab6337c59b8ea11d66104c769830b0986214442b87a7114615b41f4853d19ae01640ef812927963552209c55d0ab615dc2858c6e80c7018c2098e6b1d8610ac3048edc8827108c76140638802391c0318413084a108c21385b70abe39dc7608cc908d251ec7028865101218340458d848a1b0754a3a43e7889e3a62031c3e700c60f9c20d842b1cee100401d857f10a21e9c1f3842f085615b466443e79c8e16dc30382b3080215842af860f1cce00ec286857f19be3a0c42888551d3a1e9c46683e70b0e2444305460f8c12384a303c6070c1e108c709460f9d86181c20085610abe183c30a8e13084a109c7418cd300c20fa4430886f1cd2113c74e46158826106c733460f8c0e183a198c3312525183e2008e5b0826109c73b8cc928f6219440491891b0a183615d926e8c0f181c304c50d0802391c2de8cdf007618247508e870b62130c2288ed28c1316f466f803b0afe214442b87a7114651ec73a84512c3239f2303c50d00761004303842b085a3a0c76e8cd30afe48742b646078802391c2de8cdf0c0e15842ad848d08f631da286c4011c8e16f466f84190c121432305c4511d9d182672386079a021144749450d9c8e16f466f803b0ca6215c7618e931146585426bc4511d7509ee13d83b5252e135c286822c8beb04a464e45e59cea15b4b158cc48bbf15742ad960c8ba7583c43592e28b9b16f4329922d10a6162446245b18806194c90e947a8b3f2024452458d89d61e7c4a04583898613246a64581807615fe2dc83d68adb15842af8061080a0fa218cc5cf0ac2157c034826110c60fba17dc34306320bea25dc0f3067e0de425d456786ca593c5344563a91a413a13bc56307ee09dc0e2925e8ac7086c1fc41ab810a08e445688af0fbe1f440d581d9841e0762175c48f05d5150e22e84328a63086c75f451f961a58c45a94519976e125424b8bdf158a)) (q (ReplayFast.packedGroup 6 0x84e10984b2861b0c343fe4045864601122aec67d05e106ae3c383170aba1e040d5455d862e1e042ae938116cd15762ae8c0f092e2a522aed55b0ab906ae0d594128abb2a5c24b8c1e8ab7306460b9521180d15663c489092dbd14f65e5891717a114ee0a8852503be254a271c003244d0aa6002929b016207ac0f8825b00560aa416a822e89bf294c46444d9867e1362213c42725f9136650a8709163912ae41191b30686209c004903e88870cd4946443980a210e2168c5db05a110e6001938c88671b9c2e6441f96162c442968b16883b085411291a50951105e7db817c87eb2bf405443d589f643221e5cc45124631321cfc17d15fa3f9a149c7650eda1dd49f4829283c30a040f04353891e2dba156c2bd05590c3635d870f0d361e0c1e99388844f089c24e42d1883e53a2153cf251e0d0a3e2278432850f13ac4ad4285967a09ce0be80a884d7497c1354255892e06ca105c12121b907f628984aa8297052ca9c41d3861a1a541884079862e01e419241cf864e46820c7cac315822ae4563818f1579072e27184df032e41520e4d211126646020cdc85925c506363558ffe82cf176c2b74035807600d40208ee6828b1a1c19195aa820f555c27a40d7941200143f240d1831a08e404287cc815b36ac46c9344812746d45a840878796310203bcf691f0613c477a40739bee1272038cbcb257a2eca037c3630821013e2408127092a013c24b86610bae57147cf85e6809f125c16f902680932544024401b891e125c04b81c90cf6006c22e845f08a6124c247806f0cea013c3b0879d092e001403980030b92282c03b8071059e2bcc52640778f3a125c00280030b920de4b258ad71daa17a410f82170212024c12a83151b860342039c01b08ba117c2298493091e01bc33d964b0cea013c3b0879d092e00144c885c9141601cc03b8ad71daa17a41ea821f042e07f43d04077800a09542d48071054e1072039c00513221724b258073044a0b54084902f020d01ce3ce8497132217243b08ed512ea01c6002876d02ce2a62027c36300361174249848f00de19ec027964b05b201c41a98379069a27ec619891d087207c42b440718f3a19ec22e806f009e1724229801b08be124c24784970cea592c1698ad70e0608b416c800506f601c450e8255039e01cc115844301c203544dd8dfc80e71d341b1814500ee461c0cd894309b22cac10596ad1c6501c604980f3003201dc73c406f88be01c43a686d3058619d433d80e5091e124c22e801b0f3a00142e4870506f2023c03785e90f4101be03886d305860afc33a867b01ca123c249845308be117400d806f00e501c617082c3057e19ec06b80e301ca123c249845308ba006c3ce8497000a172456b87050e06092427989e3074e47244dd807080df1e74116806f092e0a14124874d010e47dc5798c8b2231021e002839f002e074a039c49708fe0b8403980d701c60394249845f0f3a001401580ad050e0d4c1a68249010e09cc3a68d74815b0b84147407380e602b20e4c48f021b19ec33e84930c25032e60080cb15a901c60798f5306f5006e22e845f08fe114c249848f0a7a072400d807119b201c429e853b0df21c0422e845f08fe114c249848f0392006c03d81cb07ea1354086879d000a2d5433a89910526172451c410d88be1174105879d0cea04344c88f2e839714ec249953080e314f429d86f90e02117422f847f08a6124c24781c90036001427983f5039601c44b941cb800617243ce837901e6072c33a8254839700143278cbe83931e7420b8ebf0e061e741fd859d05a20fe424b800509aa15641bc81c90e9a024c57b820b0be5072615f80e30e9a035c0e5802b0392497a2accebf1b7e0d8c24b85590e9a310c2f9904b0d562ab22acc36315d114f6247847f00f6117424b8edf013114ee247847f0cf629c220bc76d0da2105a286c04b01ca565a285cef31ece3c3c7be81e91ef1135e2de8ef6898f02c49eb44a5a40e267a243ce2720d511a609484330256047c243821b2d0e08aa221c57d04910be6095811f05f110f68d795ee80b70b1c374865c808b011402d443b808a3dca02ec04500b9108602291d488270114b3342e5808a0b921f7c04528590fa602287e88423011410843e7808a1eda1f0c0450fe50f4e02288ba8733174449b431988ea08aa126cd3308b23e648094123969a3302083c37b012700140798e2d01aa32ba03cc399123901c603c801b009607ac0f8810680db110c5f5406988de118a031c2b30a1901160228cf708ba384c03480631c8e130c718406980c601c4036803507ce114c0498ed300d23a62049ce47049a38fa038c063008a391c67e8e6b01263982036c063008a391c0388cfd1cd639840368093a98a114c729406d80e232f40318e61008a33f41f08e47098e12e472d8d3500da395a038c3e100c6391c0498071098612f42c18d01199e3ab4036d4b52c5601ae036806b134501c604983e100c601c476983191a9a02cc6c5804102450c660318ed3007e048e034841280e3391c038803f049a335c9e08ec280e3024c1f0812306320f4c02080710166351c9e08ca087a7391c12685b11aaa335c7618cbb1d0d0c667238edd07a60104126412387c2024c091923900e3391c6ca8d851a3a329cb0a94b51ac2227c0388d5d0f4e0c646bc41239c8e01041268d5519ae) (ReplayFast.packedGroup 6 0x45dc27e808d008e05c48e190172332377c84e885d10a25a34201842922c902361e884c9007e3dfc0b88093214602320b8c2b305864df47e74147807e1f6c0b4800902da05c43e093c1028e12fc2648f77007e087c04685c5080a457c33d8166828f4f0401f87db02d20024005816d042e1f0425884d52b0a13f4264803f028e5954892414787a2051c7c58b650119051e1e885b91e923f64887814711dd087e25f84c9007e054485d821f203e348c7bb421f807e0f4425884cd09aa3ba40468f891ec616cc2e783ed0f4e2144b464217898a05b20e2c21f042e0ada0d4cb8b1fa62f1a07fc1cb016900f65df803d15962f7c0d48ba5031603fc5c981650f1216b20d4c03d17be03fc5c986ab1596059430a8a8f04722efc3c493ed06e2211c415832d05e606a41de83852ac648045f341a98c2a2f7c565803d01fe2e4c5df82f7165e4fb442387df06e207140b2824b09de167c0d442f786e21aac0b293ed108e20ac197884511aa212c3f787890a72165ca95861712b1092e0e2879f159600f407f8b93177e4fb442288d517be1aaca0f85471e6d07165f8803d038a2f7a07fc0ff0c2a0bc207fcacb01fe2e940c58bbf29f600f45658bdf0c2a2a3c11c88fb109622c44e98bf10f1218749a840ff97be00f407f8bf1038b4f9c5df40ff85ee2cbc0e28bb10942092c1b1926b0da61e7c30a870501fe1c1c218859f0aee3d0a125c03d177e18545478acb04722f7c47d884511aa092c1de83790da61e7c38280ff0e0e10c42cf8f2c894300f45ef852d0ea22fb20e2c2f7165e18540e282ee85ef2b2c5ef803d0c2a2efc17b8bb10a0a06dc5f68e8105dd0bde01e8acb17be184c5df403d97f24bb45658285177e2fe49768b2f15962f7c30a803d17e24b2c17b8bb106c6174ca7d403d97f2187c9768b2f17be185401e8bed0a5e18842c68be7094236c42fb859f012e12b47b794711ee118865fc92ed165e2f7c01e8bed0a5e0d8c5df8acb17be2fe49768b2f02c21854547823926e22ec4afd92c28c3f2efc5658bdf17f24bb459781610c2a0ef4935878f05ee2fc4346861d891a167a30bc7111a6d18565df84952b2a2fc2309c1b50a0917de2ca859d143116ae36686988aff003c00c82810e95157e26a96172889150e2af88968a6313ec12644e78e120ef2187cb87061d0fe618b8c8287ef0fdc1fc859d2c2d12be177822305e10ffe0a093e28263000c098800f1c950dfe4448ac885d737a455f42c1a4aa2254999420b96e6149495e8b66815b19140564125903e15fc92e410791fa0e0c86440af824e049417580d5000a07ac0f8804b091e11fc0578221058201ec1c086cf002902be092848f08ba02bc0fb85f7020e07c40f5820b06c60c665798ae885d702bc0f881eb0416041c0fb941f00360bac273854309390bae06a80af000a07ac0f8804b0442086c68c8cd9095e4e3409e84752d1e0ffc969941b06f5041e06a80af000a07ac0f8804b05d61bdc08386f30b56106c18c8530820f0bac00d80af03ee507c08381eb03e20dfc24e82ff09cf0394229874f2c950dfe05780b30096346477c845d08023eec00281f7096e114c37642eb81aa07c40f5800500960e14577817504560414a1b41078cf60acc17840af815e0bac00d810685d7049c092c0e505e102be002804b015e03542d540af81ca07ac02580af03e208ac0a181052c9502be02580e503d604940f880af04560dfc002861313c613ec273879905d5139e309919509cd184e02581eb1a3207c40578005044208ac3098b5506f5184e16c935a86ff012c2758d1906fe039406a800503d607c402585ab195e08ac09281091269183e15e833e8c1b0c5407945a1864602a22a2d01b216d0d4e00d84930a8a2644001849706a512ae18e84aa8a7702fc29d402d843a00b222cc15108b111363b1844c838308740e042838b420a0a049c0a50125182e001899088130894204401f8006007a304c0050e15181e002903c8beb0f0c68f45f3acae2aba1f5c77507d5159612085648bd3073c63d45e589923f42226c76f089907060e181c08baf0d8c76341e18006078207ec0fd277d0ee618b8fc484530ee41144409842a10222d4c859061503465678a9317b203445f443bd8b622fcc2468bc1159a08ec2d48bf70f260ef42eb8bce8bbf37e4a4945d7978216a45fb87930b622fcc24a847d152236cc5eb45a98b6216a22e9ce0b25010bde3ca92b5116a21342b582f68a13066428445cd85ae0abc38e822c8b6356545e045a989262fca063c0852de2083c063459f95962a3c0428bcc8b0f1e1ca094505a4aa4e6414a4237846e14dc31985050eb24b9a0e2c1c50602243a2c1c0b30151131e02984a880d73bac78482bb1e8d010e02184c700d60aa22bfc291058915c65f0964f112d15be3108625046115b60da8d4886b7531c91442838b22166c141835a8ad32ef42b88bf08ac30a741624035806a3744785802f1f2d132e0948d6c87f719a4606436b82fa0914257418f87f613b41ff407789224b1c5ce849729f623f41b1849517922ad4a8b88a910ee2dec1f2818f0da211ac24a849729f60374094810f00ed0a5e14b8405099501de55592c717922ad4a8b88a910ee2dec1f18b7f06ca0c5c72a8403080e01dc22d89fa80ef3d44aee844f00ee3c420c7c18f17420dac5dc455f8da61d2a27cc4f92191)))) (q (q (q (ReplayFast.packedGroup 6 0x8a032cb172b2a2c12011c02300de019422d845d0252125c3548325067e1d340358181106501e61ef803c804701bc159964b0252117422d806500aa01bc2488c11092a008c37f812b02023bf4240810f09e614642668169049608a416b827480df03a416f80e900de0c5c02a845d023e04ac0d9802306f61bfc48e82c503ae01e20d9c32500dd05262f1819917b608aa074c06f062e12543c0841080df117422d820101d212543a68b3300de0cfa074c05508b61174227848109221254094849701d2080408f812b05be1d34527860f01e60814011821f05f21b7c1bc8395062a052499482dd16562612074c45d05890156240849100aa03a40278d9f04aa40a411886f70366072c753837b0e5603ca0d9c49100aa03a433b953b0026367c027845b068a12d428c41558c6600f2074c49100aa03a41bd845b0366014c0118dbd2bd61b7caee8347063e09841a6815481d306cc029845b0922577422e84870366014c22e84912bba015422d820101e6008c1bc8dbd2bd6004c008844f058a0b7c0a48df10a420c2407484b30969008e2488022836706cc1a0849123820154aee806508b611742278481092a043c6de95eb05160c5c10a86d12a3a54a45558fc8842b04a42488481089e116c02a91c1068236f414583170b2a5774032845d021e2dc4522893915c208547e484b91c4e40c2145c5950b220dec36983c5148a12d4a56801506d6040414543c5a3d229b45a7951c8367015424895dd06c611742278495092e043c0d98384868301541b184951b3503a602a8363092a03a20aac05506f60d0403295ad06c6116c22e844f092a04a424b810f0a1600f4017840b20b2418c81183c50146199c127805f0ba24f542ea880f0f9220543d980c9213a061c0aa969f0ad1102e15d8ca513b21ffc8b986032105098603295ad0922015422d845d089e120424a8129092e043c7798f9b1f9600cc09c840b00f63e742e8837b007a0d049ea91b30ffe09841efc63315590d1e02a8363092a310a10ad17720ce13c47e741b3862e414a02ad0c908b604a45a882150a1e014cb7a85030902125c02a81b300ed0a8e256803c80ab085422d812916a21d3424a8491258e140c032845d089e120424b805500a65bd4285840b080e116210ac45b089e120424884971fae0d1c1ef85c3211a176410e8215044a5b44290850f00a60a8c28c450f87be1244a9d440b9f7a45548b081e920a10f7e38483478922125c308849108ba113c24b810f24d6572c53483fb062e40cc570406580ca0d1c287836308ba113c24884950252043caee84fb20ca46448ba8fcd0b6a32a44ec40658a1e0d8c03283470e110196205850f06c60d1c24a849109e607d41ef85c70b2a116c2278481023e04ac032822f098e05fc99c83cd096641fc5c3440b89225894032c45b08ba080403243e5892a125c01e8f132b2a2b245ea823b2ba901962408495092e2ad4521845b08ba01921a3c4910bd6143c1b18495092e00f4846866b07ca23848b588b117921e44a6b8347157d0f9624b803d0cd6238445888db10d2120424883d1092a3c4c1a38bcb17aa2f941f2840a8a1f125c01e8481092a17542cf8f1311c655fc322884b0a1e2f522eacac927022afa2cfc23b1e25139677c8c3287f717c41de402380460e121e7c49716ea29941e783fa896f13942cf85d5083212dc027959309f512de2cf82452c96049c20c81010bbe0b740e381ed038601ec31185932c4a12da2efc4810b3d17562cf8245238a592c08084e50902106427984dd0456071c0e18393015e0d8c03d84b72c4a164c9f985d39f3e104225bc463096e4bd22d6c6ff06f64f8c701459f89ca10642cf91c5015e0d8c9768eb9082229340358323281e319a2cfc4e5083213ec4cc84f305e219ec78e44a388fe431a168c08505a106ee0bd91c91df613d2090c6190b9e0f0c2d787fd00c20f0c42e87a5094606ec84e40438242010a132c5bb04c9167611d85de8b2f125c01e458d83aa35ca2bcc0a1102e4602191ca83192a2eca02ec32300b915be98c887b24b1157e3e4885923de3ea487880371ce5092e20a824a8a8f33e41708728831b05940c6452f971e2b141b88bb6896312c419c452d8ade0aba269c4510c510a8e15184b4896f189c32c404982fa0122257cb0515a608dc55944ad96fe3952250d56702c2059459d4459956a00f45bf8aab1e2a2f240148bbc8863201c13244038dd6336c62843f784724e5a1dcc0030709093632291d3266d050e83b84b702860932187c30f0b8a164c1dc933d003219ec15889448773171416982c5065b117c3a6430f8e4227f437186110e9a171422f8491095d0bde16f808685e715e412442cd8b3a168c2ca82cd198d0b8e11b803c85a30904a6b905d14410ade1998348849713541fb411d815e047210fc6ff0f45085e2e881b082e339949d0957680932e5c0248ffe82db093428c4087a5da27f43a687210a9e5b44230845f00e6116c0b382d10abe171416282d305c60e3c18783b902fa175c7f4808682d330d415d8f90828f1b1c2ea84d281272f1c5438085158902363ed816d101202340a393c10125051e40487db02da0234049803f097e13243e083d112f63c5c82f84b109aa415c2b194ae812713246789066811b00fc3ed81690012002c0b684c90f961f040a883d1028e116480c96552b0a) (ReplayFast.packedGroup 6 0x120403d83cb187101ee2408001092a090c24b940f090a30ea03cc001092a412203bc1ab2ae101c6095811f00020dec15a86b080ab125424b8b0718ba31cc2ce8c708003000424a874d00ee082c0008071092e124402a861113fa1c841bc8077182237ac00281ad059a049c3a68e0b00063e7c29689f90256004424d84bb0a9a12040e5407780e2049c000812b023e0b7c00182c51c161d340d68497092201543088deb079208141bc8721089a120407f4055892201c4093800100ee382c001836300f201546d04079862e125424b810f09f6414a03bc00108a21d32038c49100e2008c09484970c2201dc86488fd2b962bcc24085e280ef125427d8071800201546c3400180f2165c3c880710002008c24a8129012a2ad406e8b2101f601ec07e8b1b092212045918b2515e6192ca07947916520d8c8b5807681f7000406e80790b2e01c42f582df156208f458d40dd81ba04045e140dd80f214dc95e849100f22afc5d993cf115221dc4568887116a14dc0008495156a01c42408bb501ba2e641d6818b05be2df4b4d95cf01f610d499d8413177606d45d58523176e127c0b0829681bb02542408071176601e49e788a910ee20d406e865105be5a6a06ec37929f248046738baa812b01e42cb8071000212542d8813917862afc59094dd115a22340a580dd06c612445d984810bc6025417540dd8b622afca6e88ab11aa2c8429b81810eae1d7435d86bd0d42124459085370b622afc4ce89a10f220acc0118497021e2ecc3088173029e4f1431580dd22421fe4aa284510abd060624a8ab523c62eda0a5cabf0a6e23f45cc87bd04321b2a09cc49517f601e42d8800110f24d2c558410180f2000424a8aab257901e624a8bbd092a2fd403c85970002125455a802302522cb40809507109621f407e8b83091617ac248848100f62f2c5ea8cb915e5040624a8bc906c6000459680790b2e008c094849109022f2c2f18bd513ca17ac03d8af281fb0b7c038407980f200042cb8071092a30b455a80fd00520fec2488bca81fb125455a8c2d2afe191c07e82df184d03f624a8c2d09221bc45e54071892e00f4038800101b3125406c8b730c662fd206cc481092a2ad403c94930c8a2f5203cc495177901c624b80711552000417184972b2a2d1c029c63300a501c65bc800116324f3c45a884d24aa2d9a029c495156a12040298071046e4c2c62f4071a6163022029d30b1681000602992ed0002125424b807880a712041f2400181b2014c6ad89e90002124407e401da19a3cb47d2814b2185000624880d9092a04a402982010a4a02a40118191016a091446b811f0566075418b810f00e255dc4fd89f709e651e4000801d0f8e575c3eb813513ae47b488b40538252008c06c8101092a014c4fb849115cd014e087812900460c5c0ea82b301b204040e08181202a06cc19a82bd092e00f40298139007600bc79c4139821e0acc00087c3004604a40eb8a131e7243f48568139095643bca3c907483af00043e5885b0f860f040a583d71e4e3d247a38f1b0bde094c343949680a7075408782b300021f2c42d81290046040480a8005023e43e4894803b07ae0c2c200957700a63c820e0c2b303aa0c5c0019015036700d482181c1000206cc3e48431208107067d489f71f2906ce00087c9100e099481d814b1e110606080812901b20acc0ea8023219a3cb40b4d0c31f4a043c0a5d3b11121014e029839282031244002811f048a0404029892101f904060a584970c2204a406c8023092a040407e91a50a4a01c41628a9b137d052e24b8deb0252001408f80d9048a0b7c01184951b923efc115852500a601c44df85db066d040608096d127d103f624b8deb0252008c06c80b5048a0b7c07e81e7038257144a2410180060b12074d6dd0be502d6133903880f7125c01e8055004612540948491090224c455683e50c66179c4fd8497007a125402a8aad0f0a120416f8491156a04ac08f83e300f60b7410e8fc700ee02d42ba940f2d3102d624a8d0a80ab01545208101035a008c24b812b01d20b7c5048005000647dc37c82cf05ce251438e872103ce137405a40e98256015452081010f2e06b4011849713fa1db40fa8721000647dc35b964b04b21734173847709ba126a02ac1010f2e06b424a842b0e020a94390811f0256015463e80e880ab04ac08f842b092a01542794101820206b412b8495092e177423c830f0296082c3a6414b854a1c7424b82570bba11e41878e7b08561dfc3584101820213b45208a090256049c0d6849500060b3c38e871f0e42052c48682df016a0b120a5c2b30dae1ac2080c12b024e29043cb84950252469c2798a33074e0d8c00182df05a62ba4803841081d30e3c1a5964301e501560d68e0b045a1c8438f92ed00aa45aca3c8f6c80ab0e3c1a5826709520cea029c49509e6137424b8055040a014a02ac49502ee13cc27d812b023e08bc093812900aa013c15286fb01d2066420e838f08a2299c7ab40e982ee125c19a91c32b8a0af4976894b0b4a09aa029c023092a014a02ac49509e6137401180538252277a011c4950922120422e845b00aa008c029962509f6171c279811f0256131c1e692ed083a03a203cc0790bcd03a61b585990b2a164c24b822b038e070c0a5872d13c601ec7e384b7170e0b7cab782ce80df013cac94023a066)) (q (ReplayFast.packedGroup 6 0x38d48f7885110b6215c42e87db11a60b0c22991272216186406580cf087e427422f91210e76036c4a385010b0a1914340878b08410366ac290b6819f002c04d921301cd032e194854521b64332056cd9d23de160c82040a5894a23d204aca83257a2a3203dc4c91a5101e605f811103f606bc1084071817e0492037c4f52191015601080110fea0a7c1784053836a0842027c0011cd25b6490a402d8576033a013c00105dd008e33d8204803b1a8c9384001804e125424884fb00021244037849500f20d9c013802d003a047c000817d0046049c029894b00aa0b1451a84630726137403c837b02561244240807b0252285a00ec053000201e41bd802d023e04ac248848100f6049c15980230252043c03881d513d2046c027801c80e3000403c837b005a047c0958491090201ec0384079804e00b4000811f02561244240807b024e06640a4809500f201bc0138497092a0004095811f005a12042488149043e014c16f812713d2046c9fa82ed0426323a04ac22b135608bc0be8393038e16b203dc36302920d92027c02700de125c51b84611bd6013c39682a4805b12441df802780a60b7c0008095004e01ec1c2837b1b7a1b4c01680cb043a06641a783a1015a2534052859b211d032e095811f06c2032c9fb8921166900b6056812b023e014c16f807b005a0004011809516be049c159894d01b23f0464b40d992420e4c84940a5800201ec1bd8027014a04ac0118495025211a416d83188197014c16f812b023e049c000822b06c227544a694ed0b46079a056c001023e015404a407b8002009c03d40a586c61c24534402780a60b7c000849709221844052802706c60d942eb86d3026d009e052805300020b7c013894f06f64322013c0a5092e014c24886110dbe013c09481270046000404a928d006a0b7c159849521920dec37e86f7192613947949581260e009c1da8eae814b125c029849108c2000404a928d0256047c093943b067a2754115834f219204ac0298001012a4a3409384970922118408f833d13aa50ec115819905fe008c52c85eb092a04a46908993260e295cac083270902014c16f82b30002125c08782a3046a540a04ac0232752146203dc70916c501e6000817d092a02a403c940f15f901de03c94f715f901c624a807b281e0e7a037c06f00020d94705806f06c6000424a80710f2e219c2358707107613cc24085fc80e301bc0008a6880df4bb4000817d0e9a149403794f707e901be24a800125da01e4139405580a20daa029c0532b2a01c2029c497007a120424880530002008c24a805500ee1e5c83984f31cde01bc11687210bfa265403d82450aaa047c28c822905e901ee0be8fe700f3128428f407786ea0f5202ac001070a014c1b180710f26125402a8555156a0eec42587ef13fa00040be852500a6125439080a909422ebc6238b531a4a2c32038c05300e2155402a4071800205f41fa40558e9a014e02a805309022f0c24b8bbf0c661254789405380a6000424a8065ab2a348202ac4950002014c02a8001092a2ffc6068ad3182612440d580ca80ab5654601837115b1014e24b807900aa0194292807100ee01ec04a8b4700a62d2204ac49705d20254580954d18d50256abd84ae80f7000424a8b4502be2bfa03bc05500ca1494a7b80d90002125424b8285162501c603285250922015403c8495092e2dd406e807129ee0362038cc0d00ee304a032c48109220154093807900461254231806500e22c6406e8c0d182614dc03b40718256047c0938001004604a4b258071070a0dec03d86b1238a0294439826d0152003c0b68591167e063c4fd407b8176532c28d8c3d056a145428983a080e30b1c53986a91e5a430c169818320e20da486640658046049c23184810002015409480652c960b1c0388a730d52430ca6582d3030657c427e8fe71f0a432c868853f180901c603d86b100e236b203dc497000212548e280a9281e0364528406580aa125c5ba959501b1015603c849500aa019408d87491c6629940b280a880cb015408f81270046054403d846300ca0e4a03dc05509221254651807b086a054424b805516ea12040ea812700f2008c24a8a65184a0f3c0d58785041e303460d868d02d2093203dc45100aa12042488023092a04a424b94271396071c0e1969d182a11c42cd83c902e202544fd4065830a03ea02ac481024e008c02a8463234a049c100812b023e08ac49081c72d3a30f42c98a73249e1ac202ac12b023e01e424a84970a4a152c02a8921072602a405682e929ee01ec10392f311562354032815514610196032816518c102b624a80ad190e059458b40ad892a146435581650e6a2bfa02ac525090201e424a8497030a015403d80fd0a321aac0c68b13015a2c2207ec495092e31a46438c91162e0594334407b8902125424b82e929ee01ec0328c6102ca03f203dc49700f62c0457d86331e9d01eea6d851880ab08740c285250922047c093800102a20dac4d580510d521ac45cd810300f60154a7b80fe80ab125424b890300a901ee0938023025201ec36a40ff80461254094849705d203f4a118b0115f218cc53b40fda846019207dc495079d03762ad8b1880f704ac08f84810922008c09482dd2aed01e6000849700f601e424a8f5d0c66163c61f4095892e087c1f5822c80f7000424a8243092e) (ReplayFast.packedGroup 6 0x3d1402f824f007e4334001912700b2010c87c803b078200042c0885101121e94096806105662d0caf88873273e09b4054801105ae164c09982af216e0e5c1a8855d0459018602c8f45008643e401f90cd224e1604022907d01120f0412788510076017c3d280030b7238d40308f0d00fa05640a99097057a2b42044c05900724484051808c80c300fc8668059015201840509681212d01860548051008643e402c803f219a449c2c08851008a41f402f824f000600ec2dc83c11e1a16343d24045807e43340018039224201149278591060e528c1c9817c808b01847a28059200a425c050803f219a2d0c09890b7008643e48938045225101f605085b908763c32022c0a90266132402285a1276602144bb4061a902022201cc04321f200fc866912700b244a46e990970072000c03080a9057a57c201cc0610152016405f803880c344a48938059008643e426291fd10ae228c05f852502a2118c0c9889d212e189c05d820100121cec3a6853f0a8213f42b592f5019a27ec3f140599f62114c02c845d21f10136057929a807f446c02190f9224e00c4054803f009a3ec40309121098a23d442d87db00fa07947a28089801244a203ec03101520ca48944061809a3ec489380310152010c87c803f08a2442c051806111ea214442e909d09fa01f4044893d22510226893804d1f621144885804321f200c4054803f00c223d4428885d1cd2119400081a31e8a10b482d93fe80fb04d409980d92229018601880a9008643e42649128809f16e442d887511a21604200804e809b117c8908061008643e405f804d2251018601880a9008643e4262804321f200c405489972081010e893845d08b6448488d84231f62113c88595dd03d24102019c719093900c61b19127006200e422e90f9208200cc4e3845f224228147454031a24e01fc7a28363000202cc7d89129005e00c403e84010086108c20c90f9220a1604030885110b62154ab691cb0f962334089809d1996072485b9097111e027a03ed12900fe3d1400080b31f6200bc028912706c60014021808921f2025c88289fb00c22a142c0811310a2216c42a91cb10461f2c466809d2be234245b48e8d014e164c2ca8b4302ea44542048e5909664a0c80292d900fa118c22481fc813b00040598fb100a2054415982bd013a425c88a92f91275025e00080b31f62449c1b18043011243e41e09129006201fc7a2802f012e1654a239115097a1a148fe885110aa472c41188cd014e0acc15e909704a2340c44e91210aee2f740e886412949029e8948031000202cc7d891271996072485b90970276027e802907c813b12f48fe8855119a214401882b3057a425c0508d03113a30a467d83592a81025e87c8363008601fc7a2800101663ec4017912900a2449c002827104de0c5c19a90b70d0e251c890857708a20af484b84df234e41f404c805f068600f453f8ba329220732044c5c72c490026054842721f2002482095011cc6114c02cc45f0159002600490cd224e02a421390f923de2154466885b0f96214441191cb099216f401f8047000e138c001804d27824454159838b00b202fc04480970e6e1cc415e9097014e52a414d9181113a33b485b838901de076c323814513660b944454097a3de215446692cd011b11448854089a24e02a487c84c922421d340c98201297d0026054842721f247bc42891b310b613242de803f0652269c85b80970112448402681df224e023428b89470e7600242c485e51b960dbc13e907c8113022404bc36327821362044c08b011202a2045c0010661022621390f9000e47bc4d3911510a242dc3d38697029a00046e58097085241f4200835b2209001e0038f4500ff4f0488d40318b6e449a003c08b21f200c42608135078e47bc42891b3019e4334001912700fe06840ce8089000e021404080452c8242dc84b8131057a4e7c136907d10e60b1c2ca8013130609e2044c04d21f1001e8669127000647bc4288881094e216c3e587db236613040008e350112226c44e80c9216e425c003809f01460274098820922160fa483e82ad111a0b1c0a3827e811307544f3407f826a43e406790cd000647bc4288881094e133442d87c10fb600c403f84c1078e25dc0b58545026241f4127805f0f4a032c044840113f6397402680a308de442a065c0c101963ec2067c1a31279022e893808b0062130409a86850652068c0b787d911d6244c22d91208117022c86640b1a0821ed406e930280b3109c14c4043942a139a01ccfb102a241048938e630072113c87c876908a228148904039994a200c46688070f921ffc42e85bb0072442c0f480a30c3239cca3a8e69242a18ec84e8233036e19140f19401237100ce82082bf00863d14019800108ba4a6c06790f9224e07c40f580590592086c83e89fb0f6a41042dd90cd01ba098c05887ff216e46cc411834304f20bec1638387289d02c682082b30b76567c0218f450066098c3ff91b300020acc058804b04b64a6c0f881eb04360b24882907d1e460b1cb2540ddab3e4104159831701ba047486683272251037682080a9065644a2067c04b055102b6893910b224200041e880bf22522814026873b015a410442d88550082202446680a5259a425c15980cf13b602a2067d29b008602bc7a285bf219901360008fb1016602a401f84c9009a))) (q (q (ReplayFast.packedGroup 6 0x1a143568f4308a2003479e40338012010478480b1015210e4044400b9e82009477580091e8e47f4428888100823c240018363001e001c0058f4300660544028817d147610e47a4874d1e4e3edc79f873b0dca51042be8c8712be2c3a019c00b1e8600947a38201255600e47a4400b804a3bac0048f4723fa216c3e580411e1200ec2288f3d001a02a40058f48801b000c0be80632389002e0128eeb00123d1c8fe885110ba114479e80a3213a13f442c8363001e001c2d98cb3001a3c6c02e800b1e4e1a1404b400da3fa214401d85b30782094415c81d116da17b4021400b80123d1c1b180411e12003c00385b3078200947758cb30522017479381311e32093c2e8800d0ff100267a080330096002c03d8577010e002404d4087810e01047848051236202260508f3e80f7002c0258f2d1e923d0c0208f09001e001c2d980251dd61b9c261830b10ae234c07a8f27147602a495583291671002e025803300823c2400780070b660094775831700f60cd40548f4909920224955851700163a8a044c577001e001c2288f3d013e25e203dc07b00823c24133804b1e4e02240508f3f239203ca050c4bd1e91022618b8f2d01123d22004c009013f009477580a3013e3d1a04dc00f000e16cc01292e31dd502260128eeb001e001c2d986e7287a066c475404b9e5a0104784800f000e16cc0128eeb25da0284054809b14763c9c02583171e920224373943d1e8616a4475404b80823c2405080a914763c9c0288f2d271a3cfc7a4831d0095022600780071e921b9c0208f09015201442bb8089271a474479f8f27063a312c5728c4711da1e1c0c58a208113010478480251dd600ec00780070b660f4418b83351e4e1a1ca1e922d11ca1004044888128e232c479f409b80823c2405080a900a200140ea8033001e001c2d983d1004a3bac7a484bd09863cfc7a1938d011207b40f9833505fa0b24657809b1e1902860ea8033001e001c2d983d1004a3bac0a88201014212fc79f808908a241ec79e40a182a20094100857717ba56545db407b80660094775807b015214ec7a18f410aee3d242648c0a813f1864428885510ba233422092cd09fa03e2044c40128e627ea03dc0411e120144b108f471e5a3d2401980251dd600ec7938687063a251c7a18b510aee179a025c00f000e1b9c0128eeb007616cc1e884bd1292169c21984cd1e3210048084033804a3bac0198f1b05723d1a019cf2d00823c240128eeb001e001c2d983d10782401478c8099049e17447a38f41009600cc237804f1e7a2174437861910a222e48fe867f00f63cfca238087816202a203dc6851e9100ce20c80010066127422880ab055a532c2be82d52842145416e404f804a3bac232846f0141012e00780070ba20094775803b07a227ec0d886e71e910106012825d00d60f440128eeb001e001c0448807101221643da957700823d0c22885771e8e013c79e4041804a3bac1858f48804b01ec7848f47004a0afc78d845f1e86117479c8f4900821cec26180a4804b009403d8f09009638b404f404b804a01ec78480e1013e009418b807b023a3cb48e88eb6804b01ec784804b001e001c002845f08ba02cc7a18f39162a021c05480250be22e5471680d5044102ce03d8f471e12117c229845d1e863cf479c86190082036c7a440b189923d2204fc0a906563d22043d3031e1101ee7a3800f000e182c7968001016602a422f845d1e863ce47a486e7010d012e04f860b1e12027c000807b015202bc025804d15e2117422f91c91e723bbc745407b9e12117479c8f49065601ea04fc00f000e3cb47a4845d1e72027c784832700823ad4403885908be135c7a1409f800202cc0548f471e5a3d2422e8f390dbe117c7a180878e761792007c09f010e3c24058800f1e7102c6b3c867b010e3c2402085c11e9202ec7a087011e5a0c9c67887ff100e200c42e8859119a3d1c03580b081773d047a49679010e3c24380845f1e5a3d0c1938fe4816302c42c583db0d3e18ea058c001128e3d0c2bb845f093a3bac2328451014339a479e40878cf6021c0588f4108561c0437d8f492b8e3cb4050852e8163261c7a040ad88b63ce2053c2bd1e650286aee8f390992130c25e80a91e8609ec79f408780063cb42e28001000a48e433d8f491dd63d1c2db80a11e8210ac51b81672b8a27446f58f3b0b960bbc05c82f107360f0c1638055010e3c6c1338225103235c4517869f147d028633d85c5131a027e2158f40813b00041784097ab0a3cfa012cf3b08ba0092046c2d305dd02262da926f154a3baa007c45d08b6113c7758f47001e3d0a03fd2ed02f901f61b983bc80f31724304405f80be2eca030c0011509017eaca8493179501660a8819d00f100861588021238e1832022c47726f61dec16740438cca00fe315830c80731cec3a68b56801f07a479e400d8c3200262288f3c800f01fc7a28059017e449c003959f208200e4890804321f23a6c05888092aee15dc228804f2215001e01c9121007e43340008003000e44a40bc8008800f011483e824f007e433400180392242449c02c804321f200ec1e08f4500be0184abb857708a2442c0518007009e1f2c006947503aa05f4054815902b62e3a003c04300c227ecabb8401007e433400182b3238a21cc13680a92252003c2c8800713ea0ff2030c04520fa) (ReplayFast.packedGroup 6 0x18ac45b85f90e1e230c1e987a70d860fb2053c47d149d027e2468a4e803f007c0a982ca803f496445592410482007c0ae92c0813b152c0e382010a3a17ec231408f844a0c1c1af406f80a205ea023c04725f9019e1b1810080930a740134047808e138c2168049236a2852024c42d008e138c8da84e6808f10b4023808f01f6372c02487670195012602381ef085210b40478dcb057a0274024833b136e027c033800f091a01ba024c4cb03de372c04e8047011e019c15e931f0b2a029c188874b1c160a4c02440a786362e3a033c09d085a019c9d4409d9476011c2168dcb099623dc907800304d20d5c04e80a72d22041a084c2b300d503d68718321215503a6084802681c70a8432c407180e24a22070c23b0776211c3ef891b2645037e59095951659036623d8bd4805b0fec01e401b803600b2014c01b0051035e00d80e880ab006c02a40d58036087a01ec01b007901ce00d807281a3006c07a40cd8036038205cc01b0171032e00d80d88193006c2f940a78036413204ec01b0191023600d8172810f006c64440798036118203bc01b010d01ae00d809c804f006c013405fa4d6006e247867b0036017c03c88fc8037006c03c849307a9017e249806b00be006c03c849309f211fc7eb405fa5fa11fc00d85e300be01e41de8009000e1b9c203910680d701e427d401b8926023402f836300f2006c0478003013201ac23f83170cc601dc39784fb1e1e097c7be4099877a03f4a07837f0075023603c8493070a13ec5b140798002124c23f810d06c62ba403bc83100ee503c3c48bd5159224a401d4077977a2afc087804a80af03445e8402f81da046200dc2890cf6006c22e8057091e00bc249845f08fe00241c1838500be2bcc03b83330a62024a03bca6d14dd015e247801b092613ea017c01b091e124c0178b5108ba026433d83532c960b4c02b95cb2b72128c73f4057805e117404c964b05a60d4c0048123169a0352017c45d005e015c24795ca80af0264244867b05860afc159866309a228343a9900b0c361fda017c45d0cf6026424482c301220acc52f402d813a3a040134029858a0272010c02f0102521a00fc53724b222ac46a9241115220d445a8787075650aca0e81b52ce21c5490580c10e7e1a1c0c480a707ce03b42bc40118eba00a2000c00101ae36c4504809d05ee009a000c00100064094008883b0b92382c6d0874d0f2e1064303848f08be027404682c480231d344fe871d0e3600044338003003e409418b86df0e5e4bb40108dbd0196009c04e82b3002201dc58182bf006a015c049854f08a201ec2268f611f72460c996802d0b163d548bb4057a04a000400f89fd0e9a219c38d871d0042032c0138dbd013a00440018077057e037c2328b0305662964976852506c61cbc2a7845100f6113402b849880ef27fc06f402180024bb43a689fd0e3a1c6c433800306f20d8c2a78077065a00842e9800106f2000c43389fd0e361c74976870100ee0cb4010879708fe1d3407c81ad204a1b5c581854705ba01e2010c2e100420b1203bc0010e9a153c2798797000640943808c4f25da03e44fe871b10ce009c04e80770cb6037a03bc22305b2038c25484ba80af3bc44748dd51eca3d2a000d2ed0002382c41d8da109de27f40fa817d06c601dc3a64001a5da27f43a68e0b035a1c8438d871d01ee4bf408f96d11b7a032c03d837b013a009c008805508b6021c22f800102160cf40be80570199047e0938125013a047c0134125a5da1d344fe81f506c60492093c0d706c61d34976812582fa03dc03bc52500ee02a208fc70105ed037e2a78086816b037c05a411d82121422064c0c90139046e1b18570822f3adc153411386c6159a087c08512ad040e21e81168203480456f40ff8a965bd2053c3af01de0f82000c001014d0236000808c809b000402640958002025202ac00100a903f6000832281f700040e240f980020bca002c00509bd034600080d080e7000403940f58002089a073c0051f41038600084da8127000404940dd800a32ba06dc005044102e600080b881b300041cd40d580020d52067c0050e2d03360028f52819700142ff40c9800223fa05dc00513c502de00086d88167001462d40b18002258a056c005076502ae0008aec814b000474440a1800a111204fc00509c1026e002892e802f001400b4097800a1e62044c0050c91021e000849c80f70004124402b800a00aa031c00114f501760008a8880a7000453e404f800229d2025c0011505010e0008a8080830004543403b80022a3201cc00114d500ce0008a92804b000454540158da60052008c30f1319003e2a18be0801b0eac029400ba19e22747d240099e8e002479c800b1bae3d02005c0091e72113c79e80251dd6002c7a181e91e11002e05680099e92003405480251dd600247a3803323fa2154466800b00823c2400183630076003c00385b307a232cc01c92111e36017415e9005273e3c9c439826d1e320b5c00885930ba20abc1ec83972aee0b3c1dc40398012010478480251dd63d1c01991fd10a2217400183d1001e001c0008663007210044fd957707f6013c05b8e5c807300240208f091e920034054803300160094775803b001e001c0a28f270262085c78c400d9e92009477580091e8e00cc8fe885711a6216c3e5800b00823c2401d84391e7e)) (q (ReplayFast.packedGroup 6 0x1e97e800b00d60acc0088015004602bc52c803513f61d345e880091c2a001c1eb885b101249bc09383992041005600892fd001601ac029801500f2009c022805f29da0a740728028808b4bb45e889932195005697e80110016014c80589930029004697e800b00d6014c0fb8011058a27ec03c802300920fe2008c00b00d60acc00892ed132606a43dc4011802207b40f981f7001601ac16292ed008a0e4c16a8026808b52b4112834f07020aac275836680234bb40088013008a15dc279819906cd011600581f700d603ec16281ed03e60e4c16a855109f659dc0228e590d260e82008d38d008d002e028938d00160044023c17f027a15dcb3b401180160044934928d008e27ec4c940158e9a432c0488bd0802349a44e680510016004400a847d271a118c22380bb09e5005603b857d082d00463a6800b00222f441dc90ca8017009c028817f027a01ac15e8a3b02fa4e3493489cd04ba014c0a8848d0226007405b940f00160ee41bd8bdd002a3d7c1db863f108e20ac19784c313e5002e0ea837d2056002c844405f822e0434202805f039e03d202fc563206a0c74816404d883201a200cc4eb00be1e7c277804d00e203dc00c8973048e036c03a407189de1e7ca5694430caa1c12026c4ef009a1e7c07b857d00e201d6926847d04ed01c64b9805e809b013403a802680bf11f479a402d880259e4016405b88fa2b0a008c40125fa0024534805300b603dc01e83fb077a007402f8039159e08fc352801080bf0214377803280b710041de811f00be30b404c840100b5017eaca801c80230044201405bacf24bf47bd402b807a0074a0780ab1b4e2f52002c0052cf200b4ae54005803a01f402981092b7223f402d817502ee00140f580d303e2039c04480e90455001602f801d00fa014c02d8177021256e45f088fd00560d8c03891a52346455c01380050446038c57a83dd028500160238a3b04d20af4002835d26ea032414080a1051d01c602f801d00fa014c02d81092b7223f401583630116009c0bb8175020a0e4c0ca8089053e0b1405e8a3b04d20a0c3a28455174d017e00e807d00a6016c47e802b09ea017c2bb8177004e091c45f842d050210644f5405b80b6017e08480e52b71016e1008551003a080429280a524f630b2015c363021256e402f88fd014a480401584e9085a30b4af788af00e2016c04f40718fa223f41b19201060645ac08495b9014a017c00e8071024e039c08e8b8480b7561451d80fe80574804181916b23d23a9cb2983f101ce088c51d826703c20804015965503f1012e0b080d0806f19148dc40218c0a026c02d9352803b00745de848d0041007e2a4874c803b00f4025824100d60acc0108401003e1e2c4ce89a1004e0b1c01b8bab053a006c5dd808d24b222a44559241003a2c84b4f81b7184202fc06280c1058a011c00480fd0eb638ec7178db90a0e116c0618e0e803b00f4025808d24b222ac46a806b006e2eac00d8bbb004e007c3d78bc3003a2eda046c06b006e2eac00d8bbb004e14ac2948b210f5e2f0a01bc08d164200dc01e801f0f16012c0468b21036a0eac1208021080226744d0925905964c6c45488af018a03043e8810301fb04441f3819d025e154a046c08d25da2f0a046c01f00961c5448c8bb6806f14d45db4021803e1b7c0468122803f012c55f8239077a00f400f8021091a0a1c23e8bb301fa2ed432893bc80432edc5de801f03aa00f40958bc30f0a00dc5d5804b157e08e44ce89a10a66274c45588af11aa1f441d28021176603f41688d3926b200bc0b1815701d703aca434021977a2afc0958bc313a622bc3e8804b04720084081d22b0251008601e804b1342267455f80371756007c0ea812b178614cc4e988ab11aa0e9401092fb00a622d4454810301e204a2081c03d02562f0c3c2803717560eac0258abf04720ef420983e724ca2e640cf8bb906f213b48644021841a06e40de810300421a2a00fc03d009626844ce8abf006e2eac0958bc31642007c5de81b5176e058414a87eb0fda1f7c3e880d1091a2eca068c23903b2069200fc1b50f0a14dc2b9801e806f006c025803d01a22ef43c8812101fa53cc01b8bb4824304ac5e180d1024104ae00083bc82432afc01e804b177a2edc3c894d71152224c43b8bbb0a4e08e44ce847b176a15bc98594f31aae369c21b85af0106394409088c281a3034459081091f862d9a068cbbb176e123455f80f717861c4c1de80fd25fa19c45dc84eb1e8100de01e80d101fa0f8c01e804b17662afc3c89413115a21a420683d126b202fc69c80eb01da090420782d1077a00045e1899d134215ac03480371776152c5908161176d00de01b8565026a4c3c22b40d19766012c3c8856b02560ef40008bc3157e161c69c88a9041a03bc4498b7d0e9e034421a81bf177504ae07e8bb3009615ac36f811f2cf252445be80d100e62eec0958bb70a4e4f048c6412b9f02149c5db412988f62ed2093c223004d04960af8052824759e4003402d805a001a08fc5f10079043e5608bc507ee0182086cea90bd23af2034c06900ed03ce18d80f28203170cb1280a681f70ce48ce805281e703cc02940a7864a0cfc029409fa3d2427c6fd40539712027c5c5803d00a6029c267408181e219143c9823f0752212c42188490fa621f446e922b08da500c04085cf0c62) (q (ReplayFast.packedGroup 6 0x212c4208fc300860a1c02e963b0ea20092003c027003200740008033009e08ec08480630082141400a81b5000d0016002800b091a000a003c0251d02010a002c003091a00140358003048e0ef400c801d007a568442488dd109621f43e988470fbe210c444837704761e4c1d48001134a2f442a88fc3175a11f40878bc50c8a4c646d3922b006e0fbc051808300b21afc2fa8187034d00161de8019003a00f4ad0884b10fa211c4798889000600040028b3116462c9c3518b5b06da2ca458f84832a3e3dac5924005877a006400e888900060014ab28f4c800b0ef400c801d007a5684425887d1112000c0008bd116ba13a4241810717b23daca8f4003803200740008003000a2fd45968007077a55945ee4007800200640018005165a04940028bf5003a2cb492a884b0fde04245b989bd007608ec0038ba30316003402483a31fd62facb3182c12dc2119c90280c502a603b407881dc801b2fd492a884b007600f452e8baf264e003414880ef01e2009c8de8bd5058227fc03685e0800f00145fa801d165a04245b98007175e06d42828bdc800f01240034005803a08ec01e8011000a48ec9924011803a2aac93d400786020e3410e839c800b00cc4e98040800700f400e801903aa1e4c000800301560384556808515d211ec055803d003a1e4c0708083010a56544de89c104764c9442488dd109621f41d4810900562f54002891f268600dc32294750c6202042e78016800b00f4008803a80070064000801d000a0ddc1b1803d04764c9442587d303aa0424aca8aad007627044de8bdd002600245e580a9000e00c404080d880034bb4000801d00060d8c07b8019007a0ef400d8b2d0722013a00dc01d06c600f4010801d01ee00f4ad0884b17ba1fbc00f816101ee00745f593012dc1000e00c803d000600041de801b009e57bc45a884d2b42007200dc0030002006c01e801d00430e44b398040803700641de83770039000e07b8019165a00045ee8161185a43247f380030e99006600e80192b2a2b2200cc48d007a00e4560801d2316016a00bc03f0f85004e42587d3108e1f7c11f80d10012031a007c081006d00260d1815702c6046408a802f01d5001e246802700120b64003806b002e01ec117953d00de088a004c41b002610bc0038001001e123401382c70032002486790c3218a41c42dc8742803300745e48a3f2696037a007c007004e01ac00b86010c0a1b4c04780d701c6026c182817c800f006c00b842b0ece0084003896f00a5001e013806b08565b44ac7841b002e006c3b3802101f600640098007085e02d425890c91d5e003a010c02724724a345b080ca8037005c013806b0c020b6416980e504464a3402884430856006c36988c9217a11448d2401b80260a34a7f83b121923c7c08d4017802e029a00cd6391c82519200bd239002e004c079806b003a009c133842b2da2106c246801918ca2f7400d846300421494182889729ed006e000845104023dd200cd6391c8238e40cb86c8802f10ac07980130836080c632852f2191004e2128012802b495442588410fde14e438985592dc213049da401380d6005caee80151b3e0064029831f003257742e1802700f257848e080130ac20c4a00cd6790b86577422e837900f20b14013829d1c46470200bd5dd02010056aee8d9f0046029a003c055004d000e22f8015091a0064084820b000e005c0018051057a09a420c91c909da471c0dd80cf0eda1dd42694003802a000c246810904160544292801709da0ef4013801d044645ac04392b329ed005e00a8003091a0064292815109ea36c400b4003803225cc07c80070666000c00a806b004e049c162848d125a0b5416b800109da0de416785570a220aaa00cc525000e05442a8806b003a00641b180030666049ca7b892d06f2021a00cc00702ea05dc01381050726007403585510a4a054400c82c5053e022495e80868033001c0ba8177004e04141c98185002a154400e854b03da07cc00c815100360014022401b800e01ac1348a3b017205d40bb8027020a13b4ac981f527de032c2d582c9015a037414180b30896356200cc42b002b009c2bb8007002a025c1c984f309ba01ca00ac577002a00b4000852502a2005e2ab801b003a00f404a8793257a2cb42b68bae802b009c03580150aee149400384f3002e45ac90082d3066a14341624017803a4b1cade40158aee13ec0038027000213cc00180770216197c167845b00e647dc26e83f3002e0e4c2ab4007802a15dc0038419002a05f400384f309ba0e4c23a8076802b0054003806b00320134072817c8033001c20c8007003205f427b84d5295a11cc2bd806b002a3ae407284631f8642fc1a48067124a002417a8092802b001c20a96250b220054a5684fe802b116c0038dcd082a0ffc22e8eb900a6113c0be92ed013a467400488bd06c614f40588085161628b4a07841e801700b4030400782fa00540358027070a1be403f8007091a03541bd801d015e0d8c0058151058a088c16b829d056e0d840c28044802b001c246802700a6002c003806b02fa00a400e842b02a217248ce8141006a0b1411182a1053a31d457a8185002a011601e940f0cd22b2201ac2bf01ce074c149857e8053108c003401580ca0072008d31917a9001e0be800708ba17ec9f1813f027a59dc2a8824703fd) (ReplayFast.packedGroup 3 0x6401e8109003a08ec00180050dbe001c00581d500024c9442488dd091a11f4066800d007a08ec992884b0fa6211c3ef918b01a2031c4d889ad001100060058003000a0004246847d050e015a005c0070006006400e823b0212000401e93250016003c4b68969091a2c8c0098b26801f000c2468019000200740018005000e002c01e823b264a1b7c23e884911ba212c3e988470fbe007401e80cd009600364d289a9001e2f12005c03d04764c9442587d3108e1f7c598848d17a2012c5f140078212018c0008033000a000c00c801d047600f40038041264a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30336 : (runProg 6 (evenMask 217) (s30336,get4 s30336 0) p30336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h44 h76 h84 h88 h94 h96 h102 h104 h106 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30336 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z7131,(R u1 Z4 1)⟩,⟨(R Z722 u94 94),Z4494,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1818,Z5330,Z1818,Z1818⟩,⟨Z2681,Z6472,Z2681,Z2681⟩⟩,⟨⟨Z146,Z3697,(R (R (R Z7352 u30 30) u94 94) u122 122),Z146⟩,⟨Z960,(R (R Z4772 u20 20) u84 84),Z960,Z960⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5843 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2914 49),Z6590,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R (R (R Z7700 u30 30) u44 44) u94 94),(R u79 Z334 79)⟩,⟨Z1262,(R (R Z5009 u76 76) u96 96),Z1262,Z1262⟩,⟨Z2303,Z6067,Z2303,Z2303⟩,⟨Z3117,Z6742,Z3117,Z3117⟩⟩,⟨⟨(R Z510 u106 106),Z4174,(R Z7834 u44 44),(R Z510 u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5215 u20 20) u84 84) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2509 49),Z6211,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,Z6878,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R (R Z7177 u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),Z4580,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1853,Z5408,Z1853,Z1853⟩,⟨(R u113 Z2739 113),(R (R Z6504 u30 30) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3745,Z7458,(R u1 Z200 1)⟩,⟨Z1053,(R Z4855 u96 96),Z1053,Z1053⟩,⟨Z2084,Z5959,Z2084,Z2084⟩,⟨Z2976,(R Z6623 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u88 Z391 88),Z3978,(R (R Z7727 u30 30) u94 94),(R u88 Z391 88)⟩,⟨Z1297,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1297,Z1297⟩,⟨Z2345,Z6108,Z2345,Z2345⟩,⟨(R u127 Z3154 127),Z6790,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z576,(R (R (R Z4211 u20 20) u84 84) u96 96),Z576,Z576⟩,⟨(R Z1496 u94 94),(R (R Z5241 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2533 113),Z6256,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),Z6937,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R (R Z7245 u30 30) u94 94),(R u1 Z45 1)⟩,⟨(R u15 Z767 15),(R Z4668 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),(R Z5544 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2808 63),(R (R (R Z6528 u30 30) u94 94) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z249,Z3774,(R (R Z7626 u44 44) u122 122),Z249⟩,⟨Z1108,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1108,Z1108⟩,⟨Z2146,Z5994,Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z6679 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R Z7758 u122 122),(R u65 Z440 65)⟩,⟨Z1341,(R Z5140 u96 96),Z1341,Z1341⟩,⟨(R Z2374 u38 38),Z6140,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3201 u30 30),(R (R (R Z6834 u30 30) u44 44) u94 94),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4239 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5266 u20 20) u84 84) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z6311,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R Z7007 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R Z7283 u44 44),(R u1 Z92 1)⟩,⟨(R Z887 u20 20),Z4724,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1968 102),(R (R Z5737 u96 96) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2855,Z6555,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z291 102),Z3831,Z7657,(R u102 Z291 102)⟩,⟨(R u88 Z1212 88),(R Z4967 u76 76),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2237,Z6032,Z2237,Z2237⟩,⟨Z3073,(R Z6706 u122 122),Z3073,Z3073⟩⟩,⟨⟨Z472,(R Z4108 u76 76),(R Z7787 u44 44),Z472⟩,⟨Z1393,Z5192,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6174,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6854 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4428 u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1762 u106 106),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2633 113),Z6410,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3436,(R (R Z7071 u30 30) u94 94),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,Z7141,(R u1 Z9 1)⟩,⟨(R u15 Z728 15),Z4502,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,(R Z5365 u96 96),Z1834,Z1834⟩,⟨Z2694,(R Z6486 u118 118),Z2694,Z2694⟩⟩,⟨⟨Z163,Z3716,(R (R Z7423 u30 30) u94 94),Z163⟩,⟨(R Z965 u84 84),(R (R Z4778 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2064 104),(R Z5852 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2927 49),(R Z6596 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R (R Z7708 u30 30) u94 94),(R u79 Z343 79)⟩,⟨Z1268,(R Z5032 u76 76),Z1268,Z1268⟩,⟨Z2321,(R Z6083 u44 44),Z2321,Z2321⟩,⟨(R Z3121 u122 122),(R (R Z6753 u30 30) u94 94),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4190 u20 20) u84 84),(R Z7839 u122 122),(R u15 Z517 15)⟩,⟨Z1464,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1464,Z1464⟩,⟨(R u49 Z2515 49),Z6218,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),(R Z6882 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3561,(R (R Z7216 u30 30) u94 94),(R u65 Z32 65)⟩,⟨(R u79 Z753 79),Z4628,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1858,(R Z5510 u96 96),Z1858,Z1858⟩,⟨(R Z2750 u118 118),(R (R (R Z6514 u30 30) u44 44) u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z212 1),Z3758,Z7568,(R u1 Z212 1)⟩,⟨Z1070,(R Z4888 u106 106),Z1070,Z1070⟩,⟨Z2108,Z5964,Z2108,Z2108⟩,⟨Z2982,(R Z6656 u44 44),Z2982,Z2982⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4000,(R (R (R Z7731 u30 30) u94 94) u122 122),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1304,(R (R Z5067 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2351,Z6122,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z6813 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4215 u20 20) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5246 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6279,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R (R Z6982 u30 30) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R Z7252 u44 44),(R u65 Z65 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4680,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u102 Z1906 102),(R Z5569 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2824 63),(R (R (R Z6532 u30 30) u94 94) u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3800,(R (R (R Z7638 u30 30) u44 44) u94 94),(R Z269 u38 38)⟩,⟨Z1141,(R (R (R Z4933 u20 20) u76 76) u84 84),Z1141,Z1141⟩,⟨Z2156,(R Z6011 u44 44),Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R (R Z6686 u44 44) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4056 u20 20) u76 76) u84 84),(R (R Z7762 u44 44) u122 122),(R u65 Z449 65)⟩,⟨Z1364,(R Z5147 u96 96),Z1364,Z1364⟩,⟨(R u102 Z2382 102),(R Z6152 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z6838 u30 30) u94 94) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4248 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5272 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2593 u118 118) u122 122),Z6328,(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,⟨Z3378,(R Z7027 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R Z7289 u122 122),(R u1 Z104 1)⟩,⟨Z908,(R Z4733 u76 76),Z908,Z908⟩,⟨Z1990,(R Z5749 u96 96),Z1990,Z1990⟩,⟨(R Z2880 u40 40),(R Z6562 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,Z3847,(R Z7679 u44 44),Z300⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z4974 u76 76),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2273,Z6039,Z2273,Z2273⟩,⟨(R Z3092 u44 44),Z6716,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z480,(R (R Z4121 u20 20) u84 84),(R Z7793 u122 122),Z480⟩,⟨Z1398,(R (R Z5198 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6184,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z6859,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4452,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1787,(R (R Z5302 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2645,Z6428,Z2645,Z2645⟩,⟨Z3452,Z7108,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z7162 u122 122),(R u65 Z20 65)⟩,⟨(R u15 Z741 15),(R Z4522 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5371 u96 96),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2698 u84 84),(R (R Z6494 u30 30) u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z189 u76 76),Z3724,(R (R Z7436 u30 30) u94 94),(R Z189 u76 76)⟩,⟨Z1023,(R (R Z4782 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5870,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2953 113),Z6607,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z354,Z3883,(R (R (R Z7718 u30 30) u44 44) u94 94),Z354⟩,⟨Z1285,(R Z5047 u76 76),Z1285,Z1285⟩,⟨Z2331,Z6090,Z2331,Z2331⟩,⟨(R u63 Z3126 63),Z6760,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4198 u20 20) u84 84),(R (R Z7846 u44 44) u118 118),(R u79 Z550 79)⟩,⟨(R Z1470 u30 30),(R (R Z5231 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2525 113),Z6223,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z6895,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R (R Z7227 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z4644,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1864,(R Z5521 u96 96),Z1864,Z1864⟩,⟨Z2764,(R (R Z6519 u30 30) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R (R Z7580 u30 30) u94 94),(R u65 Z226 65)⟩,⟨Z1075,(R (R (R Z4904 u20 20) u76 76) u84 84),Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z5984,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2988,(R Z6666 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z411 1),Z4010,(R Z7736 u44 44),(R u1 Z411 1)⟩,⟨Z1316,(R (R Z5072 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2358,(R (R Z6127 u30 30) u94 94),Z2358,Z2358⟩,⟨Z3182,Z6820,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4223 u20 20) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5255 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6288 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R Z6989 u30 30) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R Z7260 u44 44),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4696,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5601 u96 96) u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2837 127),Z6538,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3817,(R (R (R Z7642 u30 30) u94 94) u122 122),(R Z273 u38 38)⟩,⟨(R Z1154 u24 24),(R Z4938 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2212 u44 44),Z6018,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6694 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,(R (R Z4080 u76 76) u96 96),(R Z7767 u122 122),Z459⟩,⟨Z1371,(R Z5173 u106 106),Z1371,Z1371⟩,⟨(R u102 Z2389 102),Z6159,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3232 63),Z6844,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4302,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R (R Z5276 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2598 49),(R Z6342 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R Z7033 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R (R Z7332 u30 30) u94 94),(R u65 Z118 65)⟩,⟨(R Z914 u84 84),(R (R Z4744 u76 76) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2006 104),Z5783,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6568 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R (R Z7689 u30 30) u94 94),(R u15 Z309 15)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z4978 u76 76),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R Z2289 u106 106),Z6054,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3096 u44 44),Z6725,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z484,Z4142,(R Z7808 u44 44),Z484⟩,⟨Z1406,(R (R Z5203 u20 20) u84 84),Z1406,Z1406⟩,⟨(R Z2477 u44 44),(R (R Z6192 u30 30) u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),Z6870,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,Z4468,Z708,Z708⟩,⟨Z1800,(R (R Z5307 u20 20) u84 84),Z1800,Z1800⟩,⟨Z2664,(R Z6444 u118 118),Z2664,Z2664⟩,⟨Z3458,(R (R Z7119 u30 30) u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R (R Z7166 u44 44) u122 122),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R Z4564 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1849 104),Z5381,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2706 49),(R (R Z6499 u30 30) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3738,(R (R (R Z7442 u30 30) u94 94) u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨Z1046,Z4795,Z1046,Z1046⟩,⟨(R u104 Z2073 104),(R Z5934 u44 44),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2961 u122 122),Z6615,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3903,(R (R (R Z7723 u30 30) u44 44) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1290,(R (R Z5057 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2341,(R Z6100 u122 122),Z2341,Z2341⟩,⟨(R u63 Z3140 63),(R (R Z6768 u30 30) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4206 u20 20) u84 84),(R (R Z7852 u118 118) u122 122),(R u79 Z557 79)⟩,⟨Z1492,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R Z6230 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),Z6908,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z7237 u122 122),(R u1 Z41 1)⟩,⟨(R u15 Z763 15),(R Z4656 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1887,(R Z5538 u96 96),Z1887,Z1887⟩,⟨(R Z2777 u38 38),(R (R Z6524 u30 30) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3767,(R (R (R Z7586 u30 30) u94 94) u118 118),(R u65 Z238 65)⟩,⟨Z1086,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1086,Z1086⟩,⟨Z2142,(R (R Z5988 u30 30) u94 94),Z2142,Z2142⟩,⟨Z3018,(R Z6672 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z423 1),Z4028,Z7742,(R u1 Z423 1)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5108 u106 106),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2367,Z6134,Z2367,Z2367⟩,⟨Z3191,(R (R Z6829 u30 30) u94 94),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4234 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z5262 u20 20) u84 84) u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z6305 u30 30) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R Z6996 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7267 u44 44),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z4712,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1959 102),(R Z5658 u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2847 127),Z6548,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z287,Z3827,Z7648,Z287⟩,⟨(R u88 Z1161 88),(R Z4948 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2219,(R Z6024 u118 118),Z2219,Z2219⟩,⟨(R u127 Z3061 127),(R Z6700 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z465,(R Z4098 u76 76),(R Z7782 u44 44),Z465⟩,⟨Z1388,Z5183,Z1388,Z1388⟩,⟨Z2401,(R Z6166 u122 122),Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z6848,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z678,Z4356,Z678,Z678⟩,⟨Z1736,(R (R Z5291 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u113 Z2622 113),(R (R Z6405 u30 30) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R Z7048 u44 44),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3683,(R (R (R Z7348 u30 30) u44 44) u94 94),(R u65 Z129 65)⟩,⟨(R Z938 u20 20),(R Z4761 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2029,(R Z5822 u106 106),Z2029,Z2029⟩,⟨(R u88 Z2903 88),(R Z6584 u44 44),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3864,(R (R Z7694 u30 30) u94 94),(R u15 Z318 15)⟩,⟨Z1254,(R (R Z5002 u76 76) u96 96),Z1254,Z1254⟩,⟨(R Z2293 u76 76),(R (R Z6060 u30 30) u94 94),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3107,(R Z6729 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R Z506 u76 76),Z4160,(R Z7814 u122 122),(R Z506 u76 76)⟩,⟨Z1424,(R (R Z5207 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2493,Z6199,Z2493,Z2493⟩,⟨(R u127 Z3259 127),(R Z6874 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4484,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1813,(R (R Z5311 u20 20) u84 84),Z1813,Z1813⟩,⟨(R Z2671 u20 20),Z6456,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3464,(R (R Z7124 u30 30) u94 94),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R Z7132 u44 44),(R u1 Z5 1)⟩,⟨(R Z723 u94 94),Z4496,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1821,Z5336,Z1821,Z1821⟩,⟨Z2684,(R Z6474 u44 44),Z2684,Z2684⟩⟩,⟨⟨Z152,Z3701,(R Z7372 u44 44),Z152⟩,⟨Z961,(R (R (R Z4773 u20 20) u84 84) u96 96),Z961,Z961⟩,⟨(R u104 Z2061 104),(R Z5846 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2917 49),Z6591,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R (R Z7701 u30 30) u94 94),(R u79 Z335 79)⟩,⟨Z1264,(R (R Z5010 u76 76) u96 96),Z1264,Z1264⟩,⟨Z2304,Z6070,Z2304,Z2304⟩,⟨(R Z3118 u122 122),Z6749,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4176,(R (R Z7835 u44 44) u118 118),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5218 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2510 49),Z6212,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R Z6879 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7183 u44 44),(R u65 Z29 65)⟩,⟨(R u79 Z750 79),Z4584,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1855 104),Z5411,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2743 113),(R (R Z6510 u30 30) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3746,(R Z7459 u118 118),(R u1 Z201 1)⟩,⟨Z1057,Z4864,Z1057,Z1057⟩,⟨Z2099,Z5960,Z2099,Z2099⟩,⟨Z2977,(R Z6624 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z3982 u20 20) u84 84),(R (R (R Z7728 u30 30) u94 94) u118 118),(R u104 Z392 104)⟩,⟨Z1298,(R (R Z5063 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2347,Z6110,Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z6791 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R (R (R Z4212 u20 20) u84 84) u96 96),Z579,Z579⟩,⟨(R Z1497 u94 94),(R (R Z5243 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),Z6263,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u96 96),(R (R Z6960 u30 30) u94 94),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R (R (R Z7246 u30 30) u94 94) u118 118),(R u65 Z62 65)⟩,⟨(R u15 Z768 15),(R Z4672 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1899 102),Z5547,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2811 63),(R (R (R Z6529 u30 30) u94 94) u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z255,Z3793,(R (R Z7633 u30 30) u94 94),Z255⟩,⟨(R u88 Z1114 88),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2153,Z5998,Z2153,Z2153⟩,⟨(R u63 Z3030 63),(R (R Z6683 u44 44) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4044,(R Z7759 u44 44),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5141 u96 96) u106 106),Z1343,Z1343⟩,⟨(R u102 Z2376 102),Z6146,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3202 u30 30),(R (R Z6835 u30 30) u94 94),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4240 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5267 u20 20) u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6312,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,(R Z7022 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R Z7284 u44 44),(R u1 Z100 1)⟩,⟨(R Z888 u20 20),Z4726,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5743 u96 96),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2859,Z6556,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z292 102),Z3832,(R Z7659 u122 122),(R u102 Z292 102)⟩,⟨(R u88 Z1218 88),(R (R Z4968 u76 76) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨Z3080,(R (R Z6710 u118 118) u122 122),Z3080,Z3080⟩⟩,⟨⟨Z474,(R Z4112 u76 76),(R Z7788 u44 44),Z474⟩,⟨Z1394,(R (R Z5194 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6175,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6855 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4432,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1765,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6412,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R (R Z7096 u30 30) u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R Z7147 u44 44),(R u1 Z12 1)⟩,⟨(R u15 Z731 15),Z4504,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5366 u96 96) u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2695 u84 84),(R Z6490 u122 122),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z164 u20 20),Z3718,(R Z7429 u44 44),(R Z164 u20 20)⟩,⟨(R Z966 u84 84),(R (R Z4779 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2066 104),Z5853,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2930 49),(R Z6598 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3880,(R (R Z7709 u30 30) u94 94),(R u79 Z346 79)⟩,⟨Z1277,(R (R Z5037 u76 76) u106 106),Z1277,Z1277⟩,⟨Z2326,(R Z6084 u44 44),Z2326,Z2326⟩,⟨Z3122,Z6754,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4192 u20 20) u84 84),(R Z7841 u122 122),(R u15 Z518 15)⟩,⟨Z1465,(R (R Z5225 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z6219,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R (R Z6883 u118 118) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7217,(R u65 Z34 65)⟩,⟨(R u79 Z754 79),Z4632,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1861 104),(R Z5514 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2755,(R (R (R Z6515 u30 30) u44 44) u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z213 1),Z3759,Z7569,(R u1 Z213 1)⟩,⟨Z1071,Z4894,Z1071,Z1071⟩,⟨Z2122,Z5970,Z2122,Z2122⟩,⟨Z2984,Z6658,Z2984,Z2984⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4002,(R (R (R (R Z7732 u30 30) u94 94) u118 118) u122 122),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1308,(R (R Z5068 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2352,Z6124,Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z6817 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4216 u20 20) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5247 u20 20) u84 84) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6280,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R (R Z6984 u30 30) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z7254,(R u65 Z66 65)⟩,⟨Z811,Z4684,Z811,Z811⟩,⟨(R u102 Z1907 102),(R Z5571 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2826 63),Z6534,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3810,(R (R Z7639 u30 30) u94 94),(R Z270 u38 38)⟩,⟨Z1142,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1142,Z1142⟩,⟨(R Z2158 u44 44),(R Z6012 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z6688 u44 44) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4072 u76 76),Z7763,(R u65 Z450 65)⟩,⟨Z1366,Z5152,Z1366,Z1366⟩,⟨(R u102 Z2383 102),Z6154,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6840,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4250 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5273 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6332 u44 44),Z2594,Z2594⟩,⟨Z3380,(R Z7028 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z7290 u118 118),(R u65 Z115 65)⟩,⟨(R Z911 u84 84),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z2001 u40 40),(R Z5751 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6563 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,(R (R Z7680 u44 44) u118 118),(R u15 Z302 15)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4975 u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2274,Z6040,Z2274,Z2274⟩,⟨Z3093,(R (R Z6720 u30 30) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z481,(R (R Z4122 u20 20) u84 84),(R Z7794 u118 118),Z481⟩,⟨Z1400,(R (R Z5200 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2454,Z6186,Z2454,Z2454⟩,⟨(R u127 Z3252 127),Z6860,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,Z4456,Z702,Z702⟩,⟨Z1788,(R (R Z5303 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2647,(R Z6432 u44 44),Z2647,Z2647⟩,⟨Z3454,Z7112,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z7163 u44 44),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R Z4538 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1845 104),(R Z5372 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2699 u84 84),(R (R Z6495 u30 30) u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,(R (R (R Z7439 u30 30) u44 44) u94 94),(R Z190 u84 84)⟩,⟨Z1025,(R (R Z4783 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5871,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6611 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z364,Z3885,(R (R Z7719 u30 30) u94 94),Z364⟩,⟨Z1286,(R Z5051 u76 76),Z1286,Z1286⟩,⟨Z2338,(R Z6094 u118 118),Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z6761,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4200 u20 20) u84 84),(R (R Z7847 u44 44) u122 122),(R u79 Z551 79)⟩,⟨(R Z1471 u30 30),(R (R Z5232 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2526 113),(R Z6226 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z6897,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,Z7228,(R u1 Z38 1)⟩,⟨(R u15 Z760 15),Z4648,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1868,(R Z5532 u96 96),Z1868,Z1868⟩,⟨Z2768,(R (R Z6520 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R (R (R Z7583 u30 30) u44 44) u94 94),(R u65 Z227 65)⟩,⟨Z1076,(R (R Z4910 u76 76) u96 96),Z1076,Z1076⟩,⟨(R Z2134 u106 106),(R (R Z5985 u30 30) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2989,(R Z6667 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),Z4012,Z7738,(R u1 Z414 1)⟩,⟨Z1317,Z5074,Z1317,Z1317⟩,⟨Z2360,(R (R Z6128 u30 30) u94 94),Z2360,Z2360⟩,⟨Z3183,(R Z6824 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4224 u20 20) u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5258 u20 20) u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6292 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R (R Z6990 u30 30) u94 94) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z7262,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4700,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5604 u96 96),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2840 127),Z6539,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z281,Z3820,Z7643,Z281⟩,⟨(R u88 Z1156 88),(R (R Z4941 u76 76) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2214 u44 44),Z6019,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6695 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,(R Z4084 u76 76),(R (R Z7768 u118 118) u122 122),Z460⟩,⟨Z1375,(R Z5174 u106 106),Z1375,Z1375⟩,⟨Z2390,(R Z6162 u118 118),Z2390,Z2390⟩,⟨(R u63 Z3233 63),Z6845,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,Z4320,Z669,Z669⟩,⟨(R Z1733 u38 38),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2609 49),(R Z6344 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R Z7034 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R Z7338 u44 44),(R u65 Z126 65)⟩,⟨Z917,(R Z4747 u76 76),Z917,Z917⟩,⟨(R u104 Z2009 104),Z5785,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2892 88),Z6570,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z314 15),Z3860,(R (R Z7691 u30 30) u94 94),(R u15 Z314 15)⟩,⟨Z1235,(R (R Z4980 u76 76) u96 96),Z1235,Z1235⟩,⟨(R (R Z2290 u76 76) u106 106),Z6056,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3097 u44 44),(R Z6726 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z485,Z4144,(R Z7809 u44 44),Z485⟩,⟨Z1407,(R (R Z5204 u20 20) u84 84),Z1407,Z1407⟩,⟨(R Z2478 u40 40),Z6194,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),Z6871,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,(R Z4470 u96 96),Z710,Z710⟩,⟨Z1808,(R (R Z5308 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2668,(R Z6448 u122 122),Z2668,Z2668⟩,⟨Z3460,(R (R Z7120 u30 30) u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z7167,(R u65 Z25 65)⟩,⟨(R u79 Z746 79),Z4568,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1850 104),Z5393,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2707 49),(R (R Z6500 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3739,(R (R (R Z7443 u30 30) u94 94) u122 122),Z194⟩,⟨Z1048,(R Z4815 u96 96),Z1048,Z1048⟩,⟨(R u104 Z2076 104),Z5954,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2966,Z6618,Z2966,Z2966⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z3907 u20 20) u84 84),(R (R (R Z7724 u30 30) u44 44) u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,(R (R Z5058 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2342,Z6102,Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R (R Z6782 u30 30) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4208 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1493,(R (R Z5237 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u113 Z2530 113),(R Z6232 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R Z6912 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,(R (R Z7238 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R u15 Z764 15),(R Z4658 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),(R Z5539 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2778 u38 38),(R (R (R Z6525 u30 30) u94 94) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R (R (R Z7587 u30 30) u94 94) u122 122),(R u65 Z239 65)⟩,⟨Z1095,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1095,Z1095⟩,⟨Z2143,Z5990,Z2143,Z2143⟩,⟨(R u63 Z3019 63),(R Z6675 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4032,(R Z7754 u44 44),(R u1 Z426 1)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5111,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2369 u38 38),Z6136,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3194,(R (R Z6830 u30 30) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4236 u20 20) u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1629 u30 30),(R (R (R Z5263 u20 20) u84 84) u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2548 49),(R (R Z6306 u30 30) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,Z6998,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R Z7278 u44 44),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4714,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5698,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2849 127),(R Z6551 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3828,Z7649,(R u102 Z288 102)⟩,⟨(R u88 Z1162 88),(R Z4949 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2223,(R Z6026 u122 122),Z2223,Z2223⟩,⟨(R u127 Z3062 127),(R Z6702 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z466,(R Z4100 u76 76),Z7783,Z466⟩,⟨Z1389,Z5186,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6168 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3240 63),Z6850,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z682,Z4364,Z682,Z682⟩,⟨(R Z1737 u38 38),(R (R (R Z5292 u20 20) u84 84) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2623 113),(R (R Z6406 u30 30) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7049,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R (R Z7349 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R Z940 u20 20),(R (R Z4768 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5824,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6586,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R (R (R Z7695 u30 30) u94 94) u118 118),(R u15 Z320 15)⟩,⟨Z1257,(R (R Z5004 u76 76) u96 96),Z1257,Z1257⟩,⟨(R (R Z2294 u76 76) u106 106),Z6062,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3114,(R Z6730 u122 122),Z3114,Z3114⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4162 u106 106),(R Z7816 u122 122),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5209 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u104 Z2497 104),Z6202,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3260 127),(R Z6875 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,(R Z4486 u106 106),Z719,Z719⟩,⟨Z1814,(R (R Z5312 u20 20) u84 84),Z1814,Z1814⟩,⟨(R Z2672 u20 20),Z6458,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3465,(R (R Z7125 u30 30) u94 94),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,Z7133,(R u1 Z7 1)⟩,⟨(R u15 Z726 15),Z4498,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,Z5339,Z1822,Z1822⟩,⟨Z2687,(R Z6475 u44 44),Z2687,Z2687⟩⟩,⟨⟨Z159,Z3703,(R (R Z7390 u44 44) u118 118),Z159⟩,⟨Z963,(R (R Z4774 u20 20) u84 84),Z963,Z963⟩,⟨(R u104 Z2062 104),(R Z5847 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2920 49),(R Z6594 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R (R Z7702 u30 30) u94 94),(R u79 Z340 79)⟩,⟨Z1265,(R (R Z5011 u76 76) u96 96),Z1265,Z1265⟩,⟨Z2318,Z6078,Z2318,Z2318⟩,⟨(R Z3119 u122 122),Z6751,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z512,Z4178,(R (R Z7836 u44 44) u122 122),Z512⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5220 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2511 49),(R Z6215 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z6880 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R (R Z7191 u30 30) u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),Z4588,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1856 104),Z5414,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2744 113),(R (R Z6511 u30 30) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3749,(R Z7486 u118 118),(R u1 Z206 1)⟩,⟨Z1063,(R Z4884 u106 106),Z1063,Z1063⟩,⟨Z2104,Z5962,Z2104,Z2104⟩,⟨Z2978,(R Z6626 u122 122),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z3984 u20 20) u84 84),(R (R (R Z7729 u30 30) u94 94) u122 122),(R u88 Z393 88)⟩,⟨Z1302,(R (R Z5065 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2348,Z6112,Z2348,Z2348⟩,⟨(R u127 Z3163 127),Z6806,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4213 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1499,(R (R Z5244 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6272,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R Z6971 u30 30) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R (R (R Z7247 u30 30) u94 94) u122 122),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z4676,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1900 102),Z5562,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z6530 u30 30) u94 94) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z258,Z3794,(R (R Z7634 u30 30) u94 94),Z258⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2154,Z5999,Z2154,Z2154⟩,⟨(R u63 Z3031 63),(R (R Z6684 u44 44) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4048,(R Z7760 u44 44),(R u65 Z446 65)⟩,⟨Z1355,(R Z5144 u96 96),Z1355,Z1355⟩,⟨Z2377,Z6148,Z2377,Z2377⟩,⟨(R Z3203 u30 30),(R (R Z6836 u30 30) u94 94),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4242 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5269 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2571 113),Z6314,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3375,Z7023,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R (R Z7285 u44 44) u118 118),(R u1 Z101 1)⟩,⟨Z889,Z4728,Z889,Z889⟩,⟨Z1977,(R Z5746 u96 96),Z1977,Z1977⟩,⟨Z2860,Z6558,Z2860,Z2860⟩⟩,⟨⟨(R u102 Z293 102),Z3842,Z7674,(R u102 Z293 102)⟩,⟨(R u88 Z1224 88),(R (R Z4972 u76 76) u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2240,Z6035,Z2240,Z2240⟩,⟨Z3082,Z6713,Z3082,Z3082⟩⟩,⟨⟨Z475,(R Z4116 u76 76),(R (R Z7790 u44 44) u122 122),Z475⟩,⟨Z1395,(R (R Z5196 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6176,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z6857,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4440,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1770,(R (R Z5299 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2635 113),Z6414,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,(R Z7102 u44 44),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R Z7158 u44 44),(R u1 Z18 1)⟩,⟨(R u15 Z732 15),Z4508,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5369 u96 96),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2696 u84 84),(R Z6492 u122 122),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z165 u20 20),Z3719,(R (R Z7434 u30 30) u94 94),(R Z165 u20 20)⟩,⟨(R Z967 u84 84),(R (R Z4780 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5865,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u49 Z2932 49),(R Z6600 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z3881,(R (R (R Z7710 u30 30) u94 94) u118 118),Z349⟩,⟨Z1282,(R (R Z5038 u76 76) u106 106),Z1282,Z1282⟩,⟨Z2327,Z6086,Z2327,Z2327⟩,⟨(R Z3123 u122 122),Z6755,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4194 u20 20) u84 84),(R Z7843 u44 44),(R u15 Z519 15)⟩,⟨Z1467,(R (R Z5227 u20 20) u84 84),Z1467,Z1467⟩,⟨(R u49 Z2522 49),Z6220,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3270 63),Z6884,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7218,Z35⟩,⟨(R u79 Z755 79),Z4636,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1862 104),Z5517,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2757,(R (R (R Z6516 u30 30) u44 44) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R Z7578 u30 30) u94 94),(R u65 Z221 65)⟩,⟨Z1072,Z4897,Z1072,Z1072⟩,⟨(R Z2130 u106 106),Z5978,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2986,Z6659,Z2986,Z2986⟩⟩,⟨⟨Z406,Z4004,Z7733,Z406⟩,⟨(R Z1311 u30 30),(R (R Z5069 u20 20) u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2354,(R (R Z6125 u30 30) u94 94),Z2354,Z2354⟩,⟨Z3175,(R (R Z6818 u30 30) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4221 u20 20) u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5248 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6284,Z2541,Z2541⟩,⟨Z3321,(R (R (R Z6987 u30 30) u44 44) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R Z7255 u118 118),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4688,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z5581,Z1923,Z1923⟩,⟨Z2829,Z6535,Z2829,Z2829⟩⟩,⟨⟨(R Z271 u38 38),Z3813,(R (R Z7640 u30 30) u94 94),(R Z271 u38 38)⟩,⟨Z1148,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1148,Z1148⟩,⟨Z2189,Z6014,Z2189,Z2189⟩,⟨(R u127 Z3045 127),Z6690,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4076 u76 76),(R Z7765 u122 122),(R u65 Z452 65)⟩,⟨Z1369,Z5153,Z1369,Z1369⟩,⟨Z2384,Z6155,Z2384,Z2384⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),Z6842,(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4252 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5274 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6336,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R (R Z7029 u44 44) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R (R Z7292 u118 118) u122 122),(R u65 Z116 65)⟩,⟨(R Z912 u84 84),(R Z4737 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5769 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6564 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3849,(R Z7684 u122 122),(R u15 Z305 15)⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z4976 u76 76),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2276,Z6042,Z2276,Z2276⟩,⟨(R Z3094 u44 44),Z6721,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z482,(R (R Z4123 u20 20) u84 84),(R Z7795 u122 122),Z482⟩,⟨Z1401,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1401,Z1401⟩,⟨(R (R Z2475 u40 40) u44 44),Z6188,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R Z6862 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4460,Z704,Z704⟩,⟨Z1789,(R (R Z5304 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2652,Z6434,Z2652,Z2652⟩,⟨Z3455,(R Z7117 u122 122),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R Z7164 u44 44),(R u65 Z22 65)⟩,⟨(R u79 Z743 79),(R Z4542 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1846,Z5377,Z1846,Z1846⟩,⟨Z2700,(R (R Z6496 u30 30) u94 94),Z2700,Z2700⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3735,(R (R Z7440 u30 30) u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1037,(R Z4788 u96 96),Z1037,Z1037⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5879,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6612 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3886,(R (R Z7720 u30 30) u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,(R Z5052 u76 76),Z1287,Z1287⟩,⟨Z2339,(R Z6095 u118 118),Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R Z6762 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4202 u20 20) u84 84),(R (R (R Z7848 u44 44) u118 118) u122 122),(R u79 Z555 79)⟩,⟨Z1490,(R (R Z5233 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6227 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R (R Z6906 u30 30) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7229,(R u1 Z39 1)⟩,⟨(R u15 Z761 15),(R Z4652 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R Z5534 u96 96),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R (R Z6521 u30 30) u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R (R Z7584 u30 30) u94 94),(R u65 Z232 65)⟩,⟨Z1082,(R Z4917 u76 76),Z1082,Z1082⟩,⟨Z2135,(R (R Z5986 u30 30) u94 94),Z2135,Z2135⟩,⟨Z2990,(R Z6668 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),Z4020,(R Z7739 u118 118),(R u1 Z415 1)⟩,⟨Z1322,Z5083,Z1322,Z1322⟩,⟨Z2361,Z6131,Z2361,Z2361⟩,⟨Z3185,Z6826,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5260 u20 20) u84 84) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6298,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R (R (R Z6991 u30 30) u94 94) u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R Z7263 u118 118),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4704,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1955 102),(R Z5606 u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2841 127),Z6540,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3823,Z7646,(R u102 Z282 102)⟩,⟨(R u88 Z1158 88),(R Z4942 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2217,(R Z6022 u118 118),Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R Z6697 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z462,(R Z4092 u76 76),(R Z7771 u44 44),Z462⟩,⟨Z1376,(R Z5175 u106 106),Z1376,Z1376⟩,⟨(R u102 Z2394 102),(R Z6163 u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3234 63),(R Z6846 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R Z4344 u106 106),Z671,Z671⟩,⟨(R Z1734 u38 38),(R (R Z5288 u20 20) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2610 49),(R Z6346 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R (R Z7042 u30 30) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R (R Z7343 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z935,(R (R Z4751 u20 20) u84 84),Z935,Z935⟩,⟨(R u104 Z2010 104),(R Z5818 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6571,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R (R (R Z7692 u30 30) u44 44) u94 94),(R u15 Z315 15)⟩,⟨Z1236,(R Z4987 u76 76),Z1236,Z1236⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6058 u30 30) u94 94),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3105,Z6727,Z3105,Z3105⟩⟩,⟨⟨Z491,(R Z4146 u96 96),(R (R Z7810 u44 44) u118 118),Z491⟩,⟨Z1410,(R (R Z5205 u20 20) u84 84),Z1410,Z1410⟩,⟨(R (R Z2479 u40 40) u44 44),Z6196,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R Z6872 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,Z4476,Z712,Z712⟩,⟨Z1811,(R (R Z5309 u20 20) u84 84),Z1811,Z1811⟩,⟨(R Z2669 u20 20),(R (R Z6450 u30 30) u94 94),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3462,(R (R Z7122 u30 30) u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R Z7169 u122 122),(R u65 Z26 65)⟩,⟨(R u79 Z747 79),Z4572,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1851 104),(R Z5399 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2719 49),(R (R Z6502 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,Z7444,(R u1 Z195 1)⟩,⟨Z1051,(R Z4819 u106 106),Z1051,Z1051⟩,⟨(R u104 Z2081 104),Z5955,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2969,Z6619,Z2969,Z2969⟩⟩,⟨⟨(R u88 Z382 88),Z3966,(R (R (R (R Z7725 u30 30) u44 44) u94 94) u118 118),(R u88 Z382 88)⟩,⟨Z1292,(R (R Z5059 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2343,Z6103,Z2343,Z2343⟩,⟨(R u127 Z3152 127),Z6783,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,(R (R (R Z4209 u20 20) u84 84) u96 96),Z567,Z567⟩,⟨(R Z1494 u94 94),(R (R Z5239 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z6250 u30 30) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z6927 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R (R (R Z7243 u30 30) u44 44) u94 94),(R u1 Z43 1)⟩,⟨(R u15 Z765 15),(R Z4660 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),(R Z5540 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2779 u38 38),(R (R (R Z6526 u30 30) u94 94) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z244,Z3771,(R Z7592 u44 44),Z244⟩,⟨(R u88 Z1103 88),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2144,Z5991,Z2144,Z2144⟩,⟨(R u63 Z3023 63),(R Z6676 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4034,Z7755,(R u65 Z434 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5112,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2370 u38 38),Z6138,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3198,(R (R Z6831 u30 30) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4237 u20 20) u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5264 u20 20) u84 84) u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),(R (R Z6308 u30 30) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R Z7004 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,Z7279,(R u1 Z90 1)⟩,⟨Z864,Z4716,Z864,Z864⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5713 u96 96),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6552 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3829,(R Z7651 u122 122),(R u102 Z289 102)⟩,⟨Z1181,(R Z4950 u76 76),Z1181,Z1181⟩,⟨Z2224,Z6030,Z2224,Z2224⟩,⟨(R u127 Z3063 127),(R Z6703 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z470,(R Z4104 u76 76),Z7784,Z470⟩,⟨Z1390,Z5187,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6171,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6851 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z684,Z4408,Z684,Z684⟩,⟨(R u102 Z1750 102),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2624 113),(R (R Z6407 u30 30) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3432,(R Z7052 u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R (R Z7350 u30 30) u94 94),Z139⟩,⟨(R Z941 u20 20),(R (R Z4770 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5828,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6587,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R (R (R Z7696 u30 30) u94 94) u122 122),(R u79 Z328 79)⟩,⟨Z1259,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1259,Z1259⟩,⟨Z2295,Z6063,Z2295,Z2295⟩,⟨Z3115,Z6731,Z3115,Z3115⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4164 u106 106),(R (R Z7817 u118 118) u122 122),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5211 u20 20) u84 84) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u104 Z2498 104),Z6203,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3261 127),(R (R Z6876 u44 44) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4488 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1815,Z5327,Z1815,Z1815⟩,⟨(R Z2673 u20 20),Z6460,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3467,(R (R (R Z7126 u30 30) u94 94) u118 118),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R Z7136 u122 122),(R u1 Z8 1)⟩,⟨(R u15 Z727 15),Z4500,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R Z5363 u96 96),Z1828,Z1828⟩,⟨Z2690,(R Z6476 u44 44),Z2690,Z2690⟩⟩,⟨⟨(R Z162 u20 20),Z3710,(R (R Z7412 u30 30) u94 94),(R Z162 u20 20)⟩,⟨(R Z964 u84 84),(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2063 104),(R Z5849 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2921 49),(R Z6595 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3878,(R (R (R Z7704 u30 30) u94 94) u122 122),(R u79 Z341 79)⟩,⟨Z1267,(R Z5017 u76 76),Z1267,Z1267⟩,⟨Z2319,Z6079,Z2319,Z2319⟩,⟨(R Z3120 u122 122),Z6752,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z513 15),Z4184,Z7837,(R u15 Z513 15)⟩,⟨Z1447,(R (R Z5222 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z6216 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),(R Z6881 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3560,Z7193,(R u65 Z31 65)⟩,⟨(R u79 Z752 79),(R Z4624 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1857 104),Z5504,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2745 113),(R (R Z6512 u30 30) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,(R (R Z7567 u30 30) u94 94),(R u1 Z207 1)⟩,⟨Z1064,(R Z4885 u106 106),Z1064,Z1064⟩,⟨Z2107,Z5963,Z2107,Z2107⟩,⟨Z2981,(R Z6628 u122 122),Z2981,Z2981⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3992,(R (R (R Z7730 u30 30) u94 94) u118 118),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1303,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1303,Z1303⟩,⟨Z2349,Z6120,Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R (R Z6807 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4214 u20 20) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1553,(R (R Z5245 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2537 113),(R Z6276 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z6977 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,Z7248,(R u65 Z64 65)⟩,⟨(R u79 Z788 79),Z4678,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1901 102),(R Z5568 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2815 63),(R (R (R Z6531 u30 30) u94 94) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z3799,(R (R Z7637 u30 30) u94 94),Z261⟩,⟨Z1129,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1129,Z1129⟩,⟨Z2155,Z6006,Z2155,Z2155⟩,⟨(R u63 Z3035 63),(R (R Z6685 u44 44) u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R Z7761 u44 44) u118 118),(R u65 Z447 65)⟩,⟨Z1356,(R Z5145 u96 96),Z1356,Z1356⟩,⟨Z2378,(R Z6151 u44 44),Z2378,Z2378⟩,⟨(R (R Z3224 u118 118) u122 122),(R (R (R Z6837 u30 30) u94 94) u118 118),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4244 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2577 113),Z6318,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3376,(R Z7026 u122 122),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3652,(R (R Z7286 u44 44) u122 122),(R u1 Z102 1)⟩,⟨Z907,Z4732,Z907,Z907⟩,⟨Z1989,(R Z5748 u96 96),Z1989,Z1989⟩,⟨Z2870,Z6559,Z2870,Z2870⟩⟩,⟨⟨Z294,Z3845,(R Z7677 u122 122),Z294⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z4973 u76 76),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2241,Z6036,Z2241,Z2241⟩,⟨Z3086,Z6714,Z3086,Z3086⟩⟩,⟨⟨Z478,(R Z4120 u76 76),Z7791,Z478⟩,⟨Z1397,(R (R (R Z5197 u20 20) u84 84) u96 96),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6182,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6858 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4444 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1786,(R (R Z5300 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2636 113),Z6418,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R (R Z7107 u30 30) u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7159,(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R Z4514 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5370 u96 96),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2697 u84 84),(R (R Z6493 u30 30) u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3722,(R (R Z7435 u30 30) u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z969,(R (R Z4781 u20 20) u84 84),Z969,Z969⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5868,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2952 113),Z6606,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z3882,(R (R (R Z7711 u30 30) u94 94) u122 122),Z353⟩,⟨Z1283,(R (R Z5041 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2328,Z6087,Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R Z6759 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4196 u20 20) u84 84),(R (R Z7845 u44 44) u122 122),(R u15 Z531 15)⟩,⟨(R Z1469 u30 30),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2524 49),Z6222,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R (R Z6890 u30 30) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7222 u44 44),(R u1 Z36 1)⟩,⟨(R u79 Z757 79),Z4640,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1863 104),Z5519,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2762,(R (R Z6517 u30 30) u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R (R Z7579 u30 30) u94 94),(R u65 Z225 65)⟩,⟨Z1074,Z4900,Z1074,Z1074⟩,⟨(R Z2131 u106 106),Z5982,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2987,Z6660,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z408 1),(R Z4006 u96 96),Z7735,(R u1 Z408 1)⟩,⟨(R Z1314 u30 30),(R (R Z5070 u20 20) u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2355,(R (R Z6126 u30 30) u94 94),Z2355,Z2355⟩,⟨Z3177,Z6819,Z3177,Z3177⟩⟩,⟨⟨Z618,(R (R Z4222 u20 20) u84 84),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5254 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6287 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R (R Z6988 u30 30) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7256 u122 122),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4694,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5583,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2834 127),Z6536,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3814,(R (R (R Z7641 u30 30) u94 94) u118 118),(R Z272 u38 38)⟩,⟨(R Z1153 u24 24),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2205,Z6015,Z2205,Z2205⟩,⟨(R u127 Z3049 127),Z6691,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,(R (R Z4078 u76 76) u96 96),(R Z7766 u118 118),Z455⟩,⟨Z1370,Z5156,Z1370,Z1370⟩,⟨(R u102 Z2388 102),Z6158,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),(R Z6843 u44 44),(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4288 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5275 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6338,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R (R Z7030 u44 44) u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R (R Z7321 u30 30) u94 94),(R u65 Z117 65)⟩,⟨(R Z913 u84 84),(R (R Z4740 u76 76) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2004 104),Z5779,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6566 u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R (R Z7688 u30 30) u94 94),(R u15 Z308 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4977 u76 76),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2285,Z6050,Z2285,Z2285⟩,⟨(R Z3095 u44 44),Z6722,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z483,(R (R Z4124 u20 20) u84 84),(R (R Z7796 u118 118) u122 122),Z483⟩,⟨Z1404,(R (R Z5202 u20 20) u84 84),Z1404,Z1404⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6190 u30 30) u94 94),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z6869 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,Z4464,Z706,Z706⟩,⟨Z1791,(R (R Z5306 u20 20) u84 84),Z1791,Z1791⟩,⟨Z2653,(R Z6442 u118 118),Z2653,Z2653⟩,⟨Z3456,(R (R Z7118 u30 30) u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R (R Z7165 u44 44) u118 118),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),Z4560,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1847,Z5378,Z1847,Z1847⟩,⟨(R u49 Z2701 49),(R (R Z6498 u30 30) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3737,(R (R Z7441 u30 30) u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1038,(R Z4792 u106 106),Z1038,Z1038⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5915,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2958 113),Z6614,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3895,(R (R (R Z7722 u30 30) u94 94) u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨Z1288,(R Z5053 u76 76),Z1288,Z1288⟩,⟨Z2340,(R Z6098 u122 122),Z2340,Z2340⟩,⟨(R u63 Z3137 63),(R Z6763 u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4204 u20 20) u84 84),(R Z7850 u122 122),(R u79 Z556 79)⟩,⟨Z1491,(R (R Z5234 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u113 Z2528 113),(R Z6228 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),Z6907,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R Z7233 u44 44),(R u1 Z40 1)⟩,⟨(R u15 Z762 15),(R Z4654 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R (R Z5535 u96 96) u106 106),Z1886,Z1886⟩,⟨(R Z2776 u38 38),(R (R Z6522 u30 30) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R (R Z7585 u30 30) u94 94),(R u65 Z237 65)⟩,⟨Z1083,(R (R (R Z4921 u20 20) u76 76) u84 84),Z1083,Z1083⟩,⟨Z2141,(R (R Z5987 u30 30) u94 94),Z2141,Z2141⟩,⟨Z2991,(R Z6670 u122 122),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z420 1),(R Z4024 u106 106),(R Z7740 u122 122),(R u1 Z420 1)⟩,⟨Z1328,(R Z5104 u96 96),Z1328,Z1328⟩,⟨Z2364,Z6132,Z2364,Z2364⟩,⟨Z3188,(R Z6828 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4232 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2546 49),Z6304,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z6992,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3637,(R Z7264 u122 122),Z87⟩,⟨(R u113 (R u65 Z853 65) 113),Z4710,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1957 102),(R Z5653 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2846 127),Z6547,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3826,(R Z7647 u44 44),(R u102 Z283 102)⟩,⟨(R u88 Z1159 88),(R Z4944 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2218,(R Z6023 u118 118),Z2218,Z2218⟩,⟨(R u127 Z3057 127),(R Z6698 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z463,(R (R Z4096 u76 76) u106 106),Z7773,Z463⟩,⟨Z1387,(R Z5177 u106 106),Z1387,Z1387⟩,⟨(R Z2397 u106 106),(R Z6164 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3237 63),(R Z6847 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,Z4348,Z676,Z676⟩,⟨(R Z1735 u38 38),(R (R Z5290 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2621 113),(R Z6348 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z7047,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R (R Z7345 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z937,Z4754,Z937,Z937⟩,⟨(R u104 Z2013 104),(R Z5819 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2902 104),(R Z6583 u44 44),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3863,(R (R Z7693 u30 30) u94 94),(R u15 Z317 15)⟩,⟨Z1248,(R Z4989 u76 76),Z1248,Z1248⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6059 u30 30) u94 94),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3106,Z6728,Z3106,Z3106⟩⟩,⟨⟨Z502,Z4158,(R (R Z7811 u44 44) u122 122),Z502⟩,⟨Z1413,(R (R Z5206 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u104 Z2491 104),Z6198,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3258 127),(R Z6873 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,Z4482,Z715,Z715⟩,⟨Z1812,(R (R Z5310 u20 20) u84 84),Z1812,Z1812⟩,⟨(R Z2670 u20 20),(R (R Z6452 u30 30) u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3463,(R (R (R Z7123 u30 30) u44 44) u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,(R Z7171 u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),Z4576,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1852,(R Z5400 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2738 113),(R (R Z6503 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3742,Z7450,(R u1 Z199 1)⟩,⟨Z1052,Z4822,Z1052,Z1052⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨Z2971,(R Z6622 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z3976 u76 76),(R (R (R (R Z7726 u30 30) u44 44) u94 94) u122 122),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1296,(R (R Z5060 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2344,Z6104,Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z6784,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z573,(R (R (R Z4210 u20 20) u84 84) u96 96),Z573,Z573⟩,⟨(R Z1495 u94 94),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z6252 u30 30) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),(R (R Z6935 u30 30) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R (R Z7244 u30 30) u94 94),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),(R Z4664 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),(R Z5541 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R (R (R Z6527 u30 30) u94 94) u118 118),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3773,(R Z7600 u44 44),Z247⟩,⟨(R u88 Z1105 88),(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2145,Z5992,Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R Z6678 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4036,Z7756,(R u65 Z437 65)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5138 u96 96),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2373 u38 38),Z6139,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3200 u30 30),(R (R Z6833 u30 30) u94 94),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4238 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z6310,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,Z7006,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7282 u122 122),(R u1 Z91 1)⟩,⟨(R Z886 u20 20),Z4720,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5731 u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2852 127),Z6554,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z290,Z3830,(R Z7655 u44 44),Z290⟩,⟨(R u88 Z1211 88),(R Z4966 u76 76),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2236,Z6031,Z2236,Z2236⟩,⟨Z3071,(R Z6705 u122 122),Z3071,Z3071⟩⟩,⟨⟨Z471,(R Z4106 u76 76),(R Z7786 u122 122),Z471⟩,⟨Z1392,Z5189,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6172,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z6852,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z689,Z4424,Z689,Z689⟩,⟨(R u102 Z1757 102),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2632 113),(R (R Z6408 u30 30) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R (R Z7057 u30 30) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3688,(R (R (R Z7351 u30 30) u94 94) u118 118),Z141⟩,⟨Z943,(R (R Z4771 u20 20) u84 84),Z943,Z943⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5839 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2912,Z6588,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R (R Z7697 u30 30) u94 94),(R u79 Z331 79)⟩,⟨Z1260,(R (R Z5008 u76 76) u96 96),Z1260,Z1260⟩,⟨Z2300,Z6066,Z2300,Z2300⟩,⟨Z3116,(R (R Z6737 u30 30) u94 94),Z3116,Z3116⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4170,(R Z7833 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5214 u20 20) u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2503,Z6210,Z2503,Z2503⟩,⟨(R u127 Z3263 127),(R (R Z6877 u44 44) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4492,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1817,(R Z5329 u96 96),Z1817,Z1817⟩,⟨Z2678,Z6464,Z2678,Z2678⟩,⟨Z3488,(R (R (R Z7127 u30 30) u94 94) u122 122),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30336 ok30336)
