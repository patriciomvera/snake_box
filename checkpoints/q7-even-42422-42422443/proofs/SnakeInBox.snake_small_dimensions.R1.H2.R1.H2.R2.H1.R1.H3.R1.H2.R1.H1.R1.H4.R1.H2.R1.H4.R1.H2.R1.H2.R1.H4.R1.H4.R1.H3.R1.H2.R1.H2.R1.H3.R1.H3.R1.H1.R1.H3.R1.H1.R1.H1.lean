import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s37536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 990868890010124300) (lf 57349)) (node (lf 270351) (lf 1116999921649516590) (lf 13288128580) (lf 270351)) (node (lf 14430101703) (lf 9150593950447406153752) (lf 14430101703) (lf 14430101703)) (node (lf 7449976939) (lf 860280996711710732) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778631) (lf 3490127) (lf 93465468026916) (lf 10268778631)) (node (lf 127005875314855) (lf 1008919577168183374) (lf 127005875314855) (lf 127005875314855)) (node (lf 63228026216531) (lf 131952670539828) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 12818645028) (lf 7718199347) (lf 7718199347))) (node (node (lf 82208726765350394861289480) (lf 3375485) (lf 11140923430) (lf 82208726765350394861289480)) (node (lf 1466419) (lf 92368640835600) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 9150548926545760272430) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812229816) (lf 1004418177973239864) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945329673) (lf 981891931351760920) (lf 13288128560) (lf 48929945329673)) (node (lf 106115288604825) (lf 9298122862643030704144) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332555800657) (lf 8265105220901695832128) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445859000902036996286) (lf 765686706665242632) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597575) (lf 3309873) (lf 81370840072212) (lf 1597575)) (node (lf 1564827) (lf 131952334995508) (lf 120959835799626) (lf 1564827)) (node (lf 12175256455500754599946) (lf 7084333436405832597532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 1099000914021089292) (lf 1941613) (lf 1941613))) (node (node (lf 5033385995) (lf 3539287) (lf 97863514603556) (lf 5033385995)) (node (lf 3154468875) (lf 1135024766928781398) (lf 3154468875) (lf 3154468875)) (node (lf 14564352149) (lf 1080969474960392256) (lf 14564352149) (lf 14564352149)) (node (lf 66528306044981) (lf 93464864260138) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3422773267) (lf 878285499884830736) (lf 7748434245155675324458) (lf 3422773267)) (node (lf 64325255864371) (lf 7895990169053459496976) (lf 64325255864371) (lf 64325255864371)) (node (lf 104575551798932480008470554) (lf 1008911876090232884) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 15839256684) (lf 16846315707) (lf 16846315707))) (node (node (lf 119309428007061) (lf 878307490923020316) (lf 108857020432432) (lf 119309428007061)) (node (lf 11585104751532957843482) (lf 8855139800492854706200) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 8855419053356566134862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 666609713080860684) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 1062930883168043028) (lf 4630683653)) (node (lf 6509830161) (lf 1080971125167358006) (lf 134156257230956) (lf 6509830161)) (node (lf 15906463885) (lf 7600923335263932383260) (lf 15906463885) (lf 15906463885)) (node (lf 16175194347) (lf 122605479264276) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 3514795) (lf 6979878948) (lf 86321394720907)) (node (lf 7315267621) (lf 1117024662070427760) (lf 7315267621) (lf 7315267621)) (node (lf 48934106587159) (lf 1080987067146436704) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 12818350128) (lf 8121147447) (lf 8121147447))) (node (node (lf 29138736029701) (lf 878304191582781456) (lf 1062942977796112426) (lf 29138736029701)) (node (lf 93696104730989123407855638) (lf 7084369458605781860368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846489067610) (lf 1080987063388209204) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224719085) (lf 12818645060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 100066833752118) (lf 129749620686896) (lf 10537361547)) (node (lf 1564855) (lf 7600842268271616311320) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 9298239994716249522262) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 1098955282677268492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 1098959680724336660) (lf 13355786375)) (node (lf 417827) (lf 927847087293972544) (lf 1098997064119550032) (lf 417827)) (node (lf 131405532684431) (lf 9150666010240467468316) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184976) (lf 12818350116) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745239183) (lf 3482023) (lf 1099008059235991588) (lf 11745239183)) (node (lf 855780147877691534) (lf 8855121781696298680336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769431) (lf 9297978763947629002798) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 134153237332016) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691175955) (lf 1135014318145765392) (lf 97861903990832) (lf 3691175955)) (node (lf 66524279136309) (lf 7896071233846752313360) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304989) (lf 8855401025763917086774) (lf 15101304989) (lf 15101304989)) (node (lf 974943) (lf 115455701016658) (lf 974943) (lf 974943))) (node (node (lf 10478164980977407000588) (lf 138551552704636) (lf 115461069619256) (lf 10478164980977407000588)) (node (lf 614467) (lf 8855256894083166552088) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1004400582565707784) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 97865930522636) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548869) (lf 3211559) (lf 1062926485121990668) (lf 548869)) (node (lf 778267) (lf 107214597963828) (lf 14496235588) (lf 778267)) (node (lf 14430036103) (lf 783718704608559132) (lf 14430036103) (lf 14430036103)) (node (lf 8255266891) (lf 1004400582834143244) (lf 8255266891) (lf 8255266891))) (node (node (lf 92919001325701) (lf 3244369) (lf 393252) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 1080977173353726030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12470512451469747699730) (lf 927841590071377974) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662547) (lf 134155384815652) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724190736521) (lf 3506557) (lf 972868784883367974) (lf 79724190736521)) (node (lf 92487031319406406267060242) (lf 927833891879370768) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16711950553) (lf 8855446057362144362542) (lf 16711950553) (lf 16711950553)) (node (lf 2056315) (lf 1564740) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252196339615170568) (lf 1116982327987077144) (lf 14764703792) (lf 84628054252196339615170568)) (node (lf 864792845495894168) (lf 9298140877041540218896) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 106390194929471084095471648) (lf 9298140903429819285568) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067553) (lf 74771354484744) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3277107) (lf 6567806583544469602324) (lf 1335443)) (node (lf 1564815) (lf 136352529055796) (lf 14764703824) (lf 1564815)) (node (lf 14698537163) (lf 8264925057125391384604) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091627) (lf 765693306889125908) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 3277145) (lf 1062950674377408548) (lf 11476770955)) (node (lf 837765199679471754) (lf 1117012567442522202) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443482329) (lf 1080977171541786702) (lf 16443482329) (lf 16443482329)) (node (lf 139104933028083) (lf 990885382885965866) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 92369916657680) (lf 7969822195638356869162) (lf 12013707411)) (node (lf 31339638464533) (lf 9150368766067990708240) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139083) (lf 963883575726948404) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 122608834625604) (lf 2072701) (lf 2072701))) (node (node (lf 7969714099905612644488) (lf 981891931620196380) (lf 1062960569982206000) (lf 7969714099905612644488)) (node (lf 855786745484361882) (lf 92369177706520) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 9150593980134220103758) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 7969660049559096819724) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 801722104512135188) (lf 10000375941)) (node (lf 12953329821) (lf 1135014320695902262) (lf 6979977284) (lf 12953329821)) (node (lf 15839346828) (lf 9150449837458353291292) (lf 15839346828) (lf 15839346828)) (node (lf 16040943823) (lf 122606686879780) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940485) (lf 3309923) (lf 972888576092618788) (lf 9731940485)) (node (lf 1351139264657915916) (lf 1135043458626453624) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 103366625961301253300994070) (lf 1135039058768003184) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130775) (lf 111057050353712) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 878307490117713936) (lf 972870983906623530) (lf 86321931657363)) (node (lf 135802102669491) (lf 8264961079325340647440) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 1135039055815114804) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606975724) (lf 129757338239044) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111123) (lf 107215269986368) (lf 11945934898) (lf 14698111123)) (node (lf 11806492703664705568816) (lf 9150368770466037219352) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047258149) (lf 9298239996915272777818) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 6789167508031340363788) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 91264834125860) (lf 13355901063)) (node (lf 3557072901) (lf 981891934036115520) (lf 3557072901) (lf 3557072901)) (node (lf 1071978770998018190) (lf 864786797241565230) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541484) (lf 108858027065380) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222791) (lf 3178869) (lf 828753594659766310) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 6420169578360718196752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956297302) (lf 7600923345159537033262) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955258445950812216) (lf 12819251250) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282175639) (lf 107213659242520) (lf 12348489776) (lf 12282175639)) (node (lf 35737953542169) (lf 9150449830861283524624) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353181) (lf 9150666024534118629430) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 1062968266563772504) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 837765199141748782) (lf 134152767569976) (lf 88521223348365)) (node (lf 1728707) (lf 8855301930079440338968) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 122604673859592) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 9395798028) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 81367081975828) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 113260637044788) (lf 16375513156) (lf 86441664369572614215221262)) (node (lf 14497136776) (lf 981877088213221404) (lf 14497136776) (lf 14497136776)) (node (lf 15906726091) (lf 76972189843468) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268844169) (lf 3162451) (lf 5369102372) (lf 10268844169)) (node (lf 101166412513416) (lf 1135020368882270286) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430134419) (lf 1116992774421282870) (lf 14430134419) (lf 14430134419)) (node (lf 16846315731) (lf 122606687125542) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724123619464) (lf 3408255) (lf 11408900138) (lf 79724123619464)) (node (lf 133603213598867) (lf 1080956279210246160) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 9298239972726016966702) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 14966898758) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715094462613) (lf 107213659275292) (lf 108856349327408) (lf 101715094462613)) (node (lf 9150449853405433495704) (lf 9150666003643397701648) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 9445746397716005191840) (lf 9150666030031676768320) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034753) (lf 9127362568) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3424565) (lf 828743699055116308) (lf 872488965)) (node (lf 2214830105) (lf 864791194952532022) (lf 118761349382226) (lf 2214830105)) (node (lf 14698504331) (lf 864776894657495068) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 1004400583371014164) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476885643) (lf 3244381) (lf 655396) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 1080987066810892384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184308434) (lf 1008923975550238806) (lf 134155184308434) (lf 134155184308434)) (node (lf 16980582645) (lf 105015306240048) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013756563) (lf 878297594512916496) (lf 111062083518506) (lf 12013756563)) (node (lf 11363716797751741530148) (lf 864770297587728400) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029675162) (lf 1135020364117164084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 14965932100) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7969822190145161560200) (lf 1080971123422527516) (lf 6979977264) (lf 7969822190145161560200)) (node (lf 9224227823600260169882) (lf 963862689435271192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 8265123247394833252438) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 76969035464716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 129752305074196) (lf 1543577607)) (node (lf 15100813465) (lf 963872585778118714) (lf 990910671452045380) (lf 15100813465)) (node (lf 1695823) (lf 8855364982673246896156) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 6375735332) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 3228009) (lf 134148203872292) (lf 1171471)) (node (lf 25841409253391) (lf 684626311687372816) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415303) (lf 927837185984856110) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 115455096930352) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537345173) (lf 981891930814890000) (lf 8117540263416377835562) (lf 10537345173)) (node (lf 7010591510958326464662) (lf 7084387473004291375120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 7896071254737473241142) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609204256988) (lf 909835982755938374) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1286173) (lf 119859855032410) (lf 134152364916786) (lf 1286173)) (node (lf 106115624272032) (lf 927825091356950552) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564549) (lf 9298276037806919712880) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 801717702841729036) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271621) (lf 3293511) (lf 828755793682972708) (lf 13745036271621)) (node (lf 56628540203047) (lf 1080969474624847936) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843434513) (lf 1080959579355742254) (lf 62127843434513) (lf 62127843434513)) (node (lf 17181843694) (lf 122609103093796) (lf 17181843694) (lf 17181843694))) (node (node (lf 1187857) (lf 3375481) (lf 1062940778772693030) (lf 1187857)) (node (lf 35737416622097) (lf 7084252365015470014480) (lf 35737416622097) (lf 35737416622097)) (node (lf 16711885015) (lf 8855301942174068244526) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 1004418177570586674) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282159239) (lf 107212584681496) (lf 101160438923312) (lf 12282159239)) (node (lf 11511308769138242404404) (lf 8265069165716397735952) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 778331) (lf 9150593969139103825978) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 1099008066416705644) (lf 2056439) (lf 2056439))) (node (node (lf 720662262378037388) (lf 963877534318641198) (lf 101162049732664) (lf 720662262378037388)) (node (lf 1459221259480481796) (lf 8855364980474223640600) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1108016365720617126) (lf 105012487913480) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359007) (lf 118756651761676) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 81369229459476) (lf 1335429)) (node (lf 1564833) (lf 119859854393396) (lf 13288407110) (lf 1564833)) (node (lf 1769608) (lf 1134999475544096796) (lf 1769608) (lf 1769608)) (node (lf 16846250187) (lf 1004418175020449804) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 3342675) (lf 129749620228132) (lf 1138699)) (node (lf 101166412513416) (lf 1008923977362178134) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 927847087629516864) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 122606955397162) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 3539327) (lf 93465468076074) (lf 1204243)) (node (lf 1089973376418857106) (lf 6715398548333900709904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978075) (lf 1116992771199516724) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980599019) (lf 14967079004) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715631349909) (lf 819744752848519196) (lf 120952453627952) (lf 101715631349909)) (node (lf 67623924949035) (lf 6715317487938654404632) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 8855401038958056620110) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 9127657480) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 909808493555744788) (lf 1409392645)) (node (lf 2214797329) (lf 981884785264377910) (lf 134154915053656) (lf 2214797329)) (node (lf 129206509461643) (lf 1134992876326256668) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 81370236354580) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3408225) (lf 852004) (lf 1155085)) (node (lf 2885984269) (lf 1117015865977405536) (lf 2885984269) (lf 2885984269)) (node (lf 134155184308372) (lf 1008926174573494362) (lf 134155184308372) (lf 134155184308372)) (node (lf 2023543) (lf 1564720) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 107212047810576) (lf 11409358890) (lf 1220629)) (node (lf 31339772796967) (lf 1080943082922737680) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 1117010363385823284) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347548) (lf 118753631862852) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6107144219) (lf 1135014318951071772) (lf 118754235842608) (lf 6107144219)) (node (lf 516151) (lf 1116985076766146584) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 8855446079352376918102) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 76971182948364) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 81370840432660) (lf 4765048839)) (node (lf 8265006124671490523280) (lf 1080966176089964602) (lf 1099008059235991620) (lf 8265006124671490523280)) (node (lf 100949364644900102929465358) (lf 9298140883638609985564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 516132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301723143) (lf 3244397) (lf 1062968266563715108) (lf 5301723143)) (node (lf 91277957943849737030778894) (lf 7600743184681767469072) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571222) (lf 1135002771930906670) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 12818645040) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 1062942977796407338) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8855274904083629555728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 9298023804341949300790) (lf 1843421) (lf 1843421)) (node (lf 1056863) (lf 972888576562495562) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 131954482937968) (lf 12348588088) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 1116976278525083672) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16376496357) (lf 122604673597448) (lf 16376496357) (lf 16376496357)) (node (lf 3293461) (lf 76971183046668) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188963496839159812) (lf 3244363) (lf 93463857414180) (lf 1188963496839159812)) (node (lf 100617059377319) (lf 1135014321366990912) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513271052884099088) (lf 102265856147508) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679251) (lf 122609640030244) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175837705) (lf 3506553) (lf 111061815083046) (lf 26939175837705)) (node (lf 7583834161) (lf 8855139796094808195088) (lf 7583834161) (lf 7583834161)) (node (lf 16711885015) (lf 9150512897748741242926) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 14966784056) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13745439023113) (lf 878307490654584856) (lf 101162049536048) (lf 13745439023113)) (node (lf 136902151184567) (lf 8043744265628499492880) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 8265069192104676802624) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 74770012209160) (lf 2023663) (lf 2023663))) (node (node (lf 990878240020267148) (lf 1008913530592428078) (lf 972878681561825336) (lf 990878240020267148)) (node (lf 47834057990151) (lf 8265123213309972791320) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621361843598311524) (lf 860268902083624972) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522847) (lf 134149814779916) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 1062926485121794060) (lf 90117)) (node (lf 778273) (lf 1135002774548742190) (lf 13556596804) (lf 778273)) (node (lf 15503843527) (lf 9298167903037351002136) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 105012756086796) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342520455) (lf 3539279) (lf 1062942977795899428) (lf 11342520455)) (node (lf 100617059360903) (lf 1008919579315667022) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618214931) (lf 136350717116468) (lf 50033618214931) (lf 50033618214931)) (node (lf 111830139851395719213236274) (lf 129755190755364) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 82209907356971112272592904) (lf 3391869) (lf 129753513033766) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 819747500822282256) (lf 32439284441139) (lf 32439284441139)) (node (lf 2040025) (lf 8265123225404600696878) (lf 2040025) (lf 2040025)) (node (lf 1121531563521802424) (lf 972882535221231672) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48932092846101) (lf 1008913529116033048) (lf 13556596784) (lf 48932092846101)) (node (lf 136902151184553) (lf 8265123208911926280208) (lf 136902151184553) (lf 136902151184553)) (node (lf 106390194929471084095537232) (lf 8855401031261475225664) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105473) (lf 93467615510536) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3326257) (lf 747678905225494548) (lf 1204363)) (node (lf 1826971) (lf 131948912074804) (lf 13556842570) (lf 1826971)) (node (lf 12175328513094792527882) (lf 7600842270470639566876) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389501035) (lf 122605478903828) (lf 8389501035) (lf 8389501035))) (node (node (lf 5033517067) (lf 3178841) (lf 12348489764) (lf 5033517067)) (node (lf 7181033515) (lf 1008926174237950042) (lf 7181033515) (lf 7181033515)) (node (lf 16443482323) (lf 1116998271979421760) (lf 16443482323) (lf 16443482323)) (node (lf 13724918087124272316468) (lf 122606955561002) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 8117369126630537445418) (lf 5570453523)) (node (lf 29140480991253) (lf 8043564121643404345360) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961242) (lf 1080969471201902644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 15839518828) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715631349897) (lf 927831143905607708) (lf 972886377069330480) (lf 101715631349897)) (node (lf 102816351084699) (lf 9150287705672744402968) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 9150566958536455831630) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 666609713886167052) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 1098959680723877908) (lf 4630814725)) (node (lf 6510092321) (lf 1116992774085738550) (lf 972886377069330500) (lf 6510092321)) (node (lf 15906611341) (lf 8043645193033766928412) (lf 15906611341) (lf 15906611341)) (node (lf 16175194343) (lf 1004418175557320724) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 3539297) (lf 129749620391972) (lf 9731940491)) (node (lf 7315267597) (lf 1135039058432458864) (lf 7315267597) (lf 7315267597)) (node (lf 65426781003847) (lf 1117015864165466208) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 6375899184) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 864770297587589136) (lf 7969885246033140170794) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 7600878292670588829712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567305453124927516) (lf 1117015860944044084) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304224653533) (lf 6980100164) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550643867) (lf 107214598897718) (lf 134148204068912) (lf 12550643867)) (node (lf 1564847) (lf 8043564126041450856472) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 8855446081551400173658) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 91268860657676) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 765703198936973348) (lf 11208351879)) (node (lf 1368227) (lf 927848738507571264) (lf 1062970465587003472) (lf 1368227)) (node (lf 1071978770998051014) (lf 9298239962830412316700) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225898279995991999184944) (lf 6375899172) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13892722831) (lf 3506545) (lf 93469628776486) (lf 13892722831)) (node (lf 1071961176664260774) (lf 9150269686876188377104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348761) (lf 7084387489496965791790) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621024313) (lf 134148203995184) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5838921751) (lf 734172511369134104) (lf 97863514603568) (lf 5838921751)) (node (lf 35737953558553) (lf 8043645186436697161744) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 9150548930943806783542) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 1062964968028889170) (lf 909407) (lf 909407))) (node (node (lf 10478164982626875768844) (lf 95668450787374) (lf 118759604551736) (lf 10478164982626875768844)) (node (lf 680003) (lf 9150404799263056248856) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 12818907144) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 101164465455116) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 90119) (lf 3309863) (lf 9003074034455920082956) (lf 90119)) (node (lf 188431) (lf 102265520603188) (lf 14764703812) (lf 188431)) (node (lf 8486466157489704943750) (lf 92369446141980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 1004403881369075724) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268778629) (lf 3260753) (lf 4563796004) (lf 10268778629)) (node (lf 8486322021408760414342) (lf 1117005968225271886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470512453668770955282) (lf 963870387090407478) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662515) (lf 1004403883113906214) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 3539325) (lf 1062940778772955174) (lf 88520417976457)) (node (lf 102816619585683) (lf 963862688898400272) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272217) (lf 9150593962542034059310) (lf 15101272217) (lf 15101272217)) (node (lf 8389615723) (lf 1826884) (lf 8389615723) (lf 8389615723))) (node (node (lf 84628054252200188107210760) (lf 1116999920173121560) (lf 852016) (lf 84628054252200188107210760)) (node (lf 1116998273120780456) (lf 8855446040869469945872) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106390194929471083827036192) (lf 8855446067257749012544) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067521) (lf 74772159791112) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3326259) (lf 93468420816916) (lf 1597587)) (node (lf 1826959) (lf 138549404860468) (lf 852048) (lf 1826959)) (node (lf 15772278987) (lf 8855220867485170778140) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 81368088707092) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624254603) (lf 3359067) (lf 557092) (lf 13624254603)) (node (lf 1053944579064422562) (lf 1135026963804553306) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832836757) (lf 1117005968560816206) (lf 14832836757) (lf 14832836757)) (node (lf 16712114419) (lf 105014769811498) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161191059) (lf 92368640958480) (lf 8707691958588081111082) (lf 14161191059)) (node (lf 64325255864357) (lf 9297942718657935556624) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 1008919572671742004) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 111063492804676) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7969822190145161576596) (lf 1008895937198424092) (lf 1098989367538040880) (lf 7969822190145161576596)) (node (lf 1126004372998078634) (lf 819747501359153176) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 9298167932724164952142) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 666609717644263436) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 81373256810629) (lf 3522875) (lf 101165002326036) (lf 81373256810629)) (node (lf 15100813469) (lf 864793393975787578) (lf 129749620490308) (lf 15100813469)) (node (lf 129757137682572) (lf 9298023790048298139676) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943791) (lf 122606955348004) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279629) (lf 3342691) (lf 118753162035236) (lf 10537279629)) (node (lf 1433647) (lf 5756068777307456864272) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1135043456814514296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 6375997488) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 927831143100301328) (lf 1062942977796210730) (lf 10268876947)) (node (lf 101717107859607) (lf 8855256889685120040976) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1135043453861691444) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606975708) (lf 134153237332036) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627467) (lf 113260973285454) (lf 11946033202) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 9297942723055982067736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 9150666047623862812768) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 93467883945996) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 972868784883023908) (lf 13356032135)) (node (lf 6778429477) (lf 1008911880586788928) (lf 6778429477) (lf 6778429477)) (node (lf 8781650092016033906830) (lf 927837192024866862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 122608834625572) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706439) (lf 3277173) (lf 11140464678) (lf 13892706439)) (node (lf 4362477615) (lf 702640710196887568) (lf 4362477615) (lf 4362477615)) (node (lf 1549304248486510616) (lf 7896071250339426730030) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 113643491687329514818043960) (lf 14966734898) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429659287) (lf 783715955561054232) (lf 101159633616944) (lf 14429659287)) (node (lf 66524816023605) (lf 9298023783451228373008) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353181) (lf 9298239977124063477814) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 1062972122102333528) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 864786796906020910) (lf 101160439021624) (lf 121506840682645)) (node (lf 178127595151426) (lf 9150449835259330035736) (lf 178127595151426) (lf 178127595151426)) (node (lf 16577781959) (lf 891817738707189768) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 108861046964236) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 9932406804) (lf 1106053)) (node (lf 1319067) (lf 113262784528436) (lf 111063962566726) (lf 1319067)) (node (lf 1622152) (lf 1008898685977493532) (lf 1622152) (lf 1622152)) (node (lf 15906726059) (lf 122604942295052) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342585993) (lf 3195219) (lf 118753161773092) (lf 11342585993)) (node (lf 12349415590) (lf 981902377450422358) (lf 12349415590) (lf 12349415590)) (node (lf 16309248211) (lf 864793394311331898) (lf 16309248211) (lf 16309248211)) (node (lf 16846315699) (lf 122606687223846) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662170764) (lf 3441023) (lf 93463052156970) (lf 87970662170764)) (node (lf 837769598262853778) (lf 1116985076229275664) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278171) (lf 9298276001523035996206) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255266875) (lf 14966931530) (lf 8255266875) (lf 8255266875))) (node (node (lf 119307280507029) (lf 783715955829489692) (lf 5369266224) (lf 119307280507029)) (node (lf 1116998273120665752) (lf 9298239956233342550032) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1153045214564941984) (lf 9298239982621621616704) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 108860778528776) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 9932505108) (lf 1409359877)) (node (lf 2214830097) (lf 878307492667850806) (lf 129756465823826) (lf 2214830097)) (node (lf 15772246155) (lf 981870486713958428) (lf 15772246155) (lf 15772246155)) (node (lf 16980517101) (lf 12819005460) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624369291) (lf 3277149) (lf 14093533220) (lf 13624369291)) (node (lf 3288686629) (lf 1080987063388209219) (lf 3288686629) (lf 3288686629)) (node (lf 120960776290452) (lf 1080981569588297814) (lf 120960776290452) (lf 120960776290452)) (node (lf 16712114405) (lf 122607492284464) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 79168327147536) (lf 11409162282) (lf 14161240211)) (node (lf 11363716797751741530132) (lf 927820693310439440) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029609626) (lf 981902372551442484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619436) (lf 115461539381316) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1269787) (lf 1116982328255512604) (lf 129749620490288) (lf 1269787)) (node (lf 1564735) (lf 981877087944785944) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 8855419057754612645974) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 828739301008506892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 134150351650836) (lf 2617319431)) (node (lf 12953329809) (lf 981886984287633466) (lf 118754235842628) (lf 12953329809)) (node (lf 44535523139655) (lf 8043744272225569259548) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 14965669924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 3260777) (lf 972892974139195428) (lf 3154255887)) (node (lf 61026049810471) (lf 6715299469142098378768) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 1008901980485484590) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 122609640030256) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876933) (lf 1008895936393117712) (lf 972870984980430890) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 7600896307069098344464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 8265006136212335362102) (lf 14832853149) (lf 14832853149)) (node (lf 1056891) (lf 1062958370959122502) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 123156577935456) (lf 972875381953036338) (lf 15944730714125)) (node (lf 140750441922744) (lf 963853888912785432) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 105012756471820) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 828739301008605196) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188959098322862084) (lf 3342663) (lf 11408850980) (lf 1188959098322862084)) (node (lf 10847144912193109418018) (lf 1080971125838446656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 62128917192721) (lf 1116988376374771758) (lf 62128917192721) (lf 62128917192721)) (node (lf 17181843692) (lf 12818448420) (lf 17181843692) (lf 17181843692))) (node (node (lf 26939175854093) (lf 3408249) (lf 101166210285606) (lf 26939175854093)) (node (lf 62126769446959) (lf 7600761199080276983824) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564384921) (lf 9150449847353957941294) (lf 14564384921) (lf 14564384921)) (node (lf 136905775554745) (lf 1004421476105519154) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 819744752580083736) (lf 945857082320945200) (lf 14429642887)) (node (lf 11511308765289750364184) (lf 8855364976076177129488) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778327) (lf 9150666026733141884986) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 76974940848136) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 981880387217866798) (lf 1062950674377605176) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 9150512885654113337368) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 74773770788872) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 120955675049996) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 945837291111481364) (lf 1597573)) (node (lf 1826977) (lf 123156241842228) (lf 129755660517446) (lf 1826977)) (node (lf 1663051) (lf 783712100559470620) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 972854491702034444) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3359063) (lf 134148203610148) (lf 2885787659)) (node (lf 12349415560) (lf 1080981569252753494) (lf 12349415560) (lf 12349415560)) (node (lf 8929206034056095482002) (lf 963875884648546368) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 860285396771553322) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1812111379) (lf 13086654499) (lf 1098971775351783466) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 6862972500923845558288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033349713947) (lf 864793387331960884) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 1564776) (lf 16980599003) (lf 16980599003))) (node (node (lf 119307817394325) (lf 878301993364799516) (lf 6979878960) (lf 119307817394325)) (node (lf 67623924949019) (lf 7084252369413516525592) (lf 67623924949019) (lf 67623924949019)) (node (lf 942183) (lf 9150548944137946316878) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 129751499767816) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 81369229557780) (lf 2483134469)) (node (lf 4362346521) (lf 1008906383028650038) (lf 134155183489116) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 7084369465202851627036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 122605479165972) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957195) (lf 3440993) (lf 15838576676) (lf 1140957195)) (node (lf 7315218469) (lf 1135030262339436640) (lf 7315218469) (lf 7315218469)) (node (lf 1761367) (lf 1080983768611553370) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 778288) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496403) (lf 819744752043212816) (lf 129753781469226) (lf 15944596496403)) (node (lf 30239992635415) (lf 1116971880478572560) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 1008926169741606964) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025498824900700) (lf 122610042732612) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6107389979) (lf 95668787241006) (lf 1062968266563715120) (lf 6107389979)) (node (lf 516143) (lf 1134999475275661336) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 9150593984532266614870) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 972854491231846412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 1062930883168305172) (lf 9597689991)) (node (lf 303139) (lf 1116994973108994106) (lf 7969939304621831503942) (lf 303139)) (node (lf 100949364644900102929432590) (lf 8855446047466539712540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695729) (lf 1564708) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301985295) (lf 3285391) (lf 1098997064119549988) (lf 5301985295)) (node (lf 96218744414351) (lf 7895891089861657165840) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061472918) (lf 7084369475098456277038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122665) (lf 6980100144) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677910035) (lf 1116982327450206224) (lf 828760191729549360) (lf 1677910035)) (node (lf 1515577) (lf 9150422809263519252496) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 8855364996966898057270) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 990902975072010314) (lf 1007735) (lf 1007735))) (node (node (lf 10477894764999764770828) (lf 136350717468792) (lf 108863999754296) (lf 10477894764999764770828)) (node (lf 1597507) (lf 7084369463003828371480) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 860280996443275272) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 972854491231944716) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92918464454791) (lf 3260747) (lf 945849385739436068) (lf 92918464454791)) (node (lf 96218610196615) (lf 963883580894396494) (lf 96218610196615) (lf 96218610196615)) (node (lf 12396716473473078771728) (lf 105564391079988) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679219) (lf 118753631862820) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 3539321) (lf 11140726822) (lf 44531361882121)) (node (lf 7583703057) (lf 9150287701274697891856) (lf 7583703057) (lf 7583703057)) (node (lf 14564384921) (lf 9298086850338686091310) (lf 14564384921) (lf 14564384921)) (node (lf 141303956054201) (lf 122607895085112) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143619751945) (lf 927831143637172248) (lf 1062950674377408560) (lf 18143619751945)) (node (lf 101717107875993) (lf 8265105194513416765456) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827031) (lf 8855365002464456196160) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 9127100424) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489035404) (lf 1080959579020197934) (lf 8707836081472738623544) (lf 990879889489035404)) (node (lf 12027736550504854511682) (lf 8855419023669752184856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361844068098150) (lf 105012755988492) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178789) (lf 972854491232108556) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 972854492306014220) (lf 155653)) (node (lf 221207) (lf 1135014320159031342) (lf 655428) (lf 221207)) (node (lf 13893165191) (lf 9150666008041444212760) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 76972189679628) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454789) (lf 3178833) (lf 97859890708516) (lf 92918464454789)) (node (lf 127005875364007) (lf 1080977167783411747) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668972421186) (lf 138549740404788) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577896691) (lf 129749620613156) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 134151559610406) (lf 82209907429036952849072140)) (node (lf 92487031301390908245950482) (lf 837761899331797008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777817) (lf 8855419035764380090414) (lf 1777817) (lf 1777817)) (node (lf 1153058410315055288) (lf 1004421476508172344) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84626873552489231146975240) (lf 1080953530968047640) (lf 655408) (lf 84626873552489231146975240)) (node (lf 136902151184537) (lf 8855419019271705673744) (lf 136902151184537) (lf 136902151184537)) (node (lf 106389051217826615441096736) (lf 8265123235300205346880) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658067577) (lf 828737101985349640) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3162419) (lf 91269397528596) (lf 1335435)) (node (lf 1237135) (lf 131954482479156) (lf 129755928952906) (lf 1237135)) (node (lf 12175328519691862294538) (lf 7895990175650529263644) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8389533805) (lf 1004393986301149204) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3211609) (lf 101160438923300) (lf 9597722763)) (node (lf 102816082649227) (lf 1008926176385433690) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832787605) (lf 1135012670488936512) (lf 14832787605) (lf 14832787605)) (node (lf 13724936101522781798452) (lf 891817740988891178) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10134659219) (lf 878287698908119056) (lf 9002812842170206535722) (lf 10134659219)) (node (lf 64324987412517) (lf 8264925050528321617936) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357895706) (lf 1116998268757737524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 16376389748) (lf 16846119099) (lf 16846119099))) (node (node (lf 119309428007049) (lf 927848736091652124) (lf 1062958370958917680) (lf 119309428007049)) (node (lf 138001260109995) (lf 9297861658262689251352) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 9298140911126400680014) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 666609715228344332) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 97866467393556) (lf 9463472261)) (node (lf 10805813401) (lf 1116999922186387510) (lf 972888576092618820) (lf 10805813401)) (node (lf 15839494346) (lf 8265006121918684200988) (lf 15839494346) (lf 15839494346)) (node (lf 16175194319) (lf 1062930883168428052) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 3162467) (lf 134148203773988) (lf 10537246859)) (node (lf 7315169293) (lf 1135039060579942512) (lf 7315169293) (lf 7315169293)) (node (lf 47834326425623) (lf 1135030262674980960) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 14965833776) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182836929063844724740) (lf 864780748316999696) (lf 8707755008982864412714) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 7896026197850478526480) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846287716380) (lf 1135030259721961524) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139104664527069) (lf 129755190755396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698127515) (lf 102265857007674) (lf 1099008059235991600) (lf 14698127515)) (node (lf 1581121) (lf 8264925054926368129048) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 9150593986731289870426) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 7969741114352389636108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 91262686642212) (lf 13355835527)) (node (lf 1400995) (lf 963877535526600768) (lf 972892975212986450) (lf 1400995)) (node (lf 999912930287337614) (lf 9298275991627431346204) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991998988336) (lf 14965833764) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745222795) (lf 3539313) (lf 7969759143044550311974) (lf 11745222795)) (node (lf 1071961176664260750) (lf 9297843639466133225488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526426882073) (lf 8264979110216524578862) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 134155384815664) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893331) (lf 878287699444989976) (lf 1062947375842476080) (lf 10268893331)) (node (lf 66524816023607) (lf 8265006115321614434320) (lf 66524816023607) (lf 66524816023607)) (node (lf 2072797) (lf 8855446061760190873654) (lf 2072797) (lf 2072797)) (node (lf 115457138689183988937637950) (lf 1099000918718709842) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 107214061076526) (lf 120958627840056) (lf 86322065875085)) (node (lf 1630403) (lf 7600923333064909127704) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 14966390792) (lf 6912794663) (lf 6912794663)) (node (lf 3244315) (lf 7969822179145682452492) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 747678904554389524) (lf 155655)) (node (lf 778263) (lf 105564055535668) (lf 852036) (lf 778263)) (node (lf 14564253833) (lf 864783497901375516) (lf 14564253833) (lf 14564253833)) (node (lf 16040960235) (lf 14966423564) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520453) (lf 3293521) (lf 108856349163556) (lf 11342520453)) (node (lf 8486322024707295297670) (lf 1117005970372755534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698602707) (lf 1008906383364194358) (lf 14698602707) (lf 14698602707)) (node (lf 16577880275) (lf 12819152934) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 3359103) (lf 8117540261217354580006) (lf 720655664502898824)) (node (lf 133603213631667) (lf 981877087407915024) (lf 133603213631667) (lf 133603213631667)) (node (lf 136904298930329) (lf 9298167915131978907694) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615707) (lf 13288128575) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107194376) (lf 1134996726496591896) (lf 15838576688) (lf 84628054252200188107194376)) (node (lf 1116998273120780440) (lf 9150593946049359642640) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1153045214564942040) (lf 9150593972437638709312) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034801) (lf 1062924286098276360) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 9002776801278559600660) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 138551552344116) (lf 15838576720) (lf 8191210140627507527822)) (node (lf 13893197963) (lf 9150368772665060474908) (lf 13893197963) (lf 13893197963)) (node (lf 16980484331) (lf 105013292957716) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 3391835) (lf 13288128548) (lf 11476787339)) (node (lf 1053937981793255562) (lf 1135026965952036954) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443449493) (lf 1135020367070330958) (lf 16443449493) (lf 16443449493)) (node (lf 16980549875) (lf 1098983323848310826) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 107213659176976) (lf 11409063978) (lf 12013723795)) (node (lf 64325255864341) (lf 819734300642934800) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 1080977167783411764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019293) (lf 111057050353732) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7969822186296669536392) (lf 1008913529384468508) (lf 118753162035248) (lf 7969822186296669536392)) (node (lf 1126004372998078618) (lf 864783497632940056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 9150666037728258162766) (lf 1925351) (lf 1925351)) (node (lf 9482761497348356702400) (lf 747674506507878412) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1105927) (lf 3350935) (lf 118757188632596) (lf 1105927)) (node (lf 10805780625) (lf 878307492936286266) (lf 134148203872324) (lf 10805780625)) (node (lf 129757137682572) (lf 7896134290838605381660) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040911055) (lf 4228251684) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 3178857) (lf 6979977252) (lf 10537246853)) (node (lf 26941189349415) (lf 756688309945827344) (lf 26941189349415) (lf 26941189349415)) (node (lf 103367511432038939215052822) (lf 819750793317351470) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 14965932080) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 927848735286345744) (lf 7969939289228668715050) (lf 10537312403)) (node (lf 135802102669479) (lf 9150404794865009737744) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 7084387493895012302902) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606910172) (lf 134148203995204) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111115) (lf 117659019796566) (lf 120958225186866) (lf 14698111115)) (node (lf 11806492703664705503264) (lf 819738698689445912) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315693637) (lf 9298240000213807661152) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 765688907835981836) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1062940778772611108) (lf 1122313)) (node (lf 10773348927598900822020) (lf 1008911876090257472) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 62128917192783) (lf 963865989043896366) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175186156) (lf 111063492804644) (lf 16175186156) (lf 16175186156))) (node (node (lf 13892968591) (lf 3309941) (lf 891803990382477350) (lf 13892968591)) (node (lf 3288719377) (lf 6715317483540607893520) (lf 3288719377) (lf 3288719377)) (node (lf 15101272279) (lf 8043645202929371578414) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445145505848) (lf 105015306387506) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159251) (lf 878297595049787416) (lf 891813885987192880) (lf 12282159251)) (node (lf 66524279119897) (lf 7896134284241535614992) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 8855301948771138011194) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 1099000919121363032) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 878307492130979886) (lf 972878680487919672) (lf 121506840682637)) (node (lf 178125514752004) (lf 7896134288639582126104) (lf 178125514752004) (lf 178125514752004)) (node (lf 16577781927) (lf 909832137216704520) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 111060070252556) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 81368424153108) (lf 1138821)) (node (lf 1319063) (lf 117660831105076) (lf 13288210502) (lf 1319063)) (node (lf 14497136776) (lf 1080956280015552540) (lf 14497136776) (lf 14497136776)) (node (lf 16040943819) (lf 891789698409218060) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342651529) (lf 3227987) (lf 120952453464100) (lf 11342651529)) (node (lf 11342758024) (lf 981902379597906006) (lf 11342758024) (lf 11342758024)) (node (lf 14698569875) (lf 1080966176425508922) (lf 14698569875) (lf 14698569875)) (node (lf 16309182643) (lf 1099000915765919782) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662170760) (lf 3473791) (lf 93463857463338) (lf 87970662170760)) (node (lf 1089973376620322978) (lf 1134999474738790416) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626206978123) (lf 864791188308672564) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 14966997074) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462601) (lf 878297595318222876) (lf 115454224400432) (lf 101715094462601)) (node (lf 1531963) (lf 9298275985030361579536) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909216) (lf 8043744299713359953998) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969217) (lf 9127460872) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 81368424251412) (lf 2483101701)) (node (lf 4362346525) (lf 927841589735833654) (lf 120960775323736) (lf 4362346525)) (node (lf 129207314800843) (lf 1008892084880834588) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484325) (lf 14966489108) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 3318163) (lf 14496235556) (lf 13624500363)) (node (lf 3288686605) (lf 1080987068958376032) (lf 3288686605) (lf 3288686605)) (node (lf 134154915823764) (lf 1117010366607327318) (lf 134154915823764) (lf 134154915823764)) (node (lf 16980549861) (lf 105015708942384) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 89619861766160) (lf 118758665027626) (lf 14161436819)) (node (lf 11363716797751741415444) (lf 981863889644191760) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9224371956382669815962) (lf 1008923970718318644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 115455096930372) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1946378259) (lf 1116999920441557020) (lf 134148203872304) (lf 1946378259)) (node (lf 532543) (lf 1008898685709058072) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 9150566962934502342742) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 9395535884) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 909808493555908628) (lf 4764803079)) (node (lf 15100813457) (lf 1008908582051905594) (lf 129749620686916) (lf 15100813457)) (node (lf 61028197556295) (lf 9298122869240100470812) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 122607492284452) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 3309929) (lf 990910671452045348) (lf 5301739535)) (node (lf 91277957943850287122169870) (lf 6862873421732043227152) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571270) (lf 1080959575597154350) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 118753631862832) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 1008913528579162128) (lf 8707836073776157229098) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 8043618164838932889616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 8855301946572114755638) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 1099000917913403462) (lf 1056887) (lf 1056887))) (node (node (lf 51129237069837) (lf 123158389915744) (lf 1098976173398556722) (lf 51129237069837)) (node (lf 1153027620231119008) (lf 1008889885857579032) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 14965792804) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 9395634188) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188963496369373188) (lf 3162443) (lf 93463052107812) (lf 1188963496369373188)) (node (lf 10847144907794593103878) (lf 1116999922857476160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1513271053890756686) (lf 1135002774884286510) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1990771) (lf 14965932068) (lf 1990771) (lf 1990771))) (node (node (lf 44531361898509) (lf 3424633) (lf 7969822193439333613606) (lf 44531361898509)) (node (lf 62125695688721) (lf 8043483056850111528976) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101272279) (lf 9298023799943902789678) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283609) (lf 1099000916571226162) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429905047) (lf 878301993096364056) (lf 972878680487821360) (lf 14429905047)) (node (lf 106115288719529) (lf 9150512881256066826256) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 7896134310629814681664) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 666607514057605128) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084564) (lf 981891932828155950) (lf 7969939296925250109496) (lf 990879889489084564)) (node (lf 1630279) (lf 8043744270026546003992) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 1062954524547579912) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 9396092940) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 972858889278357524) (lf 1138823)) (node (lf 1269911) (lf 123158389325876) (lf 134153707094086) (lf 1269911)) (node (lf 58829979607051) (lf 6715398554930970476572) (lf 58829979607051) (lf 58829979607051)) (node (lf 15772246187) (lf 76972794044428) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3424599) (lf 11945787428) (lf 5033271307)) (node (lf 1400875) (lf 1080981571400237142) (lf 1400875) (lf 1400875)) (node (lf 14832836819) (lf 981890283158061120) (lf 14832836819) (lf 14832836819)) (node (lf 68727597867109) (lf 860288695306485802) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422724115) (lf 107215269134371) (lf 97867943788586) (lf 3422724115)) (node (lf 31339638579237) (lf 7084333429808762830864) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626072694811) (lf 1116994970222805044) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980598971) (lf 852063) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094446217) (lf 837759151358033948) (lf 129749620391984) (lf 101715094446217)) (node (lf 11585104751532957909034) (lf 8043483061248158040088) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942187) (lf 9298122896727891165262) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 134149546344456) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3178809) (lf 972858889278455828) (lf 4630618117)) (node (lf 6509830169) (lf 1008913531129298998) (lf 15838576744) (lf 6509830169)) (node (lf 15906611403) (lf 8855256896282189807644) (lf 15906611403) (lf 15906611403)) (node (lf 7584210991) (lf 1004411578487455764) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946296333) (lf 3473761) (lf 16375513124) (lf 1946296333)) (node (lf 7315218445) (lf 1135030264486920288) (lf 7315218445) (lf 7315218445)) (node (lf 48934106587207) (lf 1117012565630582874) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 1826864) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944596496389) (lf 878301992559493136) (lf 134151828045866) (lf 15944596496389)) (node (lf 65424633258023) (lf 1134986279256490000) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 1117012562409111604) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 120952655151172) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85232590957988797898440714) (lf 11275624500) (lf 1098997064119550000) (lf 85232590957988797898440714)) (node (lf 1581247) (lf 783709901536215064) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 9298167937122211463254) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 76972793561100) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 1098959680724140052) (lf 10134560903)) (node (lf 319523) (lf 1135009371618508858) (lf 118754235842640) (lf 319523)) (node (lf 131405532717255) (lf 9150593952646429409308) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722499121) (lf 778276) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956875) (lf 3375473) (lf 129749620686884) (lf 9731956875)) (node (lf 131403384971431) (lf 8043465042451602014224) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 8264961095818015064110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 129755190755376) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691192343) (lf 1116999919636250640) (lf 11945787440) (lf 3691192343)) (node (lf 35737953558581) (lf 9297996761853464100880) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 9150512902146787754038) (lf 15101304989) (lf 15101304989)) (node (lf 1007727) (lf 111057654505546) (lf 1007727) (lf 1007727))) (node (node (lf 10478164982626875818004) (lf 136352529449080) (lf 111063023042616) (lf 10478164982626875818004)) (node (lf 565315) (lf 7600878297068635340824) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 74773166424072) (lf 7449944167) (lf 7449944167)) (node (lf 3375385) (lf 76972793659404) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9731907719) (lf 3359055) (lf 972870983906312228) (lf 9731907719)) (node (lf 127005338443943) (lf 963883583041880142) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513271053890756624) (lf 113260972589108) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8255332435) (lf 122610042732580) (lf 8255332435) (lf 8255332435))) (node (node (lf 44533509398541) (lf 3187075) (lf 115459861659686) (lf 44533509398541)) (node (lf 62126769446929) (lf 9297861653864642740240) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843417) (lf 8265105211006091182126) (lf 1843417) (lf 1843417)) (node (lf 1153058410315284696) (lf 1004411580903374904) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 31338296188949) (lf 963859940656201752) (lf 1098979471933243440) (lf 31338296188949)) (node (lf 136901614297257) (lf 8855401004873196158992) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 9150512907644345892928) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 74771354386440) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 1080971124630487086) (lf 1062950674377801784) (lf 270363)) (node (lf 12027736546106338197510) (lf 9298140881439586730008) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098148) (lf 76972189581324) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3195173) (lf 1062926485121695756) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 8707836057283482812428) (lf 286725)) (node (lf 221199) (lf 100066497314868) (lf 14093533252) (lf 221199)) (node (lf 15503909063) (lf 9298239960631389061144) (lf 15503909063) (lf 15503909063)) (node (lf 7449960523) (lf 122604942131212) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731907717) (lf 3211601) (lf 101158828245028) (lf 9731907717)) (node (lf 6715398561535624495238) (lf 1080977171206242382) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12470404365078690807826) (lf 864791195288076342) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846332147) (lf 134148203995172) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 972868784883269670) (lf 82209907429036952849072136)) (node (lf 92487031319405306755432466) (lf 864783497096069136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711884953) (lf 9298140893534214635566) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410180837560) (lf 1099000916973879352) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 84628054252200188107210772) (lf 1080971123154092056) (lf 14496235568) (lf 84628054252200188107210772)) (node (lf 136901614182553) (lf 9150566924451595370512) (lf 136901614182553) (lf 136901614182553)) (node (lf 106390194929471084095537184) (lf 8855419045659984740416) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067569) (lf 9127198728) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3195187) (lf 765693303735009300) (lf 1597579)) (node (lf 1826967) (lf 136350381572148) (lf 134153975529546) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 8043564128240474112028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 860280997248581652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3227993) (lf 972878680487821348) (lf 10403029131)) (node (lf 129204361715851) (lf 1080983768276009050) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443400341) (lf 1008919577503727694) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250566708) (lf 122606955659306) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10403094675) (lf 92368640696336) (lf 101166478721066) (lf 10403094675)) (node (lf 64324987412501) (lf 8855220860888101011472) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 1135012667535654964) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 108858027065412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6789122479188201341064) (lf 981874339434151964) (lf 1098987168514752560) (lf 6789122479188201341064)) (node (lf 138001260109979) (lf 783718704340123672) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 8855446074954330406990) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 666609716033650700) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3473723) (lf 801722102901522452) (lf 10000343173)) (node (lf 10805813393) (lf 1135007172595253302) (lf 118753162035268) (lf 10805813393)) (node (lf 14765605004) (lf 8855301932278463594524) (lf 14765605004) (lf 14765605004)) (node (lf 16175194287) (lf 1099000914557960212) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 3260771) (lf 972886377069330468) (lf 86321394720901)) (node (lf 1351139265060618252) (lf 1135043456478969976) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 65426781003799) (lf 1117024660258488432) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130791) (lf 108858027065392) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931262867980292) (lf 864770297789153296) (lf 9002920928561263624234) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 8043600150440423374864) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567320846489067548) (lf 1117024657037197364) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9445872513900345131228) (lf 129749620613188) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 105564391891008) (lf 101167015591986) (lf 12550627475)) (node (lf 11806208975238511067168) (lf 8855220865286147522584) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7047258181) (lf 9150666044325327929434) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 8707610877302113878028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11140382756) (lf 11208417415)) (node (lf 1466531) (lf 981890282822516800) (lf 1062968266563846232) (lf 1466531)) (node (lf 1071978770998050958) (lf 95668786331694) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111225898279995991730552880) (lf 108864469516324) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892706443) (lf 3424627) (lf 8707628905994274553894) (lf 13892706443)) (node (lf 1071961176664227982) (lf 756690508969115664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769369) (lf 8855274920576303972398) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943288) (lf 1004403883919212594) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 92369916723224) (lf 1098976173398310960) (lf 10268893319)) (node (lf 66524279136281) (lf 8855301925681393827856) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810589) (lf 9150593966940080570422) (lf 1810589) (lf 1810589)) (node (lf 2105595) (lf 990910671653404760) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 819750800632234030) (lf 129754720993336) (lf 121506572230797)) (node (lf 1663171) (lf 8265006119719660945432) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 74773166587912) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 8707691942095406694412) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548871) (lf 3375405) (lf 765693303332306964) (lf 548871)) (node (lf 516111) (lf 107215269134388) (lf 15838576708) (lf 516111)) (node (lf 1769670) (lf 927833892684677148) (lf 1769670) (lf 1769670)) (node (lf 16846266603) (lf 105012756250636) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001391241) (lf 3342673) (lf 111055640854564) (lf 92919001391241)) (node (lf 101716168335497) (lf 1135020366734786638) (lf 101716168335497) (lf 101716168335497)) (node (lf 16309215443) (lf 1080963977402253366) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 14966636582) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 3383707) (lf 828755793683021866) (lf 720655664502898824)) (node (lf 133602945163411) (lf 1008898685172187152) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711884953) (lf 9150666020136072118318) (lf 16711884953) (lf 16711884953)) (node (lf 8389615675) (lf 13289119814) (lf 8389615675) (lf 8389615675))) (node (node (lf 84122774184073) (lf 1135014318682636312) (lf 16375513136) (lf 84122774184073)) (node (lf 1116994424628641944) (lf 9298167898639304491024) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1013431976714764448) (lf 9298167925027583557696) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034785) (lf 101164197019656) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3391797) (lf 801722100888240148) (lf 1089541)) (node (lf 1318945) (lf 837769597188259894) (lf 16375513168) (lf 1318945)) (node (lf 15772377291) (lf 9297942725255005323292) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091621) (lf 122605479002132) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624270987) (lf 3490139) (lf 13556596772) (lf 13624270987)) (node (lf 1053944578863022218) (lf 1080987063388209187) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482261) (lf 981902377785966678) (lf 16443482261) (lf 16443482261)) (node (lf 139104933028069) (lf 1099000916034355242) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 783715955024183312) (lf 108863060230186) (lf 14161207443)) (node (lf 64324987297813) (lf 837748699420852240) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 1117005965339246644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 122609103093828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7969822190145161576584) (lf 1080953531236483100) (lf 120952453726256) (lf 7969822190145161576584)) (node (lf 1126004372998013082) (lf 927833892416241688) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 9298239990318203011150) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 765688905285795852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 120956211920916) (lf 1006706695)) (node (lf 12953329817) (lf 927843788759089210) (lf 972892974139195460) (lf 12953329817)) (node (lf 15839494284) (lf 8043708243428550230044) (lf 15839494284) (lf 15839494284)) (node (lf 16040911023) (lf 12818186276) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3211625) (lf 129749620490276) (lf 702640716170477700)) (node (lf 26941189316623) (lf 6420151563962208682000) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 864786790262145070) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 115454224359472) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 963877532305375248) (lf 9002956957358282653738) (lf 86321931657349)) (node (lf 100617327796375) (lf 9297978747454954586128) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810651) (lf 7600923349557583544374) (lf 1810651) (lf 1810651)) (node (lf 1139548161054703836) (lf 134155384815684) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698373275) (lf 117660831776854) (lf 129754318340146) (lf 14698373275)) (node (lf 96718788228421268019740704) (lf 864774695634239512) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315693605) (lf 9298276029010826690656) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 8707628891700623392780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271623) (lf 3260743) (lf 93461709930532) (lf 13745036271623)) (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 1008901985317683246) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541484) (lf 111057050353700) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 91264834207782) (lf 7600842263877932630150)) (node (lf 7583703087) (lf 6862891436130552741904) (lf 7583703087) (lf 7583703087)) (node (lf 1777879) (lf 8265006131814288850990) (lf 1777879) (lf 1777879)) (node (lf 113643749955257345633878072) (lf 122607492431922) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642899) (lf 89620398637080) (lf 909828284765110320) (lf 14429642899)) (node (lf 66524816023577) (lf 8043708236831480463376) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 8855446063959214129210) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 129749620686943) (lf 2105535) (lf 2105535))) (node (node (lf 121506572181645) (lf 927837191689322542) (lf 7969903268128231079992) (lf 121506572181645)) (node (lf 1459221259480481796) (lf 8043708241229526974488) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 909801897895477256) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 9395896332) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 909808493555646484) (lf 1204357)) (node (lf 1319055) (lf 119857706909748) (lf 120959567364166) (lf 1319055)) (node (lf 14497136776) (lf 1116985077034582044) (lf 14497136776) (lf 14497136776)) (node (lf 16040943787) (lf 945860934504169484) (lf 16040943787) (lf 16040943787))) (node (node (lf 6198790635083801870468) (lf 3277139) (lf 6979715108) (lf 6198790635083801870468)) (node (lf 101166412513416) (lf 1008923975214694486) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410953375891) (lf 1116994973444538426) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 105014769352746) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662154376) (lf 3506559) (lf 972870983906361386) (lf 87970662154376)) (node (lf 1089971177395601554) (lf 783705503489703952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398212635) (lf 1080963973643681844) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 14967046232) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520954912905) (lf 107212853116956) (lf 118753161936944) (lf 88520954912905)) (node (lf 32439015923739) (lf 6420169582758764707864) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 8265105228598277226574) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 120955406614536) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 891794094777827348) (lf 4630585349)) (node (lf 6509830173) (lf 963870386754863158) (lf 129756868477016) (lf 6509830173)) (node (lf 120410416439435) (lf 1116978477548339228) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416036) (lf 105013293121556) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 14764703780) (lf 7453250302387237781643)) (node (lf 7315267627) (lf 1117015863829921888) (lf 7315267627) (lf 7315267627)) (node (lf 134155184259220) (lf 1135024765116842070) (lf 134155184259220) (lf 134155184259220)) (node (lf 1135043461982863588) (lf 122607894986800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 79169333919760) (lf 120957688315946) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1008885487811067920) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1080981565829988404) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 122609640030276) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959660571) (lf 1134996726765027356) (lf 1062964968028782640) (lf 3959660571)) (node (lf 516155) (lf 1080956279747117080) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 9298140915524447191126) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 76970377641996) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 990873288056537108) (lf 4764852231)) (node (lf 15101075617) (lf 1008913531397734458) (lf 134148204068932) (lf 15101075617)) (node (lf 43435743043599) (lf 8855419025868775440412) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 122607894986788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723147) (lf 3342697) (lf 118754235842596) (lf 5301723147)) (node (lf 91277957943850287122137102) (lf 7084234350616960499728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191327264458147414166) (lf 1116988373152989230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 120952655151152) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702645114753925252) (lf 1080953530431176720) (lf 9003001993354556440618) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 8264979093723850162192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 9150449851752004452406) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 945866978798223434) (lf 1056879) (lf 1056879))) (node (node (lf 51129505521685) (lf 131952670957680) (lf 1098976173398753330) (lf 51129505521685)) (node (lf 140750441922720) (lf 1080947480969248792) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443613413) (lf 1004379691844468744) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 76970377740300) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188963496839159814) (lf 3195211) (lf 909820588183601188) (lf 1188963496839159814)) (node (lf 10847144912192639614982) (lf 1135012670153392192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513262256791076880) (lf 100066832859188) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8255348851) (lf 115455096930340) (lf 8255348851) (lf 8255348851))) (node (node (lf 26939175854089) (lf 3449251) (lf 11140628518) (lf 26939175854089)) (node (lf 4362477585) (lf 8264843985735028801552) (lf 4362477585) (lf 4362477585)) (node (lf 123709622509721) (lf 8855364992568851546158) (lf 123709622509721) (lf 123709622509721)) (node (lf 141303956283577) (lf 12819300408) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1253401) (lf 837759151089598488) (lf 990893079265738800) (lf 1253401)) (node (lf 106115288719513) (lf 9298086833846011674640) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 8043708263219759530048) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 666607516205088776) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084556) (lf 1008901984982138926) (lf 8117540271112959230008) (lf 990879889489084556)) (node (lf 56630687948871) (lf 8855401009271242670104) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621357445551800420) (lf 1099000913752653832) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490079) (lf 129751768203276) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 990873288056274964) (lf 1204359)) (node (lf 1269903) (lf 131948911951907) (lf 118760812511306) (lf 1269903)) (node (lf 12175328519692063694914) (lf 6862972507520915324956) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224444023324234301610) (lf 1098983321835044876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033287691) (lf 3490135) (lf 97861903990820) (lf 5033287691)) (node (lf 3959808043) (lf 1117010368419266646) (lf 3959808043) (lf 3959808043)) (node (lf 16443449555) (lf 1008911880922333248) (lf 16443449555) (lf 16443449555)) (node (lf 68727597867061) (lf 105014769516586) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 734170311808974864) (lf 7453286339975785627690) (lf 5570207763)) (node (lf 31339638579221) (lf 7600842263873569800208) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961290) (lf 981890277923356724) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315739) (lf 1826920) (lf 16846315739) (lf 16846315739))) (node (node (lf 119307280490633) (lf 864780749122306076) (lf 134148203774000) (lf 119307280490633)) (node (lf 11585104751532957909018) (lf 8264843990133075312664) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876579) (lf 8265123242996786741326) (lf 876579) (lf 876579)) (node (lf 17249050817) (lf 990866690986868744) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 81370840170516) (lf 2483200005)) (node (lf 4362346513) (lf 1080963977066709046) (lf 16375513192) (lf 4362346513)) (node (lf 14832722061) (lf 9150404801462079504412) (lf 14832722061) (lf 14832722061)) (node (lf 7449731119) (lf 909808494965243924) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 118753161936932) (lf 9887580933094851559428)) (node (lf 3288637453) (lf 1117024659922944112) (lf 3288637453) (lf 3288637453)) (node (lf 65426915254355) (lf 1135026964140097626) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147479) (lf 4563918896) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 837759150552727568) (lf 972870983906525226) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 6863008529720864587792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 1135026961187029044) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 122610311200836) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 13087604788) (lf 1062970465587003440) (lf 10537361555)) (node (lf 1564859) (lf 7084333434206809341976) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 9150666042126304673878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 1062926485121433612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 1062930883168501780) (lf 11208302727)) (node (lf 352291) (lf 1135014320964337722) (lf 1062968266563715152) (lf 352291)) (node (lf 113813078204559) (lf 9298167905236374257692) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 1826852) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956871) (lf 3457393) (lf 134148204068900) (lf 9731956871)) (node (lf 131403384971407) (lf 8264825971336519286800) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777753) (lf 8855256906177794457646) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 129749620613168) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838675991) (lf 1134996725959720976) (lf 97861098684464) (lf 5838675991)) (node (lf 31339772813337) (lf 7600923328666862616592) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980386013) (lf 8043744286519220420662) (lf 16980386013) (lf 16980386013)) (node (lf 1007711) (lf 122610042732624) (lf 1007711) (lf 1007711))) (node (node (lf 10478164982626875817996) (lf 138549740724348) (lf 12348686392) (lf 10478164982626875817996)) (node (lf 581699) (lf 8264961083723387158552) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 122604673695752) (lf 7986815079) (lf 7986815079)) (node (lf 3408153) (lf 1098955282677366796) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001325703) (lf 3457359) (lf 990885382684229668) (lf 92919001325703)) (node (lf 100616656707719) (lf 981897979403911246) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 123156577386548) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 122610311200804) (lf 8255332403) (lf 8255332403))) (node (node (lf 44533509398537) (lf 3219847) (lf 120957419880486) (lf 44533509398537)) (node (lf 11216124835161333678096) (lf 783718703803252752) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711950553) (lf 8855401021365870575662) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410315284664) (lf 1004413779926663224) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759285257) (lf 963877532842246168) (lf 557104) (lf 31337759285257)) (node (lf 136901614297241) (lf 9150548910053085855760) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 8043744292016778559552) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 91268592222216) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 1116988376039227438) (lf 1098979471933636664) (lf 270359)) (node (lf 12027736550504384708614) (lf 8855446045267516456984) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 122604942032908) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 972854491232206860) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p37536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61c9d4c8bb0fc323dc3f053a782a206a29d2c22b0f011fce3f98210a74704ac093933725dd4e8602083f2a73f047c1f8539d8b5e1ada44fc8c1113d20de47b8836a7371c9469e529fa53e0c129ccc24d02294e5e0e181f0a72b1a8c1f988ed90ca23b29c9c11d07e14e4612483d6a71f093c1eb538d80c64e2414446298c5218bc2df470780be1c1a9c5c06b0bde102a9c4c0e901ca00b29c3c5b100420a229c2c3c10d9605a41aa53838ade1e5c2c3538189fa156c2c8537f87860384954537d836e07729bdc237118607743f7c85b0fdd4d961219364a6f31c741d5458b8ade162a9bbc6430c8216fa9bac3c102d20d429b9c8bb11eb23dc47a5371a6e22eb41b28baaa6e30dbc1b38c86a6df017c9b6c047012d0fc61ee8041028a4cac1f8535da6ba2ee29b5c3e909694da62bd86d1080e136a9b3c2510a1606aa9b2c56f0f2e161c9b1d2eb17d54d861f3861d0b7d0eb61df83aca6bf142c1288590a6bb328c1b18c90a6b74d44122821d03e94d669a99354a6af007c04b535580be0a2a9a9c5ed0bd21e02182c26106094d4612281a6a69f0bd4679534d8e3a0eb21eac79f07a94d2e46a87c5916a1f128d3d1a72356114c8da43af877e0eba9a4c3bf0e3a0eba9a3c1c303ed4d1630e80b5055d4d0e3c2869f0e690b9e1e182e6a6830ef412483d0a67f171c2fc533d85c64cee327864b0b7d346625e84ea8b2b1e9c2ca4bcf974602f45714bcd97b62f345e78d1506de34625e7c36306ce34925e6cbdb17b22f341b28bcea6731dc43b38704a66f05ac26c5335842608740d453338d1212ca432c8b510c94cc6109821d035d1f6645a87d8a65f099c0b3812d051616bc18b532d87ba076495f92dd2657219c3edc84d0fb54a3e2f7928ea6531ddc3b98771050a0d6411282e8a64f0ef43d592e0a64b1eac2c953238f3e1d32990c7ab263f095c1eb531d8c7a0eec17a80d305a94c6e0708112a6331e7c1eb43cd8f120ed412183cca62f18f43128664a62b1e2c1e553138ade1e4c2398588a623094c1eb43ef87ba17341f7530f87ca15f42bd840aa5f3095497c48258f564c3208bc8fd1049044608b821702214c362bb82570b294966071810e836306c42e985cf24b106c686185cb218906b60d6821503614c2e09a849a86830ee41a047bf8f7e217a974c3b525d14c2601b83eea5df0f9403280ed08153a4e1f2857d25de3a4a983c345251d4c160169293061e0d52981c57b02e64c0601681bf0459205e4878816a5ff22e497ec9050fd14a9e27392a68e331c6438b85bea5f7094c97cc0e102294bde30a86528513098c144528f84c64a3a1ecc3bd0f4a0de41ec52f5877a0f62979c3e504a6045403280e308154bc60dc8524a53315f4076929888cf0f94173846725df01ac20552ed8e3e124c29852eb90ae22fe46088bea5d3090c1e752e78092049c01652e58e2a06ec1cf52e38a061bf2970c25707b14b7e34a8135062d07ee0708253021907e60fc821303f54b76193811d028d4b6e2e4826ca5b3179402c83fea5af01cc96ac7fd0f7f23fc3df470780d61052381c7070ed21c0a969c79b0e8d4b4644d890f0fb90fae1ee83eaa59f1cbc35252cd825200b21f9c3dd07e54b2e12781aaa59309140d552c7819e07940f4822ca58b218446cc8ef11b11ede3db88eb0d494b0e36a817506a921d643a88fd10b94b060cb818f04594afe2e8804107e54af6349872506314aee08f8146a5731b540ba84d8a56f08dc10885870fe2243c45b52b5828e4ace40087d791b61f5a958c15f0d7e062c37692af8fc6230447c52ad8c8a19ba955c217042a0b9c3bc8356a553191c17352a78772057436083430dda20cc48788f0a54b1c6c29852a38152033a950c5770b2919ce339819902ad19ce093822d0322055a336c66d0ed619ca093c127024a08b294fc82511fa23a2403d29f100d4a6632884668ea30f0c32882e685cb0f0c172474f8e9e1d9c3a8528984ce4a22004c00900064a62406c57d08cd1eee3dd880c90e322d4438486991fa21d23d8c7b110d1001e00380010bc609d294fc8fd11994a764358876a53705ac11648978f6e225a467c009000217841fe47b38f66233a414c7b7105121ae3d9886aa533180c211480991fe2022170c3c305c14a5e47e8806a52b22f43e7c8e10f9d05ce0b7817300594a4e0b8816d00594a460b3816500590f5e1de83d6a51f01ac145528d8af210a4233528b84920f5a107c20f040e1c3c1d087371aaf2104487890097d70ed41e6408582520c5a03dc07b010a00b25f1cbe306d60d746484be399460d846434bdb97c62fac1b6836117b52fae5f18d5706be2faa5f1c36b06ba0da45f14fcf85820afc1598fcea1c3436484982c31f753f06870909b05863f027efc2c505823f7a8fec65f0cba47f2944c1290d160c5a943c215043a07da942c263004216c41465283842e087c0fb5281868a0e3293ec2630b5e0c341465277a4fa49da7f0cfe11f6a0c947fc527da4fa42f493fc31d23a11dbe3b7876703860eb293ec32106564272938d27114e6252417a89eca4e349c44fe82f112b149ee844832522b949e6094802d0b760c6293bd0a3238e0c948f45275a4ea197432c918aa4eb463432f923ca4e70da41b5898aa4e30bcc17e8930a4df1dbc3b6926d80c6019c116526b85e60bf459443ed87ba0fb2934c2430795) (ReplayFast.packedGroup 6 0x10a49968d3ca88b05a41ab544381224e62a20c4030b7d50fe02f8288a87b044ca1dc441101950e69e68588a86f057c0c554358496158c2c954338f4e4c7aa18c1c50a6550be10f810ea85b0954a15c4fd0b1d50a60dc853d0e1a1492a13c4290a654fe611b93f8a84b095c2c95423848a05440f954218196091ca0353db88524a6246ec70f1d2618f414f88dd102e21049ed82d4841f1c3c39b820f1202205c16a53c984964f22a0fc429283b073c3928532a83750642a78d3ca83308dc29f81b90e1a1cdc48488bf109a161c29284e3083634e4a0bc40108c9505627e858ca827100423494118ef2136aa07c2552789503611b8588a81708d4a04c79517d5501e0718112a80b188422654038fa2215aa00c0e105c94ffe40a8854a7fb1e5c5f553fb8c6a1ad43a353f9a6264fde97f81dea7eb34bc9f9c63325594fc607093d2a7df1e5c9f58beaa7db06b40b4838aa7d74bac2c453e981aa11629f3c0e325194f960db81de8d4f23b435348e590b223929f1c2550b254f8697e87dea7bf095448a53d7a7ae162a9eec7e310ad4f6e10383a0a7b316249ebc8bf11c54f5643e87caa7a7191c17253d18ca20b929e7c89710c523f669e841b11f94f3639b93cb91d622e29e4c5610b254cbe322928d265e20329e3c14b03554f1627e92a0a787071469e53c184924bd29dfc05b00ba08b29dec14d00591fd600887f4a777093c97a53b9842223229dbc1050cca1f4c47253b58c8a11a29d3c0cf2747007404b53958ba24e529c6c8db0b414e06122935d8a0a4e9a9acc0c500594cf620084daa65f34f420d932d8e1a23f2992c0d5020d4c5e3228670a62b422c2e8909aa6131e24982c53f0b0d4bc646f8664a5c3191c17152dd826a1a5418c52db91d61cea967c3c32745119e1e18466a58f012496352b787824c12958c56f256d4aae1e1933ca54f098c9ac527989ca4ac2934c26327193a4e3c393168b97172c967491986ce4a9a48bc26724f124562bb938092274dc49ae49118aee4c92487c169265d24361da9314920b15ec749490387ba4c2247fc041265923f62b892f091ef086495548ef8f4e4b82470c25b25b5230602092dc916b1b1c97143cf876a0f3a16ac3bb05a9109e1f084268b1315bc2c443fb87be0fea1ffc3df07fd0d0e1dc834284ef097413b427384ba09ca13ac25d04e90b5e1dd82d688470f84211433f87720cfa1cec3b707390b661dd82d884db096c136430984c20c22183c261060d22be1da926887970ed41e543c9876a0f221e3c3b5078d216e02083ec89130f8c24443fd87be0ff2242c3e30909121e1f184868a4315c429045258ae2149222cc57508b1147e2b8851e8fe3216c3f8485990b62162425c85b109520ee42d883a8fa7216c3e94211918208423f6c8c10fd922064608880909b230445747d191821f423f1c8c10fc5208e4268822900b213440247c9909a1f223e3c84d0f8d20ae426882a802322d4008488d916a223246fc8e111bd21fe470887e9037238440d481591c22052341c8f70d0520c647b8830913b23dc44e48eb920a240a456c9051159210e4828842905f24144174811920a2042462c90f11891ee648787b89157243c455489b921e226a43ec90f10f9210648788409067243c41948db91b623aa459c8db116522a646d88a8837b23bc0de48b191de22c2444c8ef111121e64778878914b23fc452488791fe221a41fc8ff107d1fe647e87f88f5f23f43d7489191fa22423b2c9150ec9239e48c8764919724443b248c9922e1d92463c9130ec9231648687648d07239c34145a1918e16823fcc8c50b411fde46585a08feb23242d042118fee08423f8c7f904211f963fa82108f731fc410841bd8fca06f2008c7b900211ed63da80108f5f1ebc00847e9846e15bc2c488b9120a1fa40db81dd12061c3c39a88b7121e2104193839f876e0e7a1d0c3b70741148e2b88522899715cc26544c98ae61322266c5730999116e2ba845a88430f84210442587c2109220fc3e1083d122e1f1848a8b0f15bc2c345838ade160a2c2c56f0b094e0e1219382a6f30efc9bc52a58af24a922cac5770b290f561de83d4a6ab098c9aa53378af64cda9b0c26526c14d361df934ca60f17bc983531384824c4a974c79725d14c6e129931aa6171a5498552bf87ba4afa95ec26725794b961db92e4a5b30f7c96c52ed8af24bb2954c3c325510b8e1e182e285d30f0c174446b8afa11aa154c26505510ab613282ac85570994155452d8af214b221dc3e708750216133808488cb15f423244638afa118a234c57d08d10d4e1e0835286af0f041ab435987820d621d8c3bf07610eae1df83aa87530efc1d4428b84c60a2a146c26305190abe13282ae8627099c189431784ce0c5a24dc3e909350a1e131828689bb15ec26e44db8af6136a26cc57b09b10d461e0835086ab0f041aa528b877e4a2a18dc26706350c5613383148633099c18c42b184ca0ac2205c3e5081513562bd84d489af15ec26b43d3877a0f4a1e8c3bd07a116462bb8590a51b191494645358af214d2298c5790a6114be2bc852e8a6715e4299458f8aee163a2c6c5770b19164e2bb8592a7170f949c5538586fe4e129a2c26526894ece1249318a57315ec95c52df84ce4b7a961c3c125854d7e2bb855926bd4ec6023935702ad4ebe3238670a75b04540318288a757)) (q (ReplayFast.packedGroup 6 0x3ec202802d008e3e5a69cc24b295d34766a38d1d167634e4697844b048e2f645148a27019649640fc81f72833011c03e94e49a73112c1238bd928d211b4a158d429a3b2f64225946908e652546a14bd98ace112a47ec047277e00b2334d3bf012d14869e585868897112c6a18d39285a19a2225d4191a9634e461b8bd91a4a08d422580b927fa215c3f685211a8e1e6c319874d29661c749f28d1c8a432f646928c370cd2112c06180c9017250646a587971a7208d4a34846d1a5e038ca2a95010a7634f421493f5101a1daca0d444ba832352c69c8c3717b2349411a93fd10ae21342908d470f3618cc3a6844b29661c2438d88fc8a4334e461b946908da34bc290853b2a111486a34846d1a5e2f646928c37046a4ff442b87ed109a34e49b284df088e106c2148d3d03720774290813908fe12caa0ccd3929ba30daa0ac21f022934e62b28d38a65f18744064d39986e2f6469282351a9652e442888eb10ae1fb4426878b0a6e15646a1936509be14dc2a78d3d03721c340ee87350a4604e434c847f096919a669c932f167650546a3879b0c661d343b98668a82b51a42398d430f3a50529fac71b284d4cbe69c8b3b28d2157c6a184731a8e4cb63cd93f49a73352c59d932f1a72350c9968d470f4e5052996d32f1a72350c61b8bd91a4a08d4a5c88570fda2134a3484711a5e506405c932d0a7a34f49cdc42909fa163c2c682130ece14ca996c235265a077c9f281b929324e6c68e5419a8d211c4697932f186e506429e95099a7a52fe2148446a8334cbc61b80bd1fe54cbea838d39986e2f6469282352972215c42688bf076a51a42b7847308de14fc9c18d471a5e4cbc322932d01a2118c2008d39098234f42a794dc898321340dc870d042213042914bd9aa1230dc5ec94bf28324c646a5550d880a1192a0dca29144e14eca598d3d08820724232840500595066a748d470c4a5374221918c97b352fca3495092636335ca748d4704a60ef461b8a29144e11b4697857d01c64964049809100fa021c5ec8d4b07aa0e3c2b28447085210ac2168d3d252600b4156853b045a071c68e829f226d2f66a8494e91a8e51a4129846d1a5e4964071809117b21e4c98d8cd70c7a30dc29f941b0c4a3fcc85b9419057234f4107941f1a39506e3c48253186e51a42368d2f01c649640488bd90c4a506aa84cc3716765424a868d4aaa1354246a387a92a174fd46a182572a154fd6a34846f27e95436a848d47046651a4a85821704ae093c6a18bd908de1e2429f8d2f0c8a4cbc23488ab080222dc69c84e30b0d542ea8494cf1a8d5426a348473297d51a6a349509048e4614a858d2519060bac17c8cd71a8e0384954811504f20a3c0478bcd23bd542e8c294692a12091ca7483d107ae351c3b582ef1906335c07094dfa9be4bea9f7c24327dd5426a349509230a4c6469282eb05f2335ca7d8d46aa13352c61b94692a124614914853f1a864c849f18d250f4e0be46a35509a30a5424221922d0c4a19b46a355099fde0afc85855078ab2350aa82c6332965540e2218592915b22b445c550197d6077ca7fc7ed10ad53f606a8104a8d32ceca348d2505ee4612a7dc64729f31e6c33854f7a8ee0fcaa7ac0d5276d53c60368412a8d32ceca788d470f5251a48c254f38d5a4ddaa78cb3b05f64612a77c21707ad53b644d88b70b1553ae141830b005953a63d49310a9cf03040639302a9cb06fc0e0802ca9c709bc14c54e1838e08b2a6fc28f05cd52660d981b929314c661299318a9bb14fc8c454db838a07da9a4c1c3269153660df814d03e94ea62c593a90319532631e80d3116e22f440b87cf11be4c74a648104a9af1da43b8874ca9ab0a7c88854d38d9a1e02347c68f0f01534612494cf8f520f5aa66c63f05a9532e1249346a80b02e4a0254c9857a1992a63c5f9298b1ecc3fe54c390ae530645f858aa97f4c846a154bd891a14c43b884d8a78714dc29c93c303ed52ee069863d276d52e63c58beaa96f14fc3c48588a96b1e7c9c754b38a6e14ec3a6871b1a7952c60db870f074152be3d38592a95b184c15554ab819651327e6c2bf1f994a6e2bd929aa9531e2ca5054a78c421112a52c7a90ce1528e3d393c8a9432fac39b949f91d62142a4ec14f029200b29f9c79b27e5526e946842901d6039c2978495005952662998d3ca86b1e74a1a54978ac25256125942aa9271c6ca48c1c5284d4f5e9eb8664a91f162ca46d3a90315522e3b3876b0a6614c49a2849527120b92a44c0cd02aa07ca9e6c793279a4c4aa2ac1b9036e34f468e871b28a9521e20d8458a90b09bc14a53df8f3a4f7aa41c2e105ce192c157548187ea104aa3fc6330cd950962af879d284951f68c9909128f71754a3cc04307d609b4a3bc80510cd51d694a858aa8e70f2c9ee818aa8e34a4c1ab546f8f3a157ca0a546d8a7e4fe2a35c7250a6951a617693af19ad519e127838125e9519604992faa7f308dc23982fb017a4c4c9fc88bd040e1f3c082546382c61332a30c47305fa4fbaa2fc16906a94fa631d93e8a8bb3ee47e682b31fb1516e17880d317d6500c0825459854a0b82a2bc7eb0fc2061aa2ac429039e14caa29d2fd0fe5514639b944f8fde242aa26c0930221512e0718114a89306ec38a83a08a3f137c20d84291a7a1c3428f873508fe1a642b384b0a88f06ec292532d8836) (q (ReplayFast.packedGroup 6 0x36a43ab943528fe203c9568d7129262e1c126935927662da29accb5b0f260be41218beb27fa213c59488410ca24a649729345169a4b3613c82e89ae325744ad856b25992ade956943528fe36a4407856b0eae2ae455b8d71259b1c740e1934d0e9a1d3c345876b08d22034201842b2a5535c6a1a8da9265e2e34a4a943528fe36a440794931b8a35c40dd932f26b22e32956d32f286a51fc6d4880f2926039c07580ed2a5e0bbc31e92ad2a8a11cc55c9547043e15ac96652ad843e03442b5895b12ba2e1c9568b5b259b4b349a652ad853e1c540dd92ad05a94cbea1a947f1b52203c2b58abf15824cbc10f821701ce03ac94181f5019a4ef2997d47f286a36a44078b910ad61d5c22794931b8e2b0455f856b018a033499792992a7a10ac2028403005a06fca2a934d0e9e0c44a95c6b50b7d4cbea1a8dcb0482343c6d682ed269235cc9fe8d9104920f5499183750e2e093418a95369b5350846d44dad855a192499747578eae36a6a1a947f2956203e4078dcb172211bc6d6480f901e11cc2388da8901f2e342368b748eaf51fca1a93b3284254ac2b594930eae54f4a9d952f05de203caa38b69171a2e1ca9a8b5a901f54f4407553baa7a50d46c88dcb1722371c12082f72a7554f632880ed08d154eea1a8dcb1a1e4ff46b9880fa6924a0c40a80b508c91d5ea1a94930c4202e422080c5253220549a4880f1b221d5c5c8480faa5e551c1778b69101e2d6aa95d53b286a51fc316949327661884a9e95410556551c6c882f72a561d5aaa3c4731ae237140dd9358aa8b2adc2398abeaa5702e4aa1475785ee08fca9584731a1e35cc0698756aa8742247ea82b922214b3610b928303ea033496655418ad64d2440a80b5018a111aa9ed3b316d22e44935953ca8d3058ca345449853e5122a9ec56b2a7a54fe062842d088d54f65948815269253545ad553b8ad60f94a2a865101da4a6451481c3269a0b9c220842d04ca07e4094827b02aa00b2a9cd50b24ed54de6878d731ad20a7c181911caa670e84a998beaaa6b090c9fec29f0e2a06ec9fe83a12a67210c428553181522052a97cd0b08e62ca2513ca2707e554b60498114aa5736346e58d0b101e35c240ac6130559203e31e829f058e203c40a881710aa0b541009408aa53090c9fe54478e2a511aa49c55529251d5e14f82c7101e205440b885505aa1d5c5f5552783864d329accd711a161c549ac52f1836e1c5429d83a125e2077aa20c5650e3610a49fa93fb0a5a111410f84930c5a5104232552581aa08cc2379523a96e4a5694a8104aa43052c0a9802caa3f011406740f7891a1362079c1b7076e08cc07b81db01e603e43f287eb8fc2061207bc7eb0fce1f843dc80f7030954762eb86b6aa37014c13b54998ca25262a8cc2e1044a0d62a8bc1dd040a0612a8ac13f04620772a89c70d0e6d515ea2b81e2aa231164a87c87f11794b9618192e4aa1704a4189550982ea136aa4ac4732929541e2c39505a7961cd2a71c83b11cd083e14f820ea8731e24a1c54dda7120b9aa59c3e907ce14baa57c30322b9526607682e6a92b11c4a2a8da8a6b30a7c98e92ada55a0e820b3c567043a059c0b2942329124d62a34c6c30681515694c93451451514621881cd0a6550ee00f8156a8571564a15542788524f329f0d3e103b5506e0b186c3277150663f681dca7a301b408353cd8ece1dac29993c3843e2032996d44f03bd4bc63f68848a55b210c40c4e93836e1c3ca2881de9a971f843f24d478c4a0bec239878926264f3445e875d25e1350e1778e929a7b153c2994d39817a077a692c54f283d335e02480ce8fd314fc3f44c83843e14ca61bc22506ad2f6618a831302624bb259dc48d257128a607693d0944f17e428fc7b310bd112e03694e2849b289c6a3824d1a861e9c28f8b3b04aa164c29b8a28849b289c6a3824d28fe352a126c51f1676093461b82471452032c9e1424d8896352c1268a271a8e1e6ca82444b8a7e0936514851f1676093410b8a271a8e53a4692844b1a720bac66b8c83255209e41c68bd89a73147c59d824d042e289c6a394e91a4a112c08882eb19ae320c9548279051e2f34697cfe3057e428a514c51f1676289c6a394e91a4a112c51482eb19ae320c07092a9022a09e4147808f17b32f34336844323c928a628f8b3b144e351ca748d250896044c07082eb19ad289e2258a2705f23492513c51f167651a4129932107ae350c3b5846d1a5e038c4068113088249d228fca270a3e351ca688a28944f147c6a38bd91a961e6c513950b1a492f6661b8d391452147c6a38bd9042e51a422580fd0f524c846a1853f08de3fcc69792ad0c8a50ea69cc51f1a8e34e410b8d3d1a5e19144068a290f5210f43374d3da8d211bca834d398a3e351c5ecd4cf14533494513c2f70895147e17d844b8a3e112c1238bd91452289c0658d1d83f24a0c0fb9419021d147e2258bd91a3a34e46a18b3b0a3e4cb46a5451f9676112c69e82170492147c6924d3da8d2112c5ec8d1d1a72350c59d846f1a5e28a4513941b019a0314a138d250a3e087c07593bd03e9147ea34844b17b2347469c8d4304824ff442888eb10ae213445f878908de34bc322928d101a34f429c851f2705509e22594d11a39506e68e946908962f6469c8d4308de34bc3228a29144e07e494181f727863fcc23481bf0382) (ReplayFast.packedGroup 6 0x1f6446d848909164aec0a286a30d4a139435f815f0e1a14f40dc82310f0a1bb493c88f900a6213410887af013e14926f1c3bf0782542a6edc3bf0786576a3bbc05300e90ac61df83c12a160ac2302c6df0d450ac630283bf07820f0c1898315004616d41588e27056638b2302c6052b520efc1e083c3065e0c4c18a80230b6a1a2c1588ead05663b82302c301077e0f04302950b1dda0cbc71b460586363ccc1f18e0f003e178c12e83bf07820f0c189950b062a008c71b86750b6a00fc15888e11d3e1fec3fc86050c163d142208f2a803f37ec7398e8d2b7e376c00f87771bf60acc76e8dfb056637ec72785c91d1a378c470880310ca0fcc7604e038bc201542fb807308e20ff23bbc7772baa376c6fd8e8d0576007e00f8e9a8eef18846fd87771d19380632c85f69beb17846f54df180e64d2c2fb4ddb9bf63a346ed95bf1be238041598e029be33a34adf8dfb057e0ae474b4ded8dca17e26f5c65f0bed376e7408dfb1c9e172474683c1078639b46ed805f2bc20a342d695d91bd63a7418e94f69bd737ec72785c91d1a3b746f194f69bb73a047368e8d2b7e37ec72785c92b860fcc42e88691d0637ac6ed82bb1bea11046f68df10146182c22984229d07219c4028e8d2b7e3a046fd8e4f0b92570caeb88e11d4a378c15d8f209d0337ec739c0431cdb57c46fd4e4f9d1a3b646fd82b32b7e3aaa6fdcdfb2bf100262298009253a233a6fdce611d1a393c6fd8e810cb6170c1e083c300be0a342ed85f71ccf235443283ea9bf7578c74695c31d02399c74185e11bf6398422085c71cda39cc2298e4f119e197c3d888cd0bed37eeaf18dfb007a3982afec2ed05ee33c2afdc5e10bed578eaf18e60abd34a7421155e39d1a57a474083f310be1eccaf155f99d1a570c20955f785ea0bf45df55f19d8257c474655f5823e0512af9c6890b7d57c615995bf1d3d57be195826cabdb00dc1f987bf00e53a7615995bf1d3957ae01b886710be1f1c3d9807506ce4cfaad3d5a711a956fe1df83c107860aacadf82a8abd357a42e485c71cc157a67a085d51d01579e0af95372bcb4abc0c355e3ab86399c2f08e4f0bee197c739559dab3a31daaeec0432bba09b2aefc05500e93c6e36f824c9e1f12b43824ef78b6a1ada6f1cf091cb6577c18e80432b863c6c7878ef707e6575c6f195e1851e5662aefc01f1d620accad88e9aabbb1ff43d995a09e9701540bf8074803f0efc1e083c3062a0c4c2d7801f05193bb61df83c11e9656ac77655db81520ac23bbc777077e1dfc1e083c32bb216b430f828d003a0aa2aecc3bf07860b0415d82ab1d2d575e01a85e100aa0f041de886710be1f1c40287b300ea01cc47085f70bf205dc18e82fb0db20e3475a53b785f64edaaeac3bf0786574e30e80b505615746a6285f6ab9f182c21154c1a98220e2ae6c11f0cf21222ae2c5c5064e5712a63c5c9298e2382ae5c4e509ce2dea5bfcb7f15c6138c5c655c98aea036c10855c795a60d9456b52b3823a0c8c95955c58cf656e2008c0111005570e1e083c32b8317bc035828cab7f16b400e828cab7b17841fd55bb8146182c21255b98dba1a8a18dc3bf078204d434a831aab6f36441b38d54ab6b2da41768cf2ab670efc1e195a4ab630efc1e194acab5f348c1788cd4ab5b023c5eb55ab8d160c52ad4c04329ef53dc47055a790ca0fcaad2c0a905514ace0a292b311c1568e2f0805507fd567e01f959eab43178499f559f828a1f5c400826cab3b2ea41b18c7aab370d9463d559987820f0c02f8286aaaf1394aab5597876e1c3c46255959066213aac9c26504c60b8aac8c49909b91a3e349868eab1f1c3c39b558d8f4e4f8aac5c6ad0d6a4ceaac4c2550b29561e10b880cab0b188433753d18cb64f4420a55058a721c343c482372a0a52daa88c24101aa54442c555838196091c0fb5581849e0f42abfc0350ba60cacabec07525aa09b2abdc053006e01d43df83ecaaf3141420c54818d7e057c11e81870fba226ca4084ccaaef073c3928530aaeb1e643588700aa0f1e24a83557381ba037c01655718aba1e8cab3556f84a224563ce8914a807500c1e7556d836e1c3c1cf491184ae2442ab5c6d306b155a63c485390b11559e1258590aacb0954950526f8ed649bc17354fd848211bca7e55638d86058c1a1556184a6557e1c1954eaabb0b9ca41876b2515556e14f94b0aab314fc0ef555782be1afc26555559086232aaa9c5d507e555469e5873aaa9f1e9497a554d9fba20ec46152e78152099497353f7846e06e429d93f70b0d4bc611b92f0aa6b0d9ca9a4fdd86ce057436083429f7b3ef416282c3212d3ef67ee82c11f7942a68548fd305823eca854c2c50586421a7f3cfe7057e42a2804d0dd23820afc804554b8d7e54dc47c88bf113e162c0ff84caa1c305d41165007a1c2401c16282c11fb5401e8dd82bf200d5526312873aaa8f05d426e548f847a523aaa2c539174955063869438aa7708f40c555378d7e1ba2a9ac15d292954be099812f045954ae0fb934703820abaa4ac78f047a139ca4754938ace52240fb81f5018a4ef29fec23b0f160da41e548ef87820dd4477535d877e070c1165359838a10be2178532a65f1d9c33852ad9b4611bc5c34da9848a059c9ae44c9843e0fd422f84c908fe14ba6b8c7930c4a2ade38685390e6d1d5e9978ab708e6)))) (q (q (ReplayFast.packedGroup 6 0x2ec1ff82bf1d6637921ffce092c4a375a05dc1790086171c77e84ad1c4a0fcc788885f0f6617dc42e8e19023e096c6ed83df00aa57b43d782fb0176381a0bccddb1bfe395c77e8f110b8e1fd401c83f310be1ecc2fc85f70f1a219c3e3885d11221ec470c811f1bb6137c34c8e8f0ada37546078dd900aa3a74aef83ff2bda18ec0bc817b098654dc06a88f111f61fc4462851d0cfa122a607c1390aee086c111857d051e12a473a8e7f03e60764607846d182538666ed849f1c323b3473c4ed3aa6e226c4784ecd857e3b4a701c32904d9376e6ed8ecd1c053aceb128eb29c07010477e85c707e6217c3d98867100a02e47478f110bf217dc36c878d2c5e58a472f83291c063be4b128de4ac5f09b472f4ecd895a389402085c707e6217c3d98f111d9a17dab16c7f90bfe587ab15c78f27ed58a677583231cbd589e0e880ceab8b008c00b80cea53f047433d929f2b8958963b6821b051e0d141eb838a9e9700cc7a54f3398061dd43b682230af215f43a683af0c220c64011843a9c9315ec2be8e488a2f15ec2be851684c3045c13087f9060e17fc79954c58b9237aca62826cac47126c25a4f118bc2178c77ecefd1e21588602083f310ba045c08e83051fba0fc2b06c03f02893cfe43088d90c4d3bf62bd857d27163a3a745c57b0afa3bf49c58e8a9ddb0674abc4e91851e4d52717d2970f7900160028e5e90e702a415640058fea38340028e251bb63c7c2e482270eda15ec10d877b0afa103c20c83e527163a0c03085b30bb638bc1ac8873033a3c2c02183d7071a390636c8a269c5f01243ba82230252115c01680a9075d376e2568e2490e73be418e8eea90131f1c43940059c4a1fd478f88091c5e384c36c84a708863cdc79f84411e5e1444b0685c90bf2233446b8869112220141368003000a3bb421248099c5e39047128f1f0b92129c113877b2c1a3cdc7488ddb06ae3bec9448eef0d02048c19c8305104e20a4404880104ee00041364ddb895a093479d962102ee06746f480351bb558862bb857b1a6b2f4c69a8bd497a713842738bd29c8315f42bd938b1c4a12b42074e2f9c3e3c7a712cf1f1c4a388c2e48e3b00860fcc42f87b31c8238bc6f5c5c91bd5587e2bc857d015610ea9eece83081d3b3632d86591d993c3e78786fe9d330da471ec1871b934f741e54c639b92318a3face3d18063a6472582b51ca51fbe3f788e68a3f147c99f448189021fd26e4cdc90a76373274cc2bf1c7a300c15c8e98ac3b06740ab561b8a0a103a71ece3d057e3af2b03c12902ad38f6b0e86992c0e38f405c8f1f0efa1db43bd961b09561bf4338822b0aee086c2be8113101e39d2b02c4532c095876b038e3d095e3a22b0dc6dd2c3312ac73e56178c260aba724ce49271639aab0ac2430f2e0f3c97593829c7b38ec01e8f1f0b8e0fcc42f87b31c4a39042fb865f1c5d38962bd857d0bc61784712938b1c79584eb0986df0dba3c12b09cf6d0dca3c1ab08c87507e5583e3ee889b099951d623780d5048251d4083560d8af615f42f185e10a2f3a449c58f288a2b145c28a93b89eab0fd42074e958af615f474a938b1ea9582e30986369c2f144470b560982520c62b03c0b9088d581602c85e507f9580e26f84b4ac034dcc37655ff82be08f427187892756161aafcc603112a225c43c8863084a000c1f755f180c24c3a3dbc7b710c5578e28284b0980715e42be84c5816a187421d445782521156345831881b31314261845708aa4ee206bc0d701b21eba5fed49f0e652fe62bd857926152e765ce8c0317f214fc5fe4c038a7614f460154cd81b65332452c8a510bd57863be876d0cd5555638a955525c9576e0489578abb3090c3cb870d0a722434aebd49f0e69380e43387c71c06577aaeac6550c6d34d62728d34a6170fa498554f5865e09b26f1c5f71bc601ca701c85f0f66219c3e3885d0f6217847018e9d00aa17dc039863b05f608e4a7a55678f121cea2b1c79d0ac6559aa50c78b0e1a5282abec24f070a4bd2ab6c263052555169b986e8973b2e74aa28b9eaa8f1e8438254f786f60d5aa17c51f0bed4aee2e38deca53b084ca174f41ab962dfa799c395055d3cae02c82749e13210c1cf4eed8b3a122a774c34507593b8636e84e89dbb1c6c2964ead855a16b41444eab838a14d2752c5e300a609d274ec5e100aa0ff274dc345062d3a5e05980b5075d3a3636a95469d07102c03084189d034f3c1f94e339cb6027c7848ee928f60c8c7194e738baa39b6021826c9ccf0f2c727c7f70dd138b6a5c87b9109d389e11a95009c3f1754ad44e1782461a042454dfbab9223226fcc8651ba5378e17a82749ba717546a6c04307e51fde42c88fa8d47399c99f4677860e20ac3fb43b3822e0c1218dc51109150ac61f987bf00e9027e72d8301013e17542e98eec813f378c1d98d4d013e37ec70f409f8766378c1588d4d1bf20c6c70b811f1ba6010c197867904da027c40188010fb2236c0a281470d4608c433b4d4d9a9a389c6fd8ee1056656cc7564e27865e51e26a6c3bf0782353418a4ddb80a655f26a6ce2d0b6a376c1598e268cef1a6418d8301077e0f041de836706de35340db84b70a6e077c3f38841073e55b433b86a4813f0cbc04f4e3780a657b26fdc3bf078256aa1d9c2b11e81027e1368679023e0f8c00f825d07661fec40188011122) (ReplayFast.packedGroup 6 0x5a62b6dd6db2dbf0be41778c68adbb073c1d856db99420bac63856d980d60a22b6bc6f907251efe3df8078acfb019cb3e56d589ce2b82b69d0d9056e41f2b68c50507195b3e84182b51f7d5a8e07296a2ad9b104cb65c4ef2715201e2f18ea5100e17da7d7c2c3056e3ebaacac79104765652aa2c2f72a1f35ec2378d8a9447433c15b9078943f057c0ae8d608f6b35042738bd68cff1a7caa2858a82370d6c3b586391446348c1268a1f1a8234b4a3383750ade09043c780d517ae345ca88858b02360ee40ae86c1117622dc41b87b9118a3f74b2781210c1219fa08dc24d1a8234b43c7824108de046a0dec2f71b1635ec6c8824101aa11bc3c7811b88b6543c2c540a18d3e1e1406a857504721ba447c88f10fc622041089597118a061c0c5845902360284386813f028201bc0de87b4ad932c441768c70ad8f2b841768bc6ad8b2ce41768cd4ad87348c17b8b38ad83362c1758d08ad7f348c1758cd4ad7b2d2cb5bc23d2d6d5aee1768d0f19be33545e396bb1a1157f6afe8b6705d62c9ab5dc2412d6f139c360815d0f1e5adab42d68516215ae62a7848d09615ade2c588bb2d671f8441b88f52d655ad65968ad1166e09340ae86c12a6a1e4c273823d0b1622ec3f0883711ea061c7ee86ed1c5f00cc71756b3ac9e061c19386e8ad63196c925505b98425a4c6755059a0b64162b57c4e72c55497e181964ea0bf497432d925ea0b7197c32e905ea0b3416c32d9058922b245458a56ad8f0a1a7c3744fbb81fa3eeab55c6c102ba4ee2aefc05f00ba0d62aaec78f047a139c2c552d98f8e577a438c05b2ab9202e405887125b159f61a5828aa19b59f432e90cca987090ca61567dacfa4372866c65b219956567ee95950795512e12a85a50b464be4a254f7d80663df2474c0d711d15aa647888fb106621641a181ff079519fe33f85e5073619dab53c0e327315a9611292912d4702a417056a1827e5a7e9d5858aad3b061c10281daad37049c0ab410d844a0432b4cd38325d622baa61c797298622ba9a5d34b00e55a5e12992f4ad2b178c5135693827e5202b48c5a50b464beca25d44b0ca55a3e2b28746a8af08c4a2b568d8ed61de49715673ace642e2b00d6010b155a2e13c8356a9ef09e4a7b56898d821bb2b43c6c129c55a1617b8ca0a6e74dcc2c5568381c20b82ad6c8bd0cc3237c330408fab5a0dac1b48b91011e3012ad6c24d16720dbcad656819b26364434f8d22acff1a7c1b591e8acfb197c867567b85f20bbc6795679998e0be46514e2f80a63a947178072acef19ec9ca567582be523ab39c5a50b8242c432f90bb2cd60adc83980a9055a0b2c16e9067000e42aab38c5030831001e2f185f7119a235494b8865000e0fcab37c03d285f50bc1f9566d8bc617dab35cfb5058642eab34c5a50b4659a2766c11d1d99378e01b965900a62174433885f252e1f1c3d98de2acd30b74144801d0559599e05882acaccb0bec5834467a5de119a513c5c7144d579e27295e6a75308f49d4554b89c2552ab29c773265d53ae13394eaa9770bd4a5d54c985f6532295bc5bb256d577636696528c0b17143024e018b863802aa0c5392a814ace01f92b2aa2311bca8850098b8e57727decfbd201155263c39548aab308dcaac4167842a059aa2dc23f28b54a9eacc92a6acc70bb4494497f846e25fa94ac24125294ad629d92b49d6f138475b4e03807e380a9d0c5c727414a7e193929ea577178c95d5661807a0fcaae4c3bb2b9149be074926ea913159ca4453fb8aca4feaa30c24128c124663c78918acbf1ea497a506182e24182a7bc16929ed56463669590a6b3155c9ac54b9846a52e2a5bc237296d4fd62aa93f4a923155ca4848af8f2e22baab8c4ff2ae1597607193b4acb7084c10f8112a2670acc89949c785d6271ab2cc5c71205595e2e883f2acab520c15456538b7a16ec0b9802d0812136ab28c42d01ce1192a84c6d52a1159262a99648ac9f1b041a0564d81520294172564b8b12543c22d5649891a591e0e28530ac8b092c2c751d7843a08540f951d58c2a10ea032c0650459418613f835687ff04741ff505d8bc609d2823d04706460cbc8ea5047a0ba0c948235049a0c2475c1979048a0c30c941919060ac8715f4071822cac8308ec0c3497f8a76161a4bec97d12fe16fa778c4e11de158fe2888e170a8a22c444a563d847208f45c64c41ac7a14ec623846d188158f66bb846d1b0d58ee1818332ac7319242df539b8a964e6a94ac2f501a611cc94a9312aa0308dc3cb9500a8170be4a05563781aa11c431d845aac6b095c3d58590ac6702a415756318ed61dcc3a3562f8f321bf2abec7a52af9589612a8112a56b06e495a54f196da11b45be54ed848211bcab452b5846e077a7aac36506c63002778c78f2a6d3b3633d83049d6f1e3c11e94ed2aad3ace19783271ca90c6e08f831a9d3b047c08e8ef09cff047419183f09c330ddc0d54ddb8af615e4607c689093519f61fa8414817702ec7aa8efc8a3b1a2c35b43ff807e4ad413640bb81763c2a0bcc3f529e102ee6ed851d017638646ed85c71e22010408f83f310ce217c3ed88050f66380c2fc817907fd14767128005098712bc22743ff82860db40a34179895237fc0ec8e7e8177376c0bc80bb1c160afc75b40bb82f2010c6ed85c71d1e1be42568e2507e6219c402826d0646)) (q (ReplayFast.packedGroup 6 0xdbc1b18d68a5a30d6c1b3829304f23552930c7890c6a364a926d2d10315194e17c86532cca5b6c070865120b601b40c685d70ed61de40488bad2d4e327cb78924d0f261bfc37e84f906b6137cb3a8c9aa49b327c0488bad1946139c6518091175a32642eb86210c72327cb78823d2b5a5b3445b887d249a103c036863907ea116c930820b0dbe5252926c06d194602445d68c9f0bae17042778c9b02be52541b686df21a256a492654e7848e539c08955ad847a56b2329c2f90ca55d7626f975b8ab21632a2cd2dd2712512ea2c802c8ca7512c0c685d70ed61de432985090df9194e329818d0bae0becb8786352eb6197c5b58b310d3e48fabadcb6b16621a7c9175503857e3ffa329d44b031a16942d1876b2a06194c07096a6aea304e425b56a7ac4a110c9f1550384aa1dac07195030225512e82d806d031a175c3b5877905f20becb5395fd16ca19443c98b5f08da5d44b8786ff06fa1bf41ad83871682137ca258ad6aea30bec17c8b652bfa19445af806d0c725d4404a8ad6aea311b4afe82fb05f208f427395352d9a2d0445b827910fa0a4c1ad94950416057c22d8b6107ea13bca8456a78126416aa25c15d291d416eb53966528965d4482d96a72cca03840c685d72732045420c824709be5d64b75c6352dd55d663b5877906b65bbc37f9678aeaf550465d575185f25d42baac21d06b15d4e0ae964eaea35a9cb32944b20b65a9cb328651031a5bc464f86511932038431c8111022a104c20c80b9045e091c1fa84df2d9a303445b88b910fa4bf422d82070c6a556465253e5846e4f92ba7c63517255d365a582f71aa95d2eb658418a7d71e5c9f588aeae9336445f48d8b0f1e5ce29f0c13f27c15d1e35f84ccae8b23ac4795739847a5302b66c7930b155b068249020a7c308c49f08186ad4f416c3289693ace60a529c6d38d0d4959ceb668418a9cf16ac2d494e6a9833f7427394c0a0b75b6cafe85a50b46194ca2580e305360a541ad96a722561064209811509be10142008247051a0df482d96c12d7e59cc1758d0f18565a4c67f56739b22360cb498c46a0b70bbc17c967b19de416c667512ba2560bbc17c8bbea2572fa41758bc6831b59cc160818d2256024c14a82b32e7259cc0c6912b01260acc16085a5022221cc89d574180aa5cf69a595faae6f032494943a3874608b2b92d48f02b205740af8d5109e2136aad6c7932b5a162a6a5cd4b030d372611d813f1b920622b7dd29306aa51ce098822ca5b74b6c42852af88da54d2925c79728e544aeb39912b2e4947f6273878f03164abc374514582ea0d5a895c18d2ce616942d1876b23fa519cba0924b05820acc895865310e65b1c8ac84510b825cdc8a5885f0f66221c2fe95fb08ea4514273840d22a944ae3b594670b825cf4147827905ba44ac8ac97372282219c42f8043100a1ecc13696fb0bf9492e2d1829b052a0dd4925828d05ba5d0e16082b322755d06b3982c12e7749d4916524b8ed6004c00e9391019d47f6b9d818d249657f4b3982b3058247f4b9e573f8ee61dac3a6573d85961704b99d733220547f604a85c1051e0b7489591592e6e4504433885f008620143d9826d0bfa0dac36c91fcae7757f4b3982c105665cec0c6524babfa59cc0c6973d05f60be404a8ad7058219445af85c10ed6492c0218dd310ce2014136973f2d46547c9e48b6508da48b2b9fc28f04f247c41af8b40ae7b57f415982c12e770a54b9cc2dd2275492e925865f24a95cde6e991409e5717947955669842a136aa11c567284506360c6972f2cd15cd60dc932d2a2559a60c697212cd259cab98c4df083159a6b6d865105960acc160913b2cd2440cb9885c12e67483c003923cae6348b4b78c2f92de15cbe3b59310ae431daca0741e183c207f40f147ef8ade1fbcaac418dace65c84b924189831a07fc0c4572d9f7a197c8015517846614fca5b9723117622e407c87e125fa545ab95c20503b95ca63b59390ae4f5c7c640572585820afc7fb5721acca1dac1e997212ce555264808732a79714fca5b93cb2a915c8e29f94b725fe078ab90d6650ed60f5c9c88213042a085cb9096650ed60f5c12793912e46320460a8bb7058204fc8285723ae3a5c7c16082fb20a204fc56657218efe1df49638049004619cab8fc2fb16015c7617d8ae68fd31e243f4571ba7164bbc17057199b9630142718dbe9a5b34b459c846f1a815c5eb8382fb2df95c562b3844cae2702d42245711add25c3e17c82fb16d15c3605a843aae171e44a3957099a1e0bb45c85707ae0e5c24568836115a55c261b3836d16595c1e5a6824d06be2b8ab82cb1305f6331ab81c4ef08315c065db96ff998e0db464056fdadf2093468b836717ad5be6b7c96fb86da0d845f056f99ad20d7c60256f796225bd658496f388da2c3aafed5fd05f20bec1778b1ca3e747ccb7996bea3e70be417791f2ade747f4175836b1a1d47f65f4836d1b2147ceb3d8bbf06da333a8f8d1fd23e6196c8f856f1993211b464f56ef976e0dbc65056ed80ce0a2ab75cca119823054b708cc8ad9f2edc6508363191d3ebe7d796cea8e708eca3948cf919e0fca83ad07521855ba65c882f71b215b9e96e8358ad932edc66384e519655a16b6482fb05de2bfab32d68505f25992b72d0cf05863ee283ac2b720e95b8e248802c8e8f15543a356e18a7e) (q (ReplayFast.packedGroup 6 0x1dacbae80a12d0a523c0f096c502ee5a140f096fd2e125bac2eb85a70b4a1ed440f8b271696057448c956325164ecc18a8b590556449248cc4e7047a188409f81872d7a5d3a40fc23d05da03fc66f815d0d8218d48fe869f1a211ed60bb96fd20e25c220f0d44b28b23cacbb1835f09ce5adc930865f00da521448c40a1aeba5c940bb808f078a06342eb85c10ca2322c0508d2d1a825c9c68b948f02ba5bf412687b5292a046c036829a8143322c328975d2e4a023c0c685d70c42207c5c58da71aca08e42ba80d519820ee40ae835f291e372c5578c5b014204fc05e80ff030a1f743ef86350f724bf46e681b903c21e1434f96bd1b8614dcaf384df096212346dc4aaf8d820ee43b5863925164ecc6b78dcd06061c3c3c294e32c9d0286bae8c8b103e35940c685d7011e5c94660948f1b961b041af815d07722e2c3288da701aa08e45598aaf0ed618e462d813f0c6a37343c2869f0142579c26f8db921424b8e10a83d6a14315d431c877909b603dc1fa8dc326f6116a40fc18d0bae1dac3bc92e3103d31462378ca8903f063404797252eba194464582cb02ee1dacb7e881f2722203c5c88c61027e545c31a8dd0903f08f41e285d70b821e3c2738c5105fe2d2c40f882102ba1b0494b88650c6a2e4c34f86e923fa0fac478925710663a947ee4c51a722139c11e8621187a03fc2378d5b18a2057409f8635030a5af46d74c3d89ce1e3cb5b93a91879322e32882cb2eba5c94047818d0bae322ca4790a12b460bec59b55a382ee0becb8b8b3308da5ad2aa4c06d0529428604786510ed642841eb4b3f8ed618e494593b316ae2e3c38795970d3e5522105c23d0f261dac31c84e72d6e082c2c5928b276622e459f8b4f11d61a7c3878732a75308f42c588b925fa04fcb4f93a9040a03e40ed50a1831a175c0478c8b291e5d74b928177045e092485082fb2e2e2dc45c68b490aea1e34ad19725031a175c047948f171a5d745a486c1042a084c3b986390ef2137cae584d925be12345c19555075a2d5aaaac3b92aa9568e0ae8af7027e18840c396bd0c6a2e3a9bdc88303721fc2850c08f04920854117818d0bae322ca47975d2e4a05dc31082fb2e2e4284407846d0c6a139c5a18af316ee057409f96bd030d42863c981770c721de41058afb169a04fc0ae969f09be2dfc26c848d170e14ec0dc8809a6f61622105c7932d6e139c5768b430b1656b409f88b711725a7c9d4887d25fa082c102815f08b6076c018880899175c94b93975d02ee023c0c685d70ed61de464590a125e9322ebae9725011e06342eb876b0ef208bc12495a32e3a1bfc37e84f9027e0d6c26f96c12eb21e4c236858b11761f840c3815d02be322abaed725011e1dacbae96852edf0dd41e9576385de0bec58b575d831a175c04797632e4a1944bae822f04260924bb495a32edb5c9c3b98639162233046638ca9182a02f43c784e708de04fc9fb858b2a2232ec45c841b0a665dae97e853703c15da61ba976784f20a4aad1c08f2e4a06342eb86210b825c14b8f96c12eb211b431a95a2aec71dac3bc83790dfd568e3c982492e3a04fc117863906da139c2c595ad275222ec45b806d0fc221f4a4081870416116cad187b110ba240c17d8b150d3e4842baec08f0ed60f5abacc2fb16115b0617d8b0ead2308f411c8b0ea1a34bfc2c350a1a5c60e3a84fc78f198d41260499690a08f411c32f90492d82428486f5047a08e434480c8327213d5c96b97808eae17138c65a480980aa568c4048072a4bf5c2c1768cdf24be339ab85cb4b16b2497e0ae925ead7b1a7c3c287df0fc623ac47c96bb8e661d6c374512597260a7c181869f224941c6b6296eb02ee5aecb5e411b82362ce27e4cb8505da34127d9d0711f660acc7e45071857e0ad483856eb97165a9e1768d08aac72be41768c2aa9cf018423250a1864e0cbc850548f8ed61de41c186fea8b30bbc17d8b28a8970bbc17d8b189e570bec1778b249017202c795526182ba1e34a9a953b0cbe416e3f188f92d11194e1dc86c329c6558a047d05b0ca6023cb32926125a302445db5261811e5b6cb3280e1031a1dacb53818d0bae1dac3bc92e324c2023cb32905b00fa05dcb6d80e10ca601b40c685d70efe59e4bac8cc109ce512c0af8cb329ce5baa930d05b011e5994b6d80e10ca606343b596a70bae1dac3bc92e31b1608f40bb806d2cf25bbc9308d8302be1afc8fe86352d014986273817709de0e4c8f1408f8ca6416c0498095011e287e57082f717d1023e82d80932bfa1944329806d031a175c3b58779011e1bfc1be86fd09f20d6c26f840d0a12287c93082f724962e2a930cb671b1655149309724811f416c049865300da1dac3bc96e925a20bdc04794592eb6137c27a970b02be2df2a2cc2f7012657f4046808300da16ac2d4948f02b205740af8b4b16fa09e41ac84ef09b204d4a2c548f85ee2e2ca25c4e72e154b46329905b01265ba4036876b291e4f24623975d01262d9cafe86511af64b44041806d0b461dac27e91e3051e5d8c6aa944b2ecb102c2075763847203542ba83b902ba062c3ee87b90372361cbb0c54b0b19512e04680830b5616a43b5877902ea4ae41ac92a1026a4b7410b944aaebf084c298548f96ce57f432896e925a218e43bc8d8b2a8a139c3c7948f037a05640af83f51b0659d627784daab53) (ReplayFast.packedGroup 6 0x1e3c33a82f905f62b5c4a18b5f1662251c11e84e708da428445d88b7113a23d443e974f07ee2d8220ec41d071d249e43e97a4883b191c1ad83f9176e1944323835b07f232a4b93970515125d3c58884e70f1e599462897f5224a32cc45d8c150d7e23d49d986e90d3e5ff21fcc6472e4e5c143c78a890cea194431c82fb2eb2322c493892b08da08f427390a1117622dc44e88f510fa5d3c58583f78d7e057c75b9771099a54dca4a969f023e1ef41fb83f90d4200cc44880d70ff21ebc245841d08b12a26c0197950c8e1944047876b3016603c99d980d1512604417d8a4106ce261ac08c93d06ce2482544c6470ca22a22c06cac105f62572544d80d148225644c38a892faa2892c06c2fb127a2534490980d1271603e132826305c2085cc08981325ea0d6cc075813b026255c17b8a70b0270be417d8944b0232afc17d895ab01f603c5438957144228fcbea8984b01f0bec49a894b1276247cc06c46d2d6d602e32387792ed2546499d9809b01229cc17b8958b0130be417d8948b007191c04798032ee64cecb97980793b20be44e458058a6e12dac01c08f0c8e6014c0186472cca1dac132826305c2085c1c792f4b00b191c3bc951930074cecc00c92d05f62762a8cc26504c6099ca8c57ffae3a3052bfeccc905f62c52bfdc1150222089406484d9092255cabfcc23507955fde27d9336afeb0904237858aafe70dacb4c572b83721ee233bc13f0ced06d637485c5036919de11883cb10a6215c3f087ed2e5506d6360815d07761e1411888330f7223147ee964f036a19dabf8c1dd289f513c9a157ef82ba1b049bd57ed86d20932bf5c56b0c6658c2bf4d68f26ed5f9e1aa835302e20a22b33c30d0756599c1d657e583960ab2b47c6ad0ee61dacb4757e38f1204fc29f97b2afc3089408a4d1d8196159c68e57df844a044ab47c6332d1d4bde3b9848d1d1a14b42f3842925ed5f76310866c9c9f0dbc9fe869f1c9d5f6e265880a88971e3c22557d984260f5abebc63326455f5623796b6afa31e14be857d381261062be8c2372f615f3e2849564af9b038cbe5c0cb02255f2624984290a59416e273823d02ba1e34b5b813f0cbe416c0c355e583725794a8957c78fce210497257c5896212e408884912f8701240ab57c18c1a18dabdfc56703f15ef623f97518d325d42bddc26304ce0d4abdcc61710e55ede3b9876b2f6b15943a5527982be5204b4f806d0cbe49e2bd9c2310b0e22ec45c87e125fa5caeb958186af6314fc34f96bdad7a161a2c2c23d027e07741028584af5f024c14d57ad86ea5a5abd5c4012eb95ea61b396b72ec558e63269638af4f14dc3a557a59016116abd1c8f911e22204419845b10160d0a34ac1750d2a3a32bd0c56127c55e7e2499646a6034a4498052f981264be2bcec4ed2f2d38f611d8e3c899723d426586992a6d5e6e3b5979989fa5d6abcbc27902ea4ae434ac69506b15a860ae823d06be5a8271ec13f1c795e5632895acaf2709e41ac9683061a58cabc8c48f09b11bbe27d86eeaf1f0fa41f284d4af1b1aac2df578b82ee0e320f0d73903c25a22bc4c3e909655e1e2b484b6af0b099c1f486950b7d5e0e3b587792f03140c382577f89f21c12bbec5370e75112eb9c844b2a695dee1fa975c89971b0c0b187730ef2227441b84caaef30c341d657778d2a12dabbac69509695dce13282632d055d3e277974eaee308f485088bb113a1f8427386bf02be1334a4a818707f200cc039475582e6136a265c4cb28d211fc18086968ddf123c99b46eb8dde1d54375575d89de123c26a574f891e4ae2b69c2512da533861bd828c9447338451157258aaa14cab8fcc7305da2c4ab69c50b0b295b1e0b584f301ed5af645d88b911ea23ac374875b26855aee05682aca29731d41758ca499c30b048a5470b8e165b4a66ccd0d1a263364b5b8ce0ad271c340dc87352bcb513c0ee514ba2960acc86755ad81265a4aa47d48f18dd568e1268ccf2acf0dbc48655638ace113a290c5212b1d554647a88eb2a971a7cb5d54e3974e0bac5d6548f85d6327aa42cc7305d6328a8aac36d06de31ea385c2b30582455233bc70b04e219da96dc78527fa1a7c96d53ada87e4eb27e7c413083213bc9794faf9f9e3eba9d5c40d05354ea656782eb15ad4deeaf286e8a63f0d6c1ba86e90d822b4a930c13f2e4544961b6878f09ce4ea2850c4e70f1e162a2c2d3ab0b0941c6318866ca093412457f82eb160d412617b82ed18d140860ba8358811f023c3368631011d406658082ed18cd3e9e63a82ed16292ace11887850a7e139c050c5212acd023e04780a10ed64e3a0c6cc5116210286047972f01422acc5eb808f031a175c3b9876b2d8e19445db948f2ed23014b7c931f17e22b845ff824108de18d43c78621180e1a7caa08fa717f62e842b396472c9211fcaa58bf69f570bbc5d34c8b85f62b32559c08f19162acc129904895670bec177818d0bae023c645948f0ed6519c0508ae3159e194498f8ad10ed62b6456f846d27222b2c559863515c93e9e29f9551296d322e04793212e4a322a717d6a32905322e047876b19164e44b8e4c8bad0a1944050808f031a0becb8f96c12eb22b34236957d2e0a18d458a8ab38d3e4f2a48cc7b5103f197c81082bf1f551ed67d382bf20310286047932101410786717969e81435c94047818d0bae))))) (q (q (q (ReplayFast.packedGroup 6 0x35c047933b12aa082c17d8939124a04fc015801b02ae009c067881f03c1082e3b593c883c3006c17d89390056009c49280cf02ae04fc3da414181ae191cb60876b27924c9cb93835b04ae1e3417d971d046204fc0a08b0b2bce1a7c48a41418ed613d498640d78c8e192c3bc8a8901ae03840f08283180a1e3c0a08be9176e024c44f811502222f841098215048e02e41b2820b17424fdcb4c8bfb0a6e4bb2141c1e101ae038454486470c961dcc3bc814105063644b3c8093125656a408a81110426091c05c8c61115e215c3f692b51b8e124c976843f0a691d2615b9072850705040f080d71512191c3b9877d0ed60a0c049807d010e5bbc1c988f7254e5a0c07085bd0b76192c3bf87730efa1de43a48d2f0216030cb19802d062254bc35686968e9303842de85bb0ee61d24a41802d0622071c1d648f78b7a1de495b80c301c2044c7d982dd11ed1d26323808f2f82030c34ad0a91fcd0a0e0a080d71512192c3bc8283113e0e3414d42838282078406b80e1151216f43238779072632046508695191e045408888f70192030c14192b68cc31dcc3b5874908861d2a0f0c14103c21de43258a8901ae191cb3c892b071a5ebcb3c45198a9e14c2225c6250f2652dc9e588bd0dbe19820f0c0d70a3207844a1838d05f25ebc5d641e18a321e4c17c80d701c22a242bf86470ca208f4273894303c2197c23696f11a9e024c1b39689022a23e41098247117e161c29b92ed188107864a18519179a035c165865101e20be428c894303c203842258a888b0b154cbcf444b812608f485088b925fa139c3c9838d0896345408d8d592a5a091c68a823d187604fc2c2969f0a6e057c6a886ad09de5f1208dc8b911d622ec47a811a83c308f485088bb11ea139c3c98c99190e4dc4957815d03c1250e28c80d70ed65a5ca32838e8a330be406b8a890c961de428c972f12562eb228cc0d71512192c3bc85191257024c44fc0e1022a044410a97928a330504273879305f2035c54485bd0b7615fc32896f118f60db428c887f981a20861238d1c8a3308f409f969f02be5d3c64d41418ed64c4406b411b8c4a552a06bc6470ed6035c08d814107a65ba20a0c11b01ae191c3b5814115c20bdc1e98be88417137c270979117ed0506105811b1512191c28c974d06ce05045b396c30d2b0d9c273823d0f1e107442988ae8a33035c1fb43f996960d9c09f887f2fdd0fde3b583d28417046c06b8a890c8e082c57082f7176e5da45f4420b8afe191c11e820b2cca09e4b61836d0d29082e32386510ed64bd4bb4821304925db208dc0d7151215fc32386510ed61de417d811b2e1e5c1440792f52ed208545718b4d0afe09344a184df2f222dfa08dc2fb05f2035c3b5811b07a62b5a08dc11b05f60be406b86470ca2082cb328b5f168211b4225420b8236191cb8b811b04162a2208dc2fb05f2046c645976915ad046e17d82f91512194431c811b07ee0db4598411b8c8e5da4b93836d07f1035e544857f0ade191c328876b06b624ac06b811b2dd2203c5c88d69180a0574126939118c204fc07995171ae637440dec3d704264d3434597b6823724ac08d838c82831e3c2bf86470ca20b2c31c82f7048255145f497492142139c45d97db0379046e3c780d712560d6c544864705960f1408d8ae116962ce417f823d09ce1b040ae88210f8a107445d85870a6e14645be887f2fde3bc48fe814111f201cc44f8055099921fe34c869f2f6e2e4a28cc4ef091e12c4259869902725fba20ec15d0d825aca08dc41d0f1e035c495835b151215bc32386510c721de4120811b17c22fc41dc86c108de03544a384df09c22fdcbae848f07ea136422d964b02b20874441887f0a6e1fc43b292ed0a322fea4a3c0d508de1e3c31c87792fea22ec45b84cb10fa2fdcbbd845a823709041ad857f0c8e194408d8d2d08de03fc6ad86c102ba47f434c869f2f6e36ba08dc4e704820f143c7835b0afe191c32886390ef2428445d88f5128e1b04b5b96890dd2171408d49478482428445b887d117623d46ad8d1701aa30f422d93b307ea35ac34f8ef12eba358206bc92b06b62a242bf86470ca20b2c3b5877905f6035cb87880f15c62d34b5a894309be2d145bf49438f265a849c88afa81af1e4c17d82f912560d6c5448651059618e45a18ad71682250c5af8947047a139c0ae92af08da4284a60969f00a622ec45b8033106e132c43e80732c9e202c22d87bd023a035a5a1c79305f624ac20e835b151219443b5877904162b642368b4309be138456d8b45891e4b8c26c4b4395a60d6c3b58b4315b6132c45d858b045e0f5a5a1cad30d82194456c8ad106b60b2c31c84bb16864c7c34c869f2f6e2b925a1c8f9117e162c10081ff2f45082e3c982fb0c8e19443b584e718a2082c32f846d29e22d0c599815f2d12416c4788af310664a2cb27830316a5082e273823d0f260bec2bf865105965ad485096b711762d1447a86bf0dda196c1054c518ef2123c27784d90ed64b8a495c41d0c8e5da4b88841d15125da413c835b0c8e194431c83f7143e1a5632396c30f1e08f4273869516ce22bcb4c88530a6e1f8444e88f52e9e2df40af95572a6e5ef40c3469589ce08f43c7857f0c8e194431c877905ee06f4aa283f52142449445d8c4711ea1a546c1815f1d6e54dcb4f847f0d325a0409c978687ef) (ReplayFast.packedGroup 6 0x1dac98882ed07761dac31c96c515f22e4cb42836d04924a2c97a8b5906ea1c3c92f9687169506d612b876b262206d2141c1cf0505250e29d81b9256123de2a79576899714fc3c7962b0586544a0dac2ed01e6035c3b584cb128e1914273878f047a15bc176808f0c7223dc59e9019126a24e45998933126e14fc9bb80db0b0e19d445d88b711ea2104aad8b2f124e2cb436081b52d11249e3b5877906ea0c3497a821506a923de273878f047a1dac09f97b12f66257c4b085370a764ddc5c497d925d9132e273878f047a2e4cb62836d2f61095e06b84cb01e6342412b808f13f2190c32089f7124d132e12b93b301ae132c0798c2b011e265432186411326249a265c25701e6035c47b84cb06da0d9c66644cb9512035c079825711ee4c642654927ad1e16fa265c6430c8a1904273878f011e18e44a18b1713c627946688ccd08de5fd42df80d52e7222ec45b84cb124d250e32284e70f1e1dcc09f97b30a6e14ec495968f26ee27bc4a1892e9513035c079825711ee139c3c7823d19aa5bf466f813f2fde27d634c97b691ef4c6447b492b87d20f9c29689f491ef1dac47b892b128f0d6c1e9492b8ed65dbc495494388de4492495c4e70f1e406409f97b30a6e1dccbeb48f789ce1dacb428b2719aa0dd405e912525ea58ac23782131f924fd467b489fa95630ba225c56707ef032c22342578ed64c4412b835b07ed095e07980d7011e1dac31c844b04ae227c47b9391185123de273878f047a1dcc3b588f7126224bc58b8ae916324ddc20e928b0b0a211458d92e5164523de322876b272223da48ac15d0d8208f434f96b701fe47f247bcc1d18465f5460d489f9a1230ac6888cdf0ade08f43c784e725160ee43608ce70e1e5b143dac41d118d095e225808f0f6a095a40fc53f21a255623dac23103a21dfc3be876b0ef21ed459289f713f2343466e8cd3017a4ddc3c2869f0d82057409f8c6f26f6579c26f8cfd091e136420c821d042a08940b7806d011a4bd4339818509665dac3ef47b589ce1ed459597d1162d1ed632287b519f611bc66c47b589ce1e3c32282310c725f4429f8ccd13c62794668858726ee11bc06a88bb09965ce4405964a8897112c3b593910ed65dbc604444b811e08c412b844b13ee27e46868cd326ee1e1434f813f2bce5d3c67e444b8462139c3b5976f0f1e4064bd88c7484af342468884e72fa25b1208dc24906ea4bd2079c0d701e6046c9ef80d704ae19548f980d704ae0bbc17c844b184203cc12382f905de27b44f58d1c8897035c12b82ef05f233bc679844b19b6416c667444b85f20bbc06b825719e633bc66782f905de1e34273823d0caa04fcbd985370a7633b497b927919d5095e08d80d7263203ca08dc0d701e61dac08d93112cf5046e06b876b01e6503c08d420b8c2e0aaa08dc08f0caa5f0406b80f305de0be408d8cef19ea1954b6d809305de0be431284e7047a1e3408880b90196308429f962b1d2633b4671854f283e498c2368ce88283024cbfd411bae5e03ce32a95fd28b203cc9908f2a81e70bec17780f3125e24c4047811b08da2c7cb1c86ad2f6d046e32a95fd2d0a1dacbd4976f289503ce273823d05f60bbc59580f302360db4bb1411b8f1a0bec177877302822ba4a488b232ec614e408d858682831e34bd8976281e70bbc17d8b2b0caa57f43b58639163e03cc236835b08964bd41248ae881e70bbc17d8b2b09ce08f43c68b1f08da5b3408d976281af191c06b80f30282082c5f48bff05ee2b8497c8bb68417050407980d705f20bec5d68be725f22b5a0a0c20b0f6a4f7c3da820b0282035cbb98647156a095a3dac14101e6035c323979b1b160bdc5c5420baf36050407980d70c8e023c6e58ab5156237346c5878526760ed417b836f04762e2c66083cb109e038432386511b4e15d43c2864b0c721de40498115113e084c6b286c1118a1c341418dc28283050410593df04165dcc17c80f301ae29bc0a08257ab165eda105c2fb05f203cc06b81e18ed65e645b2414185f203cc06b876b02820784bd08c9f048e0384a9641e181e60be417d814101ae082c5b2414185f203cc06b808f0ed60504bb9940f0c8e5f043bc8d8d14de327c6c7878d2676189462282311b1e3634690836d027e1a7c82895e723ce49046c0838d095a5e5a0a0c08f0c8e5f0417d82f901e6035c3bc970f2cca6024c098b6516d61e3499d862515e208c45b58b3106da04fc34f91e72bce0e34bce8b6081e71dac0a080f301ae503ca328bb48283191c0a080f301ae4c845ff414181e6035c17d932115bd03ce06b864701e605049908dca82831dac0a0940f01ae03cc661946502830bec07980d726422e32079c0d7028203cc10586470ca2369c2ba81bd1aca5da466041bd8ed6350412492f506b6057455740f38ed64c44079814101ae4c843238d4081e7050406b81e12ed2095ca12836d0c8e1944047876b156a316c5588da71716359499d813f0aea057407981bd1add095e0f0814101ae4c8404786472ed20db43b58779156a316c5588dcd1aca4cec118813f0f0a1a7cbf795e709be2d146dc41e18282035c323932119810506b9782fb01ae05040f0932112a50506b94864702825da4b8b80d726421e3417d876b0ef22d2459b8af7046204fc12b84df168a572a141c54f25d9095ebf786990d3e5edc5c741e185f6)) (q (ReplayFast.packedGroup 6 0x3082105c1e101ae1dac105940f046233bc686836f2ace214c42788311082023c4fb89f926ee08c4669813f0d3e23cc19a8d0305660a0ca588ce48417078406b808f0ee6139c105914b140a33d4501937706de5a6429b853b0126341c336811109261104296420b89ce1e3c118808f0a7e161c45c88c325fa23ac42c84cb2ace33b44f589ed26ee0a0c2a7820b19c644dc9f282bd2b1d078604781e10b0a0bb4177891f12422b849bb968f0b0a078417682ef15c2035c1648ae529a22b2c247943315bd123e0f0858505da2b8c3c282ef15c2191456c8575011e247c4909377159a0eec06b82c90c721de411b871115aa249c5688ad32e0e5f4436084df09c22b6c141848f09b22b740ac81b90e1a37ea388c53f2ab61ed442482c30fda4f922c2c0d703c20b2456782fb178e1614a198bc48b0b023c4b5896d159e0bec5e3937705925a3c5e5858529a22e5a2c2c645178211bc06a896b12da4ddc3b98639017a52dc45b88b910fa4bf422c92b52ab2106c5e181b3092614d2164d3a905da0bdc5df41e181ae03cc16481e104e25c7cb8486450b0a0eec1768b7501b61c4440994a315f5204e4778b4d02ba4c9c126835b0aea08c409f88251222137c2a58187170e1f96b9587dc8e230b2406b81e104e2161417680f32e121c44a688afa8e230b2406b81e104e216141768b9501e65c241768b8d0a7e023c3c4963d12b625749bb864516ea036c2ba83bb2e3e1c4433686210f6a2d6c4938283169a4ab40ae81b92a2623ac3f947b5aab61c4e6ab958e8e23023c1768b8d2c7a256c4ae9377296e22dc420955b16b60a0c1268b8724c20b0caa0458581ae03cc16481e104e25c24594943301ae344c685858529a230b22c2c64519f211bc11c80bd24c209320f0c2d90e220bb417581e1011e0bb417589452bfa25249bb8b6b047a139c3898af10ee6023c4a295fd12924ddc2c28b630e1a14e4a83869f16611c4e273823d0f0a0bac176853f0b0e22dc45c884111d6556c2658b5105062d8a388d5fd05b2023c3b9871112622c744978b2b26ee1c4cbcd8b248e270dbc27396e12d322ba429c858516451c463b582f70e225e64677471185b20bdc67a87852bfa1914674823909ce5fd445d88b9118623d447588592b460db4bee954a8593035c164947f2bf90fe62e395ec85b30b6459482f719e50b6617682eb16d10b2607980d7030a5c2416482cf811e27fc50097e88593023c0c282ed12b6035c079970912ba5fa20c2d425030909c6bcd818582824c640c286450c82050412b82ed01ae09c45b8857501b62cdc1768b0f27662bdc09f83bb0ee61dac1e983d706ea084c5a482c904162d5c14f83032056542c88e42c9969205741b68231075e4d3415680b506024b7c29a9753170620e40dc821084e306140a0825701ae0b249d982ed15d61dac1e9835b059e139c3c7823d0ade191439482ed0c720b64499893716662cbc596829f036e057413842d98ed60f5c10986450c820eec3b983af269a2ccc59682ad016a4b7c06d815d0a6a250c59a42cf8ed60f4c1ba90188593035c12b8141030a0b24321864127660bb404787730ed60f4c1eb838f04260b3c10582d915da248c4928aef06064ddc14f911d0d165ed216cc36d09ce1e3c17687730ed604fcbd981b50a6e24ec49e94f30e950b3e1b684e70f1e08f41d7934d055a0074011828d062e1a2c3a58537052a161c03688bb0fc210740c4813f15d90b26321864105da023c3b9876b06da139c3c793b307a60dd45738929125a04fc2df97b30d5a5e9a0c2c14104ae0bb407980d726320612138c6c10776036cae4881d11f2232416c96890dd21c4438982710b8a4e320dac23d0f1e139c20e88bb0b0e14dc409815d0d8215bc1dd813f0f6a061c34c87dd2c6220cc3108fdd2ea60b3416783250fca07541644185add6139c3c793b315f208c4b42876b2d8a5dbc1fc41418282095c0da94e9030923ce386853d03725fc23dac13f04621ba49bd88f911e608143f6882f03b60afc19a41bd812613bcbfd418585da2c3c3228b710aea023c4aa895326ee2e3c3c2876b0c721de459b836d0d3e06f45a486c1030a2cfc94582c116ae0c0cacb882d066106160ae8b370d3e0db43c28af7046204fcaf38b7b2fde137c24784d902de19b420c862100da02340c281570fbe12cc475977c837b1dacbb74141836a03cc06b876b2dd6330412996972f5a0d6c6b28d41028206f42ba97cd1b4d05060798dcd0d3e1e1455a8ab101ae5bac3bc8c5b046204fcbf795e709be05046dc41b5836a095c07980d7128e1904322864329d21ed24f7c69f0f1e5af23dac78f0ade0bb404787730ed618e44f783d306b62a241ba87b515fa257c4b08b3d16ba2d3c2df86c12aaa16145c447b58f1e08f42b782ed07761ed45758b2f165a2ccc49a89390e1e1b040ae80db0b7e2324108858503762cd23dac4e70f1e08f42b782ed07761a7c3da96bd09ce1e3c11e856f0a6e14e457986c1083a231c387893f12822abc5aa4af3927624f45a38aafaf3e16fa3dacaef15da1c3c36087b49513139c11e82ed1f4e406434f8ae7125224b458285bf0e1e1614a838539161927be273878f047a15bc17683bb0ed618e4945892315fa2bac573892515e616fc1b680db124e2bb4360815d083a22ec46387e50b0e1c340d9853725da2bd24a3c78f0ade) (q (ReplayFast.packedGroup 6 0x3f6c84982b9222d2e8e360833e97431e543324b9fa2ea46e436f91bc97331e4c9eb4b9784861e5c2c592eb2a51198e3ca866311ca50225c3c0c32e6d2dfe9bc97e52699043610a810c96f70f942084b75926208ec11a8b9e96e304d425a4b698e1a06e429e852296c730fc1b18ba296c33d546b34b5d8bae147233fc78f0cfd2d6e3c784e126e63bc241ac8352c9d212e1db86c106c20c0c473883b10962d66b27839f840a0e7a5abc7f72d591fae03687ea96ab016413b4b53868a0a6a5a8c53b17112ca63c284e72609078627281e090730db441c48359e1220d2389c71329612c665948b18969f1f6c46b41bd827e06f25a6c69f0f0a08fc1b5890d0fee54da5a4c4f50b192d1e2028412968b090c2c54b43875e5822596c8eb0e612ca659682fd16512b96572802c96831e3c35f84e12c012cc65988b4116d20db456b4b4186d20dac5714b31849a2cc41b78ad0965b2cb46aa4b3facd24a8258ccb4116322d2a597cb2f2b8e0dbc1b38b40965f2da4571836316992cb617a8cda96530bc466f4b1985e62c6258bcb29162d2caead782fd05ea333a594cb3905e62cc2593c231027e5a72590cb2916562c8258ecb2716392ca659682f505e2360a593cb2705fa2ca2596cceb05fa33fa58ecb1d17152cae5b082f316f92c9e6c582f11a112c6e58d8b271b220bc46874b27a4d64d3a58dcb1b17212b3e59395f715ae0bcc5674b2985ea33ba593cbe915c20bc45e34b25978a2ffc17a8ade9647153cb114b1d964a0bcc5b24b1ba4d62da2579c7792f5658e2578c1771e812bbe09584b095db4bd410a835683ef07dc25581f095d72e6c1b28b9895d30e3414945218a7e1482572c77f0efa04b4a394add84aa501a56cc355051e0d6256ac23d23f92b4e3c883ca959742c48e58325245d2abeb8c8acb155e2ffa565c4e709ca36e2557c4e117ed2a262f3840a93fb48b432d922a93eb038c232496d8f1e1e446c5494797c20d945f44937ab5256da499d05f0cbe19749334931848608dc11e8b9a92574544166910c924f418495b4755af1e1d52477c8ef24e609341b7897091df283c53a836d12f1227e5078a750d3e29e2410c2152fc1078e5f38231188907860af8e3c837b5fe4a7f81e2830b08d4bfc94ff03b5035e3bf87730efa1dac0c2407b8ed601ec06b81bd03c2191c9c7966490271dfc3be84cb814e029411641e181ae06f403d9049049e1dac0f092f5034a132c04796850ef25e3c40986ef26ed204eb3189ba899701ec0f080d7037a5a14824824f0ed64bd404081a50c861914bb241e1aaf201ea0ded5db00f506d6209841909f6102a0c2d3530519035e03d80952af101ee03d80d7030a1dac0f09311225506160f0807b01ae132ca7494e281e7084ca0a407b913e01ec0de82eb01e607840c293b314e629c44104185913e01ec0de82eb01e6035c0c288131b225afc8f98c471b1608c409f878f09ce06d4bd98d550a6e14ec6c392f71b0627d4af34185830a227e03d81bd05d603cc0f080d70ed6204c5388a732d7e47cc4108d931b22311ca078d8b1073139cbe84813ae5e07822c2c3e9096101ee03d81e101ae132ca74948489971914ad681e082830fa4b71407b83c201ec0a081bd05d6023c26586452b59132e4e389c92fd10b3e0ba978506b109c61b68c7a84af44cc8584185a7be07820a0c18500f706f417581e1028209c403d8a7914ee2084625407b83c2023c0de82eb028209c403d825703c2032cb2d958285070f9c223425783c2023c0de82eb028209c42b3807b8ee61dac606899f13424ddca078c451862139c11e89a1133e0db44f785370a7201ec621420b843e0ec20a0c1e10ed6503c04780d7037a0bac0a0823103c21dcc1058d8f14d629bca4793771a4204fc4798d850a9e01ea105c1e1011e035c0de82eb0ee61e3c273820b04ae29e453b914b26ee349c09f97b30a6e14ec6c4807ba5da514403d425789ce1e3c11882eb011e1dcc388853f2fc6161c45c88eb0996095c16793771a3e0a0c68d42cf84ca099c53396dd1495082e2738231037a0bac1b683671a4e1de4175835b04161e3c04780d70c821dcc388853f0b0e22e447584cb04ae4ddc5e696671a35095e1f483e714d2153c296420baf7628c20dec1e1037a035c079820b1856343c3b597a104ae52acb6d420b837a03cc06b820b1a2208c44fe89fb1a1e07843b993df0aca095c6848cf12db61e3c273836f07965a64429853b113a3414a2882cf254a01ee109821f039201ec08a42cf88fe1234aab8cfe8417082cb9081e0841703cc06b81bd1a1e095c6848cf109ce0dbcb7041bd81ae1614167858503c2082c06b808f037a344a3dac55d2b1906f64ff8a0104a606f468e8c2c837b28044ff93770ed65a5c12987792642342c29f89ff14020d6c126813f2bfe34040de974f071d1616138820ba8fe078406b820b290a1614a558c2c8b0b344c679876b0b0a503c6854585afda5b8426f97d2891f0854bef420b83c21daca0781e10416035c2c2848f113e452a2c2c1e101ae30a4a55948e891f082c0f080d7011e1dcc11e84e7091e0dbcab39699109e14dc29c892b0f6a4ddc2c282831042309a3dac993295626ea2c2c7732d3214e429b892b0b7a20842de87732d3214e429b892b0ade1e1431c87791812307c613959725da1afc10981bd1849123e4f589ed1042) (ReplayFast.packedGroup 6 0x37f2242c5750ae215cc2b7886f1e6a19e424288931c73221c6fec4750cbe3b0a437cf3d1cf621bc93193051e4d21be6fe8f47088238442b8856f10de22cc2a181d983b2128471c4e7b9cc63cb4728ce511d8539de9318f269ca315d42b8856f0cbe11d4442888d10d2235420f85991bd537f62ba856f0cb211d444588b324d5000e7438f1d1bfa000a44bd2ad112d38a622284291dc5225e2ba856f24c1000e2e085750ae215bc1f5885d10be1ec4434888724c611d444b865f0836108400180990146394476385c125ae4bdc7688ed50b4a12842678e69283a0abc7ae8e289cd315c42b9856f25f139462ba856f0b820fac42f888708ea197c7284897912e39a47ed865f1d8d225e2e092f71d9239ec9829311112e39da988c0431fb64b5c32f8ed09cf739ec7ed865f1da94c361978cfc9d9339bc7ed865f1d914c162b885730ade133c771842925f313f46d84ee38aea15cc722c56f09fa365a6fecf1d1d0e17047718dfd007a4bdc96b8e77093a39ea6fece870b8237f444bd2c5112e218c1f54dfd9dc637f42218e871e3a17042ba856f25ee391495f885f110e11d432c8f63093a3da297bc5730ade1b741f588a509d139162e085750ade0fac42f888708ea19647b18e4509423da2771cf1d0bb23b8c7ed865f08863812771c5c100860fcc771885d01fa21a47a6843d1d913d362ba85711e993d76197947a9c3b15d42b885271eba240c42e886924ce10847b7809d08863872975c061081d4b9634f947aa5af0fcc9e792c58ae215cc33c8484a56315d42b78477255b21841f552a78216590a935c5710ade49aa93cc0ab005949ce054802ca4db1974761526b8e5e1502933c5750ae2180c20f488f80e61f1c44752638aea15ccade4f4d813a1082743ce871e99498632c8474a4bf04ac0164ee38aea15bc6e9886108ed3a1e7718e870aea15bc6e98fdb10be221c17d84769fb715d42b78fda860b1a0418251f38f3e0f4a8e5c5e300a62174af592972a3546f629f9460a2a31e4c2c4514588e611c4695513584864faa899c6a90d5e58e235cc3c10d961e021a1c6b90ef20d0c13782e6a2570bdc6ac51258c8e343288cd5870b1d445e128858ea21b0bac63d50df811e19c2868d26d051942a636884daa1430fa42489388a0bf191c9548fe79fce0b8a348c68f06291a36348868d0f01416e36687810d2213727f3c0e5055d3f6e6e9886108e93f2623e8861911221827d3c6870d0a1e0269cc2331a713e3638f97c89f0305340aa93889e0b141caba4f039e0a3c0c1164f778d8e1b142df46298f4218a436286a90dfd3d5631d84710cc93d061bf94449e57156c2c64f098d9213c437e4e3d8d9238de200933d044a11a26fdc6cb29ed37260af84e52e8d105e20084169b8f1e94b4b4d918f2636426e1c4012a79364612084730b1501e6354962e80ef1b2426d400180f2000403b4d7386d23722178cd7318e22c441788ca09b13184421d4b2b8bd61e0258bcb2b162d35ce6b982fd05e62bfa6b9cc6905ea2c1a6b7c14f02920f0c9c4822d038252726b5d593005a4e2402f82e69acb328c58982fd198d0ba613182e89ab70f9c2264c0f8972303c2594d59847e2faa6abc3e70b6e16a431b84448a171584125850b0b1d35462d185ad0c6d34be11980bd2e69349e3c595d727f920d6307863683ff07fc0fe8834873f214c427883710820e7c1a04d1f8ad21d3a68dc7730ece19aa68ac5650e9d344e0ba9509257233d4b734d11a4ea461240cc6b12c5d0b560b4839284030bac14f87950c7a206416a8201040e54ca40cc819102e210c42783a103fa502205dc0bb1e3d1436128850d1a1f1e8c9504d0d8f4219c2685c0550cb6170cb9e4ce587ca3392683c2dd188134162e3966091bb0bbc46e4c458baa31120d8c6210361340e366979092db1e344b64d0186ce5d4a67fc0372cad33f601a88e099f71e8cbe746ef8d9a1bba67cc6d5228933d62f796d899e305bcac84cef8e464d62676c65927a133aea59948a8a2b15c428a40d98aea0362260c571098133a6270948099cf52cca4d4ce58bce16fa671d17b1fa60b148434cdf8f1e161a66ec627258a0faa370cb9f0dc21b948e14bc5978a336e63a8fb505763f2a63ac2c518e90b3e16792b899b306541164cd5998632c42728bb499a74d142234c4180be3102668c21d0a611a9e2e880410d4d33363c993d90cc930a66148c9e974f2edc5d682f3174d2ec66668bb909c22ec2666c4e72e15322e2718cb298eb0af483948e591ca50225d0c243046e3032472c8e5174131ae05195ce98b73fc485a82b922691a9e35383f298a3174486f4c4b92ce273427189d2988b17342e390dc988717242e785d524a931062f48288987f010cb3b4c3da62a174c2ea919e9863445c15d91ba90eb21d42114c2f85d631aa616cf8d1ef20aec7c04c2999820bcc6374bdd86ca2f72613c05304db00d496b826c984b4a440d747bf920600dc3df4ae584ce2b92611c0412729308601f8f76836317340d84c1f9f3648f485d920f183b00dcb2c947711c1306eb7282c120060afcb724bfba1220b147ec4bdfa12e446415d91c096eb444c15d908a83c72dd40f14bcba222463415d908896c706dc7134aeb86ce353a498caeb16c5078e49881e2978b3fdc89d82b921752bae1b78aea96c33d545b0836f17bd2f0e2ea8e369783)))) (q (q (ReplayFast.packedGroup 6 0x36d46bf8bf50ec615cc2b88db704060834a4b8d3318a64ff420c813f0fd6214a43bc43500061a243b5876909b921ae3fb80030d1210d43b587690ae215cc2b78db109bb100426e47f780061a2421a876b0ece10a423188771019137626e8468886b10d42008435090b13bc207443590d61fdc2b78573152e2a642b88db1000612147c68429088a175cb1c93c3086912162b8856f0ae636c421485710ade15cc6d884030909222e1bc93c0886b1c7c2df84350a6521ae3fb85730ade15c42a78db08fef15645a4858d273639a23b1c5710ae635fc1b78bf48cc713a47b7456d88521112295c1cf0e4a0eb224ac65d0cb23b6a0dec369037910de1e787f70dcd10861f3869c81330f9c2eb8f1c8007108443580032ec20264001886b08421da42a480f7042a163a0eec76b0ed238da04cc00310d615d42b9809903ba1e8c9cd8d9a83bb1084001976110d502662108003104a21ac04c8e870ec615d410482030eb215cc21b8d750a9221ec88b858d2c8a163c6ce8bed0f4e313412a836f1b322db41e582fd10ae198c3f6872f03ba04e425c443780064e6c4354003800621ac210888a8007224c4358421000615b42b9856f07d2228c208848d152e1254249963908c611a421b852b0a4e085c11488fd0971228e1f4889310d6000c2b9856f0802100c54b871f092658e42df8435101a087c69e4897839200b2449c5750ade15cc6cb886b08425ae2445c54f096121de10f845f0a6921ae21085750ae215cc2b7886b10ee36c46cf8edf09ae1354112877908d122263d1979890ef1084435886f8ab212c2435c4210ae215cc435886f10ee21ec6db4877884221ac41285730ae221bc6bf80991d0e1d8c10197990f4e36cc43b85370e5e163c331825505fa2de243bc57310de15c443584212f321e9c6d988251afe15642c7825516f20bf476b486f884221ac43784010aea15c443b8da510f71e7479548778aea3a1c04c842110d621bc2008571285609445f7825516de525c62788251aee1d8c10482030ab25e643d187a70972368c6d0813906de0bf4569866310ae1cbca0c486fa856085426d87692f3121b62ba85710ae6085410b93691b2a100c326846890d715bc2b88aa30aea367c2b98db107d210840018edf15e611a411290a9267a1de436684630d3b10ac2df44dd844a1372242c46308ca1dcc641447b839e51aa210c4fd090a15d42b9856f084211ec34e8d971b561234391c5511db91a7623d842109fa12142b9856f09de2a6454b8dbd0aa24f34a20442189de13f4242809900063a1c2ba85710ae615bc54c8db11b2e2a5c2818dbb0d3a1c8c3b996390926108429a821f08c91c8e2b9856f09fa2a5c2ba8d970ae236c454c84850132000c743880d08c6087c20184210e4638a424985330c1e16fa391c0991d0e10342108f431c3a37ca38fc71f0e4616fa2a1c6451019121623d84290ae613bc2ba8e4488f713bc734442781c611a2210c40d1be63d0c7b080370ba24b5a0ecc79b0cdd02662108e87013207642138e111cf6196476444279d0e02640ec889288433a1c04c848503b3171444b40999d0e02642e28f4725ee3da41f5885d0f62224493192c51ea63d8c2678e69093a38a204cc1d9013210842208443000611ec79e8f2d0aea15c42b78f5d1d42109c43d88771166221c2a084750e52575223dc4411e5a15d42b8856f0bfe107c71c88768843110422184df1d0e171400185750ae215bc1f5885d10ce218c42f87b111222014459888724c64b1423a865508423d6c7a885410e5218dc71f840d1bde4c3473744218aea15bc74385c507d6217c44384750caa218c459885d10d2000c2b8841f084e17fc7ae86371d521ca42a041d983b202642108e111e5a3d3443b886b110e3b8c6f3840d1ced10860ec80991d0e17141f5885d0f62498c2108ee107d6217c443885d10d2103493044219c2a3b0c7a841d981323a1c2e285750ade07641f5885d10be1ec4443926308ea197c76385750ade3a1c2e283eb10be221c23a865f1c0a15d42b785c507d6217c44384750cbe4ac407d840d1bb907667438099087a15c42b78e111e7a21b4793840d1bce3b8c442888b112222cc962854303b23cd204cce870b8a15d42b8856f08f6110c22084b9009221bc79c8f591ece0fac958885d10c603c443488b30842150c04c962690df17142ba856f25ee21bc7968f3d1146229c43488891162109c23b8dfd1d4203c40e892a288f73a1c2e2847b1e72386c95880fd1da911ee74385c525ee21bc708847b114d49867718f4d1bdd3b8e2ba856f1dc53d762ba85710ae615bcb198873283a4a646ca84f51b3d3d5e2ba85730ade366c6cb87a30b193c7630885be9dc703ec23b4ee18aea15bc42f888708ea197c7024ec3807a58447a64e3f8c223d5c7ac84a11c7d21b6931886d08f7222476185750ade197c07e847a884f15d42b880a30c16109a76fc5750ae215cc2b78db10802367a768c5990c4d3b262ba856f24ce11d4731c88710ed39463d086c90df922a645488d29bfb15c42b7854289d3197c76f400389d2000c6fe8e51087a3cb2728ce631ca23d0a6fec4e9000615d42b78f471bfa3b24442926d08e93b2643492671cf710fc7964dfd800638447a3889385863b0a437c5730ade3b82274c0031e86000c242ce870aea15cc2b784851e721b7427488a71112) (q (ReplayFast.packedGroup 6 0x384617392a9011e5f026ccc6131b31383e5f484e71b15381621e84b09bfb0f94203974f0b7d37ce1f284070dde16fa6f7c21705cd094612892a09bcf5b545c54ddda1ea0b34894449987ca101c0b784989b7b02944064dbb8ba2171c8ff4db7a3f243d46dac5c7000d126626c84990b7d36ce01e8db18b8e178ca174da7961e139c5664b23964612e26d2c6890131368e92e966d221136864128cc09b3f03f48024d9d854e0b926cdc7690ef219c26ccd617055602b41734d97888607d221cc43910193656b268d6a9b0b33d49478a2925864e2a6bad0cb0cbe435a641cfe5057e429a5e9cc8319022f4c5804d5fa5ba4b0a5e9c0610bde4c3c9478cf504c60ef420683e5010e094c98d80e117a64e2c6af86e697a7038498d840d07ca10043288a292c9a0ef4048808704a64c6c5e992931ad608b449981c717dd357e0ba952f099600b269ed5210355320e17d86d9190534ce3d493ae990732043d4807b0ce1314e272815f249a3722628ccfb0a1a025a627c6451511313607082e68a87038c2a14bff8a0609325fec5030e052fd612a942a97df184cb1948ad8e2a22b25f6c4351e112de6280911696df05a4b764b6d8daa40825acd1670646410a5a7c51f2cb11b9e373938a96930c94197904495e7414c19191d095d309e41734ad1844a085c045815303512a5e3658f40952b0e04ac04a938a7a5cd2456c2370a764544456852294f729ec04a8091160129ee5688093175129b699986b690ab215c44084710c760354a4380d508e2215c42a87d111be0414a028f5491ef02ec7d348ed8af6534a458c0e1114f091cbe548a3891a23da337c0e12c4a1e9cac684430cdd225e17e847111c9224e3128ccc911705d436a92c306b221de13c839290eb24dc602486d808e497a435c023003a0c6418992dd0b5e4ae494c840a90970ee40ae87f0908b1e2c0dc853d1c4d20b61c983568fef142441247e585da034c08247d58f520f4a3cec71d26451d86193909a8ebf1e94445475986f21b2c38247338f26364423994c8860b048c182471f888e362422746f58b8e3142174c26505d11b9e95c928e8d0f1e841be87048d070f040b694730cd71b2c1aa4663a9ca07c20d6c0950359180676086011e8a198cad982c31c1d198e3008f451d820adc74f4657804600540ab46019d8256c474f82b31cc10e7e11d823f15bd0e761f588ed0c090cfe04995fc866302e4227409b84be026c3d7420d90ea374a0ffc78b06d62434429955110a102863c480a082c32edc60a813f1901050e1b083030e1e1e1434f8663105a240419887330286211415d839c82871a7c387878506060d8433189010e66188439a85370d8223c437385c3105a58ecb5684df066200fc09c839f03fe243419b86d9106e0cfc680964f28d2178c0ac820d02c2212c31c86570c021bd4343871f02861a0c3358bfe8d070e04965414384b600fc5f38d8b14da3604ac28769266e03dc23f8d850d0614f43fc87d502851c7e1379635222e2ba2343c6872c6a0e2c5d6825103551bd629f8143169e17da343ccc1193e19ae3d4866a83ff0d8418181fe8cc720cc4208b588c9f14fc11b95068a33085497a44378fca061a21ac6b32f1910be1e1864f0f010f3e9bb86708393094ca964003800613f40e442038d124cda001c1c9085e15642ba84350ae207244128d7700061a643af82030eb2163c88b858d04aa2fbc3d187a70f3a2dbc6d18da11b4a0bf41b78437079d10be0e48003085e16a42d585d70a32084c10a82510d0e163437a87690ece14cc331849709b6113c20c84090f551a1e2a581c88a3314640e4442f839210bc28c821504a24da4331c1c90fee209421a80030d321d7c2ba82030eb215cc6ba8d9d17da15242c68f570f4e0dbc3318d98886f10dc5fe442f8392000c21786870d121524baf858e885f072421a85750ae61d84217848d14f510be0e4876107d21464109871f0b7e152421747f78f3a15342c647618a32084c2a486f58a621d9c2c645198a92163a24ac1cd112d07262b9856f0aea10d46cb84ef0ae2367c246876108122a0c5408419092a07340e4802d008e1bd224ac5730ade15d421a8d970ae2367c246849515062a043b084070e3e14623d5c04524f11d8e3d287048ec315bc21a85750ae612146cb46f58a9e12ca274c2450351125600185d7092a3dbc7a38e8509d23f6a24ac495086a000c2eb85750ade19b46d344dda65a1cd221ac4dd086a153ca134663886e2ff456944dd886a1bd426e86630f561d840ee87610ec6156488b476189da14043b1469d84a60f42331c4350ae215bc2b9866289bb10d42b885730ade1374331cdb109de077226ec4fd0dea15cc21a87a70ae21fdc6d987ab1afe10dc00184dd0bae198a26ec5730ae22a4c54a843509ba1daca15855910da1a7488c443780061a643b082030eb2196432e84368deb10d437a85710ae615bc6d887a31b691bd63fb84350ed6000c2b8856f1b8a1bd471e47f7886a13d40ee47eb8ab209542c744dd886a1dac3b480030d321a2c34487f710d61e8c3d587eb09be13743b487610ae2080c3ac85731afe36d473385730ae235fc1ad88a30ec51fae21a886b0f561e743d187f700061a2c3b486990ebe15c410187590ae621dc6db8d7f1b6a1fac88b853711260d6c451c36528be357a449c735293e2b4a3f5c5730ae2) (ReplayFast.packedGroup 6 0x10343d58a1f12663b6c6638ca117230dac6404a1fa7161eac67a8a29016a117c94780610bde4c3cae180af19ee19b420683e5143e43348f88ed50ec600b49498c6d20b2049c094819706aa2ec404b87692ac9287e66396c919662dbc2708cc12a424d9a3d5c26f015e02ac3368095012602cc13c866b0d0647c4b888a1f09ca3584aca8d828d0702bc0558bcc8cd702bc055840d179a3b6a059c093012a02bc055866d081a2c6c5678b2109ca3b6c1b68b16815f33dc20683e50e0631145d3826f0bde02ec341808d17d234f49c587ab015e04d4097866b17225702057ccf7081a2e9c69e938b0e0602bc2f783e5085610d2057c40d188a1a0c5d38d3d271602bc40682171a1e12cc2b380b28f5701841f2802d0f5636f269ecbe90d0602345d3840d188a33dc03083e51a7a2c7495c802d2c9a570269ec683081a2fa40468093188a02ac67b866d00c20f94afe84912c9a00b25f4c6950d06025404989fd174e02ac336843904f257f25c8c467172228a221ccd5517d20d8c1af8d22815f103438184a70d0602345d3840d188a4ce43818cf700c202bc69e80b30f4612bc2c640af8bde0f9421a8439015e102c95c8d9d2b8134f61f293bc98db0ca4a3d4683815619b434180872cc91a0e5d38cf5081a31140308c6d012e5004381826f01764a3c36585ef19ee0f94341802d256e4a4c3598ea126c2119a636c0ab0cda0244b324ba780c20a4c161801718a2361c112821707ca33dc1618023002e3a1c14980ab081a01847508d3d0cda025c64180e1185231b42718ba69b0f0f9467b82c30046005c7438293081a3114055866d05ce30a41788091174e320c2718ea918d933de13180290585320e33689332d9e3b6a58ec16f1c391a0e1f2801500460b0c2f78cf524d2187eb26971305c902ce2068c4526721c0c05583e5012a024cab6829304b209bcae185ef017610d43418439271602bc58e82e50c3e570405990e0963b570c05882a7190608b2057c0ad015e187a341c2930bde1034381956d07ca10d413780bb015602540498259011a311499c866d00c200b4341822519ee02e4750938b25de10acae08acf1d3e2c7458b84450d7224cc76d83690a9e1e0c6c393f7188d33de2278449094610ac70e938a8d070f94030808d2ada00b4206870304de02ec0498c450d065704172861d2a3e1122622c7790ed61c1221cc0e70871310e6218c452186170c86046af8d521abc2df4c8382ea5702055c40d00c20f94764956d052617bc98780ab0e06557c3d282170eb21c14ae087790d92119c1728b918c3a10d23b1ccf70cbe5ac2055cec91d8e1034412866d23e64d044fe80ab19062e42055c09501561d8a67bd2490cba49523b1c66d0ec6379c76d4c839d920254763840d104a19b40558c05049a31846e58dd12e1208e409f80bd2e465da44078c8308022aba055c07b052602543368ee10d2a547c05480a50156593467b8a229dc35bf413c96c505da0db45e34edfa1ae1b7c86d4edba3f60b048534c8380f63b2414980951d8e19b420695c12dfa320cb26951e9d933b1c206806107ca3b241618017004600a404b824f25224f1a764c40d251e3b2476bc7a50eb13b269478ec7081a209433680611d921da436a92f5049e025c0228ed51dad3b260308ec71d920054ac080969daf2abcb808c829d9310343368ec71d92022c0228ed5176e5bfc34a4ed5808e022c20690cd126647c482c832903062ea2764c0610bde4c3c9478cf504c60f9404b802d2526093c96781aa9d8f103441283bd07ca021c04982532d2e1da43b5876d0f3e1e94763826319ea4a3c070931b28025934b7d8e3e9d8f024c043809101e219b420683e50586008c01494711d86433449991f1176205bc26c812b20b20ca40c18a7a9d87024c0368e45198e33046648c8f09ce08f4360815d06ce47f485392e523d93b06660956509221da426c4e0f9bce0bdc7074ea982de3a862488e1c97d32f5c1ae8be89d3f2c7456784e316413a1e36594708ea30b9c3a88779266e2a22293c4012572113c22485272e193a163b594009cf754bc71f811293fb49d44fe4e7789224ae2737d60f031531b66598c6d05e6326a66ac49109692ec65d88cd49aab345c5f083691aa9398615682a90c360eb2722c09325a1196e32d83eb2155342630e84448cb7217c3d985f70bc6419a161cd091c8a171c32d865f1cc20b0416183eb10be1ecc15b85f70bc63eb471f90629cc3342432d865f1c8a171c730906d0bc617dc46a88652cc23efc71f9083059a001a730cd090cb6197c72285c71ba6217c3d982bf056617dc2f18fc71c7e439a32dcd091c8a171c32d90cf2216178c73085f7057e39bcb964e6191aa21947308e6f9c7e288a32dc5c70cb60b0483485e30bee235443282b720f238fcb308fb89cd317ac364840a9ccf38fcb894e618b8e59848014e459c8a39848a08e3f1ffa0afc8614e619c8a0acc8614e4585820b0c83a8fb71c7f099403083e5008a49ca684cfbd1c7e01841f280451c8a00b41328d089c8b02a4684c2c10566456267bc2ed1a1211bc722880d19ed3916bc1807a9b3f367c92e476395c22ce41af836d06d22d2c5c88b670d961d8a71fd0dd00c20f9415b8fbd210201140548265005938e620585ad087538de2b284b89c531b2c1ac4e1d8d92136270dc7a1079d38563d0968d0ce1))) (q (ReplayFast.packedGroup 6 0xb0e45082a70156024c67a87d3251e021c03085ef261e570c131840d0a4e1c0c03d9401058619c431b85a7120a4a6423386e72586134c36a878101ee22b2482c40d00c20f9405a843d10da12c2161c09319ea103415380610156021c293870300f65004947826307ca1da416180b5268a4a4ca7583548587103415380610156021c04985270e061eb467a807b0fa64a3c2f7930f04c60b0c23348a1854e02ac0498cf50fa60384947808700c217bc98795c304c610341f288a10a4e1c0c25a84b900f6500473d8215120a1da41aa8135005a0a9405a886a920b1a342a7843d08ce4b0c36a8781115b0e9439348a18fa60f94409807b114222b43c086cf0daa16fc23385d7110522b639e873f097122863a087430971204e36595748a4f33d43e980e1251e17bc13183e50bae16fc31b86cf0d124f4c95b86e7016a150a153c0ab012633d43e980e1251e024403085ef261e570c131840d07ca4c1cb3e834d054e008c37694012c2e071c11682530a4e119c40981371b4a220e21e84b8902733d41f282630bde1f4c0958393086a3812293c093054e103429347d38c1a184ca0045279cee4a3a153c093251e0d3467a808700c217bc9878263015610341f2802d054e1bb4a00964d016a119c98d85268ddb1dac323807b011e5f0435786fc8a4f1034049928f257233d41f28061010e098c01682a7069a17bcb3e835b0156038498795c328020a741528e7b04aa091c16185270dda0be44578c95182a213c0db8841074203dc38a8cba8ddb4ae423f84010dda32646068c9308da06dc07b88ad19391bb66238d6d0c42192c6c9865b8c6a37f2325c7890a7e1c4a293cc9f05f23302161c6311bf9063627396e081df156422740af8b4a3bda055ccf700c20f94077818d1446306c02280ab2546025ca728245292502ae0c68a23183638fc07780af078602ac20680e102160b0c13785ef2cfa2414116952f038e0d06a2a86e6831b03bc05783c3015633dc336840d00c20f940c6808701c20b0c2f7967d068210043289455101a28a405a802d038e4a9c56e90071f7a197c7228c8b19810d06057818d01c20b0c2f780ab01de59f40438cf700c20f941a0802d1cce50047d7810b10250a9e153864b28010d06077840d015e063407082c30dce4e2c03085ef261e02ac74883c32a5e042c5e285270c3a1122161c0af19ee103403082c329320b9c3bc8a890c96023c24c418d81de02bc055866d081a0184b3288250682011404b8377251e52640c682fb2de90d06206866d01de599441280ab200e3ef432f818d0bde3a441bb83792e0a2abc6f38401066332a42378cc0831b02bc3369499031a3302077c0ab015e0a3c4fe82cb188603bc055828f13fa310c32d90b881df0b04b9940af93fa02ba059c2ef2db6209463740af8cda02bc04a80912d0902be05580af0586005c336840d00c202cc0778097066233044128cfb07210cc6206866d015603bc5db866b0166323c1ad83f500da0cc465984e30dd90cc605580af0cda03bc05982c3081a05bc0818ea1198d040e36c838e81df02ac336840d07ea01b4049834101de2fdc5e38acf15c21004069882507062fc45928c050c7e11bc120878f08b6592c44185370fa60cc408140ef8682024c05980ab015e0b0c011801706b633dc336840d00c222841de88250706287c9d9824901de2df46df8db91ac234dc48a8dc081df0f9420080ef2605287e05588a1070610344128093015e0b0c011866d2e12547c8038de709ce5a9a450c0ab012619b41a08b2101660e3405580af058605bc2068ea08683024c05980ab06b619b420683f500da12ec1a08383159e2c6430f86ed11123a7a376c6c302be4934a3143418976024c05980ab015e0d6c621866d081a0fd40368a1f180a2b3c5f086bf104a058c5578b2517ae518c3c788a1113620ec47883410dd21bb4192865a943f12ec0af861f18a62c6c6b488250d862abc737461f847608f411c8b8b104a2d9a059c0ab015e0b0c1ad866d081a0fd403687ab0166024c1ba837d16422c6c5678c53047608e45b340b3881a02ac05782c30f560d6c336806107ea01b45db80b3196619ac30f8c53198d1eae5b68683826a4ae230fc16d0d96187c1ac815f026a4ae4659466b847608f46d08ca08c3f005c1ad806d06f23144650924b185102ce5db816d002e02cc09a92b919665b242718c51198102ce1ac8b6d0d965b22057c28f19e902ae33680ab0166024cafe80b30526025413c80af0d0647c2057c0b3052609e404a80af01562f3434a87ab0c3e008c0598095052609e43358093015e02ac336840d087e5c44a8f96451c1d1eae30f80230166024c22484450ace547a3a8c4910965187e059808d015e33dc03083e5005a4e2403d861e8167103405984010ea21b9c94792c3026a33d405780ab19ee19b403083e525ba5994043802d054a01eca004751816602bc055866d081a01841618cf9002e05bc3d582f1012e2e9c50f8750974f02cc24882c28f5705bc33680911226320c8f88cc71c8a139c76040b3815e01ec05780ab19ee19b4206806107ca02cc1618293002e008c5d380910f5651c42f5840b29325b6a5d3c0b30586008c00b8293015633dc336840d00c20f94178809705ce4a4450fc217278d1eae3368913190647c4b6440b3a7161eac94c80b319e91eae05780ab0cda) (q (ReplayFast.packedGroup 6 0x119c08144d387ca101caf98e1c82075a146a88e1102064bba233c46701550956055825508cf3544af8425580c202ac12980070f4a095426983bd0166119a269c7790bd6102c071943c88cf02ac003840d0f4a1bf4161c5d70c6d09560558007077a10343d2857b02071b2437e85d70c6e02ce306860f0f01001e15380ab081a01841f280b30586001c043965b091e119c4eb84d304aa0ef412981132c8655cc08187ab0dd9040e23380b3000e0954206882509a6024466381031d85095600380910166119c650839308ce02cc153806d07ea331c206800701222edc335836f18a632cc2698cc90156188467c8c811d864b6c12a85370b1d134e20682a7000e02440598467010e0b0c036861f09a65b6a30fcbb70cd6331c4eb83f507ca094c3cf969702265bfc1c7957318a61eac6594467815618cc00382a726fe01eca529485054e001c9bf840d2b1201eca52948f0122538c273823d2296187c4e384668c3f02ac3108c6903fe319a233c2a7000e02449bf807b294a538c8a5840d2b12523c1f282eb08ce14fc43f446789ce08f4055862101421a7c8864007858602cc15380ab081a01b41fa865b002a022c30f807b0ce252943b487a70f3641242338e11059652641128007159a2c1c6d3969106de21ac48280f70a6e1c7a003c7590cc6139c003475985ee2eb2003cd9f115a172440f80fd1ff6001c7e2461f976e331c58896652d0a2094a4c8cc11952139c237861e8cb702cc206865b0eb2330441296648eb30a9c059865b00c2025c16180ab081a1d645888cc713ae0f9440f84e1196601ecb4282e729ba0b8c85080e502962be430984b30bae1d1431b481f9b3e3ffc92385c7007a569c6d14759854e02cc32d8b1108de32a4a4c96848cb702ac1538061012e5b4c23382c30c4210341f290710c6618ac03d8671294a1da482494992b26537424c865b160e2c3c58a8b0b048613840ff8b008cb7196c331c2f7193d196e17b8c99193611bc270861faa0622b2233cb1300f6529432d42c388ce018402282c3012e0a9c05583e500f619c4a52876d0f36412470896a32b26087c10b82252a3e35bc331446780c20114161809701660a9c05583e513ae599403d9685049e0b9cb5196a5043e08aca8f84431ade07d2161c0ab054e042430f9531012202cc206807b05865b6cac486710f36452ca47948529c6139c453875906b6119c17596e11811119e2338c0c8eb30a9c20691551bba36dc8f642c381660a9c20680ab0122042430f88250585119e273823d0f1e02ac05c8621081a01b45948ab3103e22ec34c82050fc254ec76f86df0566454a161d531263253a46648bb7198e31c466080cb0886139c60a853f125502ce15382c308ce02ca30fc07b05cd02ce16180910caa02ac2068fab05de02cc63984e71aea0acc15f861f0cbe3ffca9891488c3f4014a98915285871954b42861f054e0b0c3cf807b143d0b0e32a9705081a187c32a82a7015601843ac840715c20b0c1bb8b6d012e099c022804712312b863ac82a72932103430f88250caa02ac030806d07ca01ec70882e32b26039430986370bae2b8404594dd15f3548466a4ae185f62c245818b0f255e2b3250fcdef07ad1d6615394990caa02ac03086ed9aa2102a30fc655054e5b7c269d66508cf01ec62642cf880e1b5416742c3a93233e4544840b05ce17ac61b42a7854e33d423394fb058659921d1c3a325710b0e2698cf508ce53ec03082a70dda025c022936f015617bc987928f2b86103441293b30f3e1d6430f8a1f208e0b0a50fc79f0e7a47cc1a6807b0f01187e3cf834507a50b0e5db8cc1198e058427382c289a733d423394fb251e0a9c2068a1f104a1e7c3ac8b1b0499119e03082a70dda4dbc05585ef261e33d4131840d07ca187c32388132532119c37384d31a0618ac31885be8c3f018415386ed012e01149b780ab19ea17bc131840d16422b84b3288250c425ff45db8cc10c3e204c94c84471952153c237975695c35994412862115c22ce45c98b8b0c3e1e2440984470a6e159c2a78af9170a04fcaf24b218bde098c48cd72705f62b3448c813f2ffe204c2b38446943f287c6404b1b97a631fa50fca1f18f52c6621e8c0e943f0bf458046639b2e198a376c6ed054e103467a80ab2b8601842f7930f16de0f94131808b005a287c0d18acf14521b9c9c5928f06ee599485093d2959f0b6ca709616943f17bc5b7928f054e287c6c283551a0e1da433893bb2cc9287e1f28061081a098c67a86ed011600b4947813506160d02482d699161d22b67dd90ca90d72b346298b0a8ddb17bc03082a7002a025c5b78cf501ca008c987928f2b86103437682e5054a02d4058886b0632119c11681a325851bb61f280ab04c633d42f7840d0ef21834376486b8d9e039415280b5016221ac11681a328bd228699d85bf0c260b92409c8831b4a10f4259465b85ee328a1d1d78511150d3e1a783a285873ea415f901c854f0184ae185ef261e024c67a80e10156103415382c304a65a5c98d876b0882500494c8e7b0dcd149ea728247045a044c06092928587024c67a80e10156103416182550b1e110c08942c3854e024c9478cf5010e02ac20683e50586204c03d94010a4e02d49a2844129d61c74b2d83ac8a4f024c67a840d251e0a9c161881300f602ac3e980610bde4c3c131865b08cd) (ReplayFast.packedGroup 6 0xd0c4d0875f14de14ec11b83b7115a298c03788b18c420f943198a730c7611b466698070126104a3afd3df00dd15362a68ab2876f0f9c0834343916201be03783b7125a1d7c2b383428a172d2457943439322142c69989b1115a2694238834307060e044da896515f215644d643438a1634cc4d888ad134a11c44cb8537264e26b498988bb106e0f4499389ad042e093c4b2815d06be2be41a189b50f4a5e023afc92d00de0edc3af894126822564bb4837712d125664ba8381138525064cd976913211d7e3af89412ed24ecc4c84941a766266a3afc50b0b7616a44a0875f0db21adc4ac869f13b25da44cd94d1231e0bec52049d993860db411c853707ca0fa47468991139e13944f7855d13a91d7e3af9769133629144b0c2492abd1d7e4ee89910ebe270a4a0ca092ed226fa496c06f125a25024acca492ed227824a8c15d0772514ca8a494d8ef20b8a27bc3e507d213dc26b49419a660744013801b019e16a42db863707ce112249eca2d14321e1c3128a92925b15941db4715947a3a3454c450b8a1615644aa450b8a1634cc4ac450b8a16249411b88ad129a14dc3c9846d0b1222e4475892d12820fa41f3847b12a235c438a492d8f2614dc38a89158c4a563a38ac56512c1142e456894d0aea14dc1f383e90a1624f41dc871512ba1e3c36094d112b218ec2368915116e23143848eab12a21c342b58960922b1e3caae858312421384038894e8e2b1e949c843b780de0edc285893d125a24544ae871527662acc4928951286625543c787a9299e4e3c10b89212552139c137954d12fd24b649e891512ba1c54a1989550f522584a6894cf271e2494117821712422ca495488bb04de20dc7ee4915a24a1c5638a957d0f4a4e44584471592ba2564456894d125a5da449e89150e2a13f44aa471592ba1e342ba893d077218ec3608715118a22dc236955d0a0a248248ad63516f624544aa47158b7600ac1f383e90e1214b44a887150e1a25044b08317123924560368095255e2482285d76912590ede037850b27660eda3b7c76f15721e4c560476f8f1a1e3c55a43b78b5216dc6998637115a21ac4ec97690492557c9a085bb1a660e04015831707ae1dbc1db932106b6009c2db82af17960bec55a8a2514822b0448a898693b34d0443583c30b76008401385b70b62276432387a925160abc393905f05ca0a2c1a693a493b321ac2d485b70c6e0f9c1f489d913c22744c008625235246dc28891be963716ec2d483e90d6e12c2585c2492a9d2a4612483d4876f2b1452f8a91155a2b244c78a490c761e341db81bb0aea035438a82392d552ade55b8abc9613140c581c02b00360fa42414af986ce5adc4cb4ae187ce0fa4a59852d043e1dcc1724ab78a762ab2559c3e707d23b724e4c63b173124763cf97d92699246648c853d0a7e2a9248cc9ad0a7226a2482c5671341237e2b28a788ccf13e4332c6c92f1d14d61f283e90d821afc5198e8d14c901be0378949115a298c1f3866514de11bc3338445048218843198a790f12237c45c88eb0a6a26844358ab714d114d629f853491bf52dcab48904901721ac5344667915a298c4a4806f0cca29bc23782410a6e199c310863314f21e242c488b911d614d44d085572a2629a229ac2410f12162445c92fd07ce0fa469c8d2f015606cc53487090a69199e2b3802700360f9c06784488ccb1564a51850b804e006c1f380cf088d120e0ab84b289031564223406f94e6252417d806e820f1594222406f94e622b453189490596041c285806d00de140c5bd406f94de1e4c120863b08e203541f28a7500de01c453284e10b164f5c45e87cf11be199c2828cec80e30f941f4816b09f6135a037ca7514de1e4c120863b08e20f941f383e912f25574273806f00e222dc45e93d72a2221f43e788df0c42180cb1b94fd0cce02e404e85e10b86113424084bb1d1a202ca608a32890325e453a8a6f123a0f6c5328eb70a9e29a424184808a1701b427e8b7a820f29cc08387930f1a1e1c5378a7514f2142443d4107915a298c539894907ca041c53c891914de13f42074107929229cc4e48ab3115a298c31d847101aa0f9c5708a6f0a16157c08387d111c6529c3324ae188e2035412081070f9e22f46c8931309be14dc04a858512f21ac4aae8a74956722b453184711f15271e3918a688a1708cc11c89a10a1625e2391c3e707d21c8a456c651115924ae526870d08f629a248cc0d508e2090408387cf117a4c4ca7694b70a6e2416534886b134122b61f283e701da11aa453c21d042a07d243fc64508c521ae0e294b2903f252417689ec8eb3528c6ab473f8ede4e42376c4f91ca119ae2bf84e11b4e1bbc5854663a51e526232dc24526b9163e82890bb065e4902233c7430e7e1e021ecc43d10190a9e2eb88a084ab094c1ec410390c211e2055c53f046e50e2003c0ab000e040c3d086710c1a0f940308c4f0c86191c5f689bb2cc653a44e3410384aa5b6c12a810326325a1212ac00702061e6415380ab081a01841f294991cd258bc03c85d70e7a0954abe931907ae025c10b821b003210bc4504255815610340038061054e5264b32809101c2163c1734103854e040c12a84672cc9187e1b4835f190d163e3bc876b0c1a311454486fd0bae0b3c1c44467815603847084255adb6040e00382a7015610341de87a504aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc3588a15027206745168b0312e221acab88a1907ee28722c2c6870b091cc64028e728d0f42d48c382c1057e48dc2218ff08ccf42d4134826b06460c942f245f587ce0fa48f691f523de131c8fb45e587ce0fa490492312472487c82684af0abf48d4263ce811c2d0dc601385b707ce0fa42af8371063e0c7480e90bf2192434c86d81230d0212bc86a84c71c2e226444a95f9105621e486c95bb20fa2054157806f072a0d74184437186e217941f29093234640248dc4371804e16dc1f486670bea01bc1b882ad107a045c18290d3056645322fac5e505f217d42f2866707ca0fa486990c7060a209c3d995a121ad199e19b83390d0e199c0374687804e16dc94282ad20d60acc872466786c60bdc53d8b7a8beb009c2db83e90baa0acc73687fb0ffa045c3d985f524ca454c09186810ccd17d601385b707ca0fa4ad085f524b6450c2cd81230ccf0abc1ca83068bcb008401383db0b620f941f49243249e42fc09186810bca0cdc19c9107051a465c037925305660be42f085c9227e17d413088cc8bcb42fc1f4924f07ca490c18288270f6620fc1b89253232e17842e482f90be9162636583528b074a5c0fe455f86421a641ad8703049914d60e183a884ef024c5bd405980b2179413b833706724a248e944f781aa13dc50988ad13c9148e1f4855d096113de06980db12720edc50944c787ce0fa4864851121a512fe3d283d288d71b2c34343f78a7257fa141c5112b7507f62f28b54820f29247468aa0820b0a0c537810503fa29e41f383b714c60fdc22589a1046e041a225c723004e15ac065871e87ef07f453c8027020a0edc3918a69050629bc29b853b07ee1c7a083c8b1020d0ede1f283e713e90a0e08281fd27be29e2082c02700360a0c067810514de07f4a1a8a78820b07f453c844b156629a414180b900de0edc9388a7313da252406980270b6e09042639295020a14ec3e589a1102e4c74156829f097d112e14180b9076e29cc4a4806f13da14dc235929514dd0a0e0fe8a79089629bc2af828288d707f42af8a788897112c23544bfa6922932235c949098e090403789ed076e29cc31e927103fa29e41f48d5b0c422e6426f846b09621ac453a444b83fa237a1dbc1fd14f20d0e31983b683fb07f425f84f714de0d0c4d085370a72202a0fec1fd0c4213dc53783e7098e25242258448898f11cc2378a7304aa298a25fc3431342159c0fe862109ee29bc3c4806f13da356c05c844b1292034c1208589117a1f3c40f810488970d0c1fbc0cb134107f627b8a6f0f120d0c4d0889f00de27b41dd84c707ee1d644358a690a72112c29a8a750cce29943f48731121222fc42685890b0607f425f85228fd3227c27b8a6f07ee1d641a189a110d629a429c83e90d3212dc0a88979047a50e2225c7890ade0fa446488c5117e24042c1873109be1a6425843f787ee29cc27b8a6f068626841f3825514c611bc225894887ef0fdc3acc34312090fde27b8a6f068626844358a690a721d641a189a107ce0fda3acc06f13da18f432a894924e213fe1208473199913de1a189a10e5215843ac4343913e01bc4f683bb068629d429a8785098e1fa453784f709fe232c421955a89ff15c42ba8a692736298a27bc4f7045e1fa4a158a6e89ef227c1f483e7149a11ec53481b9068629d43c2853500de27b41dd84c70ae2239c3f48a6f09fe1fc427b8a6502be25e4495c55916f113de0ac83e507d23a3427b8a3302ba25e244fc3e707d21c3c49547e9898e0d0c53a87850a6a01bc4f683bb07ce0fa42b782370a7e11ac2c388b7117e2324acb892a898f01bc4f683e507ce18e431f846314c511ae27084e714ca01c44bc434389fe0d0c53787890a7e11ac534870d098e1d7e26f866f87ca103a263c1b90cce299411b856f00de27b41dd8587128622dc0af8163115625e451985230a0e1b2c7a084c7270e2314343863d14e513fe03789ed07ca0f9c06980db129227d4531446b868629bc1f283e707d211ec2a7852d29661dcc10f846b14c6293429f83e507ce283c3f4921708a648821a1c1d10f4613fc2ac935f160509561f283e710fd01be03783430ebe09543378a0e901308dc59488b911d614fc3c483e72d5e02e422486212a2519be3af806f068609544568a630b7616a41f283e70cde29bc404846d14e6449444f86b7244e114c90e480980de0d0c3af825513420fa41f3899108f629a40dc8a790cde29bc3c482370a7a2024a828139027e1a6444f89790a0e4daa337c06f12b2191c337495980de0d0c3af825507ce29e44568a630b5216dc1f2895893230d0c037875f04aa29e44568a630b52009c2db83e507ce0abc9f8895994e618dc3128941a4364894229922c8ec715644c1425584aa5ebc12a80e12e5e537a12ad72f01c20b9c129802b004216c400d828b0ec6055c12a476386ee0f4212ac5bb0b520084070972f05ce16c414582550d6e0fa4b018762925b246455b89b88ec724b4b9793210042038417385b10516095498d80b9115a52942d485b70c6e16ec35b80210b620a2c1f483e708f61dbc41c87631322250450c93f7143925064a08ab927ee2aa24a0c94107ca0f9c5418abd0d3e469a4a0d62b13a120e65628a25156a2b044c3883913611d8e3b19059219a51ec8238329068a47c2496c253004e16dc1578e8507ad1d7e0379319138e) (ReplayFast.packedGroup 6 0xedc4d2863f0ebe0f9c177846d27ae18842fa8444804f04fc0138eb708e611bc40f89b0804f0f14037813f132a034c1dd815f06da15cc3af83e9004e12dc559869913523bc447c88bf0422144c66f4027827e1ca42fa402182b628b456481a1131e0db408385bb0b521adc3af83e9004204143c883a1047626e41e58e9910ae04e445f84b70a6e15749c18abc804316a40ad8a2d159206844c7836d0b761adc3af802b0042009c2db85b107d20f1403782ad04aa148c1ba8a49062e0a3428d84b70a6e0fdc28085a1027e26e42ae8abd0f1e337c20e88ba8b43403c81483252059140601385b7078a01bc1568a05020e1d7c1f383e9053e297c23d8aad0ae214d44dc813f28ae0ae4280451b804e16dc1e2806f055a281400d8a2d0056055c4058aad0c9e146c14f853514bd146e1f383e90a36179431185110b41193e3af84ab03de316a311d14f064a44822f2d147064a447a2d0d123064a455a28dc75f07ce0fa483e907b20ee12ac28d452382b6278228dc51120fd14061dd875f07ce0fa480b900d2036146c1688d4a87ef08f41188abd0aba26e212ac0270b6e0f1403782ad0036056c5168ac90342263c1b682550f52597cb4b8249019e0dc67d9883c84ab009c2db83c500de0ab450285a9158a18dc17781b1a21e421c15d917a8343056c2dd85a90d6e2b240d881a0840b090439941b1878a14141f484b506e212c20d0ca2d0ebe04141b5850516f60fdc8f1417d84aa2b020adc5bb0b521adc015801b034205f408288ef02b609344b8823b2ace214c42b87e1117e081450e81b102ae13f49b541b18ebe0fa42ae8523096e13b409c81b1142908163af93830a725b8450c880b132d056e0d0817d020a1e2c47785a90b761adc3af815b13164ff442988570fc222fc1d089b5040a202c55c8aa90a724e0a1d0c75f0056006c1f481d10cee055cc0242058ebe0fa44da85e50a4612dc2768139153e06c60af964082b71e2c3af815b03625ab447d88592ff20f24457912b05f2260c3da8986836316ec2d485b70b620f941f486bf0d8225f4746897482b71a7c3c5875f07b60fa49fe823b1c9e214c42781ff0eb61aec35e86c10fc220c442086230362349c29b84b70272590419a8333040a056c12d82bb0b420e84414830882fb16ec2d486b707d2006c0d0802b0a02055c25b875f02fa0d6c3b185590c9e2ae412697e31369193e2dd85a90d6e0fa400d81a1005614040ab84b702fa15642a7835b0ec6193c4cb8a1910122872327c78502fa0d6c2dd85a90d6e0fa400d81a1005614040ab84b70a6e1d7c34f85591072188439d890711ea5ab43ad864f0e2920e62808027003616a42db83c500de0ab45e280cf034200ac0ab85bb0d6e163ca7488388ec716ec2d486b707d2006c0d0802b0a02055c25b875f131625c44b297d10ec520e62dd85a90d6e0fa400d81a10056055c25b86250ab220e241ed10f210e0ae47e9417d8faa4c9c2dd85a90d6e0fa400d81a1005614040ab84b7004e16dc1e2806f055a20e431b8625178a479c2c79051017225c44cb817d0a9e24f2415c3e72e2914062b394d11aad0fde1f481a5033a12d20d0c1a107ee16a42dd86b706e214149b54371820a093c01385b700de0ab42d484ab16f60dc40ce965f0c6d0fde2dd85a90d6e0fa4af141a18b7616a435b850107d206841fb882b0a6e578a415c75f05d627e44f297f314010fde0d0807b0b7616a435b850110560bdc1fb482b804e16dc1f383e90a6e12dc0a8891908f60abc57043f78ebe0fdc1268a1d127226fcb4c80e115d20d9450443f78ebe0fdcb4c836b06ba27744ae8a4501c22ba21fbc78b0ebe2ae44aa89d50e2a0dac0708c4d15d25ab413796a9147906862dd85a90d6e140401583e707d20fdc23d880b063220ac93b854f07d212c40d084b690571d7c50e8997104f14fc9b243f78b7616a435b83e907ee14dc4968151096d0fde3af936515722874552871506d61a7c1fb97452d5914061f4850110dd207e12a89a49017154c435471587ca0fa435f86c10e291ed64b287b51241199e06a80d30ccd041e1f283e902be057408343718ebe0dc23f8cb2d1171193e3af864f2a0e08f44b247e9a76604123e5c3e513ba025420847bb8a7608dc3c496928eb318ec44b4735843a06aa385c8a507d91a1e1da83bb00de27e2333ca83115a27e2332cb7b012a273a2fac5670aca26e22f2c5611369161603789f089830ed426088572971157e365870087ef1c343c58734872b0ed41dd806f13c90dc63858c312125048e111878080b301641b886d90b7616a42b286b680b30dc402c812307ee1b641ca8b1a87ef01645bd802b00365874bc4439596f60fa42b184b306b61a641f283e90272067450e89710f1e08f4bf795e714123a3450a412380b21a641b886d916f616ec01585a900360fa435b8729096604e40ce815703a2048c134826b0bc9048e1f383e92192434cb1f90d480b317d402c831d216901662fa812307ce491492883e9249e0f949218371004216c470b889909661eec4158059060a441c19b836500de0a32091c0270b6e0f9c1f483f72192434c86a81230d0214442458899112a20ac43c83072b760e54157907c898f010c2ea84c687ef010c2ea83e707d248c42af921e86e30dc433386870b0a0fdc2fad0a723da175402185f487ef2dec1f4824d0cca)) (q (ReplayFast.packedGroup 6 0x54a42808a4f030e29fc29d85391346549c54745018a6e0bf442a4437886e06141748a8109ee2ac431d857504ce098c13297732b260b844a9844b0ef21dac3b980d1043e085ca8c83b1147629541cc83d714d50e661dc826704c6099417e8795047e458488a90ef072e0e6419d833d277113de131826525c1112e21b818505d213dc225895289ef10dc0c282e908e611c45404483a8c24fbc225c46d12950ba6076865105d110de0c2959304c6099417082170ed64f120c2c265076e06145e5974304ca1d2485d43b784ca0edc1f38fb5056a41ca1f3c2b3057e3f2a1dbc2652a8506161db89eb04ce16ac2dc8265017210dc4fd86370f2a0be45bf91852222457484489e9072e112c4c989e307ce0c8c0c2444b819650d4497847313ed10de21b8993076e27ac13294a3019611044fb892f05ee46148889089230645fc23780a30c16083221bc02504ca00640e880cf088618ccac68a0313ee14fc8c490b7056644da20ec26707ef48ec85b832523990f9e1db89eb04c60da41b5835d12d627fc54b89e6876f0f9c4f383b713d2099c13289e30606427488e82b322b90f9e1f3826704c60fa61a983510ed214621f3c37513750f6e283870287971e1c48a43b784ce099429a89930b7a16ac4f1937907520eac5018213043e088c3b392f5076e0f6c1f286b707960e1409f896a87cb099c57990bc8797099c132853526f20ea4109821f04460eac3b392f507b6280c1db8993030e27cc29e87bb079627da1edc3bd00325a6c1c089ba8797156482743b79326278c133802900321a7c4ff838512d6055c09f8b492025061e0e7818687431cec3a98738872b139c4f743438a061ac43b8962e866b0eb41d4861b10e5046e0e18535075e1a4c3b3811b062d0cce00d8e1d0f421bb433886890cda175c9bb42778b323cfa135c5e30b9217e212ac5d50b8e425a102c7790ed61bf20f0c6c70be1068610b821f03e9062e3c595d70791062693d918e830f099c1328725076105f612084732975006e00d83e5027b140c207413b8f421bfa082c86918d5036e41f87fc80e31dcc3a5406f876a06e471640598d960d5a015c7890b0d009e3b8874a80430bdca7e401b8042009c00d80210afe00ac1a1876e8057009c038895d0ebe00acbfa8d9102fa2a32015c02700b22a34013802b00de2804038895d0ebe08140be4059917a1f3c013802b00de280402c898b00e2257411c80210ebe11bc10287e5017a2b0405c89b50c6620aa015c027004200ac00dc01b157100ae038802700562a344ae80db08e605f2015c02700e225740158ab908de036e1e280590ebe23bca614071804e1d7c0828ab901b601c4500806f298601640f08020820b4f7c010407181b6009c02c898b047a1d7c03881050f2e2d14175936281b7009c01083e507ce27d4546846d06862b02038c02700b2262c11e83bb076e2a3406d89dd00421e7c013805913161c8c55485710ebe5eb452293b303c209340ae89b5027e10da02cc0270a0a1f2a013c02700b201c42828664820f08f4b4f405987ca12140158059004e00842dd85a90b6e16c44be823d020e2a743af83e70aca1114310813b14fa11b431d8b9905f20bbc2c2413b8ebe0f941f388ad13ea27c4102894e820f0d0c010402b8042006e27e855b2ade00ac00d83e90ac6120a02cc02700422a6402c89d509de09da02cc07113060f941f48e8d147a0d9c0ae8723154a1d7c4aa823900b21f740c5806d09de2dea02cc9550cce15c434388330f72041cb2781bb0602549c52b4027804e14143374027804e01644b84107935a1a1c4aa81b90cce1ee202cc15f030e009c01087230ebe00ac00d839502ae265c02c8a191272068450e878f09ee250a02cc027030e006c0158157132e1afc0af82310312068450e8eb70f1e246c1ca80210e521d7c1ed83b714260784083805916b62d0409e813b0aa219e42e28a190d4a23a44a141e186b623bc3cf9696834312ec010802b0a9a156c27e8c0e831300840c4946f143906261f283e704aa24e44fa8a1308da07820c3c027004225c40d08187286a28740c4893904ab11cc0f0c343144906261f283e713ea112a0c3c0210ad20164a1a8a1c80b3057c3af83e90f1e08f45ad97512d3d009e010802700b2061c0c48983034209540f087e884ab0f9c1a18447130e032c239892083c31d7ca6141a186b62a444774189830e50d40104187804e008402c802b00360fa40ab8965096612dc34c818709fa260a0c3cab313021d7c3c7897f0a7622ecbf988f5020a3bc43cf836112d225d4bd68921017a58aa02cc5650041009e01085650ebe009c5bd806d06da0fa425884b30d32016409c81890fbe20bc19940278042009c082879106da078435f815f04761e441b6875f07d20f2c74c885310ae04e447a88bf0dd21a6425b85370ad2156c9c189ac804f00849d9815f06da1afc010802b0036055c0138107030e08c427e89ac830f0db40af801b0056055c3af83e9030e1f743ef87e3113620bc47c95571b92159425b86992bce1bac3c681a1066a09ac134833307ce57ec46688d51122219470b83f320a906862f09057203e056e2e38043285d041e3af83e90f1e08f49bd81870d321f8425b88bb0a6e337a013c01b0056055c010813f09fa26b411e878f027e041c0138924820f0f1403789950e52041c1a189b0820f) (q (ReplayFast.packedGroup 6 0x61c0c285ab0b72099489b94cd149e06ec89d82c70c6e4f9c1cc41bb830e00a401282650032189466d8a59019e10fc2a141b3830e00a4104818504ca06ec16882090052061c0dd818504ca06cc5258201853e0e0489b83b708860b4a0ddc185133e269c4ce82eb0e1a0a7ca2481bb040221244238841135e213440d884f0a4a533421b841b0a86268a168ca6714a61e2c175829f0e262d8c1629072836706e4014818504ca1e2c17582350672389a0c3c029030a099c132818707520f540e182d105d606cc51c8999046a14f4422833998ea52820d9c38704ce09941d587670752070c0c38029036614dc9f1833b0a7e0ce20d9c26704ca0ea40e183b70172061416882eb00521e2c0d983ab0e12389c1b283978c422f2a1b2c78b29521cdc121823b121626ac4b188590a1a0f241b289b2870f099c13283a903860cf6012801905f10cee4d3853913550ce629e8aa285a3099413183b705a20e6c169c26505a641cc89d82c117950b4e0c28265059a2f2a168c26704ca0ea40e180b90412267c014818714ce14f41ea8a31042606cc1d587670e1206141dd82630886164c8e6913721fe29ac19e82d30f121fba014c9df030a16f413385ab04ca28ac0148a5d053e44748398303064a291c89e83e50d6d00a60c2820914ee0bac132911106720d6c1048a77030a0bac13382650752070c4db8235078e213c42b8187155615c41ea8a4703660eac38483bb04c600a41c38ac70f221b0446282d321d500a61048a77136e08d45158185077600a41318019131a055c0ae813f04220b448124339830a082453b82eb04ce099419c829f14ba061c1d483d503862aac0d98a47136e15c411a8a2b06ba0cec42b83c68673082453b826704c60994871911d224e0ce452383e526ea2b1c1b7898c8023004467e4121872e0484184433b830a0eec133826304ca0d748e390f3224e0cec1688210886f1e2c6ac94b912450fa60c2826304ca422483982cd20cd0f96133826306fa162217dca5d0a72294a105c7a72f31082617d85ab0b720824a74863704150bee17d820929d2275a1eac26704c609941d583a90ee25d521cdd0e320ce0aec8814381830a098c132829f21c50bee2d585b9041253a431b85bd2ac22a5435b82fb05ea082c1f28a2085f716ac2dc820929d218dc1058ac285eb032c1db420b830a09941778bca8413061413385ab0b7209941cd83e907aa082417d8a3f041614d451786370c4a0a7c89d420b85f616ac01285b904ca006431b80cf178908261cd82090faa0f5417a820b14410bd610485bd04ce16ac93b84bf0d6d082e3c381850c7a4c9c49a8a1b01a6090423983d30f4a09341058a9512dd082e1b38437041508261ea839b030a0eec1c08383089618f43c38459126a09344b780d30d8208e421b8a0b0e1e0bd4104876511ce206c41d931d072e340217ac1850c7a034c11c82f507763aecb554437830a0eec1338265030e0eac1d48437142d11661cd83d507020e0c2d585bd0d6e112c0c2845905ea099c13283e50a6a120c34f918e8907099ca578a5a87cb099c014801902ae0f9434f8b491366262422dc13f20251166133802904ca00644ad81430d3e24fc1f2853502ad112e22c82fb0896255a22cc2fb1441112e0c280d304ce099417d8985157e08e40a18a59030e14d41d48aa7135e06cc2b8853d12a10f561cd83e912be291c1ea838108960bec56143d587aa16f413385ab0d6e49dc51543e984ce098c1ba83e88897263411c83d5158e1e340c2863d01a60d9c2259321157611cc105444b8f1a061431e83bb04ce09940c383ab07522aac21bc709036615c4b5543d5870612fa1dac24929b50e6e0c285ab0b720994b3182fb0c6e2f2a1ccc99d017a24fa17dc0250032534417cc0cf076d0ba612783d48417557445d8837118622dc2b783b92d6e1b04680884b14160e6c4624185830a10dc10597730896146423784f712ad082e21b81850416098c13297732b264b8417089290ef218e43b58957042e546449d82e925ea519caaf835b123e256cb5b893485d309944a2824305f2445484882bb11c9082e0c2826704c60994ac992e105c21de43b9821f2a320ec410589d7138a27041cc89bc8417061421b820b05d2564c3bc951904ca098c1708225042e1dac97083b5147e28c43c992f528ce557c1ad89731486281caae88b710fa58dc1fa82fb08b259d451b4459aaba22ec47a84e71de2057c193810685f7099c17d43b5830a10dc10582672b261dcc132826305c2087c1d892e1076a29c4525839914190ed613395930ee6099413182e1043e0ec410b876b25c24bd4a33955f06b60ed44b7824d2a9254d21dac267076a2afc1cc8a5a876b099cb5b898512ee0e6618182fb85f64582174d5930ef25464132826305c2085c3b582e914c2272c51a92f528ce557c1ad897b15165adc508420b886e0904078856f030a0ba413182650f2e082c1da82fd090654a4280959305c21de431c80d12a320e6451a43b58a3213dc4eb80d50482098c132959305c21de431c8773043e0894a8c8a3f076a0d6c1b18291012a26121dac797076a22bc89a94c310ae14dc26f888108b611641fa841b09b614cc54d8aa70d86058c28a420b830a10dc289826704c60994ac992e105c21dcc1058a588a330ba4131826525c22a1a289c79704820ba413382fd27de) (ReplayFast.packedGroup 6 0x1db43a68c43015e397c78587750eda14dc3a6821b044607d478885770af615e41f5947b10be58a43d9930b1e2a3c8c2fb84b3058a18942828e0d173a587c09f8f130a2231623eec7750eda14dc3a684ad0aee15ec2bc87dd0fbe32bc65d8cb9197a13843128f6a8fbf15dc2bd853d0a72304c0a88bb11e2d1f762bd84ad0aee15f46628cb7195a332466584e108da3d7a3b0c53918211d7e2bc857b0ebe4c2c3b08e428e6319e433d87e31cf10aee78f87490a6e1df411582e70fba0aec39887df1cca37fc3fa813911fe12dc3f1cbf91ca91f7e15f8e0c8e63394c7628e071a9a1fd4433832f0e610aee75e8f1f04561df417387491e2214dc3ef84451806288c32f85f711aa21941f58e651e920aec75147df9e2254c43ef865f0bee235443283eb1cca0acc75147df9cea0acc75347dd9dca3a2415f82b31c423abc16095311ee11f3e57e8af50a722bda3e5cde12cb23bba3ddc505071d113629b8c0310e6113231dcf1f0176472cb2c40d581aa18ec31293b68f7300fca6347b7810200b231fc24309c21afc31f47b59c420c94704479580a63bf23b7c3251cad1d960af81068ec711b45ad47619eca0cbc73c475f8ebe391c71183251c611d7e7598ef506463a223adc05300aa3bf23acc7191a891d4e662869f19851d262e285c91d111d1e315863108b11cee31686350b511ce600a801d0162025c0d18cd88e6701143344489823e1222391c5d10e5e1edc1f74719986a14f469d4715817a548a16ac2d506b11c463d493168deb45f4843832522b51bb6821902f064a40422abd2fd1a7101a62ab80c50862111a032c06900c91bae29e8d2e89271e4ca0643b78e361ac43cc83b7116a12c49fd862d09261162370c50f2a8d1b0e2db81f28d7b02d430e82ac8d77070c0fa46afa17a0c9c84e469381d600b2343d4270a4119de23896f28cdf172401a866780aa03fc9a58df48ccb047c245447baaee10fc23d46538ef21dac37f45fd8a9213b42c8821501ed043e061810e8bf717f42cb85fa8bcf179c595464f8ace071417a8429019a111a31fc36b16ae243200dc01b1c3518a600d88a08a4f006c29342a780360a9a311c01b0d5d186e00d94dc8beb006c5f645e5803621b221ac01b0869125600d8494879f006c1e745bf803635aa2ddc01b1f0116de00d94e48b63006c31445a980363dda2d0c01b28e1164e00d91328b13006c612458580362b922bac01b170d15be00d96388ac7006c68e455d8036562a2adc01b2ae5153600d8da88a6b006ca4e453180365482292c01b25cd148e00d933a82cf006c0b345218036510228dc01b29d5146600d88fc8a27006c934450180364dda27bc01b255513c600d930289b7006c38c44c980364a4a241c01b252105ce00d8172805b006c0164459803616fa225d4592e1110de21b82b31f9910de83c82b51f710f561ea8fc0883b006c1e1964d2602547a1f4cd3504990f96b2d80b687b3006c0438d9502250f5615f82c120150f363b09084879714c438f42218d9213e4aa341238442048a1e4c26704c638a217dc23705f50f1e07183d88777007c47b43b78e361d1a1d4c5c92bdd0e8627c8e3c854716f415141bb8b7a06ea1cfc4f11d410e663238ae8872f1c6cb9243878a0a2b421c0c5d50de90d962e48e02867b090c1cf40798d8a01e219dc54f1f19000e0018eca8673006c165818527110bee3c4852085f314f4b4942f58a9e339a169c35b0dc10b461e28930837b08ec0de42a38d9e249a150c7890e2108262b9865283771b3c95b418786c656520beca292e3500a63b88358803308240148019276605f40c28265037653520bec26704ca00649bc8185041224fc176818714b205f452583e917960edc888823f0c42110415182a10eb245fc1069182830f0614133826500324de4104893f05da061a104c2f500510806071880c8367099c131815d02be27045b689cc830f18cc5e5417d80324ecc01441638f2605f2014c02900324f7c19e402982c600a4133826500324de40c2829f14aa061414f82a1054609945e5826700324de41db83e9088218cc8c1917f14b24614236820c82c700a415983e88053006419e931904ca41cc00c818500520bac17782c114e218cc89d402984ca444200cc0250032058c17c8bf502c606cc0c380290412061416882d3053e0802169c99d0a7e2952168c99f0a7e29aa100c18504ca0bac888416385ea06140b1829f04ca082488881bb830a0bac176894482c70614104818714960bac014878b036614dc2d585b9037618dca518a55079a0bec4298857038a22743e89583127e0edc29b818504ce098c05c844128b653f429785330b02293c24687710ee64a342318a51044a13241ac8163145d06ee0c28209030e292c1758265179506ce0c38209030a09940dd8a4b05d60e5c0c28209030e06ec52582eb036600a48c485610aae29545298243294106ee0c28265040106ce0c38209030a09940d9899f133a0baca6a41b38366061c0148209030a09940dd8a4b053e06dcaad9073226e212442388410fda206c4808d390796251453893e714c2533416083e7088644ea0ddc1b30052061417594b9109e214440b88411022556c0dd82d10576153c85b42d1830a0bac01494b9109e2144420955b11d60b4401483a10d32061c20e8a0a85a3061417582651796110c1db41bb8366)))) (q (q (ReplayFast.packedGroup 6 0x2ec2a08145000a3c6411385770af6086c1268d3502ee06a4257867d0a2d150605d851f828a147c1264301800a3c6473c84a51c4502ee3b6877b0dfa0c040c080051e32128c78f81450176399473c83010b8e4e7a243c14528f502ee0a28f1f0176121c67e431f8ba20c7a28fc6dd1e3d145e7a78df72af63a52115c22b1c25121e96a848684570b147a44145828a397c79182c11d7905167858e5f008605140028f190e8a175c78f85c91e2208ac7758e410a3912f60028f1909523cea0a2c1451e49121e01a8776828b08ac7758e5f065e38d40948145000a3c6478f87f51e2238340f797c30956067478b8f0b1bca1b7428f8cfe828b051477c4301800a3c642578e2484570c04b14822a883f2b7c56d84e115c508ae1158e24873b004ca1d422b800a3c64257814504561dbc783422b8fea001478c84af060208ac19287b5000a3c6420f84af0739107e00284431e310e7677282c11ee108ae1ce876d000a3c64257877b09be1bf47448f1f0e921df42bb857b1ca608ac6ec819d1cea19c432f8aae873b0014b0c8f1884573c4436e85f911aa219467f8e64844700142548f18835f39e425e8e48828b051472f41a7808e0254b034145828a15020bfc00509563c620a2c0bb028a397c1948e24828b001478c84ab028a15140a2822b0a823c7c37281390fea001478c84a506b61dec113826f06ae086c73c8dff1caa01240f781292c0e0c5c0bb81af0b5e3994af892bb1cd622a468c4145800a12bc78c4005844e15dc2bd877b000a05140bf81a7073a02ec256826f06ae107c243835f06da358c6b384e30445107e78f8005083e395c70f8efa883f00143bd8227073a02ec137835702fe12b40d38f1f04461b94126439d82fe3c7c3a48517094215e42c1841f1cca39e474486790739107e2c1857902fe145c2508f1f0e923c44a3c8f4f1e6e1b7c33c841f0bf1160e2bc8f1f0e92001472b94791df515e60028ef9028a3c7c3a48f1106da17e446a886507d639941958f4e8a2f14dc28b84b08a8b3db41958e7c8a2f145c0028bf924ed145e0bf81a7000a3c7cb09824c883f3c7c3a488d511a6219446d83eb0c0a3d3a0bfc17f300a11fc3bd80050eda1bfc20f8f1f0ebe1d2412686df1d1251e47a7417f828a107c0bf836706be2ffc28b417f8a2e107c78f80bb028a38940bf85451cca37a42e48e03081a1fec2c18f288a8b151428b841f1e3e02ec0a28e2502fe171c9d0947910ba376494b840d03fa39aa2a2c41f1e3e38940a28f1106520db4732851f2741145e20f8e25028a060c73e81451c4a107c0c18f1f0b920ca4a3c8f3a883f3c7c0028efb0b8e395c2a29478828b001420f81451e3e145c9598ee7027217242bc857b26163c0408f85452b3d145e20f80050ef6089c28b80bb04de0d5c78f81450b92096c7888e250fea129c9448e0b1df63c0477383dd1a9a131c340885d2c5a3bfa20fc0050ef6089c28b80bb04de0d5c78f81451e2218ec71281a7095a4a2420f86e5049a0c747778043144d18ee002877b044e145c05d826f06ae3c7c0a285c91c060ca4acf880302321f646ed8e9d0d161a8a28bc487028a145c2a0c32b1e49145e78f8145090e1dec002876d0dfe1724a3c8f1b1e9d121e0028ef8828b39940a280411e3e171c24383ea863f0c9c9c941459e3e171c1f9848702720c7c0028e57028a376478f85c707e6217c3d988670fb6217494b8f11257617e473e86df081a3a24735849f03fa0d842a04487800a395c42f87b31e3e171c7888e25063e4aec2fc8e7d0dbe12b4744431f800a395c42f87b31e3e3c4405d8e890dbe4cfa0a2c1451cca00dc18f41459e3e1d8c0a28e251e220014113877b006a172418f851704de014c1ab80752afe1f1c7a788d7095a37b424345178a2e02ec02a957f1e9d0c7e78f87631e2218ecb2c8b4f2af6219c36f831e8ec73c7c0028efb2cb200dcabd886725b23a2a18fd2d91d29069e002876d0ef63c3a0a2c139034e1d8c5fc8f1f000a051477d8ee70b8e04741f883231cad051609c81a70ec62fe4019806d1e3e1dd43e187c70fae219c3e5811d063e05123bac03300ea3d2c3ca4763800a6014780863b1e6d069e09c800508fe601405d81a72af63bea0d3cf1f027201b423f98050176014c01980750f7a4a5c75281a70a221d8c601863b1d460b347624763800a3bfc31d8f2e834f001411380bb04de086c09c81a70af20a645d947198e3214fc29c8c328d47583408c83171d39151672f8e3506523be22a0ce792bea388a115c321063a3a22111c0050456089c10d82231e0639f4243d289083d113606595fc883f3cec77985d5063a51e219fc04702ad0c6e6a28d3f0a7630e2002c0050af615f49c5840f000a0c6c2bd857d2716104a18dc005051e1414281876d04360f5c1c942bb8b5a50fa002cf1f1d1e001436c82bb04d623544328dd31e150aee00286d91e3e3c4473281d78b8e1a8a002c2bb06b614dc3be877504561db410d82e707ae0c6c0eb8e25000a1d34af080af0fba113414a833f1795075e78581391e3e075c2eb87de86373c7c7888e651ca6171c1f5885f0f6617dc32f8e7483af172478886990a6e15ec2bc83eb28f62174431885f2c5221a444888b30f664c2c345851d1e2a17dc2fc87291e66047c789831b0a2216742a28541090e107c0eb87628fbf14dc7128f1f0eea) (ReplayFast.packedGroup 6 0x1a74b6d867300321d6c3d090df0ce20f3c329868b223a0c743afd47b22591d6e35c869d2db619cc03d948502fe19c437286df0d461e6c3d3914b291e14fc5d080a088d71e8499c846b044e0a323a4c4cb019e16dc6cb47398b8e114c4674737803a0a4c3988d0c8e67551c38185d70b511cc600c8773011e1404bbc80d68e2712a422346db803200b414681c706160cd235cd0490faa5a12357c5b7035d1a96094802c82ff00640bf46a3981a0bac6044673a1460acc16082bf224e479ca988fe289bb06e438684dc879b19cc1e6469580b6539a348c329065a426a347c48325911a3684d8fdf23891a0660d8bfb2365086610c8229022519f649b894710e919e66be83631ab919ce1978b588cb71a5467145d58ba600fca7a45d1818600b22c7d2ed08751516a2e80b9086e424415c91148847108c18b452f8c3210ea285d2dd283a4c2a1efc4310a5d0e9618e915c8667072c193c1c700590c7e3d985fa860f11042a1430589f20cca177c3c102d206ba139c37f03a71b2c782415d8a161abc809411da4ea17da031c06700c606ba04dc1e9029a096a02bc5d1007a19ec1ef811d257e0c7c193863b10ba218c118939503a6045c46d8ecd060e1a940ae870f0f0a1cdc38988eb0136015c3f94147a41e051c85d8df911a9051e85d923d05de486c2069237245a051c92086dd24ea17ea0a3d20f1c7e48f40228f2104e641447768125028e053495142efa47a1724b9d95fa84c3172405480451e42006446688d7100a0d94828805d005a179408c81292466473c340831d04c1017602e807d00b608aa143c09501225604336966484e742ec2ea82872206047c1399232850f42ec2ea804107e6217c3d985e32e7617da08fd0bb051e047c19191cf068a0a1c1d2411f823e01041f9885d022e0fc40bb83a5066e0d1418291ce84e709cc0ce82ef20a109ce13984a720a109ce2a2923d0b1e0e3c32d8337241e04d43448e9b2206178c85d85c9007e0fcc42e885f252e1ecc139458f8db242ec91e85c9007e483c1f9885f0f6609ac88183a5068a163a32dd0bb239e0c8c32d42efa41e05dc85d8669239e0bbc96f46698baa39fa2a2d0bb241e151409a858fa39e0c8ca3d4545a17600fc91e828f2206463470f95530646217415f82b3239e4a5c7fb913b25be38fc19b81fd24350bbe91e8c6d23ce175419b803f02ee554c959885d10be473c94b87b3068a440c2f1827384e617dc177918c850f017c14585af050e42ec79083230652473c8f3890f062a3a6c0d181c7035e0b6c89d82b323190e9685d81391d2217a42d7805f051e0a1c790865b0b1e0c8c1c786f7239e15141138e9b074a005ca0080968cb7483ca3d90ba8c77230499596568a83011c2a046058e3a1d2a2f3c645101a4a64b5d459f816206ba0a3c10b0212051c0d745838d925dfa2bec6d502ea344c3d5802d0ab6072c0d7406597c631dcacd824c800b0014032457b800a19a22bcc0050e6515de00285e68ac7001439c4545800a1a4220ec00508391506002969a8a4f001456740b3800a02ca292c0050cb5119e0028466869f00141a7451f800a149a217c005085d1466002905a899700142654517800a1a3225ec0051f4d122e00290d08913001435c4487800a4b02211c0050d1d0ff6002935c8603001429242bd800a54ba12dc0050a3108b600293be845700149634227800a4d4a111c0050ce5049e0028126843700143c041af800a08b20bfc2470ac5051e00281e52d35051694c8dac8177114c02a888f08f1004600282630e7a1d04316935308b100160bf87f51c1a051c05d80050b8e3c7a002c51702fe150405d80051e323c7c7128f11094a39c41f5885d0f62004477e845307f606bcb0c40118176150478f817f07d6218c46d885d0f620c0428b8e711c4a00440a280051e325814735840d1cfa12bc74486792b7106a62ce859b0846002c1fe417f82fe216c05d417f90be1ecc0a3854101763c7c78885c70bee197c7294147890e02ea06cc473194d02ee05d8f310022036479d840d1e52001478c84531e5e300c21e85171d463d2415e8e1281773c7c06c8f3b01763d3c008806d028a00142bb857b0afa34ac69481470dbe3bec0d28bd1047a057ca468cde828f051406c8bff1e75036605d84df0eda1dec37e80bb0a3e3d3a05dc0051e32089c10d80d9017612f426f84af035502ee06c8177000a3c642518f37002205140ce8e651c76047c01f960d0fae02ea06cc57b0aee088c79d8e65000a3c642578e3b028a3c7c7888d350f7102ee40088e11e3d00460088e650022376405d81a91bfe3c7c0bf8e2307ba00c46ea8145000a3c643ad85c70a8a05ec254849d07e63a2473c885d10ce218c398811f10d222443ed88db1846122424586a5028e026c36d81b90e1a392c6018e71013a1ebc2cf825d084603647244011890e02ec008817f1c7500462bc803504b606a405d8145000a3c64115843d1c263cbc1f0809d093a3cdc08f8f1f0eb600422bcc1a91bae0afc6ef41a9835215022a2c145000a3c6473285c7273e39e42518bf91d120c7c72a45419cea121c7984517800a10fc78c41a9800a3c640a28f1f08260fd477e84431886145ca3d81a88a2f3c446ec8e651bc6394a0d4cf11028a001478c8de919fa1ff43d98e0108863d2205dc0bb1cfa121c79d40bb817637a42438dd88177)) (q (ReplayFast.packedGroup 6 0x1efcaf682eb10ba0cdc1a2800d00a2166c08b96bf213a048418493e1053e30aa082c2b52a62015c08e8093000e095c22090ab217241cc857810521590cb6857845321590bae2e3942e856b047485c80570222024c00382eb04a653a41eb876b0226109c06e8815086e197c15a8ca885d7024c00396db2cba0cb415ac11d21623ed485682b508a641cc166c6bd215d0a860d181950995097e02985e3006e171c150422199ea104a02bc11d014242e402b953120e60884858865f04be0dd416682c9852a5704209425fa6420474b4286b929a23dec319844301fe2c541d990b684430474855811d2162028485c80572a6241cc82495fd0caa0b347bd8295082617bcae0837d06f601ec16486710f0608842e383dd01fe57f432a811d2a6241cc12f8e590032182c48195ed0e8e110c42e885f00a2013c33a90b710d2221c3fc95bb08fa177c2ee823d0a290b361479067059a0aae6da90aa80af04747da82b520e62054309801501620aac02b82eb299e093ca68811d014242c4a5280fd0ee601ec1d683832c0e4064573845b15990bae02b811d1f6a0ad483986130556205405880ad2092195408e82b520e61af485c80a1216203f4175866f052a5704b298ee88cdf0a3c8338db321550bae08e90b1215e42b4232845316be0bac58f42ed8b8e59ba02bc11d1f6a0ad483986130556205405880ad0046007400a90b91cb2396c72e8621014257f4b4282ed06ea19bc1c18d51051a169c2eb844b052a0c5c85e90ab213a1cfc36e8223216a404c20688ff00ae42b2337c61305562054011968505da582a1d9cb0f0a7e2b9a176c38306ea01ec1de879f08462472150c8070bee0bb49a5411d87660b04050811d06ea0a8433982952b821b6ca988f9b245a48f4337921a8db70acc12b91391f0619bc89746738542028408e82c1051e0c14a988146860b0acc12b913921c6178c36d8dea85430ecc050811d06ea0afc7f78ff505420a547b995c10cde3faa150c28f1f86178c2d88dea823b0ecc1de82c101420c1439c82a101e22084079825329d2132cb2181af01be19cca988ead1f3648b491e9103006a17242f1805326960472339c2b31f061cc467a867285431ce499082b32d0a19b4a6794d1294a54c4109877304ae3e0c1d7863301fe2c1458a8aff161e0a8457347398582001c35c810b29d204241eb876b08d21cc435e9531244a48b490d845324ea32a2398c2c1056644ec12b9139225e110432f913108a632a235cc0452d0a533ca68824f274d0c161de82bf058200641f38ff71fde3fd440a801d015a044c2b196851ee6533ca52866f042a01ec32286431fd60c14205411384a6044a339d0e3178644b21d9c2c10566028433986b90e620a5439c80f101e60ecc89d8f9b245a48f4054866f0552486c19a8737868a57021d9c29505660284a98825722723e0c2e480350cde44bcae08337068a447439b88e1298a09b43fd859b001a0eca39bc73708311ce635c86730e620a5415980a12bfa19b4a98825722723e0c337912f2b820d1488e912d083251ec39bc325064644f4256902a8e630acc82496db01e21954336953104ae44e47c185c9006a19bc8978cf521c61c4e02985e31be11ae633982b301421ae4049828f2bfa195433695312272438c2e485e30bee1b6e46a88651ba644b235cc2b320925b6c003866d2cba54c42208257225e1c4c8984673857e0b0405083e71fee3fbc7fa88150c26007405882ab0ce604447b990492bfa19bc14a87311fd619c4ae087671dd119ce15f83e70b92197c3399049051e3f0c2f185f70b6323544328dd31fd10a0e022805f0b61028636d829b0db60284141869d0d711b6e05086bd0db642bc141869d01265b6c0038543215a42c4389c45306591b6e141869d014219cc14d80a105061a7433986b9adb60444a98866c8ce70afc16086bd01265b6c0038543065a19cca9889408ce73fb47f584531fdd0cb66178c9885071ae4141829a85b30cb485e42838d72020c0468283014219cc85c82930b6259ac16c87d507a647cc3d2960b0896175c36f90bc85b3028414186b9011a020c14985b12cd6184c1558815016242e435e86732bfa1cdc16c86e50dbe42d438990bc85071ae414d86b90106023415f82c1014219cc14985b11fea3fdc14186130faa0f4c8f987a50c6e112c2eb86df1ff116c643980a90b5a1b6c15442838d72025416495fd01420afc16086731fee205430980b105561cdc141846ba8f63fa2110c441215d028605097af044241cc15a8fb5056e42ec050867321720a6c1498083088242bc2d890b508d61b943ea83d30f4a112a2d8c40d215642b408290b088d757f41108e5b014219cc23585b1216904162e38df508a60414466422187ce028414d82c1056644ec3398093012a110411093270faa4d041e883d323e6084c3b387a50886112c89b8533225a2e741b6947a8443028414d80932bfa195404a82c905660b0489d83e7088244c4149805f227219cc12b875b0db2088468685fb189e233446a912f225a1ec443287388eb70acc141875e8b631b9416c428386d20db4ada40a18ec641cc85c82b51f6a0adc85d86b90d3a5b6c32a80190eb61b643d08cfb0bf6437c33883cf291e23343bc86430ca6311434488690dc211042d8869909be42cca7190af229608f414180a08ec70acc89c82c10d72) (q (ReplayFast.packedGroup 6 0x479c9a082870871023e004808f0c8e19c43b380a101362fbc05d92a9043e0eb4220821701524dfc32a8613059618c4221941d03c20a5413a90f7241a3e442e4880684eb010c6e988670f8e09d47cc9101245603fc029807284eb0bac2ed85e32f0a3dfc87d90ff21f243f407f85111619078600c80452a3e078430d425fa3d20cbc82540bb811e002432386710ece1e0c050809b0caa0b2c318844308824a640e4825f1f3248ac911803501fe02ecba5921884bf172412f92051f2200d4333974b2401097e2e4804305d6374c2cc85e10bbe177442e886710d2208cba59215242e484c7868f9301fe57b43df82ff00160144027823b04e9072616d80a917de184c1e18019008a017c01681c7075a0c4409684590a4e09f408580cf0a4a025a04dc2bf1fea0afc04d8fc30012023c32a82cb1b6a3fa204dc09b0222024c15f8ff50b923fbc15a809b811e18cc15f8ff50142002416d808f0c8e19c47f794a501361e841cc81c91ee60a6c15f85c901fe097c7f441c98012023c05082db07320afc04a828f1fc62f6c15f846a820b0c7c42f409b857e3fd42e48009011e191c3388fef294a1e843d3809b1ee600d407f8667162a2c1c5898b0f1fd617bc121808f057e0b0400c87470cd607fc235409b857e3fbc2e482a6811f002404d80e10032041470882e70ed61dcc047807b0a461aa4bda41058012026c166830501260a6c13c809301c20724082430581420b34004809b01c2510c17b830486f7032428d928f08250c1697d80a917de006406484410826106494c806b27164a3c01684f90616222a17bc0a917de0b7407083c30032011408583d9038e149c264812d2dda4d346a842cd81360afc7fa8111012617247f782b582220a9e0038feb0b6237d212ec7410979026e12e80a117de0024165809b241a48142e4865f054e104c20c8f9101fe201c87b84430882482ca0e929924062e149c58511099e481a153c25d014202a404d9205241a197c5f7861300120064022951f0882070c22192992406482c15390f70776178c04a8083052637ac01688cd11aa1ec444696052402103416692092c8a18dc2c093b31b160bdc23e42a7815211049018bef2a3e070c1e1805f056a0dec900828f08a64d045b982f71af5026e12e80a117de184c004809b054e0a54b3283dd08860c121eec3d123e6085c708430588320c1431b879f143e181437c807a860b106420985a3011e0b9c27792ee854f0974050809b054e0022082c4130bde01ac20c8441253204149c542a78152104c16d841909de4e2c22081448137097405080a917de184c0048019008a547c0e18443060a0a9c1dd809501060a4c016809b04921cfc0f0c12903e9026e00c8045005a547c04d86372a4e0c44185852308b207841c6409b8032110ca8f81c30786023c1738217013607d21ddd51f07865994438837a854f0974050804508862fbc054951f0386184c00483c3003209bc16d82dd00be16fc1bd828f28f60f7413e85d7054e0eec3a0863687bb49dc09483b3826a12da1bdd51f2cca092408e430588824a642218bef0152547c0e186130032001c2068e3f012a0ad414982cd0c6e549c18881290a4637bc0fa42cd80c2070c00c85a3011e3a0c17387ab042e07d42f28129163a1cfc1c642b59c7e10340308045088602a4a8f86130786006416d85ef271613c40f484b90bae0a9c342849884eb1454212425d857e00247f78fe91fea197c165825d1b6a3f0a12ecff504ea0f14021865f05960bac6e9947b0bc2219c42f8feb10461ecc17f85fb01fe1b647b980072ed2097213ad66504f23fd432f85c91ba651ec42f87b30bf61b6412e8f73053603fc12fd78b0f7d097604a828f2df23f8a12bc5e105d5047600c951f0af214d46cb40a18566028489682b30012191c33887a125c2195489c8a29008651ec17585e1225e4e2cb8193d3042e533c9708007012a0a3c13c8bdb224d02861f38009003202843e98117a8025a0c047807b2f8217a4311866081430acc89c80090142095c896865f078a0b2c021947b1b6a438c6e982eb10ce217c2f088230f6644bc17f85fb01fe1b647c18007012a0a3cbb496f9224d0286b3280091452028414d86db052a01ac9c5827904fa1064082c1b509f20e32050c2b32272095c32f966500120c1404a828f04f210e4893405780a600dc03987bd0f8e4a5c43382750b2e240a004c105022e03cc08e8057219a59ac05090b91ef642ec00482b720e602a415483350e6e419c12f90aa822f015c33680a12bfa5a1414a83752b82002602b811d21723dec85d90b1215a03fc15b8d0b20e600241664105820a047402b966b022e024c085800707ae1dac2138007023a015c866866d217642c415b90730d7a0cb46544117823a015c866866d020a59ac02280a10d720a3c1c1844b023a015cb3590b92176419c2e182b704ba178c83985f70d7a21cc95188cd11a242bc2ff85a50b6a4ecc46c83e10d6e189c3fc869b2179041602b866d2bfa024cb6d4057820a015c08b8121a9d24c646a88fce822f0ad408280570032045c09082950c5618c422084130a865704184cdfd2715048608b82b500ae047431980cb0886452c351958d216e14fca474117820a5b6c14a811d21723dec15a953104ae197c83980b900ae03c4050835b089a1064855841309be171c01b96592b82) (ReplayFast.packedGroup 6 0x1d321f1c5a907c61cf410d40c78b1e1162060c0c1018e00b21bdc71b04350c1e1e0857c844f007c113415ba222461487591810146460a027c04f0a8619b4183965301e6056c30995312c6602a49bf837b0759013e0ad8543021619b4a98804f26fd056e000918b27e2150c33683070caa03c4888918502b633d4220918108f2460a0adc00121d6178c000865502b5150e08885330cda184c0008fd50caa462c2a18001231646042f090891faa00ec2c0c2eb22fd150e00090890b924614336863100320c1c32a80f1081a45fc8c3861d0b02462421e85430cfe186c875467f8bde0c249aa41cb839a072c39346758782132401681af02620d622f9c5c72b4e17ca00dc7a11b36006c2eb86fe8ce72ed464f8363191910de21b8c9e8cdf32dc5dd84e3198904362ba810c8a33146485484588cd701047d0444d82de1132333c6471881131e8b5916f22ee456c8b984c7210d197e7e9917922d636cc874465da122464c81d8c6d22e118be0008fd721160ae4889461d9f92598230dc0431b6118661b78c988c170caca3d410382060fba23cc45308f2398c6354603881200b2051c60b014517362e6872f19b9028e05184532bd2581228ac0010a2916fe5d48bad06d62ee228ac515233916e60008c2c855b02c415782ad038e191c2df43078cda513418395ac8b63463c94f90328b3340cc197918e8507172401a974082b742240ad917e809f013c1414597800246122b1d08928f245fa299c0012a85146e00091688a2f00048448fd5058a463228ac00116e913e6849947b232d13c6843947b22d506c600081b0899f1e6c31783ce8933010480844959b360d5223ec21106a911ee108945e88ef1af4223446b84220d6213ac4bd04e9116e124965e889b124426b444babba12646784437975a138c64d44278f1e1e146e64425897212c409597c2883f318c29f853918ad10762f28e3305790f9e34192c287631c841d843e38b521bf21f0c0b30c6d0f7639296dc8777205430996bb0ac50e662eb80af0c6d0e5631a862d04210cd625e951c865b16e42d58636863f190421a968c862310b440643059a421a7c6c64301847a0e5217fcd5f25710bdeae0829485db4b7425b42e3844e122a16ec5032da10b36adf82172d7616b424542c18422086a15fc05108890ade16d82ee830b191c165818507861e842d4821a856b183c3908458856723b4368845885571b041b0867e8553127434b40bb9aa602ec6c642a7847a2b5a143c7a70ce109d628b84b684c354f426242118da61b3c22c41e195e2107a0eac4950a65072630c821a83531ad422c41878de61bdc10d41479b320b8a08fc61308b104765ca8b8d2fc62bea08bc5bb03e502fe058961681770d9c5f340a18b521bfa04dc193033606ba005c00b1fdd015e0548335055100c605380ce801703f407c8f94801309bc00f81af0992122a000c00b0062000400482cb1ef642ac83390b101fe015a033c0a900ce335a005c00b006200047bd90b1215642ec07f85cd1206197442f888708f21144b39400b8062002c0048441253259ca027c6472c9a01142df83c317de149c0e3812d265e0eb2018c0310cda00040279067006242ec8588009059642e432e82aa809f000485c800b008a0064000803121760adc83980a900be00b400482db216219741e185c3009e03c40858093057a001c859953d215a0f8c2f08051215e0cb43018a8508f222143d8886903521fe2028c0a90c3a4d1423d843a809f002c00c8001006242ec15b90730152017c00482dd05b642c432e951f009e025413c828f21464d0421c404f808a599404b8249083900c6000800b001242e402283c30032013c0188647294a593433885bf0ece1e8402893f10216024c0e485270b461324b7640518c8e5934022805f07860064a8f85b70c6207241728217023a025413c828f179a428a027d0b10cbe0b2c15590668063006401887d301260bdc08b4031a1620114018828f009e0f4c1e893410ed6085c95182e4809f0114018828f214609e404a865f087100c602f9665012e5604a5a83771aa20a2a005c0011f6a000485c90ab0002002c0888093000e42b42f090b10cbe0bb2005c0010016419c7da90b90bc642c432f82ed2155003e2c0847710c20fb2005c00100123ed400790ab1ef642e41658e5d1cb242c42e3803101f2197cb3087bf2bda219c42f800b00a2013c3e488230f66221c05f82ff0bf611f411a836f09ce2b4cb4c885703aa0842007c0012156000485c80091f6a003c858408f8f524e3a007c5c70596197c07e966110ce217c41187b32bf617ec17f90ad0db20f140038279051e025459790a280030b0404780090596000488182c1247a178c2e482b322760afc7fb922d0cbe37ac40388cd1f364a5c82e800f04c2051c6da91d88003000416082b3011e44ec00482bf1fee483c04d80f105b648f4916939925f6197c7cd923d0596307cb2c886710be208c3d982ff0bf60dac36c91e710ee0e3204dc2dd05b648f42e480a90786011402f85bf02160c0415e90512466483ca3d811f0652479a000c08f0cda0002033c0a9045607a403383008003023c00482c1247a48b4907865f04de0b04159913b057e3fdc16580431ba60bac433885f0bc21f1c41187b3243617ec04d8f9b01fe2c4400082ff04f2061c5a5409b8152547c0038279051e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c25e8509885600642848529881e100c21a45098db200bc10283a1081e0a140308097008e220c3358222897b036428487a30b1a152c233430f861e0d62240c007027a0e4a233c52f23aa122201ec5db008200f47d1445d87120e4c24783c9010e103c03086cb005e19ec102845d087a176423383592ac6581a233c06107260e2436583c10bde4c1c67a80e105ca147c9b0812b82561a5a22ed65b07821174a10851f01ba17941e5445d825612c21e6c3c90d960f0430885d709a60f341ac868b013233942bb83e310690f362f7938b0132117425e43a9885610d217dc40f1c724f742948576858b19648dd4223858a0f3436040a3990a0bec605402f8002028c111802f23623f648c9803d0b8e0fcc433880521220d941d4903b095a46d21b1c69120220cac82141fda64e1d7a051c363005e45c4051931b0226037434088150a89028e11191931fb200f48d885c707e6217494b840d234251f40518503071d028e8488337014607f487740a3a6de0d1481d832322c100be2248363005e044c98d80dd0ec900be224822309fa1b6c111840d013a036434a84632a7a111c04b8c410ee600bc2548815187a028c32f86a307e6217443387b110d2201439085d50ee90f9e6969145166611b459b43e598fe31f42368c80878f1d8c84b436386c6140c111436384e20e4c28d42718b7e09c41b797ec84e309c465142a9a32642448da860b22e1088e11187eb0901088e2c7840f0892111c1f28481091e088c1e380e3080619241028c4502260e241e484348447111c24083e500c20f9c1548219013a021c1118e831512168c2d684670c6d091e21c836308da19ca111c447091e596c10c8e1d09461c0c10286fd189a1e941c483070f56085c12382230ac730f42b185998b3242221f3c779040239a2154c6d1081e017c13183e50902123c10c928f19ea17bc04386cb01c24a649ee84d90a3e04ac9478cf5091e4a642f793dd0d96136419b844709461c0c1a282a9231504ae095833e87cb163c223844909020f94368840f091e0f9c98d8061010e1db63b68bb08ef755ac3bbc12916e11db612983070d070e3c34e4307860e099c5b643e787262ec467c85651a06244ca8e916b21d245e416985b12d290f96207805f04c612049478cf50bde021c98d92991d060e4c34183e7111600b41f282a525b9120622484810ed91dd681b90392c0a408a3b9c2850ace0cfa3b6c76d0b2d1dbeb0585328edb1b6c3af92990ecb205429942f9827e0be23b1d03f065e470a3afc09d01b11c06169880e8ddb0f0436580b2818f1bdc06346a7879a1bb228cd4110a311a362d687d3287d00ee021803a85830f0416046638cc654f22d8c0430b610fee5db83fb194119aebba8b228be719648bc43d5a5d6025a198c03d0cd500ee01d803f1f490b1619886c107aa0b14611859b0be519ee3b887670df917ce36082c500821b041ea82c50be64e54353867b0c4a459233bc55b0225199e35e8bc486c72ebc644836319310f8e3cc83e28cbf1c04051463b8b4e18da304c80d1cd10cc684b919b238630fc8b1414182822f02169c2d3173e45e436e917c81b35bdc19896f70cee0362303c52305cd176e7eb8039206916c601e8fb087f70dbc66343a3a11251ec8bf43918c764212154c5b122b90a1600b9356841b33d42f7817c839f40fc84b832322c5031e37980b30869027604e8d9b2ca619b43158631009e1b6c32a8533102a191c0c292a9294a089441683911226000432f409d8cda013c36d801926de14cc40a82db013a031c9da8403081a204a063c66d013a013cb2995991b36199c10d87a10db614cc40a9617294a36240e780c7050a0e44489851a818f10f431586310032031a04ec04f00be594cacc8d9b0cce086c3d087830db619b4299881505b6585ca52826f0c5618c432a8447101a14dc1d1840f09be0aa414583911226176c000809c841308540f8409da10e45c47e9916b22de45b46e9809d08a6217442f820d0f62221c303860907f611d410496151a9d0aa625482850e4e0c34154441f8afe107a033d5bf00cd0f561ea868c80bb007402e40118c6a00423adc4e30ec901be11a806e8c530064314474d80022f7a3a3c0012a010bd600c82f4859b0b6c166473980022e5a31dc0410c75043e06e810e8e6300045e544f7803213da163c001058d109e3c6842687bf08dc98441cd839a0f7a397c79f0c091c9e00c8746873f11c49f4416f82de0e7a2b9c08d01060064016422784de089a2b8c5732835130629e84c089a7134c03b406f8ae201ba11dc23b1d310d3e1e0834e859f0b3ca8446d58daa344a1d1c40d07451c9694c8cf485730ae48084721a356469c635911a8573409c15c8fa2874717bc9c583a3251d1c06a3d862e83db178c3dc41e783da079c2bc46db802a4e8a368c001230d0b16845919d058a3f5a360c001202241041628fa28147423484790652122028c83746b9a06a422c191915e816302b405884868d47467c845832f206910ee224843b0a9e113a34dc3552f76132223ec47d04c60d421f2c02d0ab60f92341c40d0dcd19fe64f8cc306de2ed2182c3051b1d1686bdd85a081772d8405d44098c461c020a0cbb10eaa136420481408c3b04c40d7458f800e103a2bec17309b10ace159821a8a875d3c9c543cd82720f3218fc7a10ce2190c18f44798f36) (ReplayFast.packedGroup 6 0x8c21b1c53d17050d7e95c928f09aa135c2f696ec869702f495a4341800245d2193c6c50e4d0c86190908486470384b5d413182620eba12fc25f21450c661959088825b04b418c431d862e4b7c58e42fb98ba2bec2398c6085f3330c2398b1285db0eac1d682a5064d08262da863a813f027c5f341b3836608245c784711b550826236847316ed07b623689c8838f1b740f641418e821cf4160410b8ca22a22060c4030841027e56b846f17c9025e10e820880fb4a649c5405b85f645e2007c00f038e016c085807d0f4a0f5a03ec001038e01f400780b905f2025c060809f1d623ad41e08e5b063a5672060c1090216030204bc05b0a060bb404b82f9001e016c0e38109021601f4027865d0186003c02286d9017200640a0802d02c21074259844324e90be602d81c7001e0424085807d012e01141c486cb0186006433a42ed85f2071a162c6592081071e02d8503001e01141ea409780b6140c04b4133a69a582a04bc05b001e011402f8097081e0424085805f2b3201149478cf502660d2c0b68c4507b104ce67a8263099606bc01681c702660d020e4d1ad058a46e202ec0ef05a6093202dc05b00ba1a0c0e442bd8b464e720f3c24d18ee0d9c5d441c98002072202dc05d071e016c36d800f2682547a02dc00f008a025c02d805f057a0726138805d071e45a20d9cb931b9a11bc6d7405d800206cc02e869d039101760d9805d039106ce00083930782003c02e807d021604240d980c1824e150400c80c083670e4c02e835b00da079c13185ab04ce16f45b689bd0d4e276c4b381b3139a1a6435b86bf27be2b544e941e7801e0e4c02e8109021601f402783c126324c841eb87690ed6079c191802302da04b40d781c70e624d141578145015e1a9c1f2859683cf0424085804f078201146a880c30aea00b433a81af0d1a50fc0e382af2801017600783c1008a006436d8285012e547c264805b00ba4e4412481e707fa1da4aef845505d90c8e00780450ba104b6096861c85f719648bd42f98196003a15ed66525524122123c7712c9108c65d5835d1759028e63c80a318fd086663f8bb5198233146098cb90f0e08c417c41fd896a12e415e854f0935062e2eb80b30e7a18da089cd4117ae138c69b40ef86c6421c818832f22f902762f190ec810f0d7c648407786464572017c75b196d00963cc86fe801f165c0008025001e103417d4025810e00bc077931b0d7a2f140078087004a03bc08980dd00ee5a5c3b3802f2cb64c9c04e843d07960f94250849f06c503be03b81fc804b021c03b802f004a4c6c35e8370810f000400780870a0609c2043c07722d1009604e800f09fa0362007c58f004a003c017808701de3b5c331866681df103c007818b0049021e2078061001e00bc012845f0226025c0238285080210a458c4025801e009403b965b077a094c116802f26361af46e38825010e103c67a876d1781009600788250ebd003e2c780ef004a038c247941315ba01dc017800f0e0610ac2078403086a09946258bc0801f003c077802501c6123ca098add00ee0274138917522f617cc557400f8b1e00bc30880ef004a086422880f100ee027400787030bae18dc2eb86a9003215bc1f1400f84e245d48b585b1087a003c8bb40258b1e03bc2478077013a0ea467d80250cb6113c207870309461b9c123402581de0ea467d807d091e01dc017809d22d2103c3818e69004a4e2c123c059048d00962eb861109a6009407b8d88875301dc0e4c27122d103be1e4809d01de072403b802f081e100c20083a9111209c467143a980320f341d48702879b09c45d89174879300bc077843d08520a1420780610802025c0238c0e86f7421c818832322b503be03b802f013a0dec07780d886f710f406c858d0f4609ae138851a84471e7c1bd41c9800e54f41784141a06a404481f8dd310be1ecc135902280ef00bc03b822302821e94129811301ba0ef404e848f2cb6590c03e8503081e39a440c86fd0d66072431b843a839318540e442238282140c03b81410fee163c0a085030ebe0504284802e828300040a0840d04460bee017953d05f50c1e5808c8108e631fa17dc6bd0a65088e0a084fd02820e3c03b802f013a036408980dd2636021c247965b044612ac250871f089e4bb41e592a52aee1dc4b0483591aa250fa111c0d902260374b2d83e505f612a424f871f089e4bb411142fb81b24c6c35382670cee04d418584b72ba610f45e24223a54a54720a0c38f00ee0504207818b904a10045d886d08283209404e80d92636094c08980dd081e021c03e848f005e33d41838e830b6617acab5802d0616574c0a0407789020e4c28184bd091e0e4c03b802f071210ac1e4852900ee12f41c98389091e0f24043807d005e10b401686d90eee1174441822280ef0e4c2818393097a33ec1c4848f0792021c03e835b0d960f04017852f0d321bdc17d802301ba10c421980b50a3e2f0419f8077086e206421a8c0f0cde103c2bb85370e12062a03bc077080e17d217dc40f091e0f24043807d005a00bc23384970782027417d83cd089d125e24b8e1c8a5f0e241c984bd091e0f24043807d078200bc33d82050a5e00b42ad80b50a3e500419f854b081e4e2c741866b2ad5152e74b86d48a5f0e241c984bd091e05bc207938b0ef63a0a25ec3930a0600bc1c98389013a)) (q (ReplayFast.packedGroup 6 0x47693b85b32a72245c07492cc813f00642e880290ad614cc2508155029a02160ff844680531744014865719ae17440148657094212ac04285332c2e55dc2cf8719063502162e880290cae027c25084ab041214ccad8960b2c2e20542e09577023a0dd4042800103110476165865709de12ac1ad813909be0964275871f01da19442a0812307ee3f841928acb2cc2217494b822f023a0b5463180bd060a2e3a08ec69f05f6047421383e4845f08bc91f4123871a0d241a381228053027c10485d1003200a4062835103d2079402495b12a620ed41ba808506290ed61c684c90b7606ba1a8c5d100520314220809f04fe0ef40628049003205340028573082509fe1c681e9078207940248019099206bc0d980050b7609fcafe815a838307040fb43158e7e585a014c533013e174400c84ab088e02d425084ab029a06cc94384470ae6104c03584051b120ed4241964700520e32117d1051d4a3e720d9c155029a00b204fc5d10366027cae297c2813f17440d984ab013e111c11783e70852167c3ac841f08a908be2558447094215149a280b50d7a55dc38f93ab2a7906ce2e881b30092079422080c503d2082400c84ef029a15cc0168315045e168a18ad5b100c60a5a117c4c904fe41841a88771168506ce0d9809f0ba2111c00c84a102aa05340ff854507ce54fc0168573168d07fe9a280b50d7a55dc6c4802d080a54f20d9c4ab0ba1027e2e89277013e046e0d3829a813f174493b8209010a12acb048129013e5da408d95312995027e2e88155041249dc04281290032027c0628573005a09fc148409f8ba2082493b85bf095604a4250848309de582409c84df0c4212041178447053610342b996511d2e06cc40787092cfe07fc1b6809e82630c5c09883148bb7585c29945d98492147e0fa81bf038a126a13ac3bd00e2147c3cf82748ba317442e9c0010745174600085988b570f3458b824d07fa2cc416c85ab048218f42398b988b47168c03e82968b8b184c5bf94ac838f071c8d645b3abfa0c6216fc2df2d750b1e9ff82c68b6316bc36797e686730ce429182e485b316c4126425f84be16cc16c90128b7f477c917832b216115be207841900c24db2140c21108b215bc14084030be10ad615a83ae8b670ca419590528b6303fc1b78bbc8b57348c1b78bd68b47104cae0829681f73fcc07d8f96845308a43bf880c87cb0f9417d44d58806193423144cd89ca1afc0af8ed30999071e81d91b5212246c4877832f038d123e26a838a84eb09d424d4381891e0e0486285c52181167e905947b216d163e2f181d68aeb04940a6857487870f0c1788eb8877f039c2344123871a1eb41e0812306b10c4e1df83128b1b16bc2584311805a039c18844bd897a2d9a2bac38d2c0e2b622adc2172541024e04980918122003a258c4b10aa2126a002c1e9000904fe5668b15161e2c045738b0d2d2204fc1ea87892bc9115638c8b3c8017002c22a44bd897a2d922a8caef0971152e108830d2eaa4d32119c41909be15441b38233049a330c213c4731ba25f8c6024233883213bc2a884df06ce08cc21383070a962ed409f8cb10ea6579a2a5c4732fa2301c09f854a8aa32b9c60a84731825152e2398ce91b810d9e1b38acc823b0474571452f89de2cea017c02f177514a66658cc30a7e305a17bc37505ed00be0178cc481f346bc80080f91f3d147e1de82230aa2009a173d2ef05cd146696f86a680fb01f42094509806e01047ba44f7852a0df4ae044eb85ba140c43b44d7841a05f467044d5842205ca269c4a10d2d0b8613c82e088d72d74057846b071907c610f821703e10b864a682e0851b1c1c14644cb852a0df424543a7852a0e4a187c33905c90b8627b82e1044a0c3c19c4123874e048c0d744bd88da11cc5af430986124a3a218c4711af1107e239841e860b11cc5a842d585aa2e920ffc3e7101e25b40d981ff0d3e0c1404f95e7086214e46bf430597ce0c146c68d8112da579a10cc7530431125e21387890f26374216acc6518aa33a462f40e781ce1a4a038c76b00e1009e3b4802682e70b541c540b7816e05ca192d0ab23920c9490843a7835e0e9c096448f8702174c2e4925689074af4b23448183f24d1cb0444678aee116222fd28f081d117629a935081ff333c679836d177d03f61208714810f55e4043400b801603f407f8f7288ab3f548c280fb1f0d10ee056859e886f033406284828327064c219c4cb19ad0c9e627828680a3127c02840878cda021c3d08419064e1e843789780864f0c9c37f44318f121fc4015436796022c5458797e315cd0a66120802a810f0d9c043829904e110867c59091236230748c940878f520a641b38d9b010d1076a3d8fb086cf1954000916b1f0a43a48bc9087006a36c2168c0bd05a230ec5cd83671891045e10b811687fb107421083fd17cd10861b683691b1910761268d2106de2f521fec36b180100160a681e5000a00b213bc3f304ee0baa1f2c53d1b890f668f5947b21490f5629f8760879b428ca3d91d883531ab40d441e78f4e5d6a043caed010e079a159c06b0b4108c6118959c840705ac15985190ef2080c6724319a2d20c648c743cb896a12e42a7930a8793086c2bb86d6875b1c2c27543ab8c5a11621d4c72527150e260008bea810f021c5dc83611755021e1b68086864f1b1c19342318c3e) (q (ReplayFast.packedGroup 6 0xe6415c873d0e82175c1c683c10d5a104c1ca81a285731cf43a083bd0c5a06a42bb84128267001c2828132855b146425b42a787ce51f2128c419039614140ff41a58d4e069211dc3e909f108ce20e8fd6840712f4a878473086107f612082a68397001c0e58413224a13da0e5c007052a001c20985ef0e4e106417696531b36141494081cb095a134a0e5c5d3000201de81980772111033e00c802d05be033a0e3c313084505c60b89198834b0694845903507fe457a0d2d47b062a426a0b8d47b2129042ea3d909a800f042c00386b102e1068e059846682e3042c00386f30dee175c0b881a307860f820d1c10b00320c7a0b8c10b000e1be420c8385001d001e08581710a1e1064207800706fe117c2868eed096a4b7c70a81c70d4e0c1a0b8c10b001e59c208cc551097212c4a18833f0831042e08c81710e821cf40d185d70032003ca5a81a50102103c316838b07820b041018ce502161a2c67a848e834710642828413023205c43a0873d07260ef42bb8173803218b40d4417182e20e6408cc173001e06940ce8e3702e605c4007819d034606940bb8d510412103c00381190ed609440e584bb080203648da9193212246b48d8903b0dba00fc1d641cb8efe103c9ee846103f904660b98171001e06942078007041235440ce8019023210040e581c7125603620e5c1a50116068cacc935506ee0d7c49584910f5a072a08cc17302e2003c0d2840f000e35440ce808b010205dc00c93dd0622046411d82e704660e0425c83cb08861a9c15c83f10c5d08ee0ca81a32b3250fc11d84d682e7106428281ff02e3006415685d702e61de432286470c861404344868b05de10642098cf502e21eea177c00f2fee06949ee41718ef22db41ac8171189d05ce15694f90bae1adc28e8685294a0e4c0b98eed0a0a1bbc536840f087a0ea2156c63305590b3e3cd82b7989e19c2156c2ef068e0064007808f03460654040808b07160f043a482ef064a0d1c007808f0716022c3158631055a0d1416783ca855b003c047838b03460064247853304660ab415b4347833a003a192c2ef034a003a17dd4751a610bbeabc839329a20e4c20982ef073a5c0c07d42ef864a12dcb81838f08260064315863104220bbc220850b05f50bbe1c9891105de1062192c41909fa110c177c4df06b6002c1b341cb8e0e0d34289802d0166086c0e582ee86371b4c2174315a8f60e4480841a797ba2f92095c095034e04aa182c505001d0c0631185a9085d0bee1c9838f299e529410a864506120d6211fc23f2806040207dcc4f294903e607d80f885db529432382f6816302c42984075882633d4043400d8f8a003403a42df8b6e04da15cc001057104be097867881ab1e1c06a422b8a0608aa07ec00101f90b561b68300859b006430342cb8032193a158c0eb2a190a463c58388850b087c16642678c2e0b7a132c2670d49047e132811e84ff006467542758b4e112a11dc0230a4d006e00d866c846756c41dd422f8a7a1372004c2630011035623880d4845715541db4223877215c2110c2350981083e000820e8433133c33641ff826600a40e0c00f083104fe65e853b198504ce09f81330052109409f8133005200640e083bd03fd0706062801903820e341e081ff818a033425c8551000a15cc20841c1803212e42a881b30ae610440358290827f00a409984470aa214cc05a813e8247048c188413f8ae61062099c5d30052159c20c808d00021664b0381888237103408d412f86de2baa091c405077d02de1e983d10ed6561a051c21d044a02da04fcd51041218a2017c0bb165e11cc33e4029813e4c84091802f2b8a5f0c01484410886027c26f862109de12dc285827502ba082424d941d0145048e014802f013e09241de84ef0266092422181f5096e06fc2ec8275041100be0e080290246027c1de801909de08bc223812f0cae00bc31a8071004e1e7c111874b0e3e1c5c06094ef08d100be9d8839d088e18846a88413081610a40ff93b1027e04e41ad8219092e00bc1ea9228825f111c1c78019096e08ac31a872f0f3e09d43a5934525ba0a1409784db2ad64ca4110422f8382048c0148565045700041ad800f046646120e0c09f049207042b394cb0bb504ce06280cd00320794002857b0825048e04f93270052048c09991f303ff32145808c8118fe51b4605413f827e086420f80fa8267000418c4123a682027a08ed169211245fc305918e813f00a41c98271009b59948b4402989fa1744014804d0956195c66b809f0e5e176a08dc28f0be1027e2e8804d0cae335c2508029095618d43168019013e0e3408d84772c2e13acabb854b05021c7a08dc04d0ba2195c66b8532813f01342e88657094200a4255802700e20e7431a862d0c42006404f9617102a1c7408d82ed0d2e011c22c827d052d027e26f811d0b56027c5e683cc823b046c93b409fad160894966404d80524ecc2e8809f03d2031422081e500920064026838d07820ed4a98827e809b00a404f84410ba207941cb80c5009215ac01380710c6a04e426f862100320474ad8953117de04cc94c871d02521d2c2508005036616ec2b98783009a41841158bcd02b2048c1f383d8824716fc8f2875723d247648f090a31f1e476c8ee86a100860ac42298511047635da08ec019269204742d5929907ce0f645e684c92d15) (ReplayFast.packedGroup 6 0x99480840538002015408480531f0d01562e785c92381014e18f8731064616b4000810901c2037410b821f2bb60d7c0d3807300aa014c8d290f106a60a6c1a882f725023982039c0010e620d7c0d380732365069e0008109230a00d419185ad0002038406e8217043e03c432c8713050639848c090eb06a61cdc14d4073806a1cc419185b50b4a17fc00080f100e609b43e087c711b2219c46b8dd3233a196431385fb0e521a7c36c86b7233d0036197800c825f04bc0d38bf2839f014c01b85c70bc6073a1b3c04f2bb62eda1b1ced11c010d7e000918a83033e1c0c0918684c34d1435e852b04c10a8604882a086b345a418c9089074a0ca422b9032801b00fc2ea959f001a200a13ac5b504e90d4e15a93ac81d7038c075409d802e027211dc093082d00f6276823a803f007c2bf803c821f024c087435189960a6a13bc5c304ed0bde17b829a8613098c18442758b7a09d219cc01906710d3618f84328283175c0a04349885208021a3cbef19a50d0e14f92f0841f1e1c107433d848a1b0a12dc6b317f907c60d0844303e1064e26280a9088d055e00280492b8a0c7c0c98156800b0c7c0f481e50032031402480050956536412d8412866314fc1b140eb80320c7c10b8225014a03ac0d98432864f4e2c1a94325863e0124002841483af45a48c3917f21d6462c2f181d683df07bc3a7431f80023ae215ac0e105690c5e3d393ae814f091400c81f503f24cd405381bf008a1eda18ac01904b61622133c46304ce11920c5c18b21e50c4e0fe82b684a30a6c1d441fd812607f408d93192bb659c41c941fd8126106427780f30aca01c407880c90882104c1288201271607f2107c63d0c4a083a183c7a506f2157a177c217044a06aa147c28f001d061e2eb88352f82061c1cc41938336064a176c6cb00490b66aed81492b89064eaed8192821705a408542a185421b6a0ebc6e503ad03fe16c80ff06d60da45e442e78eaa027430142df8526003a167c40109090b2626a87270889077e10380f503bd0b06049841880bb1c0c02e42b9a5be55dc5ec41dd85720772073c44d070e039a0eec4f5080207742ad84688573100415c42bb812659c215cc76b0ef213d459f42b7abb65134007811083f7003c0fd42b5abb6003c08a42ad855a1e4c84f42ad99821e34661425f80760cc212ac7990e7618b42044251abb6097c93b96070ace560a11dc549091a17f42c887712ebd019e16d8066847315ac0fc420599425854660411bace20a5410283450002046a0b6c00102d908a60719499043107f61c081fd045251ec83380531ef5015e02b81c32b4908a60fe95ed28f63dea0fec1fd215508660548dac840b576c1c692fb059105be6a8960b02dd07f687b8c271f21073e9a585f8839727f468840bf8a2e02fc299413f827e305a0c5c0531f1d036e06d88e083131104330880c82f3098c035802c82df006415a416d9f0e43ac029917f1f0e0fe48c5415d8d6234520add033211245fc334915c826713cc0b581aa825714ec3a341198ee21d9c0c5410ba6ea0aec23e40998fc22274a1b81791b9100f619e81fc803f0cf400f823916c9007e19e81fd17cd001e00385d70216000404c803d02321b6436486f710320f8400f86010b1e3b6208cc0070bae042c04c803d00320e64356840f080e0eaa003c03d0232001c08582050d9202641d086fd0f4658bc104837d000205bc18b8189054d046600381cb012a02640ff410b89de00f2063c255211617248cd4099807a001c0e5828f012a00640638099063e175c1c681752e9e08642354099800e072c01e84ef081e101c06380951c2a0262063c03d09de103c20387a90e4e4b8c681409d804612442be4099871a5d3c3934085a12e01e6a3d919a80d3042c8cf403d800e072c0418095003200f4034850300f220641a186b1081e39a431a856501820462034c03d0032021403487410e7a000431681a91d7215da034c0070396020c01e8085059e01a2042c03d000e072c14780950032103c04285d70e821cf43a286ad095a000431681a9013a0e34160831b01325efc22097b902b5026600381cb011a0a3c04c409d800e072c046828f27660f5c10b82cd013302649518476813314cc220815a810b026400381cb010a103a04cc633007b001c0e5808d01060a3c00c803d0706140c207809d0412354420594992bfa04ac04c8229018d04ae10283110eee046e0c483a2813b1e8415b403d800e072c0418095003200f427e840f064e08246a897992856102c0ff876b042e0264406403d807a0e6400381cb007a01a604a81fe807b001c0e5803d081e0234041828f012a006407d8c4f00d2175c15e838d08d6102c0b6831080d3001c0e58083007a103c6278d9b01f6023404a8019000208ec04e8575005a0cfc18880690ace1634205409d87961a9a01ec03d073200f40994085812a00a201ec1cb081a001c147803d095a2d7432a85d300021ae40e7825507d6217c3d985f72bf6027201ec0070396366cb298655081a023404a8019023609442e9812b000200f425584a10aea0214299412b8106110c0ae812b018a06ca0aed77702b9094600c80070396366c08d96530caa10341ba87a9294a4e4403d812b07460ab4221803d87021a8c128803d2b4d09468c095fb078d046e31887270a02046a0e5d6710832141400c81cb04a2)))) (q (q (ReplayFast.packedGroup 6 0x10649d98025005e0134b6b826b0d620092026c505005e4ecc0a880250d62022412285690d761ab4026801929ae07e40d088a7008a098c09681ab2bbe0e2a026c17f000e01640268245004a175c3a2802f2766054435686b10266536445381a126b6147c2208525025a01145f780010672131c085806480b30134012874502a207e2026c0250e8a01340fc802f001e037a026c02f001e4ecc191805904e2013202cc02f001e106401285d70e7a1d0400c86a90de2068c209405180220a4a017c02500a2175c3a2817f003200bc0fc92870a66184c02c868b2512047c0a082110bd208e202cc051004a1cf43a080192a4e171402c855d0255016630985d70ef21a14058811e805f0094028873d0e8205fc04b802f03d2079402c8283015900be0178059804a01440bf8019072a031406680070b420a8c008402f81360094028807100b24d24000817f00324ecca1a9185018200bc2c995ab00ee0f9a017c02f000e146a060c25d002202b60038292813718cc028409780b24d2401280510e8a05fc04d807100b2009402885d700920b8404b409b8bae006445381a105ca38bc291827b018a0334344868b019d025e01293b3012e0e345e6851a812f175c39e8741003218b41804059804a01442eb873d0e821d1400c93b32a622fbc30983012a4e1a2c08f827d06360a4c02c838c80a300940bf94350e520744038856b0d62026c0008051012e0fa455781e1211246248bf826907da218c4598547013b11cc8c24097804a025c28b87310152014426f86b100e200649d9809d015a146c5e6950919f203340bc40ad80a2137c04b8019013a009439885170d621ab42b5807127660e3495c9509094e38fc0d080ad2a4e3a6c14a40ad8152569413c9654812f15aca6b4051804a0144000809b0d621ab435a856b00e205fc00c93b3286a461410184450856030414080dd071a025a028d56300a2000404d80250d6201c40bf93b3015a2cc45cb875708e60dbc1b58bd6815b009435686b50ad64ecc05687310da2127c15f40038006231a072c00311cd02fe00188c480a300943589435276601c41fe8051004a1ab435a856b276602b600c87310da2146c16e8d090501014601280010ad6558c222873100a2461a04dc1d90ad65cfa03fc07f0932422a03fc043007e40d2038c1510ad60684453807f2701016614a8195033a068403f8294804b15ac3a78633004a01643a7807103e200940bf8059276657f461e81a4812f2f340d84071a69254c40fc4025804a025a013c2650d350096056809b054e05fc0138071004a00640ff8149029e048a056c05902fe4ecc04d95fd054e0aa40bf8059276657f4153943506320f9a02cc56b015a01643a740ad815a09142b5801903864d24152860503ea49bc29a4059817e0bb405682a700b200640a382e504f60894072809508b902fe05682450ad6184c5f7952a815b15ac05680bf1a364b4a05fc633015b0a9c2b5817f0e9e009c01281fe813718ccbf581d8812f07bc227405985da0a9c0008d1f012e05fc00c9435063202fc04d8059009218cc28d918503120f9c0a4812280b3089400c93b30a664a0c28d8613015a5aec3a1961705b603a4a9385350252071c02c8270817f07940e180be8137025c0bf81f70832055c153809703ee10649d9809b0a3507de0fd800e8137026c0fb81eb004e009413842ed8ad601c2153c17f000e347a11cc00706ad06960e881a483e34b74bc34189a76609c41ad82ed0461025e68f8239048a062404b8533272e184c18582ae8313347c000859902fe50d431981f103120a9a11ccd1f000216640bf9435001e08e431981f103120f9c210432382fe001a070c40f27ba0384bfb82de81971784876403d807a1da43b380ca800700040014089a7da13a203fc019011201fc13141158066045218fc00111250b461688b2e816309f405842a1863e0a8218ac31f06290c2e18f843a83470c7c0d142f7863e0f22096c31f0259046618f811885c70c7c1f142cd863e0cd204dc31f01350a0e18f82e284bb0c7c12e4063863e018a139c31f0af109b618f857681670c7c059422d863e122a10dc31f253507ee18f8486835f0c7c1164127863e049a095c31f0435047618f81ae81ef06e409540cb81ee1234668404d8032031406680cb009a18c43158087082601ac2f7928f0376116206dd5db019607ea058cfe70599004618f801080a709cc1bf86cb0dc202c49c280532afa115c039837f066e05dc36c826d22d2462c844835901b502c61bf83da80a7141c20c8a9700be141c029957d06fe1b2caa3826d22d242248bf831f003231b403980b10e61014e9c2830d152e0dfc00c80530bd2194c30685d708b1014e1bf82832afa014c24487a104da18dc2eb811c8507141c99c4053a70a0c3454b837f0b5a16943078613075e087c31480530a1e4cc2029c01900a650fa06dc373007e036a136d5db2cca37ecafe4267800e0a6a131c31f048a1aba113c53f2269005e00b830b0d35069e2eb82630d162d7422c873d0e82089a0c3c31f030d0426b0d800e81c3570495c938a81bf12b420c40ddaa7a1af41334073800240ca02ac0bd1829014e03f8089066500ce39883230b5a0384000810901ba085c10f80532122426484b86590b863984019835316a60a12019c1091ef2425c06f80dd01e2419438980c90066) (q (ReplayFast.packedGroup 6 0x6441a64005818a00140f481e500c60072002c0c5000a07940f481af003b00640d94005852a03140f481e502a2007400280190649010e169802a806f00dc0218f78815717342ce872280df169c03740978c8a025a04cc0371b6102463668274803b024413940138026007201ac0430069005e0118016807b13b401e402d89ca026200fcb2f003e02ea014c30501061034014819f0942001c00c8503095a13f425581b3029a055c01684832ca2064c1b8800903fd00b6b2881cd088e1314000918501660dc400483e68053067c0238007060a0cfc256839d0cae581c0928503081a335c01482170526195c66b81ff2cbe12545e6828506e100a627e8265003200b409380ab0a0612b412c87d5005102ae0f5844704c214ca040c5e12ba20d92037c5b50d1611ea015c02b19864c840158cc3292e02040158cc328de01ba040c149005700ac04080010156328c068806e817b03f4a5b82070aae22e2055c081199600ac60b80010156331c0278b13017a549406d40ab8102332c0158c170f1215fc29482370156189417c846d04a632ac08782b50126038c92c821918e602e4064820f1526325c65e834908520f74158858481a300ac2bf80810a52332c60b80f5028232f2040c0d10afe02041568cc70056305c11b800101aa14dc09f941d1146507c20d8cab08da03a458995db176207b42c5862111861e7442c940b194503a600080bd073e4f54a7e40d58102331c0158c1701aa4fe458940d58afe02041568cc70056305c11b95db01aa230c249813b0b0d035642c940b2632328a068cc970002020466389db0aca0354651952901a2215c589884d012603a40768cab08da5cc439c40ed8aca1a1a074c02b182e15fc65e813f01ee511c05c841b088d035664b8081198e00ac60b857f13b61e7c2cb82f908da094c65582b5012614846399259197a02e41a140d18102331c23982fd230902060278b130056305c05e800127e632aca7e87cd25fa04bc1a58cbc805703440748cc7009e2c4c076846f1956035465182430afe0a4442b8081059e0b2c45f8bb1197a14e401540ed81d2331c0278b1301aa328c1218001004a332c148885727de2e5c3e8853909be32f420c82cb029d03a6000857f02fe0be48c240d58afe03540aa8b1305f211bc66380db8e2232aa06ac0d5028e331a06ac0d1049218940af8c7301b62c4c12080e901aa041ca1140d5848218944ed80b9086e035465580ed023a041e0e29541197903a60af8c7301b62c4c120824913b603a405c80cd01aa32ac32880ed02464a6409381bf087e07d2074cbb902be31cc06d8b130f2609242bf89db1a8e14dc29c94cb197a03a40e2811d03e652240ac813904fe4f041ad838f020e05d45d8415f8c4a000446e8d43192e238c0e188bf02be2c4caed9583177214dc11e915082bf18f40b184ff017214dca654155809e331c23694211955053e03693251955051e0278b130f5200040a391848293082c66140d1804a332a040c00113b6059c12281510ace14142a681ab00da022c040808f06b6098c19e8ca301a202e43cb823e828f11bc98b8caa81eb013c589884527de4d9423780f5195608841678cb48283330c0278b1327de4d942378cab0c8a10a49468463043e10045d8838705e904be31985550e3611e2037c12f1996305c0a0892b00dd05065fa812e80df331c6b29185194652e442b87ed177208d45fa8b1308e232ac0ee939b196a32f40af853d03be01ba097ccc71996328c60b8cc30a5246f458995db025e31cc179936527de04ee26f8bb108da08ec655412f998e305c6518ccb198646f458995db0a5200049b293ef176211b46e18caa815708dc29f8625063e1d740554115822a0442096c0c50d1e09140f282d9062902ce37a80b30642426a01dc26d035100e612f803b1f6e00e480a412b848e5b1a08fc24b0ac207d208bc70f289e4df2085c2e30c6d0406049804f0202061c08d41018126013c20982c11aa2576c28184ef25e60e4a03ec41300fa570207fc0430a110106020803f1ef900f62a4803c81af05ac27994bc81670cac93f405f8fd6001c0f385590fd6017c381911703fd017e20c892b05be21ec20c805f01660824bcc87a32a3902ce2eb80191b360a1c2ca87a7062e02cc28080d7042a1a2c23e40e9843e045a070d57d001d033e00090308143092435d40098142002406740dda586102c2f58326819f0d6c000918f23161b7c18c824c803f11bc097400986b6116c0508bcd003e033c01282932ece037433682cd0ed20af405781a706aa159c10e8215044a475ca4480c5001103761ad845b01422f3401282bd003e05540a684a7095a4ae403dc01902464f7200fc0cf06b61de432386450c86007c25384ad01c20a6a00fc64706b6116c05080ff179a013c59885670c82033c03d86390ef2034c149829b04de01b416b881d0fa2116c027866d2946069c00f8355020202e48eb40a186b600643d080dd0b5e16d42d384350141037600c835b0035033e336835b019e1e8422d82310d961bb409d85d70d9604ec00c96530036061434585b0819f0d6c22d827081832eec1b78ca48163141404d40ad84261cd204dc24f02d2386200ec01d0565025e00c8310806b00d461040898f9e0cc45c4853b171d01c607784f080b302a4a8f404da5020e9a017c4d105ed0096017804d001e) (ReplayFast.packedGroup 6 0x6400380870bde116423e830d068e0a6c106409f8c56013c00380870bde01acb81840b189e179ca52800b16620dc204dc441000e021cb818250811f2cf459b85391669022e06f811a80fb1ab4104407b8c4a331202ac39b0b7214540e7874c80832f6c1c691688037576c0a88197031e0d340ce80190d661ac4355804100361dba020c151032e576c0c7834d0a2d00f60209014807749f41d8402f800e0f4425f802f049e1064124803d067e00ec2a8403da3e61f541cc402f8032093c0e08419005e12e4259868923e6175c01e8d51042e027c149828d1dae0e6201ec7a9079d00be2b2803b007a003c05682ef011e093c0d5808b04364bd40b2876b005d00f61e985650f52354421e803d016e4f7201ec40f0f521da4046803b035a10f402a80130aca20942218401007a184c16181fe807b006405184d9094600f202ac7a501c24bd40418217081e1c1462286088077001c2578565094a10f401d80130e06070420c8083016e103c02a80fb1aa23a0a02ac82525720b7cae08d33007b00043809184807715942528153011e093c0a592f50ed21dacbfb802f9aa201ea010c0a1007a3304017802b0076139c5db84e1196602ec0108cc9013607443c4807d162209041bb8c8f1902050c34f8c95114632ec02a822e814302ec01e8cc1005e00ac01d84e7176e093c2708cb30042332404d853f00fa2c4412081330272320408b88f3192a228c65d403b81760084664803d1982026c29f802f005601f458883df117223ac64093430e1a32ec050803a8177026c017802b0042332401e8cc1194202ec5db83fb031902ee04d80211992328401e8cc10a7e00bc015807d003202ec26f84e1196605ac05e93ef01a2036205ec02f005600f466084e11966328404d8021199201f417880bd1722089a05ecdc301b102ee04d80211992328401e8cc10a7e00bc01597f3190102c629c829881373054017802b190202f404d836d06c22edc64781510161026e05e802119923204017802b0d3e00f4660807d1622090404d8bb709ce0b5429c8cbb01420aac5ad8c8f0a5e32ca050c03d198201f405d409b817a00846648c81182a00bc015807d162200f4660824102a2034c65d853913de137c2b3809b0142323c0a18c9481a702f4017802b00423324640869f182a01f4588803d198209040e2855301ae32cc5ad80bb81b202ec05940bd80423324640802f00561a7c60a803d1982328405e836b0c7e2edcaec8cb3025632ea05ec02f005632841b7803d1982139c0bb8021199201f45888c8107262d341a084ef196500be0178596807714fc05e402f805e000401e8cc1004233243c4807d1622090400c80d90a0602cc65d870d0076305402a884503724ad41178ca10fce1a64455830716d250a4647847f083612d422482b1253203ac02495c5062231c4a0b863901a6088c659403b8042332401e8cc100fa036401780b3197614e40008567231100be0008021199201f4588803d19820904310802f007632ec29c94a119421e94124800725e900ee310802f004233bc31b800704b500be000803d19820084664878900fa2c441208c1500aa14fc37595251d2632ec6548d251929008600c80210d621e64281815d116a001c12a402180fa039c5db8025007a33046408021049e1e7c2b2803b192a4bd403e8b1100aa30546408377000e323c181802f19765f1c95a402f80fa2c4402a80010e520ae47e8916522be458c017803704ed00ee06a82e8804332840738bb7007a330401d88af10ae1f443f6807d004a305401e8cc11622006402a834b004232ec0768ca881cf5bfc03e8177004a2c4402a803d198200ac273816101ce0d0406793b101d1039e01e8cc1003201f40bb8025182a00acb578cbb02c2139c1568b1104820e4c06a879f192a14840db8ca903b64bfcbfa403da8de00f407a8cb2807b33240738537007a13b465d96450a7a305207ac0e70a6e2de45db8911111200ac6508cc900fa2c442728b4d1901039e07a855912223284444802b0f2201f458880e701722de45db81bd190103d6a4b8c1481cf2de400780f880fb01f40738ca081d3140c277802b2dfe33a465940e784a6576c00780e38026045203ec00101c650b40bf8c15198201f407388271991039e660807d02fe30541e295db2a524d9442988570a761f843f68cbb01d20fec07340e9803208aa073c17f182a14ec65d807d0f2e038c1e283672bb632040b083931ae62c9c067834100da02e4250929d2549038e1e295db0a6e00042ac8cc100fa081415d83fa80fb0d9c27382bb005500ee1ad836b06ba00ac0e98c8e805f0a84a8f4007800e004e07182bb056e110404997030076576c07880e9002601f414b891301cd004e074804f005e0cb415b80c30192110c04984130076043407a877906ae0d54009817904ca0eca07ac093056e1104209970304024e2c04980f102d903a615d804f073200be15b809308260aec160804f03fa04643a080db0d5a00643bc8395005d039e8ec8f8f031636ecaf640e38126048201dc1010626038c00c873d0e82024c316803b0825038e027818681b71d0435a86ad0e7a00640d140d58aca001c3ce40d18802039ca09406980e201a478d80848177001c31080190a9e03b49ed84290676509ca0f82c9199231c464a93c1053e192c60a40b38a9e15b2031d5db0332))) (q (ReplayFast.packedGroup 6 0x34055872b212a0394255883b202258848428ba3068a01a2006c7851c9a001c8c6835b09be426c37488f1017e1cb42549094800700d4a3d8007231a01448c58035230a196420983f518860d6c7c48ebf206a33f43fd88010ffa224446d87b3003e17ec70087850b36177c2ee80170b961cac0069199000605ec24e802d00b9005e1ad850509fa13bc0338063002e019201ac007231a46148c5865900a200d42098023052a45fc038c007231a19641ad84df07de09dc175885d10be166c2ef85dd11221ecc44385fb0d3e1e14374859911f223c445f849f2d96114408184750482337c058872d017e38ac3328ece809724cc0e44015802a012a037c015022501b600a843880d700545574069802a345a033c01517ad019600a8d3680c700546a0402b802a00aa030c0151a91017e00a8c0680b300546c94043802a3742005c05900be010c005805880bf001402cc007098501560048d1480a70604039401ba30a006c32c807880a3001c024c517000a00e602480390e6101362f180ca8087195c01d401b8536008a00cc4ef003100460a880a68017054403140098086002c0088009000e01f40284011800e0044005800900360a6a021c01100120e6400580550037025402640118002002c0038503083202345fe82930e0e001c1d19089002245a2005c0090002010c2eb811900fa002c02f850300b2070420c861302ee014c098801b02b5002e00485d70ef25f0406d800a80bf010c004839900861d040b98009023209b40054043800e2ff40008043000e2ff40048505009900f682c903f058a461201ac0ff006a00f202ed5cd2329006600c82e680b3006408540138026016202ac01304cd013e0098156809b004c0ff404b80260f9a023c0190b6d0106009951e8077004c66b403980264a8a019c013167900c60098b14805f004c5ca402b80262e4a014c013171d009e0098b8080432dac009c17f0025005e3c784cc8027009c0098093002e046c010825325f655841ba931901e60a5415e822c804f004c049808b002d008600982b70126005c14a80f31042030c064811b2bb6009c16081790df2008402681368043004c04980170236127c16040178056005c5fa82b70052013c01080b90b2e331460c8ca508da03dc6568cbf0026001c05940298026001c049802904a60452014c029009e18940104029809e00842cb801306b62fd415b80b900520a74aed81e3005e11b40548787000e00c46068c99152600cc0a28429193900c600082b70172004c1ad82c725d100be3948c9f00f60b1c486402b8126094c07140298026001c39840278126104a00bc013000e576c0ae83928027024c14d80930222004c00b82530126045200bc59717ea013c00b80130042024c20c800100b6140c02780210b2e576c015867f08da18645d740178026013c01080010b2e576c00b827100b5005e0498413080a100c00980c30192009c144828b02f251543658016804f1b6404980f104520152008c0010bae002400c83a506b21a2c199801102dd008e00a8020803f19643ff87fd11b21ecc1b14015801219b2005c1090825002631586310032001c014801f00160a6c04a82932756023403085ef08b200241518023012e150a004c62b0c62013c00c85ef08b2570432380090bde019cb26809102f9002601780070c56013c00c8733002a002428d4015800e0004020823305a213c2005c01f0052366c02780070002002c20c856f00c2011c0a88197031e0d3400a845f03ad0056013830b0a65002e00f80291b36001c182808700ea17bc035928f001613ec0da819b28be4bbc106834f28a9002e3158631003200a40038305010e17bc22c965300ea061418b8647251e01ac01c801f1b36027c018801500760abc186800b01b900ee1828007010e18ac3188a29061100c60138023016a0c3a00fc0292ca618ac3188019000e007c018803b060a021c03a804b0bde01ac9478647030a11640dd8023012e0c3c0da80b5013d00ee00386310c6618ac014801f0076000400c8733005e070402e806500de547201dc00100321954843917922d6186c87485ef00e21162018c01f005200c401cc305013500c622184412ca618ac318804f0032001c20c81c100c201140ea812d2b8a37cc607401f805218ac318804f0032001c14d809505264eac04680610bde017c399802f08b200e4000918500e20024018951f2b8a4a8c052809727a64f7400f803b05fd00e63158631003200a400382930bde11649d587330536025400080390caa01a4036807189e20dec345807080db031c0278655001201b41f9919b1fae465c3728183179d01b6433885f100a1ecc7019093212e1b942fd4069a07a033c7d19035207e341437281048053013c32a80070826103c0148069088200e4000808100da40d481b8257207d02068b6917904ae45aa036c06d211a31b48c8406d80da095c636909680db031c8cd8081211501a609e8069000e104c20783050526013c014862b000e000407781a700ed01a6027887f000e103c2098029060a025409e863300da02140008068810b093426f9653009e127c254852d041600042788171010a002438c8759011e1b8c17d400b885a10f432294bf0802001c3158631009e006404385ef08b201ac0dd843d0142085410e94890c665294005808916624792050c62b0c62) (q (ReplayFast.packedGroup 4 0xfc00d917e8007000c00f8011000e000400c800b0a364d0414d80c1000a2eea001c0030002004400380530396017a001c0730002174c01083290006146a010c0012111007e00080490ac5004628284190012141428b8731015201042b38010803300e428b4015802a461200bc5670965001e2e98001002e04e403f80190e5245a48bf8007231a006e1af81cb04ed00661949088802f00940398657007601542578009089d00160029497004a005c021809d1b9d005e1ad9497004a2c2c00b8d8f06d2351200bc35b161600140128017013a016200bc369000a4614012847300c10016012802f00361da42818005004a005c0109497005200242b3803306d20d0427180270032113a00dc005004a005c01094970066140c01483690682138c2c18026800b006c00486fb0dee159c25c8005089d006ea4b8025005200ac00485030096138c01386c91e12002cbdf8019819a031400c4017804a2584018400d801a000c14d400d8012463400191850046016c32c9097009e006c194803c8007001c8c691850826000c7bc908b212e00dc32c809920ca003484b8007231a422c1f7885f0f66196413b80710bf61a7c005909a801b000c8c28007231a422c7bc90970cb20264832803707de217c3d98e4d18860d6c13b82eb0bf61e142cd85df0bba) (ReplayFast.packedGroup 3 0x90002000c20c400180060004006851680070044003801f0a2e1cc4022800f0026020c02380050092047c0014005815215cc009805710e604a409a80af0a06005a001c01100024634001862500920014147835f0016103403f804d0b01002e28b8731002600440078049015215cc000918d00061894368800b00d6159c3a8400b8da20044002828f2932145c02287310026003c02480a90ae600048c680030c4a0df4005806f00ee04d400b400b81220c7403b8014800b145c39880130022003c000918d0006189428d9341052609e403640038a2e1cc405480110006003c0098083003a01cc000918d0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37536 : (runProg 6 (evenMask 217) (s37536,get4 s37536 0) p37536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [23, 40] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h30 h82 h86 h88 h90 h94 h100 h102 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R Z7018 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),Z4364,(R (R (R Z7688 u30 30) u94 94) u98 98),(R u15 Z728 15)⟩,⟨(R u100 Z1796 100),Z5052,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2701 49),Z6042,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3686,(R (R Z7199 u82 82) u116 116),(R u100 Z176 100)⟩,⟨Z952,Z4634,Z952,Z952⟩,⟨Z2095,(R (R Z5232 u20 20) u90 90),Z2095,Z2095⟩,⟨(R u49 Z2932 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z374,Z3873,(R (R (R Z7350 u30 30) u94 94) u116 116),Z374⟩,⟨Z1235,(R (R Z4770 u20 20) u90 90),Z1235,Z1235⟩,⟨(R u106 Z2281 106),Z5497,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3120,Z6472,Z3120,Z3120⟩⟩,⟨⟨Z580,Z4104,(R (R (R Z7513 u30 30) u88 88) u94 94),Z580⟩,⟨Z1437,Z4893,Z1437,Z1437⟩,⟨Z2465,Z5739,Z2465,Z2465⟩,⟨(R u127 Z3263 127),(R Z6779 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R (R Z7050 u82 82) u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z749 79),(R Z4410 u90 90),(R (R Z7708 u30 30) u94 94),(R u79 Z749 79)⟩,⟨(R Z1893 u38 38),Z5091,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,Z6100,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z212 1),Z3724,(R (R Z7224 u82 82) u116 116),(R u1 Z212 1)⟩,⟨(R u22 Z1026 22),Z4692,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u106 Z2166 106),(R Z5265 u20 20),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2980,(R Z6311 u98 98),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z423 1),Z3976,Z7417,(R u1 Z423 1)⟩,⟨Z1292,Z4807,Z1292,Z1292⟩,⟨Z2317,(R Z5538 u90 90),Z2317,Z2317⟩,⟨(R u127 Z3163 127),(R (R Z6526 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z607,Z4148,(R (R Z7532 u88 88) u104 104),Z607⟩,⟨(R Z1471 u30 30),Z4918,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),Z5829,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z6884 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7093 u88 88),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),Z4460,(R (R Z7732 u30 30) u94 94),(R u15 Z767 15)⟩,⟨(R u102 Z1960 102),Z5140,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2834 127),(R Z6144 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,Z3763,(R (R (R Z7254 u82 82) u98 98) u116 116),Z275⟩,⟨(R u22 Z1089 22),Z4724,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2193,(R Z5307 u20 20),Z2193,Z2193⟩,⟨(R u63 Z3025 63),(R (R Z6362 u88 88) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z473,Z4004,(R Z7451 u98 98),Z473⟩,⟨Z1364,Z4827,Z1364,Z1364⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5581 u90 90),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3214,(R (R Z6558 u98 98) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),(R Z4202 u20 20),(R (R Z7564 u88 88) u116 116),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4958,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z5861,Z2541,Z2541⟩,⟨Z3353,(R Z6916 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R Z7171 u116 116),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4522,(R Z7826 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,Z5190,Z2022,Z2022⟩,⟨Z2880,(R (R Z6194 u82 82) u98 98),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R Z7292 u82 82),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),Z4748,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2248,Z5442,Z2248,Z2248⟩,⟨Z3087,(R Z6398 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z524 15),Z4048,(R (R Z7494 u88 88) u104 104),(R u15 Z524 15)⟩,⟨Z1398,Z4853,Z1398,Z1398⟩,⟨(R u102 Z2389 102),Z5640,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3242 63),(R Z6663 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4252 u20 20),(R (R Z7637 u30 30) u94 94),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4988,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z5980,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R (R Z6960 u30 30) u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R Z7034 u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z734 15),(R Z4372 u90 90),(R (R (R Z7692 u30 30) u94 94) u98 98),(R u15 Z734 15)⟩,⟨(R u100 Z1800 100),(R Z5058 u20 20),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2717 49),Z6052,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z181,Z3691,(R (R (R (R Z7204 u30 30) u82 82) u88 88) u94 94),Z181⟩,⟨Z966,Z4640,Z966,Z966⟩,⟨(R Z2107 u42 42),(R Z5239 u20 20),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2946 113),(R Z6232 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z380,Z3878,(R Z7378 u104 104),Z380⟩,⟨Z1261,(R Z4776 u20 20),Z1261,Z1261⟩,⟨(R u100 Z2285 100),Z5503,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3124,(R (R (R Z6494 u30 30) u94 94) u98 98),Z3124,Z3124⟩⟩,⟨⟨Z589,Z4114,(R (R (R Z7518 u30 30) u88 88) u94 94),Z589⟩,⟨(R Z1441 u90 90),Z4897,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨Z2478,Z5746,Z2478,Z2478⟩,⟨(R u63 Z3267 63),(R (R Z6796 u88 88) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,Z7069,(R u65 Z31 65)⟩,⟨(R u79 Z754 79),(R Z4416 u90 90),(R (R (R Z7714 u30 30) u94 94) u104 104),(R u79 Z754 79)⟩,⟨(R u102 Z1899 102),Z5098,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2781,Z6111,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R Z7236 u82 82),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),Z4704,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2174 106),(R Z5289 u20 20),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2992,Z6335,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),(R Z3982 u20 20),Z7429,(R u65 Z440 65)⟩,⟨Z1302,Z4811,Z1302,Z1302⟩,⟨Z2329,(R Z5560 u90 90),Z2329,Z2329⟩,⟨Z3177,(R Z6536 u98 98),Z3177,Z3177⟩⟩,⟨⟨Z613,Z4172,(R Z7544 u88 88),Z613⟩,⟨(R Z1494 u94 94),(R (R Z4923 u20 20) u90 90),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2528 113),Z5833,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),Z6896,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R Z7104 u116 116),(R u65 Z66 65)⟩,⟨(R u79 Z787 79),Z4468,(R (R (R Z7751 u98 98) u104 104) u116 116),(R u79 Z787 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5146,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6172 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3773,(R Z7267 u82 82),(R u102 Z286 102)⟩,⟨(R (R u22 Z1101 22) u30 30),Z4732,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2211,(R Z5311 u20 20),Z2211,Z2211⟩,⟨(R u127 Z3050 127),(R Z6371 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z486,Z4008,(R Z7469 u104 104),Z486⟩,⟨Z1371,Z4834,Z1371,Z1371⟩,⟨(R u106 Z2375 106),(R Z5585 u90 90),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3225 u94 94),(R Z6564 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4212 u20 20),(R (R (R Z7578 u30 30) u94 94) u98 98),(R u79 Z657 79)⟩,⟨(R Z1628 u30 30),Z4964,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u49 Z2545 49),Z5867,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R (R Z7181 u82 82) u104 104),(R u65 Z129 65)⟩,⟨(R u22 Z881 22),Z4536,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R Z2028 u104 104),(R Z5211 u20 20),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6199 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3842,(R Z7308 u88 88),(R u79 Z343 79)⟩,⟨Z1181,Z4753,Z1181,Z1181⟩,⟨(R (R Z2263 u36 36) u42 42),Z5456,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3094,(R (R Z6406 u30 30) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z544 79),(R Z4056 u20 20),(R (R (R Z7501 u30 30) u88 88) u94 94),(R u79 Z544 79)⟩,⟨Z1406,Z4857,Z1406,Z1406⟩,⟨(R u106 Z2393 106),Z5650,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3249 127),Z6683,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,Z4322,(R (R Z7642 u30 30) u94 94),Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5009,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z5992 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R (R (R Z6982 u30 30) u94 94) u98 98),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R (R Z7039 u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z741 15),(R Z4390 u90 90),(R (R (R Z7696 u30 30) u94 94) u98 98),(R u15 Z741 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),(R Z5068 u20 20),(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨(R u113 Z2732 113),(R Z6063 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3697,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u100 Z185 100)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4648,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u106 Z2113 106),(R Z5245 u20 20),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2955 113),(R Z6256 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3882,(R (R (R Z7400 u30 30) u88 88) u94 94),(R (R Z402 u88 88) u104 104)⟩,⟨Z1280,(R Z4781 u20 20),Z1280,Z1280⟩,⟨Z2300,Z5507,Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R (R Z6500 u30 30) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z594,(R Z4124 u20 20),(R (R Z7522 u88 88) u98 98),Z594⟩,⟨Z1445,Z4901,Z1445,Z1445⟩,⟨Z2503,Z5750,Z2503,Z2503⟩,⟨(R u63 Z3271 63),(R (R (R Z6829 u30 30) u94 94) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R Z7083 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4426,(R (R Z7718 u30 30) u94 94),(R u15 Z759 15)⟩,⟨(R u102 Z1906 102),(R Z5104 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2791 102),Z6120,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3745,(R (R (R (R Z7241 u30 30) u82 82) u94 94) u104 104),(R u65 Z237 65)⟩,⟨Z1075,Z4710,Z1075,Z1075⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z5299 u20 20),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u106 Z3003 106),(R Z6350 u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z449 65),Z3992,(R (R Z7436 u30 30) u94 94),(R u65 Z449 65)⟩,⟨(R Z1310 u30 30),(R Z4815 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2344,(R Z5565 u90 90),Z2344,Z2344⟩,⟨Z3198,(R (R Z6544 u98 98) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z617,Z4180,(R (R (R Z7549 u88 88) u104 104) u116 116),Z617⟩,⟨Z1499,(R Z4931 u20 20),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z5853,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R (R Z6903 u82 82) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R (R Z7126 u30 30) u94 94),(R u1 Z90 1)⟩,⟨(R u79 Z791 79),Z4490,(R Z7759 u98 98),(R u79 Z791 79)⟩,⟨Z1977,Z5169,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z6179 u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3795,(R (R Z7277 u82 82) u104 104),Z300⟩,⟨Z1141,(R Z4737 u90 90),Z1141,Z1141⟩,⟨Z2223,(R Z5423 u90 90),Z2223,Z2223⟩,⟨(R u127 Z3061 127),(R Z6379 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4032,Z7479,(R u106 Z498 106)⟩,⟨Z1388,Z4838,Z1388,Z1388⟩,⟨(R u106 Z2380 106),Z5602,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3229 u94 94),Z6571,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z671,(R Z4236 u20 20),(R (R Z7587 u30 30) u94 94),Z671⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z4971 u90 90),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2549 49),Z5872,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z6946 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z152,Z3649,(R Z7190 u82 82),Z152⟩,⟨Z935,Z4542,Z935,Z935⟩,⟨Z2040,(R Z5219 u20 20),Z2040,Z2040⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6204 u82 82),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z353,Z3858,(R Z7318 u88 88),Z353⟩,⟨Z1190,Z4757,Z1190,Z1190⟩,⟨(R u106 Z2271 106),Z5461,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3100,Z6428,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z555 79),(R Z4068 u90 90),(R (R Z7505 u88 88) u104 104),(R u79 Z555 79)⟩,⟨(R Z1416 u20 20),Z4879,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5703,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),Z6712,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4348,(R (R Z7670 u104 104) u116 116),(R Z718 u94 94)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5033,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2645 u116 116),(R Z6002 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3460,(R (R Z6987 u30 30) u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R (R Z7046 u82 82) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z745 79),(R Z4404 u90 90),(R (R (R Z7702 u30 30) u94 94) u116 116),(R u79 Z745 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R Z5072 u20 20),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,⟨(R u113 Z2743 113),Z6080,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3706,(R (R Z7213 u82 82) u88 88),Z194⟩,⟨(R (R Z1021 u88 88) u116 116),Z4680,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2125,(R Z5260 u20 20),Z2125,Z2125⟩,⟨Z2965,(R Z6296 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z406,Z3886,(R (R Z7408 u88 88) u116 116),Z406⟩,⟨(R Z1286 u90 90),Z4800,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2305,(R Z5519 u90 90),Z2305,Z2305⟩,⟨(R u127 Z3152 127),(R (R Z6520 u30 30) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z603,Z4138,(R (R Z7527 u88 88) u98 98),Z603⟩,⟨Z1465,Z4908,Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z5825,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z6836 u30 30) u94 94) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R Z7087 u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4450,(R (R Z7726 u30 30) u94 94),(R u15 Z763 15)⟩,⟨Z1913,(R Z5114 u90 90),Z1913,Z1913⟩,⟨Z2806,(R Z6131 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3759,(R (R (R (R Z7245 u30 30) u82 82) u94 94) u116 116),Z247⟩,⟨(R u22 Z1082 22),Z4716,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 (R Z2188 u98 98) 106),(R Z5303 u20 20),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z3018,(R (R (R Z6358 u30 30) u88 88) u94 94),Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z3996 u90 90),(R (R (R Z7441 u30 30) u94 94) u116 116),Z459⟩,⟨Z1343,(R Z4823 u90 90),Z1343,Z1343⟩,⟨Z2351,(R Z5575 u90 90),Z2351,Z2351⟩,⟨(R Z3202 u30 30),(R Z6551 u98 98),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4188,(R (R Z7558 u88 88) u116 116),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4935 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z5857,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R (R Z6910 u82 82) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z7155 u104 104) u116 116),(R u1 Z104 1)⟩,⟨Z810,Z4502,(R Z7768 u98 98),Z810⟩,⟨Z2001,Z5186,Z2001,Z2001⟩,⟨Z2871,(R (R (R Z6189 u30 30) u82 82) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z318 15),Z3813,(R Z7285 u82 82),(R u15 Z318 15)⟩,⟨Z1155,Z4743,Z1155,Z1155⟩,⟨Z2238,(R Z5430 u90 90),Z2238,Z2238⟩,⟨Z3071,(R (R Z6390 u88 88) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z512,Z4040,(R Z7486 u116 116),Z512⟩,⟨Z1393,Z4846,Z1393,Z1393⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5607,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3235 63),Z6611,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,(R Z4244 u20 20),(R (R (R Z7633 u30 30) u94 94) u98 98),Z689⟩,⟨(R Z1657 u88 88),(R Z4977 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),(R Z5964 u82 82),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3418,(R (R Z6952 u88 88) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3665,(R (R Z7195 u82 82) u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨Z948,Z4552,Z948,Z948⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5223 u20 20) u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R Z6212 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z365,Z3863,(R (R Z7345 u30 30) u94 94),Z365⟩,⟨(R u22 Z1197 22),Z4765,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u100 Z2276 100),Z5486,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3113,(R (R Z6452 u30 30) u94 94),Z3113,Z3113⟩⟩,⟨⟨Z567,Z4080,(R (R Z7509 u88 88) u116 116),Z567⟩,⟨Z1427,Z4889,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5728,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4356,(R Z7679 u116 116),(R Z722 u94 94)⟩,⟨Z1783,Z5047,Z1783,Z1783⟩,⟨(R (R Z2671 u20 20) u36 36),Z6030,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3467,(R (R Z6991 u30 30) u94 94),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R Z7020 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z730 15),Z4366,(R (R (R Z7689 u30 30) u94 94) u98 98),(R u15 Z730 15)⟩,⟨(R u100 Z1797 100),Z5053,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2706 49),(R Z6046 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3688,(R Z7200 u82 82),(R u100 Z177 100)⟩,⟨Z960,Z4636,Z960,Z960⟩,⟨Z2096,(R (R Z5233 u20 20) u90 90),Z2096,Z2096⟩,⟨Z2935,(R Z6226 u82 82),Z2935,Z2935⟩⟩,⟨⟨Z375,Z3874,(R (R Z7351 u30 30) u94 94),Z375⟩,⟨Z1236,(R Z4771 u20 20),Z1236,Z1236⟩,⟨(R u106 (R u100 Z2282 100) 106),Z5499,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨(R Z3121 u116 116),Z6474,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z581,Z4108,(R (R (R Z7514 u30 30) u88 88) u94 94),Z581⟩,⟨Z1438,Z4894,Z1438,Z1438⟩,⟨Z2475,Z5740,Z2475,Z2475⟩,⟨Z3264,(R (R Z6782 u30 30) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3551,(R Z7054 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z750 79),(R Z4411 u90 90),(R (R (R Z7709 u30 30) u94 94) u116 116),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),Z5094,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u22 Z2762 22),(R Z6104 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3725,(R (R (R Z7227 u30 30) u82 82) u94 94),(R u1 Z213 1)⟩,⟨(R u22 Z1027 22),Z4694,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u106 Z2168 106),(R Z5266 u20 20),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2989 u42 42),(R Z6312 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z3978,Z7419,(R u1 Z426 1)⟩,⟨Z1296,Z4808,Z1296,Z1296⟩,⟨Z2318,(R Z5539 u90 90),Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R (R Z6528 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z608,Z4158,(R Z7534 u88 88),Z608⟩,⟨Z1490,Z4919,Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z5830,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z6887 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R Z7094 u88 88),(R u1 Z45 1)⟩,⟨(R u15 Z768 15),Z4462,(R Z7736 u98 98),(R u15 Z768 15)⟩,⟨(R u102 Z1970 102),Z5143,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2837 127),Z6148,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3764,(R (R Z7255 u82 82) u98 98),(R u102 Z277 102)⟩,⟨(R u22 Z1092 22),Z4726,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2203,(R Z5308 u20 20),Z2203,Z2203⟩,⟨(R u63 Z3037 63),(R (R Z6363 u88 88) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4005,Z7456,(R Z481 u42 42)⟩,⟨Z1366,Z4830,Z1366,Z1366⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5582 u90 90),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3217,(R (R Z6559 u98 98) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z647 79),(R Z4204 u20 20),(R (R Z7565 u88 88) u116 116),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4961,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),Z5863,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3355,(R (R Z6921 u30 30) u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7173 u82 82),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4524,(R Z7828 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2024 u104 104),Z5191,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2881,(R (R Z6195 u82 82) u98 98),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z335 79),Z3831,(R (R Z7296 u30 30) u94 94),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),Z4749,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2249,Z5443,Z2249,Z2249⟩,⟨Z3089,(R Z6399 u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z531 15),Z4050,(R (R Z7498 u88 88) u116 116),(R u15 Z531 15)⟩,⟨Z1400,Z4854,Z1400,Z1400⟩,⟨Z2390,Z5641,Z2390,Z2390⟩,⟨(R u63 Z3244 63),Z6667,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4314 u90 90),(R (R Z7638 u30 30) u94 94),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4989,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z5986 u30 30) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,(R (R Z6971 u30 30) u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7036,(R u1 Z8 1)⟩,⟨(R u15 Z735 15),(R Z4374 u90 90),(R (R (R Z7693 u30 30) u94 94) u98 98),(R u15 Z735 15)⟩,⟨Z1817,(R (R Z5059 u20 20) u90 90),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6056,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3692,(R (R (R Z7205 u82 82) u88 88) u98 98),(R u100 Z182 100)⟩,⟨Z967,Z4642,Z967,Z967⟩,⟨(R Z2108 u42 42),(R Z5241 u20 20),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2947 113),Z6248,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z390,Z3879,(R Z7381 u104 104),Z390⟩,⟨Z1273,(R Z4778 u20 20),Z1273,Z1273⟩,⟨(R u100 Z2286 100),Z5504,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3126 63),(R (R (R Z6496 u30 30) u94 94) u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z590,Z4116,(R (R (R (R Z7519 u30 30) u88 88) u94 94) u116 116),Z590⟩,⟨(R Z1442 u90 90),Z4898,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2479,Z5747,Z2479,Z2479⟩,⟨(R u63 Z3268 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3561,(R (R Z7071 u30 30) u94 94),(R u65 Z32 65)⟩,⟨(R u79 Z755 79),(R Z4418 u90 90),(R (R (R (R Z7715 u30 30) u94 94) u104 104) u116 116),(R u79 Z755 79)⟩,⟨(R u102 Z1900 102),Z5099,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2782 102),(R Z6113 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R (R (R (R Z7238 u30 30) u82 82) u94 94) u98 98),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),Z4706,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2175 106),(R Z5290 u20 20),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2994 106),(R Z6338 u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3983 u20 20),Z7432,(R u65 Z441 65)⟩,⟨Z1303,Z4812,Z1303,Z1303⟩,⟨Z2339,(R Z5562 u90 90),Z2339,Z2339⟩,⟨Z3182,(R Z6538 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z614,Z4174,(R Z7545 u88 88),Z614⟩,⟨(R Z1495 u94 94),(R Z4924 u20 20),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2529 113),Z5834,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),(R Z6898 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3596,(R (R Z7107 u30 30) u94 94),(R (R Z87 u82 82) u98 98)⟩,⟨(R u79 Z788 79),Z4470,(R (R Z7752 u98 98) u104 104),(R u79 Z788 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5147,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2847 127),(R Z6176 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3774,(R (R Z7273 u82 82) u104 104),(R u102 Z288 102)⟩,⟨Z1129,Z4733,Z1129,Z1129⟩,⟨Z2212,(R Z5312 u20 20),Z2212,Z2212⟩,⟨(R u127 Z3051 127),(R (R Z6375 u88 88) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4018,(R Z7472 u104 104),(R u106 Z489 106)⟩,⟨Z1375,Z4835,Z1375,Z1375⟩,⟨(R u102 Z2376 102),(R Z5586 u90 90),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3226 u94 94),(R Z6566 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4222 u20 20),(R (R (R Z7581 u30 30) u94 94) u104 104),(R u79 Z658 79)⟩,⟨(R Z1629 u30 30),Z4965,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2546 49),Z5869,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R (R Z6935 u30 30) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7183 u82 82),(R u65 Z130 65)⟩,⟨(R u22 Z882 22),Z4538,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z2029,(R Z5214 u20 20),Z2029,Z2029⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6200 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R (R (R Z7309 u30 30) u88 88) u94 94),(R u79 Z344 79)⟩,⟨(R u22 Z1184 22),(R Z4754 u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R (R Z2266 u36 36) u42 42),Z5458,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3095,(R (R Z6408 u30 30) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z545 79),Z4062,(R (R Z7502 u88 88) u98 98),(R u79 Z545 79)⟩,⟨Z1407,Z4858,Z1407,Z1407⟩,⟨(R u102 Z2394 102),Z5651,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3250 127),Z6684,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,Z4326,(R (R Z7645 u98 98) u104 104),Z710⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5010,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z5994,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,(R (R Z6983 u30 30) u94 94),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R (R (R Z7042 u30 30) u82 82) u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R Z4392 u90 90),(R (R Z7697 u30 30) u94 94),(R u79 Z742 79)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R Z5069 u20 20),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨(R u113 Z2733 113),(R Z6064 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3699,(R (R Z7210 u82 82) u88 88),(R u100 Z186 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4674,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u106 Z2115 106),(R Z5247 u20 20),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2956 113),(R Z6268 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3883,(R (R Z7401 u88 88) u98 98),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1282 u90 90),(R Z4782 u20 20),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2302,Z5508,Z2302,Z2302⟩,⟨(R u63 Z3139 63),(R (R Z6504 u30 30) u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z595,Z4130,(R (R (R Z7524 u88 88) u98 98) u104 104),Z595⟩,⟨(R Z1446 u90 90),Z4902,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R Z2504 u104 104),Z5751,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3272 63),(R (R Z6830 u30 30) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R (R (R Z7084 u30 30) u88 88) u94 94),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4428,(R (R Z7721 u30 30) u94 94),(R u15 Z760 15)⟩,⟨(R u102 Z1907 102),(R Z5110 u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2793 102),(R (R Z6126 u30 30) u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3746,(R (R (R Z7242 u30 30) u82 82) u94 94),(R u65 Z238 65)⟩,⟨(R u22 Z1077 22),Z4711,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R Z5300 u20 20),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u106 Z3005 106),(R Z6352 u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3993 u90 90),(R (R (R Z7437 u30 30) u94 94) u104 104),(R u65 Z450 65)⟩,⟨(R Z1311 u30 30),(R Z4818 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2345,(R Z5572 u90 90),Z2345,Z2345⟩,⟨(R Z3199 u30 30),(R Z6546 u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z618,Z4182,(R (R Z7550 u88 88) u104 104),Z618⟩,⟨Z1553,(R Z4932 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2533 113),Z5854,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z6905 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R (R Z7127 u30 30) u94 94),(R u1 Z91 1)⟩,⟨(R u79 Z792 79),Z4494,(R (R Z7760 u98 98) u116 116),(R u79 Z792 79)⟩,⟨Z1978,Z5178,Z1978,Z1978⟩,⟨Z2855,(R (R Z6180 u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3797,(R Z7278 u82 82),(R u15 Z308 15)⟩,⟨Z1142,Z4738,Z1142,Z1142⟩,⟨Z2230,(R Z5427 u90 90),Z2230,Z2230⟩,⟨(R u127 Z3062 127),(R Z6380 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4034,(R Z7480 u116 116),(R u106 Z500 106)⟩,⟨Z1389,Z4841,Z1389,Z1389⟩,⟨(R u106 Z2381 106),Z5604,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3232 63),Z6595,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,(R Z4238 u20 20),(R Z7592 u98 98),Z676⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z4973 u90 90),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2550 49),Z5879,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,(R Z6947 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3651,(R (R (R Z7191 u30 30) u82 82) u94 94),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z939 u20 20),Z4544,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2050,(R Z5220 u20 20),Z2050,Z2050⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z6206 u82 82) u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z356,Z3859,(R (R Z7332 u30 30) u94 94),Z356⟩,⟨Z1191,Z4760,Z1191,Z1191⟩,⟨(R u106 Z2272 106),Z5462,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3101,Z6432,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),Z4070,(R Z7506 u88 88),(R u79 Z556 79)⟩,⟨(R Z1418 u20 20),Z4880,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5705,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z6720 u30 30) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,Z4350,(R Z7671 u104 104),Z719⟩,⟨(R (R Z1737 u38 38) u42 42),Z5034,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2668 u36 36),(R Z6019 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3462,(R (R Z6988 u30 30) u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R Z7047 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),(R Z4406 u90 90),(R (R Z7703 u30 30) u94 94),(R u79 Z746 79)⟩,⟨Z1871,(R Z5088 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6083,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R (R Z7214 u82 82) u88 88),(R u1 Z200 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4682,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2135,(R Z5262 u20 20),Z2135,Z2135⟩,⟨Z2966,Z6298,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z411 1),(R Z3918 u90 90),(R Z7410 u88 88),(R u1 Z411 1)⟩,⟨Z1287,Z4801,Z1287,Z1287⟩,⟨Z2313,(R Z5521 u90 90),Z2313,Z2313⟩,⟨(R u127 Z3153 127),(R (R (R Z6522 u30 30) u94 94) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z604,Z4140,(R (R (R Z7528 u88 88) u98 98) u116 116),Z604⟩,⟨Z1466,Z4910,Z1466,Z1466⟩,⟨(R u49 Z2515 49),Z5826,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R (R Z6837 u30 30) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R (R Z7088 u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z4454,(R (R Z7729 u30 30) u94 94),(R u15 Z764 15)⟩,⟨Z1923,Z5116,Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6132 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u22 Z250 22),Z3760,(R (R (R Z7246 u30 30) u82 82) u94 94),(R u22 Z250 22)⟩,⟨(R u22 Z1083 22),Z4718,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2189,(R Z5304 u20 20),Z2189,Z2189⟩,⟨(R u63 Z3019 63),(R (R (R Z6359 u30 30) u88 88) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z460,Z3998,(R (R Z7442 u30 30) u94 94),Z460⟩,⟨Z1355,(R Z4824 u90 90),Z1355,Z1355⟩,⟨Z2352,(R Z5577 u90 90),Z2352,Z2352⟩,⟨(R Z3203 u30 30),(R Z6552 u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4194 u20 20),(R Z7559 u88 88),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4936 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z5858,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R Z6912 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z7156 u104 104),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4506,Z7782,(R u49 (R u1 Z821 1) 49)⟩,⟨Z2002,Z5187,Z2002,Z2002⟩,⟨Z2872,(R (R (R Z6190 u30 30) u82 82) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z320 15),Z3823,(R Z7286 u82 82),(R u15 Z320 15)⟩,⟨Z1167,Z4745,Z1167,Z1167⟩,⟨Z2240,Z5432,Z2240,Z2240⟩,⟨Z3082,(R (R Z6391 u88 88) u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z513 15),Z4042,(R Z7489 u88 88),(R u15 Z513 15)⟩,⟨Z1394,Z4847,Z1394,Z1394⟩,⟨(R u106 Z2386 106),Z5629,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3237 63),Z6615,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4246 u20 20),(R (R Z7634 u30 30) u94 94),(R Z692 u30 30)⟩,⟨Z1659,Z4980,Z1659,Z1659⟩,⟨Z2594,Z5970,Z2594,Z2594⟩,⟨Z3420,(R Z6954 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z173,Z3666,(R Z7196 u82 82),Z173⟩,⟨Z949,Z4626,Z949,Z949⟩,⟨(R Z2055 u36 36),(R (R Z5224 u20 20) u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2921 49),(R Z6215 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z366,Z3864,(R (R (R Z7346 u30 30) u94 94) u104 104),Z366⟩,⟨(R u22 Z1198 22),Z4766,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u100 Z2277 100),Z5487,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3116,(R Z6456 u98 98),Z3116,Z3116⟩⟩,⟨⟨Z576,Z4090,(R Z7510 u88 88),Z576⟩,⟨Z1428,Z4890,Z1428,Z1428⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5729,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R (R (R Z6753 u30 30) u82 82) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4358,Z7680,(R Z723 u94 94)⟩,⟨(R Z1786 u36 36),Z5048,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6034 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3488,(R Z6996 u98 98),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R Z7028 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z731 15),Z4368,(R (R (R (R Z7690 u30 30) u94 94) u98 98) u104 104),(R u15 Z731 15)⟩,⟨(R u100 Z1798 100),Z5054,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2707 49),(R Z6047 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z179,Z3689,(R (R Z7202 u82 82) u88 88),Z179⟩,⟨Z961,Z4637,Z961,Z961⟩,⟨(R Z2104 u42 42),(R (R Z5234 u20 20) u90 90),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2940 113),(R Z6227 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z377,Z3875,(R (R Z7352 u30 30) u94 94),Z377⟩,⟨Z1259,(R Z4772 u20 20),Z1259,Z1259⟩,⟨(R u106 (R u100 Z2283 100) 106),Z5500,(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨(R Z3122 u116 116),Z6476,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z586,Z4110,(R (R (R (R Z7515 u30 30) u88 88) u94 94) u104 104),Z586⟩,⟨Z1439,Z4895,Z1439,Z1439⟩,⟨Z2476,Z5743,Z2476,Z2476⟩,⟨(R u63 Z3265 63),(R Z6794 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R (R Z7057 u30 30) u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z751 79),(R Z4412 u90 90),(R (R Z7710 u30 30) u94 94),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),Z5096,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u22 Z2768 22),Z6108,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,(R (R Z7231 u82 82) u104 104),(R u65 Z221 65)⟩,⟨Z1063,Z4696,Z1063,Z1063⟩,⟨(R u106 Z2169 106),(R Z5267 u20 20),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2990 u42 42),Z6314,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z434 65),Z3980,Z7422,(R u65 Z434 65)⟩,⟨Z1297,Z4809,Z1297,Z1297⟩,⟨Z2319,(R Z5540 u90 90),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z6532 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z611,Z4160,(R Z7537 u88 88),Z611⟩,⟨Z1491,Z4920,Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z5831,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),(R Z6891 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,(R (R Z7096 u30 30) u94 94),(R u65 Z62 65)⟩,⟨(R u79 Z785 79),Z4464,(R Z7743 u98 98),(R u79 Z785 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5144,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6163,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3765,(R (R Z7256 u82 82) u98 98),(R u102 Z282 102)⟩,⟨(R u22 Z1095 22),Z4728,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2204,(R Z5309 u20 20),Z2204,Z2204⟩,⟨(R u127 Z3045 127),(R (R Z6364 u88 88) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4006,Z7459,(R Z483 u42 42)⟩,⟨Z1369,Z4832,Z1369,Z1369⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5583 u90 90),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3220,(R Z6562 u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z648 79),(R Z4206 u20 20),(R Z7566 u88 88),(R u79 Z648 79)⟩,⟨Z1606,Z4962,Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z5864,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,Z6927,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R (R Z7174 u82 82) u88 88),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4532,(R Z7834 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2025 u104 104),Z5192,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2883,(R (R Z6196 u82 82) u98 98),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z340 79),Z3832,Z7302,(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),Z4750,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2252,Z5450,Z2252,Z2252⟩,⟨Z3091,(R Z6400 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z539 79),Z4052,(R Z7499 u88 88),(R u79 Z539 79)⟩,⟨Z1401,Z4855,Z1401,Z1401⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5647,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3247 63),Z6672,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R Z4316 u90 90),(R (R Z7639 u30 30) u94 94),Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5004,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z5988 u30 30) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3445,Z6977,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R Z7037 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z737 15),(R Z4378 u90 90),(R (R (R (R Z7694 u30 30) u94 94) u98 98) u116 116),(R u15 Z737 15)⟩,⟨(R u100 Z1853 100),(R Z5062 u20 20),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2727 113),(R (R Z6060 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3694,(R (R Z7206 u82 82) u88 88),(R u100 Z183 100)⟩,⟨Z969,Z4644,Z969,Z969⟩,⟨(R u106 Z2110 106),(R Z5243 u20 20),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2952 113),(R (R Z6250 u30 30) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3880,Z7388,(R Z400 u88 88)⟩,⟨Z1274,(R Z4779 u20 20),Z1274,Z1274⟩,⟨Z2287,Z5505,Z2287,Z2287⟩,⟨(R u63 Z3127 63),(R (R Z6497 u30 30) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z591,Z4118,(R (R (R Z7520 u30 30) u88 88) u94 94),Z591⟩,⟨(R Z1443 u90 90),Z4899,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2501 u104 104),Z5748,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3269 63),(R Z6804 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z7081,(R u65 Z34 65)⟩,⟨(R u79 Z757 79),(R Z4420 u90 90),(R (R (R Z7716 u30 30) u94 94) u104 104),(R u79 Z757 79)⟩,⟨(R u102 Z1901 102),Z5100,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2787 102),(R Z6114 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R (R (R Z7239 u30 30) u82 82) u94 94),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),Z4708,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2178 106),(R Z5291 u20 20),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2997 106),Z6346,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3984 u20 20),(R (R (R Z7434 u30 30) u94 94) u98 98),(R u65 Z446 65)⟩,⟨Z1304,(R Z4813 u90 90),Z1304,Z1304⟩,⟨Z2342,(R Z5563 u90 90),Z2342,Z2342⟩,⟨Z3185,(R Z6539 u98 98),Z3185,Z3185⟩⟩,⟨⟨Z615,Z4176,(R (R Z7547 u88 88) u104 104),Z615⟩,⟨(R Z1496 u94 94),(R Z4926 u20 20),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2530 113),Z5835,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3316,(R Z6901 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R Z7123 u30 30) u94 94),Z88⟩,⟨(R u79 Z789 79),Z4472,(R (R Z7753 u98 98) u104 104),(R u79 Z789 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5166,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z2849 127),(R (R Z6177 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3793,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u102 Z291 102)⟩,⟨Z1130,(R Z4734 u20 20),Z1130,Z1130⟩,⟨Z2214,(R Z5418 u90 90),Z2214,Z2214⟩,⟨(R u127 Z3056 127),(R (R Z6376 u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4020,Z7474,(R u106 Z492 106)⟩,⟨Z1376,Z4836,Z1376,Z1376⟩,⟨Z2377,Z5587,Z2377,Z2377⟩,⟨(R Z3227 u94 94),(R Z6567 u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4230 u20 20),(R (R Z7584 u30 30) u94 94),(R u79 Z659 79)⟩,⟨(R Z1630 u30 30),(R Z4966 u90 90),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2547 49),Z5870,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,(R Z6939 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R Z7186 u82 82),Z141⟩,⟨(R Z888 u20 20),Z4539,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2038,(R Z5216 u20 20),Z2038,Z2038⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6202 u82 82),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3848,(R Z7311 u88 88),(R u79 Z346 79)⟩,⟨(R u22 Z1185 22),Z4755,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u106 Z2269 106),Z5459,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3096,(R Z6410 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z550 79),Z4064,(R Z7503 u88 88),(R u79 Z550 79)⟩,⟨Z1410,Z4877,Z1410,Z1410⟩,⟨Z2401,Z5660,Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z6688,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,Z4328,(R Z7647 u98 98),Z712⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5030,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2635 113),Z5998,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R (R Z6984 u30 30) u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R (R Z7043 u82 82) u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R Z4400 u90 90),(R (R (R Z7698 u30 30) u94 94) u104 104),(R u79 Z743 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),(R Z5070 u20 20),(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨(R u113 Z2738 113),Z6067,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3701,(R (R Z7211 u82 82) u88 88),(R u100 Z187 100)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4676,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u106 Z2116 106),(R Z5255 u20 20),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2958 113),Z6292,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3884,(R (R Z7404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1283 u90 90),(R Z4783 u20 20),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2303,(R Z5510 u90 90),Z2303,Z2303⟩,⟨(R u63 Z3140 63),(R (R Z6512 u30 30) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z599,Z4132,(R (R Z7525 u88 88) u98 98),Z599⟩,⟨Z1447,Z4903,Z1447,Z1447⟩,⟨(R Z2505 u104 104),Z5823,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3273 63),(R (R (R Z6832 u30 30) u94 94) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R (R Z7085 u88 88) u98 98),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4438,(R (R Z7723 u30 30) u94 94),(R u15 Z761 15)⟩,⟨Z1911,(R Z5111 u90 90),Z1911,Z1911⟩,⟨(R u102 Z2796 102),(R (R Z6128 u30 30) u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R (R (R Z7243 u30 30) u82 82) u94 94),(R u65 Z239 65)⟩,⟨(R u22 Z1079 22),Z4712,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z5301 u20 20),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u106 Z3008 106),(R Z6354 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3994 u90 90),(R (R Z7439 u30 30) u94 94),(R u65 Z452 65)⟩,⟨(R Z1314 u30 30),(R Z4821 u90 90),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2347,(R Z5573 u90 90),Z2347,Z2347⟩,⟨(R Z3200 u30 30),(R Z6547 u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z619 15),Z4184,(R (R Z7551 u88 88) u104 104),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4933 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z5855,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,(R (R (R Z6906 u30 30) u82 82) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R Z7129 u98 98),(R u1 Z92 1)⟩,⟨(R u79 Z793 79),Z4498,(R (R Z7766 u98 98) u116 116),(R u79 Z793 79)⟩,⟨Z1989,Z5182,Z1989,Z1989⟩,⟨Z2859,(R Z6184 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3799,(R Z7283 u82 82),(R u15 Z309 15)⟩,⟨Z1153,Z4739,Z1153,Z1153⟩,⟨Z2236,(R Z5428 u90 90),Z2236,Z2236⟩,⟨(R u127 Z3063 127),(R Z6383 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4036,Z7481,(R u106 Z503 106)⟩,⟨Z1390,Z4844,Z1390,Z1390⟩,⟨(R u102 Z2382 102),Z5605,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),Z6600,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z680,(R Z4240 u20 20),(R Z7617 u104 104),Z680⟩,⟨(R Z1655 u94 94),(R Z4975 u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2551 49),(R Z5886 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R (R (R Z6948 u30 30) u88 88) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3661,(R (R Z7192 u82 82) u98 98),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z4548,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5221 u20 20),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2912,(R (R Z6208 u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨Z357,Z3860,Z7338,Z357⟩,⟨Z1192,Z4763,Z1192,Z1192⟩,⟨(R u100 Z2273 100),Z5463,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3109,Z6448,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z557 79),Z4072,(R Z7507 u88 88),(R u79 Z557 79)⟩,⟨Z1425,Z4881,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5726,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6731 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4352,Z7673,(R Z720 u94 94)⟩,⟨Z1765,Z5042,Z1765,Z1765⟩,⟨(R Z2669 u20 20),Z6022,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,(R (R (R Z6989 u30 30) u94 94) u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R Z7048 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R Z4408 u90 90),(R (R Z7704 u30 30) u94 94),(R u79 Z747 79)⟩,⟨Z1891,Z5089,Z1891,Z1891⟩,⟨(R u113 Z2745 113),(R Z6091 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3719,(R (R (R Z7216 u30 30) u82 82) u94 94),(R u1 Z201 1)⟩,⟨Z1023,Z4684,Z1023,Z1023⟩,⟨(R u106 Z2163 106),(R Z5263 u20 20),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2976,Z6302,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),Z3930,(R (R Z7412 u30 30) u94 94),(R u1 Z414 1)⟩,⟨Z1290,Z4802,Z1290,Z1290⟩,⟨Z2314,(R Z5530 u90 90),Z2314,Z2314⟩,⟨(R u127 Z3154 127),(R (R (R Z6523 u30 30) u94 94) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z605,Z4142,(R (R Z7529 u88 88) u98 98),Z605⟩,⟨(R Z1469 u30 30),Z4916,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2518 49),Z5827,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R (R Z6838 u30 30) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,(R Z7090 u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4456,(R (R (R Z7730 u30 30) u94 94) u116 116),(R u15 Z765 15)⟩,⟨(R u102 Z1958 102),Z5124,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2815 63),Z6136,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3761,(R (R (R Z7247 u30 30) u82 82) u94 94),(R u22 Z261 22)⟩,⟨(R u22 Z1086 22),Z4720,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2191,(R Z5305 u20 20),Z2191,Z2191⟩,⟨(R u63 Z3023 63),(R (R (R Z6360 u30 30) u88 88) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z470,Z4000,(R (R Z7443 u30 30) u94 94),Z470⟩,⟨Z1356,(R Z4825 u90 90),Z1356,Z1356⟩,⟨Z2358,(R Z5579 u90 90),Z2358,Z2358⟩,⟨Z3208,(R Z6555 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z643,(R (R Z4198 u20 20) u90 90),(R Z7560 u88 88),Z643⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4952 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z5859,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,(R (R Z6914 u82 82) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R Z7157 u104 104),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4510,(R (R Z7824 u104 104) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,Z5188,Z2015,Z2015⟩,⟨Z2875,(R (R (R Z6191 u30 30) u82 82) u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z328 79),Z3826,(R (R Z7290 u82 82) u116 116),(R u79 Z328 79)⟩,⟨Z1168,Z4746,Z1168,Z1168⟩,⟨Z2241,Z5439,Z2241,Z2241⟩,⟨Z3085,(R Z6394 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z518 15),Z4044,(R (R (R Z7490 u30 30) u88 88) u94 94),(R u15 Z518 15)⟩,⟨Z1395,Z4848,Z1395,Z1395⟩,⟨(R u106 Z2387 106),Z5630,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3238 63),(R Z6619 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4248 u20 20),(R (R Z7635 u30 30) u94 94),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4983,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),(R Z5975 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3432,(R (R Z6956 u88 88) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3680,(R Z7197 u82 82),(R u100 Z174 100)⟩,⟨Z950,Z4628,Z950,Z950⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5227 u20 20) u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2929 49),(R Z6216 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z369,Z3866,(R (R Z7347 u30 30) u94 94),Z369⟩,⟨Z1202,Z4767,Z1202,Z1202⟩,⟨(R u106 (R u100 Z2279 100) 106),Z5495,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨(R Z3118 u116 116),Z6460,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z577,Z4098,(R Z7511 u88 88),Z577⟩,⟨Z1429,Z4891,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5730,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z6754 u82 82) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4360,(R Z7685 u116 116),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),Z5050,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6035 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3489,(R Z6999 u98 98),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z7029,(R u1 Z6 1)⟩,⟨(R u15 Z732 15),(R Z4370 u90 90),(R (R (R Z7691 u30 30) u94 94) u98 98),(R u15 Z732 15)⟩,⟨(R u100 Z1799 100),Z5055,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2712 49),(R Z6048 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3690,(R (R Z7203 u82 82) u88 88),(R u100 Z180 100)⟩,⟨Z964,Z4638,Z964,Z964⟩,⟨(R Z2105 u42 42),(R Z5236 u20 20),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2943 113),(R Z6231 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z378,Z3876,(R Z7357 u98 98),Z378⟩,⟨Z1260,(R Z4773 u20 20),Z1260,Z1260⟩,⟨(R u106 Z2284 106),Z5502,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3123 u116 116),Z6492,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z588,Z4112,(R (R (R Z7517 u30 30) u88 88) u94 94),Z588⟩,⟨Z1440,Z4896,Z1440,Z1440⟩,⟨Z2477,Z5744,Z2477,Z2477⟩,⟨(R u63 Z3266 63),(R (R (R Z6795 u30 30) u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,(R Z7068 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z753 79),(R Z4414 u90 90),(R (R Z7711 u30 30) u94 94),(R u79 Z753 79)⟩,⟨Z1897,Z5097,Z1897,Z1897⟩,⟨(R Z2774 u38 38),Z6110,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3727,(R Z7233 u82 82),(R u65 Z225 65)⟩,⟨Z1065,Z4698,Z1065,Z1065⟩,⟨(R u106 Z2172 106),(R Z5288 u20 20),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2991 u42 42),(R Z6324 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3981 u20 20),(R (R Z7423 u30 30) u94 94),(R u65 Z437 65)⟩,⟨Z1298,Z4810,Z1298,Z1298⟩,⟨Z2326,(R Z5541 u90 90),Z2326,Z2326⟩,⟨Z3175,(R Z6535 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z612,Z4170,(R Z7538 u88 88),Z612⟩,⟨Z1492,(R Z4922 u20 20),Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z5832,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R Z6894 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,(R Z7100 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z4466,(R (R Z7749 u98 98) u104 104),(R u79 Z786 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5145,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6168,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,Z3771,(R Z7260 u82 82),Z284⟩,⟨(R (R u22 Z1100 22) u30 30),Z4730,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2205,(R Z5310 u20 20),Z2205,Z2205⟩,⟨(R u127 Z3049 127),(R Z6367 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4007,Z7467,(R Z484 u42 42)⟩,⟨Z1370,Z4833,Z1370,Z1370⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5584 u90 90),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3224,(R Z6563 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),(R Z4210 u20 20),(R (R Z7567 u30 30) u94 94),(R u79 Z656 79)⟩,⟨(R Z1627 u30 30),Z4963,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2544 49),Z5866,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,Z6930,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R (R (R Z7177 u30 30) u82 82) u94 94),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4534,(R Z7846 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),(R (R Z5208 u20 20) u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2884,(R Z6198 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z341 79),Z3837,Z7305,(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),(R Z4751 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2261,Z5451,Z2261,Z2261⟩,⟨Z3093,Z6404,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z543 79),(R Z4054 u20 20),(R Z7500 u88 88),(R u79 Z543 79)⟩,⟨Z1404,Z4856,Z1404,Z1404⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5648,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3248 127),Z6675,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z706,Z4318,(R (R Z7641 u30 30) u94 94),Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5008,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z5991 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,Z6980,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R Z7038 u82 82),(R u1 Z11 1)⟩,⟨(R u15 Z738 15),(R Z4380 u90 90),(R (R (R Z7695 u30 30) u94 94) u98 98),(R u15 Z738 15)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R Z5065 u20 20),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨(R u113 Z2731 113),(R Z6062 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z184,Z3696,(R (R Z7207 u82 82) u88 88),Z184⟩,⟨Z1004,Z4646,Z1004,Z1004⟩,⟨(R u106 Z2112 106),(R Z5244 u20 20),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2953 113),(R (R Z6252 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3881,(R Z7399 u88 88),(R Z401 u104 104)⟩,⟨Z1277,(R Z4780 u20 20),Z1277,Z1277⟩,⟨(R u100 Z2288 100),Z5506,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3128 63),(R (R Z6498 u30 30) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z593,Z4120,(R (R (R Z7521 u30 30) u88 88) u94 94),Z593⟩,⟨(R Z1444 u90 90),Z4900,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2502 u104 104),Z5749,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3270 63),(R (R Z6818 u30 30) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7082 u88 88),Z35⟩,⟨Z758,Z4422,(R (R (R Z7717 u30 30) u94 94) u104 104),Z758⟩,⟨(R u102 Z1905 102),Z5101,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2790,(R Z6116 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R (R (R Z7240 u30 30) u82 82) u94 94),(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),Z4709,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2181 106),(R Z5298 u20 20),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3002,Z6348,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),Z3990,(R (R Z7435 u30 30) u94 94),(R u65 Z447 65)⟩,⟨Z1308,(R Z4814 u90 90),Z1308,Z1308⟩,⟨Z2343,(R Z5564 u90 90),Z2343,Z2343⟩,⟨Z3194,(R Z6540 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z616,Z4178,(R (R Z7548 u88 88) u104 104),Z616⟩,⟨(R Z1497 u94 94),(R Z4929 u20 20),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2531 113),Z5836,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z6902 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R (R Z7124 u30 30) u94 94),(R u1 Z89 1)⟩,⟨(R u79 Z790 79),Z4482,(R Z7754 u98 98),(R u79 Z790 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5167,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z6178 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3794,(R (R Z7276 u82 82) u104 104),(R Z294 u86 86)⟩,⟨Z1135,Z4736,Z1135,Z1135⟩,⟨Z2217,(R Z5420 u90 90),Z2217,Z2217⟩,⟨(R u127 Z3057 127),(R Z6377 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z496,Z4028,Z7478,Z496⟩,⟨Z1381,Z4837,Z1381,Z1381⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5600,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R Z3228 u94 94),(R Z6568 u98 98),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4232 u20 20),(R (R Z7586 u30 30) u94 94),(R u79 Z660 79)⟩,⟨Z1631,(R Z4968 u90 90),Z1631,Z1631⟩,⟨(R u49 Z2548 49),Z5871,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,Z6944,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z146,Z3647,(R (R Z7188 u82 82) u88 88),Z146⟩,⟨Z917,Z4540,Z917,Z917⟩,⟨Z2039,(R Z5218 u20 20),Z2039,Z2039⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6203 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z349,Z3854,(R (R Z7313 u88 88) u104 104),Z349⟩,⟨(R u22 Z1186 22),Z4756,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u106 (R u100 Z2270 100) 106),Z5460,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨Z3097,(R Z6412 u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z551 79),(R Z4066 u90 90),(R Z7504 u88 88),(R u79 Z551 79)⟩,⟨Z1413,Z4878,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5702,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6703 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z715,Z4338,Z7662,Z715⟩,⟨(R (R Z1735 u36 36) u38 38),Z5031,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z5999,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R (R (R Z6985 u30 30) u94 94) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z7045 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R Z4402 u90 90),(R (R Z7701 u30 30) u94 94),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5071 u20 20),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u113 Z2739 113),Z6078,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z188,Z3703,(R (R (R Z7212 u82 82) u88 88) u116 116),Z188⟩,⟨(R (R Z1020 u82 82) u116 116),Z4678,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2122,(R Z5256 u20 20),Z2122,Z2122⟩,⟨Z2961,(R Z6294 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3885,(R Z7406 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1285 u90 90),(R Z4799 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2304,(R Z5518 u90 90),Z2304,Z2304⟩,⟨(R u127 Z3151 127),(R (R Z6516 u30 30) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z602,(R Z4136 u90 90),(R (R Z7526 u88 88) u98 98),Z602⟩,⟨Z1464,Z4906,Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z5824,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R (R Z6835 u30 30) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7086 u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4446,(R (R Z7725 u30 30) u94 94),(R u15 Z762 15)⟩,⟨Z1912,(R Z5113 u90 90),Z1912,Z1912⟩,⟨(R Z2801 u86 86),(R Z6130 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z244,Z3758,(R (R (R Z7244 u30 30) u82 82) u94 94),Z244⟩,⟨(R u22 Z1080 22),Z4714,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5302 u20 20),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z3013 u90 90),(R Z6356 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z455,(R Z3995 u90 90),(R (R Z7440 u30 30) u94 94),Z455⟩,⟨Z1341,(R Z4822 u90 90),Z1341,Z1341⟩,⟨Z2348,(R Z5574 u90 90),Z2348,Z2348⟩,⟨(R Z3201 u30 30),(R Z6548 u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4186,(R Z7555 u88 88),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4934 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z5856,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R (R Z6907 u82 82) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R Z7133 u98 98),(R u1 Z101 1)⟩,⟨(R u79 Z794 79),Z4500,(R (R Z7767 u98 98) u116 116),(R u79 Z794 79)⟩,⟨Z1990,Z5184,Z1990,Z1990⟩,⟨Z2860,(R Z6188 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z315 15),Z3800,(R (R Z7284 u82 82) u116 116),(R u15 Z315 15)⟩,⟨Z1154,Z4740,Z1154,Z1154⟩,⟨Z2237,(R Z5429 u90 90),Z2237,Z2237⟩,⟨Z3068,(R Z6387 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z506 u90 90),Z4038,Z7485,(R Z506 u90 90)⟩,⟨Z1392,Z4845,Z1392,Z1392⟩,⟨(R u102 Z2383 102),Z5606,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3234 63),Z6607,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z684,(R Z4242 u20 20),(R Z7631 u116 116),Z684⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z4976 u90 90),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2572 113),Z5956,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,(R (R Z6949 u88 88) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3663,(R Z7194 u82 82),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z941 u20 20),Z4550,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5222 u20 20) u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2917 49),(R Z6211 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z359,Z3861,(R (R (R Z7343 u30 30) u94 94) u98 98),Z359⟩,⟨(R u22 Z1196 22),Z4764,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2275,Z5485,Z2275,Z2275⟩,⟨Z3110,(R (R Z6450 u30 30) u94 94),Z3110,Z3110⟩⟩,⟨⟨Z565,Z4074,(R Z7508 u88 88),Z565⟩,⟨Z1426,Z4882,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5727,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6738 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4354,Z7678,(R Z721 u94 94)⟩,⟨Z1782,Z5044,Z1782,Z1782⟩,⟨(R (R Z2670 u20 20) u36 36),Z6028,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3465,(R (R Z6990 u30 30) u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R Z7049 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R Z4409 u90 90),(R (R Z7707 u30 30) u94 94),(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),Z5090,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2750,Z6098,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R (R Z7220 u82 82) u104 104),(R u1 Z207 1)⟩,⟨(R u22 Z1025 22),Z4688,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u106 Z2165 106),(R Z5264 u20 20),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2978,(R Z6310 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),Z3974,Z7415,(R u1 Z415 1)⟩,⟨Z1291,Z4805,Z1291,Z1291⟩,⟨Z2316,(R Z5537 u90 90),Z2316,Z2316⟩,⟨(R u127 Z3162 127),(R (R (R Z6524 u30 30) u94 94) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z606,Z4146,(R (R Z7530 u88 88) u98 98),Z606⟩,⟨(R Z1470 u30 30),Z4917,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2520 49),Z5828,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3294 127),(R Z6865 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R (R Z7092 u88 88) u116 116),(R u1 Z43 1)⟩,⟨(R u15 Z766 15),Z4458,(R (R (R Z7731 u30 30) u94 94) u116 116),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),Z5125,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2826 63),Z6139,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3762,(R (R Z7252 u82 82) u98 98),(R Z269 u38 38)⟩,⟨(R u22 Z1088 22),Z4722,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2192,(R Z5306 u20 20),Z2192,Z2192⟩,⟨(R u63 Z3024 63),(R (R Z6361 u88 88) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z471,Z4002,(R Z7448 u98 98),Z471⟩,⟨Z1363,Z4826,Z1363,Z1363⟩,⟨Z2364,(R Z5580 u90 90),Z2364,Z2364⟩,⟨Z3211,(R Z6556 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4200 u20 20) u90 90),(R Z7562 u88 88),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4955,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z5860,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R Z6915 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z7170 u116 116),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4512,(R Z7825 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,Z5189,Z2016,Z2016⟩,⟨Z2878,(R (R (R Z6192 u30 30) u82 82) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z331 79),Z3829,(R (R Z7291 u82 82) u116 116),(R u79 Z331 79)⟩,⟨Z1171,Z4747,Z1171,Z1171⟩,⟨Z2242,Z5440,Z2242,Z2242⟩,⟨Z3086,(R Z6395 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z519 15),Z4046,(R (R Z7491 u88 88) u98 98),(R u15 Z519 15)⟩,⟨Z1397,Z4851,Z1397,Z1397⟩,⟨(R u102 Z2388 102),Z5638,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3239 63),(R Z6636 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4250 u20 20),(R (R (R Z7636 u30 30) u94 94) u104 104),(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4987,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),(R Z5976 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3433,(R Z6958 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z175,Z3684,(R Z7198 u82 82),Z175⟩,⟨Z951,Z4630,Z951,Z951⟩,⟨Z2083,(R (R Z5231 u20 20) u90 90),Z2083,Z2083⟩,⟨(R u49 Z2930 49),(R Z6220 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z372,Z3868,(R (R Z7349 u30 30) u94 94),Z372⟩,⟨(R Z1207 u20 20),(R Z4769 u20 20),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u106 Z2280 106),Z5496,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3119 u116 116),Z6464,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z579,Z4100,(R (R (R (R Z7512 u30 30) u88 88) u94 94) u98 98),Z579⟩,⟨Z1430,Z4892,Z1430,Z1430⟩,⟨Z2454,Z5738,Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R (R Z6768 u30 30) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4362,(R Z7686 u116 116),(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),Z5051,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,(R Z6036 u82 82),Z2700,Z2700⟩,⟨Z3491,(R Z7017 u104 104),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37536 ok37536)
