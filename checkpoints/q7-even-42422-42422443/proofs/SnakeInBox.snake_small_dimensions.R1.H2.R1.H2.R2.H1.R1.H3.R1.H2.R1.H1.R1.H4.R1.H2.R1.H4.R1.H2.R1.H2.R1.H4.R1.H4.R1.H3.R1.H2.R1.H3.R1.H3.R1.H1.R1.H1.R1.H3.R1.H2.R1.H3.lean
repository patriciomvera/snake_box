import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s22619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379562399781945344016) (lf 57349) (lf 57349)) (node (lf 7315218445) (lf 900822185693216826) (lf 7315218445) (lf 7315218445)) (node (lf 64327135043605) (lf 118758262374436) (lf 64327135043605) (lf 64327135043605)) (lf 2023663)) (node (node (lf 1138699) (lf 1008908577555300376) (lf 1138699) (lf 1138699)) (node (lf 846776247694688404) (lf 8855446073854818779212) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 121510733373595) (lf 1654858) (lf 121510733373595) (lf 121510733373595)) (lf 3162407)) (node (node (lf 12013707411) (lf 1008908577555300380) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 6272631652368769122316) (lf 1613893) (lf 1613893)) (node (lf 2040041) (lf 129757942218856) (lf 2040041) (lf 2040041)) (lf 3162451)) (node (node (lf 221207) (lf 1116988373153251374) (lf 221207) (lf 221207)) (node (lf 59929625469003) (lf 1212436) (lf 59929625469003) (lf 59929625469003)) (lf 16712130775) (lf 1008885487810928656))) (node (node (node (lf 1409359877) (lf 8043699229632225706000) (lf 1409359877) (lf 1409359877)) (node (lf 11745419407) (lf 900825484228100160) (lf 11745419407) (lf 11745419407)) (node (lf 1108004270019068054) (lf 127554489745446) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17248952545)) (node (node (lf 1140957189) (lf 1117002666804314136) (lf 1140957189) (lf 1140957189)) (node (lf 135252212498582) (lf 9150666047623862812768) (lf 135252212498582) (lf 135252212498582)) (node (lf 53332555702301) (lf 8560172059089269456956) (lf 53332555702301) (lf 53332555702301)) (lf 3457327)) (node (node (lf 83418980840614172431630340) (lf 1080973869248479260) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 118210990497927) (lf 7305676342096147333132) (lf 118210990497927) (lf 118210990497927)) (lf 1974509) (lf 3318163)) (node (node (lf 2214797329) (lf 7527136372163099492404) (lf 2214797329) (lf 2214797329)) (node (lf 1062970472097464516) (lf 108861583835156) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 141303956283609) (lf 837748699420622864))) (node (node (node (lf 13221666949) (lf 98959536390168) (lf 13221666949) (lf 13221666949)) (node (lf 63225878454323) (lf 9150593972437638709312) (lf 63225878454323) (lf 63225878454323)) (node (lf 53332287332377) (lf 115460130095146) (lf 53332287332377) (lf 53332287332377)) (lf 3383707)) (node (node (lf 1140973579) (lf 1080987063388209176) (lf 1140973579) (lf 1140973579)) (node (lf 1126003273486450858) (lf 7969759126551875895304) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1153045214430691488) (lf 127556503011396) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3375425)) (node (node (lf 14429642887) (lf 1008923970718318620) (lf 14429642887) (lf 14429642887)) (node (lf 57730333745161) (lf 103363488743436) (lf 57730333745161) (lf 57730333745161)) (lf 70926084186217) (lf 3309929)) (node (node (lf 1482917) (lf 927840484922605620) (lf 1482917) (lf 1482917)) (node (lf 130855776862350) (lf 7231889378995314442276) (lf 130855776862350) (lf 130855776862350)) (lf 16846332125) (lf 79170474573840))) (node (node (node (lf 7305658333200028598407) (lf 918833285130780696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412501) (lf 9150548940839411433544) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159866687688) (lf 1540156) (lf 123159866687688) (lf 123159866687688)) (lf 3244315)) (node (node (lf 1224996691971784712) (lf 900818886352863260) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12685107381) (lf 120955406614536) (lf 12685107381) (lf 12685107381)) (node (lf 1613989) (lf 134153707094086) (lf 1613989) (lf 1613989)) (lf 3293511)) (node (node (lf 14698111123) (lf 837765193840148526) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385855918146) (lf 120955675049996) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 66528305913909) (lf 3375481)) (node (node (lf 1908873) (lf 8264979114614571089974) (lf 1908873) (lf 1908873)) (node (lf 48933972369429) (lf 127554355527716) (lf 48933972369429) (lf 48933972369429)) (lf 1153058959936684220) (lf 8043591143241168617488)))) (node (node (node (node (lf 548869) (lf 8043645186436697161744) (lf 548869) (lf 548869)) (node (lf 7315365901) (lf 918836584202731578) (lf 7315365901) (lf 7315365901)) (node (lf 102762974726248130400518164) (lf 134151425392676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8658034753)) (node (node (lf 9597722763) (lf 105558753935384) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 1080977167783460942) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020867820241050) (lf 1802332) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3162411)) (node (node (lf 12013756563) (lf 918839882200645660) (lf 12013756563) (lf 12013756563)) (node (lf 11953868503918561476612) (lf 7231862344203410636812) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175145161) (lf 9002984000946279481426) (lf 16175145161) (lf 16175145161)) (lf 3342675)) (node (node (lf 1319067) (lf 7084369478396991160372) (lf 1319067) (lf 1319067)) (node (lf 51132458639373) (lf 129752305074196) (lf 51132458639373) (lf 51132458639373)) (lf 2039929) (lf 105557411520540))) (node (node (node (lf 2483134469) (lf 927820693713305616) (lf 2483134469) (lf 2483134469)) (node (lf 1581231) (lf 9150485886046581620800) (lf 1581231) (lf 1581231)) (node (lf 53332287348821) (lf 107763548586026) (lf 53332287348821) (lf 53332287348821)) (lf 3195139)) (node (node (lf 1946263557) (lf 981896874993221656) (lf 1946263557) (lf 1946263557)) (node (lf 67623924949035) (lf 7305541231908302716936) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853197) (lf 129754989428796) (lf 14832853197) (lf 14832853197)) (lf 3195187)) (node (node (lf 12080816274) (lf 963882476215304220) (lf 12080816274) (lf 12080816274)) (node (lf 117661167575174) (lf 97865930522636) (lf 117661167575174) (lf 117661167575174)) (lf 1957999) (lf 3473761)) (node (node (lf 6509830161) (lf 9150449850652492824628) (lf 6509830161) (lf 6509830161)) (node (lf 8707854107422429315212) (lf 120956211920916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153058410315284696) (lf 981863889643962384))) (node (node (node (lf 2617319431) (lf 5637373976) (lf 2617319431) (lf 2617319431)) (node (lf 100617462112403) (lf 8043699260418551283784) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769417) (lf 129753781469226) (lf 66526963769417) (lf 66526963769417)) (lf 3326217)) (node (node (lf 5301985295) (lf 819750793317302300) (lf 5301985295) (lf 5301985295)) (node (lf 1548349) (lf 127552476479496) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 8117513256112264724548) (lf 942183) (lf 942183)) (lf 3506497)) (node (node (lf 10330320810210796666888) (lf 1117024657037197340) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 128107668906183) (lf 7305793435686459179020) (lf 128107668906183) (lf 128107668906183)) (lf 1657395039200723052) (lf 3408241)) (node (node (lf 56628540203047) (lf 981883680853753908) (lf 56628540203047) (lf 56628540203047)) (node (lf 63228026216531) (lf 8560054952304818077732) (lf 63228026216531) (lf 63228026216531)) (lf 16846135485) (lf 1116971880478375952))) (node (node (node (lf 40133315338245) (lf 981883680853491736) (lf 40133315338245) (lf 40133315338245)) (node (lf 64324987297813) (lf 9150666034429723279432) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354476007624) (lf 129754989428796) (lf 136354476007624) (lf 136354476007624)) (lf 3473693)) (node (node (lf 88520417976457) (lf 963869282075574300) (lf 88520417976457) (lf 88520417976457)) (node (lf 175926223011872) (lf 8560262102494514708488) (lf 175926223011872) (lf 175926223011872)) (node (lf 7449927719) (lf 129755928952906) (lf 7449927719) (lf 7449927719)) (lf 3195211)) (node (node (lf 981886983751221386) (lf 7527172397661583638574) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 120410416455883) (lf 8560235083095773691916) (lf 120410416455883) (lf 120410416455883)) (lf 1675403390463148084) (lf 3506553)) (node (node (lf 7181033515) (lf 7896107283534492270646) (lf 7181033515) (lf 7181033515)) (node (lf 64327135158341) (lf 7969840206738331500580) (lf 64327135158341) (lf 64327135158341)) (lf 1056891) (lf 6863008529720864587792)))) (node (node (node (node (lf 1138821) (lf 7600959357463881646096) (lf 1138821) (lf 1138821)) (node (lf 1351139265865875468) (lf 1008908577555513402) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 12618104419007622332438) (lf 8707836070477622345764) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 14167680478939081080896)) (node (node (lf 11476787339) (lf 1080969471201902616) (lf 11476787339) (lf 11476787339)) (node (lf 1396180759362289686) (lf 1008926169741606996) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332555817045) (lf 120960372670546) (lf 53332555817045) (lf 53332555817045)) (lf 3375405)) (node (node (lf 15944596496403) (lf 981890277923356700) (lf 15944596496403) (lf 15944596496403)) (node (lf 13758931077) (lf 7969732107153134878732) (lf 13758931077) (lf 13758931077)) (node (lf 7315742763) (lf 9003074085033454960744) (lf 7315742763) (lf 7315742763)) (lf 3408215)) (node (node (lf 1269903) (lf 7379535397975390371892) (lf 1269903) (lf 1269903)) (node (lf 12249124496039062568972) (lf 7969840197942238478356) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 70926621122649) (lf 123151745048604))) (node (node (node (lf 4630814725) (lf 1116971880478834704) (lf 4630814725) (lf 4630814725)) (node (lf 1581201) (lf 8855355995265201438784) (lf 1581201) (lf 1581201)) (node (lf 53332287348809) (lf 129753781469226) (lf 53332287348809) (lf 53332287348809)) (lf 3260675)) (node (node (lf 112709673787525) (lf 117653516222488) (lf 112709673787525) (lf 112709673787525)) (node (lf 11585104750433446215706) (lf 8707493781512778776584) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1585337444088905816) (lf 8707908141265799938108) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3506485)) (node (node (lf 1677910035) (lf 1117004865827602460) (lf 1677910035) (lf 1677910035)) (node (lf 57729259987013) (lf 107761535320076) (lf 57729259987013) (lf 57729259987013)) (lf 7584210991) (lf 3162467)) (node (node (lf 15101075617) (lf 8855337974269622157364) (lf 15101075617) (lf 15101075617)) (node (lf 1504262753983479822) (lf 7969939277134040809492) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 2056315) (lf 783705503086903312))) (node (node (node (lf 9597689991) (lf 810743593928343576) (lf 9597689991) (lf 9597689991)) (node (lf 102266662445202) (lf 927851480038883400) (lf 102266662445202) (lf 102266662445202)) (node (lf 103971162662587912732344344) (lf 1458226) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3490065)) (node (node (lf 13892706443) (lf 927837185984806940) (lf 13892706443) (lf 13892706443)) (node (lf 33539064504349) (lf 8560136001704948105224) (lf 33539064504349) (lf 33539064504349)) (node (lf 2007273) (lf 8707836088069808390212) (lf 2007273) (lf 2007273)) (lf 3195205)) (node (node (lf 10330573015638421454856) (lf 7600869301964008489006) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1044953874296258756) (lf 8707745985290935238668) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 8255348851) (lf 3506545)) (node (node (lf 12282355879) (lf 8265105214304626065460) (lf 12282355879) (lf 12282355879)) (node (lf 120410953375891) (lf 8560090981101837107236) (lf 120410953375891) (lf 120410953375891)) (lf 17248919741) (lf 6715425569931664982032))) (node (node (node (lf 9740205143287027277830) (lf 864791188308672536) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915996995733) (lf 981896874993287244) (lf 103915996995733) (lf 103915996995733)) (node (lf 67626072629275) (lf 115461874925636) (lf 67626072629275) (lf 67626072629275)) (lf 3473695)) (node (node (lf 720655664502898824) (lf 1116991671687872540) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 175930450911264) (lf 81373255860236) (lf 175930450911264) (lf 175930450911264)) (node (lf 66528037642343) (lf 134154512400466) (lf 66528037642343) (lf 66528037642343)) (lf 3457357)) (node (node (lf 85837127537679366701088780) (lf 918829987132964910) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 981897982156300426) (lf 8707908114877520871436) (lf 981897982156300426) (lf 981897982156300426)) (lf 16712114357) (lf 3416479)) (node (node (lf 12483674283) (lf 8855355989767643299894) (lf 12483674283) (lf 12483674283)) (node (lf 64327672078421) (lf 8117450188125295378468) (lf 64327672078421) (lf 64327672078421)) (lf 1007727) (lf 819734302656217104)))) (node (node (node (node (lf 1204363) (lf 8855337954478412857360) (lf 1204363) (lf 1204363)) (node (lf 1360147563759845390) (lf 9150593969139103825978) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 135804250415303) (lf 1359910) (lf 135804250415303) (lf 135804250415303)) (lf 2105537)) (node (node (lf 13624500363) (lf 109956800512024) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418967) (lf 1117015860944044116) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398294557) (lf 129757942218856) (lf 51133398294557) (lf 51133398294557)) (lf 3506477)) (node (node (lf 29139004497941) (lf 918844280247222300) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217785703672605851654) (lf 8560036924712169029644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941613) (lf 3359067)) (node (node (lf 2214830105) (lf 8264979113515059462196) (lf 2214830105) (lf 2214830105)) (node (lf 130305886871693) (lf 7748515297854340235284) (lf 130305886871693) (lf 130305886871693)) (lf 13872528070710259417176) (lf 1008911876090257472))) (node (node (node (lf 10000375941) (lf 8855446040869469945872) (lf 10000375941) (lf 10000375941)) (node (lf 131954281660560) (lf 1008911876090396736) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106505241) (lf 107763548586026) (lf 48934106505241) (lf 48934106505241)) (lf 3350935)) (node (node (lf 112159850864778) (lf 136347495596056) (lf 112159850864778) (lf 112159850864778)) (node (lf 103916399583387) (lf 90169080578056) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337444088872992) (lf 8560199085085080240196) (lf 1585337444088872992) (lf 1585337444088872992)) (lf 3359035)) (node (node (lf 5838921751) (lf 119852807913500) (lf 5838921751) (lf 5838921751)) (node (lf 57729259986953) (lf 127552744914956) (lf 57729259986953) (lf 57729259986953)) (lf 16040714415) (lf 3309923)) (node (node (lf 417827) (lf 8043699249423435006004) (lf 417827) (lf 417827)) (node (lf 131405532684431) (lf 9003001981259928535060) (lf 131405532684431) (lf 131405532684431)) (lf 8255135803) (lf 864770297587531792))) (node (node (node (lf 13355835527) (lf 1080959575597105176) (lf 13355835527) (lf 13355835527)) (node (lf 33538661834773) (lf 1080973869248577608) (lf 33538661834773) (lf 33538661834773)) (node (lf 136904298930391) (lf 127555295051826) (lf 136904298930391) (lf 136904298930391)) (lf 3326229)) (node (node (lf 10035172900632860393480) (lf 1080959575597105180) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362575901) (lf 108860778528776) (lf 4362575901) (lf 4362575901)) (node (lf 1941701) (lf 118760544075846) (lf 1941701) (lf 1941701)) (lf 3162439)) (node (node (lf 6107144219) (lf 8264952088618760306734) (lf 6107144219) (lf 6107144219)) (node (lf 1044953874296258696) (lf 8707754992490189996044) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 8255332435) (lf 3277173)) (node (node (lf 1368201) (lf 9150566944242804670516) (lf 1368201) (lf 1368201)) (node (lf 14631461010) (lf 1343524) (lf 14631461010) (lf 14631461010)) (lf 16443482301) (lf 7527082309176361648144))) (node (node (node (lf 9731907717) (lf 1080963973643681816) (lf 9731907717) (lf 9731907717)) (node (lf 134702322573461) (lf 8043744298613848326220) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439179) (lf 129755526299716) (lf 121510733439179) (lf 121510733439179)) (lf 3195173)) (node (node (lf 3422773267) (lf 1080963973643681820) (lf 3422773267) (lf 3422773267)) (node (lf 565315) (lf 8117234002149041668108) (lf 565315) (lf 565315)) (node (lf 1621361843598311496) (lf 134154915053656) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3440975)) (node (node (lf 85837127663781805736230924) (lf 963865983540953134) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1679437) (lf 93468420816916) (lf 1679437) (lf 1679437)) (lf 8121147479) (lf 3539327)) (node (node (lf 2885984269) (lf 8265006138411358617658) (lf 2885984269) (lf 2885984269)) (node (lf 64327403610133) (lf 8560181053094384680996) (lf 64327403610133) (lf 64327403610133)) (lf 2105591) (lf 7527109330774125920272))))) (node (node (node (node (node (lf 90117) (lf 7527136352371890192400) (lf 90117) (lf 90117)) (node (lf 4093943821) (lf 8043681238323460374586) (lf 4093943821) (lf 4093943821)) (node (lf 102762089264516544363790356) (lf 120957285662756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140754267586798)) (node (node (lf 5033271307) (lf 900825483422728216) (lf 5033271307) (lf 5033271307)) (node (lf 1098981675319574692) (lf 9150593979034708475980) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 120410684874907) (lf 120959835799626) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 14161191059) (lf 1080966172666970140) (lf 14161191059) (lf 14161191059)) (node (lf 46734412161093) (lf 6567779557548658819084) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908937) (lf 134155988795496) (lf 1908937) (lf 1908937)) (lf 3195219)) (node (node (lf 221199) (lf 8855446057362144362542) (lf 221199) (lf 221199)) (node (lf 51132458688525) (lf 115458653700116) (lf 51132458688525) (lf 51132458688525)) (lf 16712130743) (lf 1008885487811190800))) (node (node (node (lf 2483101701) (lf 8265060158517142978576) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 8043681241621995257920) (lf 16040452263) (lf 16040452263)) (node (lf 1108004270018969750) (lf 129753513033766) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17248821441)) (node (node (lf 1946296333) (lf 927853678659469336) (lf 1946296333) (lf 1946296333)) (node (lf 1107986125593821334) (lf 5460866824533992112136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51132995575837) (lf 9002893916859104002108) (lf 51132995575837) (lf 51132995575837)) (lf 3506479)) (node (node (lf 83418980840616371454885892) (lf 1117002666804314140) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 118211393151111) (lf 93467883945996) (lf 118211393151111) (lf 118211393151111)) (lf 16175177933) (lf 3375457)) (node (node (lf 4362346521) (lf 864790090139303988) (lf 4362346521) (lf 4362346521)) (node (lf 990904631520952460) (lf 111060607123476) (lf 990904631520952460) (lf 990904631520952460)) (lf 141303956185305) (lf 864770297587499024))) (node (node (node (lf 13221798021) (lf 105557411463192) (lf 13221798021) (lf 13221798021)) (node (lf 92487031301390908245950482) (lf 9150666030031676768320) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426865737) (lf 118758665027626) (lf 66526426865737) (lf 66526426865737)) (lf 3178761)) (node (node (lf 1140973575) (lf 1117015860944044056) (lf 1140973575) (lf 1140973575)) (node (lf 1126003273486450842) (lf 107761266884616) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589652128) (lf 129755526299716) (lf 140752589652128) (lf 140752589652128)) (lf 3408193)) (node (node (lf 14429905047) (lf 1008926169741606940) (lf 14429905047) (lf 14429905047)) (node (lf 12101532535098123534344) (lf 7969840193544191967244) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 13577380161132323242088) (lf 3178861)) (node (node (lf 1351813) (lf 8043708256622689763380) (lf 1351813) (lf 1351813)) (node (lf 1071970524325265550) (lf 7305676355290286866468) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16846332093) (lf 981863889643995152))) (node (node (node (lf 1122313) (lf 927840484519739416) (lf 1122313) (lf 1122313)) (node (lf 33538661720085) (lf 8265123239698251857992) (lf 33538661720085) (lf 33538661720085)) (node (lf 136354476007638) (lf 115461338054716) (lf 136354476007638) (lf 136354476007638)) (lf 3375389)) (node (node (lf 1224996691971768328) (lf 918833285130780700) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12953559221) (lf 127552476479496) (lf 12953559221) (lf 12953559221)) (node (lf 1099008067021340836) (lf 8560262136579375169606) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3342663)) (node (node (lf 12550627467) (lf 9150422825756193669166) (lf 12550627467) (lf 12550627467)) (node (lf 99740291179273090748661770) (lf 127552744914956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1675405039932162132) (lf 3408249)) (node (node (lf 127554490237064) (lf 7527136373262611120182) (lf 127554490237064) (lf 127554490237064)) (node (lf 51132995625029) (lf 129753378816036) (lf 51132995625029) (lf 51132995625029)) (lf 1153058959399813308) (lf 8264952072126085890064)))) (node (node (node (node (lf 155659) (lf 8265006115321614434320) (lf 155659) (lf 155659)) (node (lf 1351112876378849292) (lf 8265060181606887161914) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1761367) (lf 8117513238520078680100) (lf 1761367) (lf 1761367)) (lf 8657969249)) (node (node (lf 10403029131) (lf 963875879145439256) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675319459988) (lf 1008923970718318676) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1126020867820175514) (lf 1900648) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3195179)) (node (node (lf 14161240211) (lf 927847081589604380) (lf 14161240211) (lf 14161240211)) (node (lf 13758963909) (lf 7305649320498383061004) (lf 13758963909) (lf 13758963909)) (node (lf 16712016073) (lf 9003002015344788996178) (lf 16712016073) (lf 16712016073)) (lf 3391829)) (node (node (lf 1319063) (lf 819754093865517108) (lf 1319063) (lf 1319063)) (node (lf 59928551661581) (lf 134150351650836) (lf 59928551661581) (lf 59928551661581)) (lf 66528440393833) (lf 105557613084700))) (node (node (node (lf 4630618117) (lf 981863889644453904) (lf 4630618117) (lf 4630618117)) (node (lf 1433745) (lf 7600977398250670227520) (lf 1433745) (lf 1433745)) (node (lf 48934106603593) (lf 1392682) (lf 48934106603593) (lf 48934106603593)) (lf 3219847)) (node (node (lf 5167489029) (lf 1008918473160097816) (lf 5167489029) (lf 5167489029)) (node (lf 67623924949019) (lf 7453115184498247565320) (lf 67623924949019) (lf 67623924949019)) (node (lf 15101305037) (lf 134153036005436) (lf 15101305037) (lf 15101305037)) (lf 3277107)) (node (node (lf 98966046916740) (lf 981896874993221660) (lf 98966046916740) (lf 98966046916740)) (node (lf 117661570228358) (lf 97865930522636) (lf 117661570228358) (lf 117661570228358)) (lf 7584211051) (lf 3490145)) (node (node (lf 6510092321) (lf 900818887158333492) (lf 6510092321) (lf 6510092321)) (node (lf 1062970472097415308) (lf 127553281785876) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1121531563521933528) (lf 1008885487810838544))) (node (node (node (lf 4764803079) (lf 123151744991256) (lf 4764803079) (lf 4764803079)) (node (lf 102816619585683) (lf 8265060189303468556360) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287234073) (lf 8707836073776157229098) (lf 53332287234073) (lf 53332287234073)) (lf 3375377)) (node (node (lf 9731956875) (lf 837765192095219740) (lf 9731956875) (lf 9731956875)) (node (lf 4362575931) (lf 129751499767816) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 9002956971651933814852) (lf 942187) (lf 942187)) (lf 3522881)) (node (node (lf 84628054144109948558278664) (lf 7084360467899201519662) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 119310502125705) (lf 107761535320076) (lf 119310502125705) (lf 119310502125705)) (lf 1657395039200723048) (lf 3441009)) (node (node (lf 10846928735012479320070) (lf 1008905279020630068) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 102158438002440724053245970) (lf 8707628904894762926116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 17248985309) (lf 6641611572038928285712))) (node (node (node (lf 40133852274697) (lf 1008905279020367896) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950764785684) (lf 927853679062138956) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1794139) (lf 134153036005436) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 9731940489) (lf 981883680853491740) (lf 9731940489) (lf 9731940489)) (node (lf 175930450911292) (lf 8707836055084459556872) (lf 175930450911292) (lf 175930450911292)) (node (lf 7986798631) (lf 8707908148962381332554) (lf 7986798631) (lf 7986798631)) (lf 3244363)) (node (node (lf 15944730714125) (lf 900815588623450158) (lf 15944730714125) (lf 15944730714125)) (node (lf 113813212455051) (lf 9002956940865608237068) (lf 113813212455051) (lf 113813212455051)) (lf 1675405039931916340) (lf 3539321)) (node (node (lf 7181131819) (lf 8855337975369133785142) (lf 7181131819) (lf 7181131819)) (node (lf 46734814781461) (lf 8560136017098110894116) (lf 46734814781461) (lf 46734814781461)) (lf 1056887) (lf 7084369458605781860368)))) (node (node (node (node (lf 1204357) (lf 900799095949033488) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1080966172667183162) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 9003001990056021557284) (lf 119311441748167) (lf 119311441748167)) (lf 2105593)) (node (node (lf 13624270987) (lf 1116998268757737496) (lf 13624270987) (lf 13624270987)) (node (lf 1396180759362191382) (lf 1080983764853276756) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332555817037) (lf 134154512400466) (lf 53332555817037) (lf 53332555817037)) (lf 3391789)) (node (node (lf 46730922074131) (lf 1008911876090232860) (lf 46730922074131) (lf 46730922074131)) (node (lf 112163609419908) (lf 8560027917512914272268) (lf 112163609419908) (lf 112163609419908)) (lf 7449960491) (lf 3424599)) (node (node (lf 1237135) (lf 7600896326860307644468) (lf 1237135) (lf 1237135)) (node (lf 121509793849541) (lf 9002857866071852417044) (lf 121509793849541) (lf 121509793849541)) (lf 66528306077785) (lf 123151745310748))) (node (node (node (lf 9463472261) (lf 8265105194513416765456) (lf 9463472261) (lf 9463472261)) (node (lf 1974465) (lf 9150503900445091135552) (lf 1974465) (lf 1974465)) (node (lf 66526963769431) (lf 134151828045866) (lf 66526963769431) (lf 66526963769431)) (lf 3285391)) (node (node (lf 79174300680324) (lf 119852807913496) (lf 79174300680324) (lf 79174300680324)) (node (lf 103916399648939) (lf 6051198663690790535176) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401323098144) (lf 108864805060676) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3359031)) (node (node (lf 1677910023) (lf 1008919572671741980) (lf 1677910023) (lf 1677910023)) (node (lf 40136939708425) (lf 1146892) (lf 40136939708425) (lf 40136939708425)) (lf 7449731119) (lf 3195235)) (node (node (lf 123158188531856) (lf 9150485879449511854132) (lf 123158188531856) (lf 123158188531856)) (node (lf 1504262753983447054) (lf 8117513229723985657876) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 8255332443) (lf 810727101253779472))) (node (node (node (lf 10134560903) (lf 918829986595848216) (lf 10134560903) (lf 10134560903)) (node (lf 102266796662930) (lf 963880277192114248) (lf 102266796662930) (lf 102266796662930)) (node (lf 103972048106303450790821912) (lf 129754318340146) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3522833)) (node (node (lf 13892706439) (lf 95663149137948) (lf 13892706439) (lf 13892706439)) (node (lf 4094124061) (lf 7305793433487435923464) (lf 4094124061) (lf 4094124061)) (node (lf 1908933) (lf 9002983993249698086980) (lf 1908933) (lf 1908933)) (lf 3260741)) (node (node (lf 10330573015638421438472) (lf 810743596075876398) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 972888033719779464) (lf 9002893890470824935436) (lf 972888033719779464) (lf 972888033719779464)) (lf 7852679251) (lf 3539313)) (node (node (lf 12282290311) (lf 9150548929844295155764) (lf 12282290311) (lf 12282290311)) (node (lf 14631485651) (lf 103365099356196) (lf 14631485651) (lf 14631485651)) (lf 17248788669) (lf 6862999522521609830416))) (node (node (node (lf 9740205143287027277828) (lf 900819985864507416) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 134702859460787) (lf 1008918473160163404) (lf 134702859460787) (lf 134702859460787)) (node (lf 12765696388745191374874) (lf 118760409858116) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3490079)) (node (node (lf 1204243) (lf 900819985864507420) (lf 1204243) (lf 1204243)) (node (lf 12953559201) (lf 7231790286609372577804) (lf 12953559201) (lf 12953559201)) (node (lf 66528037642313) (lf 120960775323736) (lf 66528037642313) (lf 66528037642313)) (lf 3490125)) (node (node (lf 85837127663781805736280084) (lf 8265060175009817395246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113263389532298) (lf 9003056020057410568204) (lf 113263389532298) (lf 113263389532298)) (lf 2007221) (lf 3359103)) (node (node (lf 11678343306) (lf 1080963973643927606) (lf 11678343306) (lf 11678343306)) (node (lf 51133264076821) (lf 8707745998485074772004) (lf 51133264076821) (lf 51133264076821)) (lf 974959) (lf 8043600150440423374864)))) (node (node (node (node (lf 80273610948740) (lf 9150485859658302554128) (lf 80273610948740) (lf 80273610948740)) (node (lf 11745452199) (lf 9150666026733141884986) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 129753513033766) (lf 119311441649815) (lf 119311441649815)) (lf 17249018097)) (node (node (lf 7453250302387237781643) (lf 963880277192015896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617260679318) (lf 1117024657037197396) (lf 100617260679318) (lf 100617260679318)) (node (lf 51133398229021) (lf 134156257230956) (lf 51133398229021) (lf 51133398229021)) (lf 3359023)) (node (node (lf 46731190542357) (lf 927851479636181020) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821732469624815622) (lf 93467883945996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584194667) (lf 3391835)) (node (node (lf 2214830097) (lf 8855274923874838855732) (lf 2214830097) (lf 2214830097)) (node (lf 121509793800333) (lf 7969876226739257507860) (lf 121509793800333) (lf 121509793800333)) (lf 13872528070710125199448) (lf 79166716444688))) (node (node (node (lf 11074117765) (lf 9150593946049359642640) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 1080969471202066496) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 8707746001783609655338) (lf 66526426882073) (lf 66526426882073)) (lf 3416479)) (node (node (lf 112159649513604) (lf 1008923970718318616) (lf 112159649513604) (lf 112159649513604)) (node (lf 138001394393259) (lf 7969732104954111623176) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890961569) (lf 115461874925636) (lf 123709890961569) (lf 123709890961569)) (lf 3391803)) (node (node (lf 12282159251) (lf 123151745450012) (lf 12282159251) (lf 12282159251)) (node (lf 57730333745221) (lf 129751768203276) (lf 57730333745221) (lf 57730333745221)) (lf 131957436039342) (lf 3342691)) (node (node (lf 1351717) (lf 8265060178308352278580) (lf 1351717) (lf 1351717)) (node (lf 130855776895174) (lf 7305658340891777351716) (lf 130855776895174) (lf 130855776895174)) (lf 2056411) (lf 900799095143366672))) (node (node (node (lf 11208417415) (lf 1116988373152940056) (lf 11208417415) (lf 11208417415)) (node (lf 64325524299827) (lf 1117002666804412488) (lf 64325524299827) (lf 64325524299827)) (node (lf 136903762043081) (lf 129754318340146) (lf 136903762043081) (lf 136903762043081)) (lf 3408153)) (node (node (lf 10035172900632860393480) (lf 1116988373152940060) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094074909) (lf 7969885227341442498568) (lf 4094074909) (lf 4094074909)) (node (lf 1941669) (lf 120959567364166) (lf 1941669) (lf 1941669)) (lf 3211591)) (node (node (lf 6107389979) (lf 8855247898978539700270) (lf 6107389979) (lf 6107389979)) (node (lf 1044953874296242312) (lf 111060070252556) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 8255332403) (lf 3309941)) (node (node (lf 1908903) (lf 8855446060660679245876) (lf 1908903) (lf 1908903)) (node (lf 51133264076883) (lf 115459727441956) (lf 51133264076883) (lf 51133264076883)) (lf 15906611389) (lf 7600869285471334072336))) (node (node (node (lf 13490004101) (lf 864793387331960856) (lf 13490004101) (lf 13490004101)) (node (lf 103915996881045) (lf 8265105227498765598796) (lf 103915996881045) (lf 103915996881045)) (node (lf 138003542139091) (lf 134153572876356) (lf 138003542139091) (lf 138003542139091)) (lf 3260709)) (node (node (lf 5570453523) (lf 864793387331960860) (lf 5570453523) (lf 5570453523)) (node (lf 581699) (lf 8559955859918876213260) (lf 581699) (lf 581699)) (node (lf 16712081641) (lf 127558113624156) (lf 16712081641) (lf 16712081641)) (lf 3457359)) (node (node (lf 270363) (lf 981880382318870574) (lf 270363) (lf 270363)) (node (lf 51132458688581) (lf 97866467393556) (lf 51132458688581) (lf 51132458688581)) (lf 8121147447) (lf 3178881)) (node (node (lf 7315218469) (lf 8855301948771138011194) (lf 7315218469) (lf 7315218469)) (node (lf 64327672045637) (lf 8707755005684329529380) (lf 64327672045637) (lf 64327672045637)) (lf 2105583) (lf 837748701165731856))))) (node (node (node (node (node (lf 155653) (lf 864770298930003984) (lf 155653) (lf 155653)) (node (lf 7315365925) (lf 8265042167208377647162) (lf 7315365925) (lf 7315365925)) (node (lf 102762974708232082422267924) (lf 127554355527716) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8658034801)) (node (node (lf 2885804043) (lf 918839882200645656) (lf 2885804043) (lf 2885804043)) (node (lf 1098981675319574676) (lf 9150666036628746534988) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003407855771) (lf 1720402) (lf 138003407855771) (lf 138003407855771)) (lf 3309863)) (node (node (lf 12013723795) (lf 1116994970222805020) (lf 12013723795) (lf 12013723795)) (node (lf 11953832472922519257092) (lf 90169349013516) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136905372803273) (lf 134156257230956) (lf 136905372803273) (lf 136905372803273)) (lf 3227987)) (node (node (lf 188431) (lf 9150593962542034059310) (lf 188431) (lf 188431)) (node (lf 59928551710733) (lf 118757188632596) (lf 59928551710733) (lf 59928551710733)) (lf 16577650871) (lf 95660598911000))) (node (node (node (lf 4630585349) (lf 8855355968876922372112) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 8265042170506912530496) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108003719927611542) (lf 97867943788586) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162371)) (node (node (lf 42333143965709) (lf 112155823800344) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 6051162634893771505672) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669900) (lf 118759872987196) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3522863)) (node (node (lf 98966046916740) (lf 927853678659469340) (lf 98966046916740) (lf 98966046916740)) (node (lf 117661570236615) (lf 8560054939110678544396) (lf 117661570236615) (lf 117661570236615)) (lf 16175177933) (lf 3408225)) (node (node (lf 6509830169) (lf 8265006135112823734324) (lf 6509830169) (lf 6509830169)) (node (lf 1062962225558880396) (lf 115458653700116) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9445854497302812360920) (lf 918813493921251344))) (node (node (node (lf 7231862348606289805445) (lf 109955994845208) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92487031319405306755432466) (lf 918844280784126024) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972287513) (lf 120957688315946) (lf 48933972287513) (lf 48933972287513)) (lf 3211529)) (node (node (lf 3154255887) (lf 1117024657037197336) (lf 3154255887) (lf 3154255887)) (node (lf 1126003273486385306) (lf 1114120) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140752589619360) (lf 134153572876356) (lf 140752589619360) (lf 140752589619360)) (lf 3440961)) (node (node (lf 963870385950048390) (lf 1080987063388209180) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 119310502125765) (lf 8560136003903971360780) (lf 119310502125765) (lf 119310502125765)) (lf 13577380161132323242088) (lf 3285391)) (node (node (lf 1368103) (lf 9150512901047276126260) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 93469494558756) (lf 1728595) (lf 1728595)) (lf 16846266589) (lf 1008885487810871312))) (node (node (node (lf 13745036271623) (lf 98961684070424) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325524299813) (lf 8855446071655795523656) (lf 64325524299813) (lf 64325524299813)) (node (lf 136354006221000) (lf 118759872987196) (lf 136354006221000) (lf 136354006221000)) (lf 3391773)) (node (node (lf 9731956877) (lf 927840484519739420) (lf 9731956877) (lf 9731956877)) (node (lf 105565801365684) (lf 129751499767816) (lf 105565801365684) (lf 105565801365684)) (node (lf 7047274567) (lf 8707836089169320017990) (lf 7047274567) (lf 7047274567)) (lf 3457353)) (node (node (lf 14698111115) (lf 864786791604420654) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233316286277107722) (lf 129751768203276) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1675405039932162100) (lf 3424633)) (node (node (lf 1400875) (lf 8265006136212335362102) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 134151425392676) (lf 64327672045651) (lf 64327672045651)) (lf 1126034063100707004) (lf 8855247882485865283600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855301925681393827856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139265865924644) (lf 9150503897146556252218) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 12618104419557713788950) (lf 9002956954059747770404) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8657969217)) (node (node (lf 11476770955) (lf 981890277923356696) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 1080981565829988436) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 1933420) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244331)) (node (node (lf 14161436819) (lf 105558753935388) (lf 14161436819) (lf 14161436819)) (node (lf 112713432342661) (lf 90169349013516) (lf 112713432342661) (lf 112713432342661)) (node (lf 8255283307) (lf 9003002018643323879512) (lf 8255283307) (lf 8255283307)) (lf 3424597)) (node (node (lf 1319055) (lf 7896026217641687826484) (lf 1319055) (lf 1319055)) (node (lf 59929625468941) (lf 7231970434992514236436) (lf 59929625468941) (lf 59929625468941)) (lf 66528440295513) (lf 112155286593564))) (node (node (node (lf 2483200005) (lf 1008885487811330064) (lf 2483200005) (lf 2483200005)) (node (lf 1974447) (lf 918839882737614912) (lf 1974447) (lf 1974447)) (node (lf 66526426882133) (lf 115460130095146) (lf 66526426882133) (lf 66526426882133)) (lf 3227907)) (node (node (lf 5167620109) (lf 1080976068271767576) (lf 5167620109) (lf 5167620109)) (node (lf 11584825526706189451290) (lf 7748263089678137262088) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123160135155916) (lf 8707836083671761879100) (lf 123160135155916) (lf 123160135155916)) (lf 3326259)) (node (node (lf 12080816260) (lf 1008918473160097820) (lf 12080816260) (lf 12080816260)) (node (lf 1646665) (lf 8560090967907697573900) (lf 1646665) (lf 1646665)) (lf 7584211047) (lf 3514795)) (node (node (lf 12953329809) (lf 8043681235024925491252) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 129752305074196) (lf 1695823) (lf 1695823)) (lf 1153058410315186392) (lf 1080943082922508304))) (node (node (node (lf 2617368583) (lf 131948911755288) (lf 2617368583) (lf 2617368583)) (node (lf 102266796671155) (lf 8855355999663247949896) (lf 102266796671155) (lf 102266796671155)) (node (lf 66526963769369) (lf 8707908131370195288106) (lf 66526963769369) (lf 66526963769369)) (lf 3440913)) (node (node (lf 13892722831) (lf 900815587817930780) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026781) (lf 7231970428395444469768) (lf 35738222026781) (lf 35738222026781)) (node (lf 13060808272824844697634) (lf 8117540277710028996676) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3547567)) (node (node (lf 10330573015638421454868) (lf 7379508373079091216430) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 128107668906181) (lf 7748515293456293724172) (lf 128107668906181) (lf 128107668906181)) (lf 1657395039200706664) (lf 3457393)) (node (node (lf 10847144907794593103878) (lf 1080962874132299828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020455122562727954) (lf 97867541135396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 17248985277) (lf 6715398548333900709904))) (node (node (node (lf 9740205138888510980100) (lf 1080962874132037656) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11363716799950764670996) (lf 9150512914241415659596) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 51133398278219) (lf 111063828348996) (lf 51133398278219) (lf 51133398278219)) (lf 3522845)) (node (node (lf 10805715085) (lf 1008905279020367900) (lf 10805715085) (lf 10805715085)) (node (lf 1441222253865304096) (lf 8707908112678497615880) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 6912794663) (lf 127557442535506) (lf 6912794663) (lf 6912794663)) (lf 3293515)) (node (node (lf 33537050976269) (lf 8855337970971087274030) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410282221707) (lf 8560262104693537964044) (lf 120410282221707) (lf 120410282221707)) (lf 2040053) (lf 3187075)) (node (node (lf 90068884532267569981440010) (lf 918834385179476022) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327135158293) (lf 107763145932836) (lf 64327135158293) (lf 64327135158293)) (lf 1056879) (lf 7527091316375616405520)))) (node (node (node (node (lf 1138823) (lf 8043681215233716191248) (lf 1138823) (lf 1138823)) (node (lf 1360147563759878182) (lf 9150566947541339553850) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 135804250415315) (lf 8707908128071660404772) (lf 135804250415315) (lf 135804250415315)) (lf 2105585)) (node (node (lf 11476885643) (lf 918844280247222296) (lf 11476885643) (lf 11476885643)) (node (lf 100617327796375) (lf 1117012562409111636) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 129757136912476) (lf 53332555816989) (lf 53332555816989)) (lf 3440941)) (node (node (lf 46731190509587) (lf 1080969471201902620) (lf 46731190509587) (lf 46731190509587)) (node (lf 1630279) (lf 8707601870102859120652) (lf 1630279) (lf 1630279)) (lf 8255266859) (lf 3490135)) (node (node (lf 87971266216078) (lf 837768492375031860) (lf 87971266216078) (lf 87971266216078)) (node (lf 112713566560397) (lf 7305793440084505690132) (lf 112713566560397) (lf 112713566560397)) (lf 13872528070710259515480) (lf 1116991671687872547))) (node (node (node (lf 10000343173) (lf 8855401004873196158992) (lf 10000343173) (lf 10000343173)) (node (lf 1974417) (lf 927847081992372288) (lf 1974417) (lf 1974417)) (node (lf 53332287348761) (lf 103365502009386) (lf 53332287348761) (lf 53332287348761)) (lf 3318163)) (node (node (lf 918813498284261508) (lf 123151745450008) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916399648923) (lf 81372987424776) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976316444704) (lf 7969885260326791331908) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 3424567)) (node (node (lf 3691192343) (lf 1080977167783411740) (lf 3691192343) (lf 3691192343)) (node (lf 57730333745223) (lf 115458116829196) (lf 57730333745223) (lf 57730333745223)) (lf 16175194319) (lf 3228003)) (node (node (lf 303139) (lf 7600977391653600460852) (lf 303139) (lf 303139)) (node (lf 12322920480632667160590) (lf 9002956945263654748180) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8255332411) (lf 819734300642738192))) (node (node (node (lf 13355786375) (lf 95663149137944) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 981894675970031688) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584074776) (lf 134152364916786) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3277077)) (node (node (lf 13892968591) (lf 981880382318559260) (lf 13892968591) (lf 13892968591)) (node (lf 4362575925) (lf 107761266884616) (lf 4362575925) (lf 4362575925)) (node (lf 1908901) (lf 9003002007648207601732) (lf 1908901) (lf 1908901)) (lf 3293509)) (node (node (lf 1269787) (lf 7896017207143898185774) (lf 1269787) (lf 1269787)) (node (lf 1044945627757707400) (lf 7748524300655548481548) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7852679219) (lf 3178869)) (node (node (lf 100067236438150) (lf 8265123228703135580212) (lf 100067236438150) (lf 100067236438150)) (node (lf 119861130453138) (lf 107763145932836) (lf 119861130453138) (lf 119861130453138)) (lf 16443613405) (lf 7084360451406527102992))) (node (node (node (lf 9731907719) (lf 918834384642424856) (lf 9731907719) (lf 9731907719)) (node (lf 99517816152213) (lf 1080976068271833164) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388745191309338) (lf 120959433146436) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3522847)) (node (node (lf 3422724115) (lf 918834384642424860) (lf 3422724115) (lf 3422724115)) (node (lf 17248559293) (lf 81373255860236) (lf 17248559293) (lf 17248559293)) (node (lf 1621361844068098150) (lf 127557845188696) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3359055)) (node (node (lf 85837127663781805736280076) (lf 9150503890549486485550) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119860459298954) (lf 90169885884436) (lf 119860459298954) (lf 119860459298954)) (lf 2023543) (lf 3383707)) (node (node (lf 12483649674) (lf 7379562422871689527354) (lf 12483649674) (lf 12483649674)) (node (lf 64327403610181) (lf 9002893903664964468772) (lf 64327403610181) (lf 64327403610181)) (lf 1720445434587955310) (lf 8264961079325340647440)))) (node (node (node (node (lf 1089541) (lf 918813494458548240) (lf 1089541) (lf 1089541)) (node (lf 11745452175) (lf 7527172407557188288576) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415255) (lf 7231970444888118886438) (lf 135804250415255) (lf 135804250415255)) (lf 17249018081)) (node (node (lf 1155085) (lf 1008916274136809496) (lf 1155085) (lf 1155085)) (node (lf 135252212596902) (lf 8855446079352376918102) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332555767885) (lf 107764756545596) (lf 53332555767885) (lf 53332555767885)) (lf 3408175)) (node (node (lf 46732801155093) (lf 109956800512028) (lf 46732801155093) (lf 46732801155093)) (node (lf 118211393167559) (lf 6936741460621285212172) (lf 118211393167559) (lf 118211393167559)) (lf 7584194637) (lf 3490139)) (node (node (lf 4362346525) (lf 9150422829054728552500) (lf 4362346525) (lf 4362346525)) (node (lf 130305886822541) (lf 8117450179329202356244) (lf 130305886822541) (lf 130305886822541)) (lf 136905775554777) (lf 783705503086870544))) (node (node (node (lf 13221601413) (lf 9150666003643397701648) (lf 13221601413) (lf 13221601413)) (node (lf 32439284441139) (lf 1116998268757901376) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287332425) (lf 8707755008982864412714) (lf 53332287332425) (lf 53332287332425)) (lf 3449251)) (node (node (lf 112159850864772) (lf 1080981565829988376) (lf 112159850864772) (lf 112159850864772)) (node (lf 138001260109995) (lf 8560027915313891016712) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589652184) (lf 118760409858116) (lf 140752589652184) (lf 140752589652184)) (lf 3506491)) (node (node (lf 14429642899) (lf 131948912214044) (lf 14429642899) (lf 14429642899)) (node (lf 48933166948361) (lf 134149814779916) (lf 48933166948361) (lf 48933166948361)) (lf 1974385) (lf 3178857)) (node (node (lf 1315079680977813508) (lf 8855355988668131672116) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 113813011087502) (lf 91270471270436) (lf 113813011087502) (lf 113813011087502)) (lf 2056379) (lf 918813493921284112))) (node (node (node (lf 13355901063) (lf 864790088797028376) (lf 13355901063) (lf 13355901063)) (node (lf 29140480991253) (lf 8265105225299742343240) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930377) (lf 134152364916786) (lf 136904298930377) (lf 136904298930377)) (lf 3424537)) (node (node (lf 1224988445433233416) (lf 837768490630152220) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106115557187765) (lf 115457848393736) (lf 106115557187765) (lf 106115557187765)) (node (lf 2007237) (lf 127556637229126) (lf 2007237) (lf 2007237)) (lf 3227975)) (node (node (lf 85232590957988797898440714) (lf 9150395804158429397038) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1663051) (lf 115458116829196) (lf 1663051) (lf 1663051)) (lf 7718199347) (lf 3342709)) (node (node (lf 1351817) (lf 9150593965840568942644) (lf 1351817) (lf 1351817)) (node (lf 48933972369477) (lf 118758262374436) (lf 48933972369477) (lf 48933972369477)) (lf 1153058959936815324) (lf 810727103401459728))) (node (node (node (lf 13490069641) (lf 918836583665713176) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460773) (lf 9150548943038434689100) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510733439131) (lf 1622086) (lf 121510733439131) (lf 121510733439131)) (lf 3309861)) (node (node (lf 10134659219) (lf 900822184887795740) (lf 10134659219) (lf 10134659219)) (node (lf 614467) (lf 8707529812508821061644) (lf 614467) (lf 614467)) (node (lf 1974505) (lf 129757136912476) (lf 1974505) (lf 1974505)) (lf 3490127)) (node (node (lf 270359) (lf 1008901980485746734) (lf 270359) (lf 270359)) (node (lf 59928551710789) (lf 103364025614356) (lf 59928551710789) (lf 59928551710789)) (lf 7986896983) (lf 810727101253836816)) (node (node (lf 4093992973) (lf 9150449853951027707962) (lf 4093992973) (lf 4093992973)) (node (lf 51132995510293) (lf 111061680865316) (lf 51132995510293) (lf 51132995510293)) (lf 2056439) (lf 8264979093723850162192))))) (node (node (node (node (node (lf 286725) (lf 7896071233846752313360) (lf 286725) (lf 286725)) (node (lf 7315169293) (lf 8855337977568157040698) (lf 7315169293) (lf 7315169293)) (node (lf 102762974726246480931749908) (lf 129753378816036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8658034785)) (node (node (lf 5033517067) (lf 927847081589604376) (lf 5033517067) (lf 5033517067)) (node (lf 1098977826827436180) (lf 1008919572671791182) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126020867820241098) (lf 1769560) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326247)) (node (node (lf 14161207443) (lf 900825483422728220) (lf 14161207443) (lf 14161207443)) (node (lf 11953868501719538221060) (lf 6936714439023520940044) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712081641) (lf 8117540285406610391122) (lf 16712081641) (lf 16712081641)) (lf 3277139)) (node (node (lf 1288047087359016974) (lf 9150666020136072118318) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 59929625468997) (lf 120956211920916) (lf 59929625468997) (lf 59929625468997)) (lf 136356019486902) (lf 95662008287256))) (node (node (node (lf 1409392645) (lf 9150503874056812068880) (lf 1409392645) (lf 1409392645)) (node (lf 1071952929991475342) (lf 8855337980866691924032) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777753) (lf 103365502009386) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 5167521805) (lf 963882476215304216) (lf 5167521805) (lf 5167521805)) (node (lf 33539064487979) (lf 76974940848136) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 127555966140476) (lf 15101305051) (lf 15101305051)) (lf 3162419)) (node (node (lf 10000416900) (lf 112155823800348) (lf 10000416900) (lf 10000416900)) (node (lf 113263121064070) (lf 8707628891700623392780) (lf 113263121064070) (lf 113263121064070)) (lf 1941709) (lf 3440993)) (node (node (lf 4362346513) (lf 8855301945472603127860) (lf 4362346513) (lf 4362346513)) (node (lf 1062970472097464460) (lf 118757188632596) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1153058410315284712) (lf 79170474541072))) (node (node (node (lf 1105927) (lf 112155286536216) (lf 1105927) (lf 1105927)) (node (lf 102816619602099) (lf 7896125307828606435400) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426865689) (lf 127554758180906) (lf 66526426865689) (lf 66526426865689)) (lf 3293449)) (node (node (lf 5301739535) (lf 810743593928343580) (lf 5301739535) (lf 5301739535)) (node (lf 1126002723126591642) (lf 120955406614536) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 7969939303522319876164) (lf 876647) (lf 876647)) (lf 3473729)) (node (node (lf 48929945329673) (lf 1117015860944044060) (lf 48929945329673) (lf 48929945329673)) (node (lf 110514274869385) (lf 9002857861673805905932) (lf 110514274869385) (lf 110514274869385)) (lf 1657386792662171752) (lf 3375473)) (node (node (lf 30239724199943) (lf 963869282075836468) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033618231379) (lf 7969759141945038684196) (lf 50033618231379) (lf 50033618231379)) (lf 16846266557) (lf 1080943082922541072))) (node (node (node (lf 13745036271621) (lf 963869282075574296) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325524299797) (lf 9150593976835685220424) (lf 64325524299797) (lf 64325524299797)) (node (lf 1117015867454570696) (lf 127555966140476) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3440925)) (node (node (lf 9731956873) (lf 98961684070428) (lf 9731956873) (lf 9731956873)) (node (lf 1581121) (lf 134149546344456) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 8707908146763358076998) (lf 7047274535) (lf 7047274535)) (lf 3162443)) (node (node (lf 14698373275) (lf 8265006131814288850990) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 134149814779916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13724918087124272185396) (lf 3449251)) (node (node (lf 3959808043) (lf 8855301946572114755638) (lf 3959808043) (lf 3959808043)) (node (lf 51132995624981) (lf 103365099356196) (lf 51132995624981) (lf 51132995624981)) (lf 1153055660864929980) (lf 9150395787665754980368)))) (node (node (node (node (lf 1106053) (lf 7527172381168909221904) (lf 1106053) (lf 1106053)) (node (lf 1351139265865924620) (lf 963872580610719802) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12618104419557713690646) (lf 8560262117887677497380) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 8657838145)) (node (node (lf 13624254603) (lf 1008911876090232856) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 1117010363385823316) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1998964) (lf 1810525) (lf 1810525)) (lf 3309867)) (node (node (lf 1220629) (lf 963875879145439260) (lf 1220629) (lf 1220629)) (node (lf 13490495621) (lf 7748371178268217606156) (lf 13490495621) (lf 13490495621)) (node (lf 7315742795) (lf 8707908156658962727000) (lf 7315742795) (lf 7315742795)) (lf 3359063)) (node (node (lf 1269911) (lf 7084387492795500675124) (lf 1269911) (lf 1269911)) (node (lf 12249052438445024641036) (lf 103364025614356) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 70926621122665) (lf 112155286855708))) (node (node (node (lf 4630683653) (lf 1080943082922999824) (lf 4630683653) (lf 4630683653)) (node (lf 12953444497) (lf 8265060184905422045248) (lf 12953444497) (lf 12953444497)) (node (lf 48934106603545) (lf 127554758180906) (lf 48934106603545) (lf 48934106603545)) (lf 3252619)) (node (node (lf 112709673787531) (lf 1117004865827602456) (lf 112709673787531) (lf 112709673787531)) (node (lf 11585104750433446281242) (lf 8559919828922833928200) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843297) (lf 9002983988851651575868) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 1237015) (lf 1080976068271767580) (lf 1237015) (lf 1237015)) (node (lf 48933166964805) (lf 103363488743436) (lf 48933166964805) (lf 48933166964805)) (lf 7584211023) (lf 3539297)) (node (node (lf 15100813457) (lf 8265042163909842763828) (lf 15100813457) (lf 15100813457)) (node (lf 1504262753983479878) (lf 134150351650836) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 1153058410180968664) (lf 1116971880478343184))) (node (node (node (lf 4765048839) (lf 136347495137304) (lf 4765048839) (lf 4765048839)) (node (lf 100067639189650) (lf 9150503904843137646664) (lf 100067639189650) (lf 100067639189650)) (node (lf 66526426767385) (lf 103366038880306) (lf 66526426767385) (lf 66526426767385)) (lf 3457297)) (node (node (lf 11745222795) (lf 918829986595848220) (lf 11745222795) (lf 11745222795)) (node (lf 4094124085) (lf 103363220307976) (lf 4094124085) (lf 4094124085)) (node (lf 1941737) (lf 8560262135479863541828) (lf 1941737) (lf 1941737)) (lf 3178821)) (node (node (lf 10330573011789929414664) (lf 7527082325669036064814) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 119310502109321) (lf 8560172032700990390284) (lf 119310502109321) (lf 119310502109321)) (lf 1153054011731837160) (lf 3482023)) (node (node (lf 10847144912192639614982) (lf 1116991671688134708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438020456222074355730) (lf 97867541135396) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 17248919773) (lf 783705505637187600))) (node (node (node (lf 9740205143286557491204) (lf 1116991671687872536) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915996995749) (lf 963882476215369804) (lf 103915996995749) (lf 103915996995749)) (node (lf 67626072694859) (lf 1605700) (lf 67626072694859) (lf 67626072694859)) (lf 3359007)) (node (node (lf 10805715081) (lf 1080962874132037660) (lf 10805715081) (lf 10805715081)) (node (lf 1441222253865304096) (lf 6051198665889813790732) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 1908841) (lf 129756465823826) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 85835946946058649289785356) (lf 9150485876150976970798) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 119860593524939) (lf 8707836057283482812428) (lf 119860593524939) (lf 119860593524939)) (lf 16712114357) (lf 3219847)) (node (node (lf 102266259726474) (lf 8265060179407863906358) (lf 102266259726474) (lf 102266259726474)) (node (lf 51133264076869) (lf 7748515306650433257508) (lf 51133264076869) (lf 51133264076869)) (lf 1007735) (lf 7600878292670588829712)))) (node (node (node (node (lf 1204359) (lf 8265042144118633463824) (lf 1204359) (lf 1204359)) (node (lf 1360147563759878158) (lf 8855446063959214129210) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 119311441748119) (lf 9003056033251550101540) (lf 119311441748119) (lf 119311441748119)) (lf 2105569)) (node (node (lf 13624369291) (lf 927851479636181016) (lf 13624369291) (lf 13624369291)) (node (lf 135801968418983) (lf 1080987063388209236) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294605) (lf 134155183489116) (lf 51133398294605) (lf 51133398294605)) (lf 3457325)) (node (node (lf 15944596496389) (lf 1116998268757737500) (lf 15944596496389) (lf 15944596496389)) (node (lf 47834058006599) (lf 91268860657676) (lf 47834058006599) (lf 47834058006599)) (lf 7181262891) (lf 3178841)) (node (node (lf 1318945) (lf 8043618184630142189620) (lf 1318945) (lf 1318945)) (node (lf 121509793849485) (lf 107762072190996) (lf 121509793849485) (lf 121509793849485)) (lf 13872496543863466164312) (lf 1116991671687995444))) (node (node (node (lf 13221568645) (lf 8265123208911926280208) (lf 13221568645) (lf 13221568645)) (node (lf 16174817425) (lf 8855365002464456196160) (lf 16174817425) (lf 16174817425)) (node (lf 66526426882121) (lf 7969840210036866383914) (lf 66526426882121) (lf 66526426882121)) (lf 3326211)) (node (node (lf 918813498284261508) (lf 131948912214040) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 138001394393267) (lf 90169080578056) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585337444088905760) (lf 111063828348996) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3506487)) (node (node (lf 5838675991) (lf 117653516222492) (lf 5838675991) (lf 5838675991)) (node (lf 48933166964745) (lf 120955675049996) (lf 48933166964745) (lf 48933166964745)) (lf 16175194287) (lf 3260771)) (node (node (lf 319523) (lf 918833285667848244) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 9002983966861419020308) (lf 131405532717255) (lf 131405532717255)) (lf 8255266875) (lf 837748699420655632))) (node (node (node (lf 11208351879) (lf 1008901980485435416) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834789) (lf 1008916274136907848) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709622509769) (lf 103366038880306) (lf 123709622509769) (lf 123709622509769)) (lf 3293461)) (node (node (lf 1187857) (lf 1008901980485435420) (lf 1187857) (lf 1187857)) (node (lf 35738221977629) (lf 7969876220142187741192) (lf 35738221977629) (lf 35738221977629)) (node (lf 2007277) (lf 115462009143366) (lf 2007277) (lf 2007277)) (lf 3342661)) (node (node (lf 3959660571) (lf 8043591159733843034158) (lf 3959660571) (lf 3959660571)) (node (lf 8560262138234951729288) (lf 8560181039900245147660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7986896979) (lf 3195253)) (node (node (lf 1368229) (lf 8855419039062914973748) (lf 1368229) (lf 1368229)) (node (lf 14363025554) (lf 108862657576996) (lf 14363025554) (lf 14363025554)) (lf 16443613373) (lf 7379508356586416799760))) (node (node (node (lf 13490004103) (lf 1008906378532012056) (lf 13490004103) (lf 13490004103)) (node (lf 134702322573477) (lf 1117004865827668044) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696388194831515674) (lf 127556503011396) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178789)) (node (node (lf 5570207763) (lf 1008906378532012060) (lf 5570207763) (lf 5570207763)) (node (lf 140750441906336) (lf 7748299120674179547148) (lf 140750441906336) (lf 140750441906336)) (node (lf 1621357445551800392) (lf 129756868477016) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3408207)) (node (node (lf 85837127663780156267462668) (lf 927837186387722286) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119860593516682) (lf 93468420816916) (lf 119860593516682) (lf 119860593516682)) (lf 8121147507) (lf 3441023)) (node (node (lf 4093992997) (lf 7527136375461634375738) (lf 4093992997) (lf 4093992997)) (node (lf 48933972254741) (lf 108862657576996) (lf 48933972254741) (lf 48933972254741)) (lf 2105595) (lf 8855256889685120040976)))) (node (node (node (node (lf 872488965) (lf 7896125277042280857616) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 7600959383852160712768) (lf 16040452267) (lf 16040452267)) (node (lf 972895731106496662) (lf 7969840207837843128358) (lf 972895731106496662) (lf 972895731106496662)) (lf 17249018049)) (node (node (lf 1140957195) (lf 1080973869248479256) (lf 1140957195) (lf 1140957195)) (node (lf 135252212596886) (lf 9150593984532266614870) (lf 135252212596886) (lf 135252212596886)) (node (lf 53332555767837) (lf 7969876248729490063420) (lf 53332555767837) (lf 53332555767837)) (lf 3440943)) (node (node (lf 46732801187861) (lf 1008916274136809500) (lf 46732801187861) (lf 46732801187861)) (node (lf 113812943986823) (lf 7231889365801174908940) (lf 113812943986823) (lf 113812943986823)) (lf 1639371844329750604) (lf 3178845)) (node (node (lf 6509830173) (lf 7379562419573154644020) (lf 6509830173) (lf 6509830173)) (node (lf 130306960629901) (lf 9002893894868871446548) (lf 130306960629901) (lf 130306960629901)) (lf 136905775456473) (lf 810727101253746704))) (node (node (node (lf 11074183301) (lf 95660598853656) (lf 11074183301) (lf 11074183301)) (node (lf 63225610018867) (lf 8855446067257749012544) (lf 63225610018867) (lf 63225610018867)) (node (lf 66526963769429) (lf 111062083518506) (lf 66526963769429) (lf 66526963769429)) (lf 3482023)) (node (node (lf 1171471) (lf 1117010363385823256) (lf 1171471) (lf 1171471)) (node (lf 846779546229620890) (lf 93467615510536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709823844512) (lf 120959433146436) (lf 123709823844512) (lf 123709823844512)) (lf 3350935)) (node (node (lf 12282159239) (lf 136347495596060) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 7231970430594467725324) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946281) (lf 3211625)) (node (node (lf 12148056197) (lf 9150503893848021368884) (lf 12148056197) (lf 12148056197)) (node (lf 130855776895118) (lf 6936741473815424745508) (lf 130855776895118) (lf 130855776895118)) (lf 16846119099) (lf 927820693310242832))) (node (node (node (lf 13356032135) (lf 900818886352863256) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 8855401035659521736776) (lf 64324987412517) (lf 64324987412517)) (node (lf 1117015867454570696) (lf 107764756545596) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3490073)) (node (node (lf 1224996691971784716) (lf 864790088797028380) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12953559227) (lf 118756383326216) (lf 12953559227) (lf 12953559227)) (node (lf 2007205) (lf 129755660517446) (lf 2007205) (lf 2007205)) (lf 3260743)) (node (node (lf 12550627475) (lf 819750795330633774) (lf 12550627475) (lf 12550627475)) (node (lf 50033081294923) (lf 118756651761676) (lf 50033081294923) (lf 50033081294923)) (lf 2007157) (lf 3252619)) (node (node (lf 1908901) (lf 9150666023434607001652) (lf 1908901) (lf 1908901)) (node (lf 64327403610195) (lf 120957285662756) (lf 64327403610195) (lf 64327403610195)) (lf 1153058959936815292) (lf 7896017190651223769104))) (node (node (node (lf 900799099506311300) (lf 102260219002904) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702859460757) (lf 8265123241897275113548) (lf 134702859460757) (lf 134702859460757)) (node (lf 138003542139083) (lf 129755660517446) (lf 138003542139083) (lf 138003542139083)) (lf 3326245)) (node (node (lf 10403094675) (lf 918836583665713180) (lf 10403094675) (lf 10403094675)) (node (lf 680003) (lf 9002677717688710758412) (lf 680003) (lf 680003)) (node (lf 16712016073) (lf 134155183489116) (lf 16712016073) (lf 16712016073)) (lf 3539279)) (node (node (lf 270351) (lf 1080959575597416494) (lf 270351) (lf 270351)) (node (lf 42336231399437) (lf 107762072190996) (lf 42336231399437) (lf 42336231399437)) (lf 7986667575) (lf 810727102260609040)) (node (node (lf 7315365931) (lf 7527172404258653405242) (lf 7315365931) (lf 7315365931)) (node (lf 64327672045589) (lf 115459727441956) (lf 64327672045589) (lf 64327672045589)) (lf 2056431) (lf 9150422809263519252496))))))
set_option maxRecDepth 524288 in
private def p22619 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c0108b75082201a406b818302fe007c00e851f01660a9c00c81ff02de198c320877309d2131a264c3cf003a035c05e44c78eaa1cf427c84c9098d13a62c5858f0012001c29f84f10bea154426644d580ce07aa263c56504aa04aa252c01902550f3e1e7806780ce075c60c44778c661c1a237c00900021156272831888a718ac39f445189f213242b1441180ce10440118c0503b62ef2208c1df03ae3082202c6330d5508fe31586da80cf031406380d700ce08fc2738001000e0734341862b0dd20094204801d0012000c05e80b306f202340478c39073a31242028c3e8813007c59944058a1e0d8a11fc023003a08fc1e782a7816602345e2423f803a08fc059808d03be311a11fc01f047d07b6341876f0d5107ae012802317d9072e3b7868280cf0314034818302fe009400f8021000e000403381cb09ce073434086830c4e18ac38f873d0d161c0c39981eb0996144428985150a2e13dc27c86050a921d1c3a4874d0c8218ec31f87190ee61994377870b0e5217d40b883910af216342c586890972101423b84a483d703140c1817f003e00840048007000607b4169816f0cc6190435c82a68397019c06280c701ae008c00e8009000e000c00081eb039a1a0c315868b0dd21ccc0e583cf017a02cc1bc808f17fa145c1b143cf8046007c58641cb818a035c012801f003a001c00183cf05a607fc0f6851708de02f4059808f03950f3e062818302fe008c00f80210012001c001816f0cc619a4320863f0d721a5c108851103da0a9e15785b5099907ae06280c701ae008c00f801d0012001c00184c703d60b4c0f6868f0c6a1bb41538b0d017a02cc1bc808f06c62ff2153c025079d072e0e5839d19d107ae27484c700ce031406380d7030605fc0128023003e008400e8009000e000c0b786630cca19a4320863b0c7e1ae43a4869704220a9c1e78409017a02cc1bc808f03d51026011801f004200745818aef080f040409543cf89aa0aa62708cc0854f031406380d70306008c00f8021003a00240038003054e02f40598379011e07ac0ef8c59194e09c45d542a7854e077c5818aef04e22c1a153cb2d168a09c457d41eb97fa0d8c37386ed0c4e18d43a1868f03da0abc2f4854b0a3d019e0628069030605fc011801f00420024003800100ce0a3c27381cd0d021a0c313862b0e7a1ccc1e782a7055207ac0b786630cd2190431f87730d2e084426684f709f215dc29f85410be90f3e354868b000e00140018245099607b21c7c6970e9e19a2147c02317b209b60ef8c8a84831db4340423f83be2d8a0e5c1df1971019e062818302fe008c00f80210012001c001800105b605bc334863f0d2e0844288823f03961a0c315868b0e6607b41548241051e019c27384cc80cf0004062800703961a0c31587330012133400080c5000e072c341862b0e061ba434086270ef61d543a187170046007c16d8021030605fc0b786670c7a1abc33186410ee613a427584ed0bea0f3c033826d07be158a033c02100460b6c00f818302fe05bc333863d0d5e0f3c334863f0d2e0844378870d0cca18ec3b187250cc619043b987190e1e01a40338185004a10442298455093e182c30784070a3e11441c743cf8b2209b2147c001018a001c0e586830c561ccc38186810c4e1d0c39e8069051e0f3c27384f8879f0004062800703961a0431386830c561ba438187330ef61d5438b8009099a035c0638255161e008c00f82db0042060c0bf816f0cd218fc34b82110cce18f438686650c761d8c39286c30cc619043b987190e1e06140128009000a13a427584ed081e0f3c1e58689093210241748450961f0094011801f004200740048003161e02f41bc836317450a3e011801f05b600840c1817f02de19a431f86970422199c31e870d0cc619043b9870f01ae0024003828f09991a362bc840e8d13060c0048005079e0f2c24c8474851f09540c280250046007c010801d0012001427384e909d613b42fa840f0c0a147c1bc80bd161e0f3c1e5849b0ac2102211fc023003e0b6c010818302fe05bc334863f0d2e084428886f10cce18f438686af0cca18ec3b187490e4a1b0c33186410ee61c643878255018a01a403380d7030a0074003800300020a3c11f823d05d209b40f686890d161a3434786270c5618bc31a87170e861d543bd86830e0a1bb40e684e709d213b42288b4f0a3e152c2f486050c16158c5d18d1b07be104422a4d1b830a060c0128023003e008400e8009000a103c58783cf07ca11d25d1c0b30032023c0958ba2969f035c0128023003e008400e8009000a0de41c780bd0946126c1e68b0f88de2bbc5878611820604aa237c4d509c22d3a228c06900ce031c0c2818302fe0094010800900060d8c1b3851d070211bc23984110bd212dc308856308a21662308c56108aa100a237c1850012001423785f50c220f2c2b18591081d18460bf83df0ac212cc3084d1981c6345e394864f8e9e193a68ac13d0282006a689c13f0276006a641c0c501c101d603a8079003531b605180d898ab110421f8429117d0e0e1c18c7506fe320a1c1c383071231b25e6c3fb07c6324a56dc331067e0cec56d4ab39566315412d8265179931565f2825718a92ace5e98c4f04be31aa552c03902552a8e5528aa3003e008c5774aa3954a2acc0148aa2954b0084013802d1549) (q (ReplayFast.packedGroup 6 0x183417745ef835e1dcc2f7886e9a9f1944364421185de084434b86c69a9b183c1774d4b9a56352632081749a8f05640ba4d458c1e18be31782ee9a87031c1d84d418e76152a69fc2df133a02b469ec15702e934ee24f89ce9a73023c05d4d378b76122a69ac6cb0ea534ce31286ce93a702b428e82108cb702f432d45ef833206bc26284c3084e115c25389cf13a6276408d813702b20f1c0b986670cc61c4c38c840d0bde11ca698c751097134be32f86c89a5b12dc3a8c6270ea11d9e3b380e09a331bd43254c6d8a660862610c0e30c9e19a23bcc0c713891dde09b814c8eeb014402981948ee7123c26147719a3234aa3b6c0df0a921d9e32987528ebf14d41e047598a6a153a3a7c31d08451d3606380e08e8b0434128412b801e005c095474183363082396c03901651ba619c87408c8b067c32243e197620f82354c0210d5118e630386e88c6b18e431a471d833631b2383c0250e0d1a0e17c868288ab0bec22a40e9806603a21b3c2fd06cd1b360d38c8286370bec18d41cf836e073a0e6c1b7039906f60da81bc848b06e4122430585f20c12184c2f906110f2e17f83ca86330bec18c46618d9a1982365c6cd0d951a9636686a48ca71b3432941878e5a061a335c72d0cd51bce39686f28dfb1cb437e46bf8e5a1c72328c72d0ca1197e396865e801b1afc006467f8d7e19fa324c6bf0c911ab635f86ac8e771d3c3a646fb8e9e1bea372c74f0dc91a863a786a08d2f1d3c34b46af8ece1aba389c7670e251c6e3b8871a8e171dc438546bb8ee21aea349c7710d251cd63ba87348c6f1dd431b47198eea1c62387c7750e1d1bd63ba86f48d731dd435c47398e8a1d620aec75f02b91bae3af86ea8ceb1db433a46258eda1892380c76d0e0117d63bc85f48e6f1ddc2fa47358ee617d2266c73709991cce39a84cc8e631ccc26646758e621332339c73b099919c639c84cc830f19cc0c3466f8ce2061a330c675030d18de337818682bb19840ae400d8c6e0032318c631001918b6316800c8c5318a400646258c4a00321b2c2fd06c90d8617e8360879b0bfc1e64ccf8356333a695c1a90d55179e30785e68b5f0bec2d74d298236273a693c14d1a4b1c9c32ec7670cb9348e0c1816e8e2b1cb438a46b58ece1ad202bc05703293486183875b8daa1d6a68fc09103e534760b2812c9a37017c1954ce38b7a094a183c2f9060d333e30784b497632ec41ef83f907ea2e625d8cbb107da0fa45cd4bb1976210046634cb985b2127c5814cb7833a0b340ab8172996b0fb4664466d8c0e10fc24f8b61033e1cbc0b986cd0cd92c0e0d58b0298b3056c2dc8c39878e11ca160c5bd05813086051863f02e13076223843f085a22ea5d1c7270ecb1d9c3b24b61833e127c25a4b4f843607c21f0cb9f19a60f846654b2d977233541f58d0a920b17e42fe85dc8ef71dec48b82cb12092c3e08683d69607183c25a862b05dd2bee01c82a695df040c1ec42438372090a3bdc2d305b227f23b7c10307ad1da62de82c28ec7186417b474189ca012c27c806f0e431d04323c7210c8d1d8606282188e9316f41624743813207d239fc62109891cae40780a312311c7e38f8ccf067232d238fc33f0666338a38bc44f14b91c3621d84350872299a383c33f060d1bc601f81248dab1c8436a46578e42195a32cc6bf0cb11bbe08782848ddb047c0b946e9887e12d2373c0cd077d1b8631181b105ed1b6e31184c28db318642f146b38a62031410b46ab8c1612da347c6230d1d1aa60a383f902411a9e113809301aa0dca34dc76d0d4d1a3e0d884c48d17033407846898b461b42343c429086a2292341c02506091a0665e838b16bd199636086558eea1a6a322c4b702e2190639280bd8ee2199205cc0b9002202f21c2c64119860e1465b46418c820dfc1be8b648c8333a41c58b5a8c7f060c06f463d82b211d21c2c38506fa2d2a29fc0d50a7d18ee04783748c7318e4661838916c918e61c3838d169518d65b08cfd071632fa319c1ab0bce18be25b862b8d92189e396872a8bcf06ac17845e58b72056c15745b5821a093a2d7c4ed009e0c6a2d5c06d0cf2168e3b786448b2316bc2fc85aa8b1f0ffc2b4458d806603ac05b40e981d202ca2bbc6330eb215a22a0c58502860a7a28fc6e70eda19da091c3ed01ee048a289c58502861082288c19f030e12d433787750e4511be33d87450ca911462cc84098cbe1cb43b443cf826a15ec149859906c71acc3ba8760825b16ec2444129825a004c09442a7811a02ca147c59f0b46180a0f5c069024902fe04c837280d303fc07e81948007000c2888513004613646034067879e1a02001c067018a01a406380d7017e1024289828f03d6147c011839517fa143c1bc800300120d8c374862b0db611bc5fb86e70c4e1d5439e839b180615041a282a71802114460445419236233429fc539077d147e00e80bc878714e41e1445187e2164c22845158bca17dc2f3451389c214460128c6e89d7075c60e44e98c721a1a26ac7210dc113263b686e68823189c36c4007800e000427381cc879f1db439e406781ae008c00e8067079e135420880bd098f0e746034411879e019c06b802308223024153c02300422dd400e80b3054e00640ff812b04fe2f9a208c4c906f2008c03383cf09aa0e545fe850f0006002406383630dd618bc39a86e70c4e) (ReplayFast.packedGroup 6 0x1c8427b4e1189ca13da707c1bd1b160c12338c4d50ce11b7e2bb86de9c1715bc2d34dc38202094a204c4090299369e70581bc90df370c0de44f990de13e235bcda70d6d383614385d905011c0e22987028cf319e40de4e0b8aee19ea704c0c9030d381e11f862888df03d412e846e9c0b017c0ea40b580fe005405a4e038cfe06f2700cdc702e537fe2c484689bfb104c28bc0550651021e043851706c937ee08682529bf302340f7446f824211bc0de431b86721394025831a9bef104c3b74df58aba03ec1e54de1887637826f9c60d1aeb069c6ba4df18d9617d26f7cb81191e09a45ec4daf819236ba6f6c137081d1bee0d480c70df612e26f5c1670b7e12224cec617133937a66a782f08db706c436d4de7835e13126f2c6cb0bcd37160d48dc49bc706a425c42938afe04e41494de1826e15e420642499a26006c124829e9bbf14bc2a44d499a9212d269dc19f1a75377609a857b0525376664c859319351c5e21d844715151c3638688c3113a10dc45d470d8e1a1c5c54f4dd19ba222e421e88a09baf37642258dd69bb7050c2124dd99bb22984226889a9bb310cc21a88a09baf112421888be9bab15e42ca4d29826a34a2083c10b020e06526e9c44b0882296a6e8c449087e2262694c607034a11346944dcd8302052a6e0c06b1b7936fe0e882269b7714e406a83c09b3b1d6c2b149c5827227126bbc08d03e535ae29882cb03ce083c34886970caa1b1c10b817f0ee535360d58d4c9acf16e46b54d5b82b212643764d4586da059c0f982c4935316e44d44d3b82ae16e424a82b10d7a05d23a3c7350e8d34ce0cd86510cd6359a657cd1701bd32766dd80de984300cc0594b91984205ba4efc06b02a1277608c819902e5276601a807e8df70ec437d8728939f050c21149a983ce1acc4d482b0938b15fc148436d86da0594245465b8cb605ba4dfc0a30ed91be66bb86f89367198437f46bd8cd61af24d4c6bb0d39257635c8637055e04bc11d829e91e30644245486f88a61cc2368c4530da11f9e04c81f28f2f32bc5c88401193d1de601b83128bdf0b646e445258cba1b1417844058b76356a11bc8f10a4a1de43f389bf10de08dc4ee8617139e1e5c4d482d90bde26cc1818d91193908de292819f080a26a411b895d13bd21be3f389bf11e202b44e7886f0252046c57a495d8a4a067c6df47e791e214943f382d91b811f9e47885251b1e27740cf87971a7626a23cbc2310a491e561028c028a4b1f9c3bc88f10336028c3ca89df0c2a1e5c4d482d9168202e4292895d13ba12ac2f185150bfe13442a7495d9b3a35123cbcdcd0f2b1f9c47880a303361de43cb87950a7a25744d4823905b218346a88b411aea1b2405c81830186030406386510cd60de46e4816f138a038c010853f06d20e544ec8c9d093221bc18481111a65267625584c292bb08a430c87e711e2028c0cd877912ba03146c280df133a192c32a86b303ca1d246e7c18905ed05c608d81709b9b08cc4ef4dcb9a2e367a6e4c2ef02ea371e33586c89b8b031c06f4dc39b160c1a318c70f0e4612e2202c4a105b23512099c1330262090c20286309b8308c44d44dbf8c16128425b87290e7608bc4ae85310a3a15226dec13502a136ee327866e9b73071415046f78e361bda3a3c7470a9136ae26e83a88d4b14c406286ff0dea194c35287471b5536de29880c50e461ca432a864f0e7636ae3598dab01bd36d62fc85fd0bc536ce30b85bd0bc536c61af8daf8a660ec26d6c533042d36ae10085488cf313e422986789b531b246d3c627097136962dd84a70bc5368e06285310ed936860ab82cd02e9367e06280de9b3b1de424784950bc616ec4ec4d9b83ca1aca6ccc1a7014e35d2372c6e50e51365e0f382b09aef1c4c2074d7380d603826b8c1ab1a8934fe0d582c91a8934c669885489a5312e469281508ef31de44ef82350fce08b44ae80c511e208cc4d4819d01460b2406f864f0d8e0ba23bcc77913ba23c41648d290fce08ac1188d8f12ba26a44df851d0a6235ca694c2c911e2066c6cb89a91aa21b24335860d10de028c6ba81831a5205ba3bcc8f10592067c3bc89df046608d411689a90fce2574051860f1aed1de630588f1033e0b2469f89bf0ef21f9c115823105ca25744d485bd0a6235446a286c9091e125437e89d91ae2059c4e2848b0192364e1ae83b08ef323c43058d3f137e067c1648d93091e12544ec85bb1b2e26a405187789b2f23c411482df12ba26746cac0a31b09364e47882c91a95364601e83129ae718346b94d8f8c2e12ac6ac464d8cba19326c6c23b055d1de61728d751ae21de26c5c67f0dad3626035844b01c6361e68b84b89b0b03140f380df0d66360e32a864a88eb16e41af84749b030bb469781509aff344c1504d7d81920eca6bdc5bf091935e608d814c9a97067c0518d2b1a961ca40c1864f01bd350e2978d429aef03146bac2ef1a9e037a6b9cd511a6a15226b8c36902ce122a6b7c207164535b60ad85b9056135ae0ad84749ad3092c14d4d678c7e05d26b2c5850c05358e6a782ee9ac304dc0a84d5f8a5e0ec26aec19101e134ee69d8d449ab70da42454d59835e130a6a5c19f1a95355e1b4853e9aab0da46a9c1670b7e122a2a6c31d0782180421145478a9a17b42a34d51833a1dca69fc2c9033e128425b8d450e4a26a405e8d3e8ee7))) (q (ReplayFast.packedGroup 6 0x11247334eb589ca19e2759c43515190c2601883088e43012c3908e109d63112c2268a289ccf182c73384b89d5f0c7429d4ead82120652755c0cd0116023c7298e8f07793aa60b3815f07b10a860a182a09d4f11642d64ea5802e01fa620c3e918813a8e2258de2839b13b40e64ea18316108a746cc6f158a0ccc63e4e3382123a320bcc71b0d85041e08383d882ef05dc0bd817882a717fc2fd8e32829f054c0be814e9d3f06040b9407582be01d221bc437088622c26c0c1a31b013a761cd83129d37022c0594e99806e01fa738c6071ce13a5e25485dc97db30045f6833d15713a5656d8e93918a2a6c2208aa09d23059c16344518af611446e044f7809239aa033c4e70796019c27b4ae985da38942cc4adb95b6230421f88b695b711342238a9695af2ba456d8ad69d1f017420d83289d1b0ad41284e8b889611345344dd19ba63742744c65d0d6a1d94148814d04c2165257ec51d015a2bf2743c5ff0bf612ac2ee4ceb8c0e069422684b897af003c67545af97aa2f5c55b44d58d0a13542d74e858876358273ac1ab1ce9398e0088e6297af0ccc5eb4e838bf618042b885010b4d1b9637284b89cd318147344e79834639e2740cd27097139fe18b840e9cfb04740a64e7b829a06040b745b38b660d9273cc44d1ce939de080824e9ceb183c6d48d4c8e431c840364e73803202ca738c4491a23344425c4e6f83a20a82736c57b0b3139ae012806d0d131a2434147378e6e1662734c57b0a87150c2cc87650e95399e394873b0a8538d636a8e349ccb023405b4e63802a01fa730c105049d397e012833f00920f2c5b6806c9c9f015419346d18da20c126c4c1a11b1119960d3866488df00b42374dc1834237026a2c5bf1a8930760cf8e4e953f307454f4e4b8352392a720c4951c8130860758c208c6310cc31846d787ce1b5a6e9c44d1ba536c60648db088eb056c23a4e5d834e367a72ac13f1ca91c1e16c8d50880b12a420242f985f21c1a69cc03d072a34e272dc47906e90dae1b580d10779273e2c289ce852315ec1484e5780b2065272ac1d305410ed606485330769199617486650ec12b4e5698e551cae0ce46604e559caa2b52569ce591caa2b4a72cce571965048e091825d04d23172091c123175d395e19f833319b93956571833115b1394e06681949ca3068c0a64e4f892a12d2726c19d034e068c3cd4c5598aa39344d181191111393608f811b10b9315642188df023a243254fcc55118631542178a9e9c9703146578d2a8bdf067c30785ee8c67183c3194e49818e14bc1d946238362188c2604481812e12041ba4e47811a07d2722c5fb0bfe1772721c6130b4939060ac8e3c9c7f067c0b94e3d833e05d26d0c19d1b4118c630381a50c62378236bc0f70dad38ee046821b03dd0bfe01682fe90df00c419d886e96db090432146e3806221ba324c6490dc5219e4338b6d10d5219e219844d10cd1dc60d487709c73053469782ec9c6f006400881269c6b0cfc3414e0389ce13da54ac1ab0c1e0bc43158cce93672a5454c8495127d0ec64d983b09b4f1bf41d84d5d818e06a46c380e09a830c541aa4279820209e412847378eca1cda688cba30b311c5e22687169a1f004c1ea4d0381320dda675c0150165339e00a8376982f0acc1724c0f819236b25fcc60d0a5e069c5b982f097a31d442a54b739a821b1a5b6c43b13a11bc608086f08da715542bbc3070aee1b4a582c5bf02ce0b12576c05f06512af617087689563186c2d646d18da213da555c10707ad2aa60c48d5c839b013c0e646a98ab2157415746598c361694312c6010a9d0c3e2dd848685ff09a40de4043914a1134539400d807a00dc021804109ba1364188830f09a6003417f83ed191d174e2e98602824311a42c08460801b003409082ff85fe2bd21e5c4e70092073217fcbad040e2dd2091c25f16f5048600e8011001e04840918ab90aa603dc17f81b504d2195c558862507960f34205846b06520dd45548aab09ca143c2bb84cc8c4b09a43124657840e2b92091c1230cb1159e272833900960c62091cbd90aa603dc13481bd0cee19f433d87010cae1ce410383cb0d52048c2b3840b015a16241948a4508ca0ce467246598aa619646d38b04955f16f42ef465984d22c12090cb671a0a081c604400d803a004c0078bab0242340c0068d0f181e081c5b6400d803a196460a8aed16e209a4312855301ee0074008800f07960f34205846b06520dd46738ceb0096020c0064659955e2d8a312ce030e11003613481b50aa603dc17f8625001a1d543848658955f081c60246598796159c205858908c9048621383c517f20ca42058513155e196457681211a212abe5b98aaf0243051c09046598cb2051c1038abc8cb304841038c16824303dc2a983cb0e121964090825504c209a41278bd097f338d45ab8bf9040e339a71ace37066e38d271bc899028e38d65768abd040e2aba719c5730bbd376e2c28dda9c630c94195805506b538be30784b69c5b00c40de4e2b8c120bb471285949b9306746e44e29833a18346e44e278aaa15a2712c6cb0ed519ce12286ad0ce5388e30485950ed6388636582f0810b1824178404d836e0214026800c9c3f00e470ec103024d1b5e23683cc89d313a436b40b5806602d270dc013003202ea70cce030eb9385e2a985689c2b0e6431d4e1380da) (q (ReplayFast.packedGroup 6 0x133c26c8e8300ea01f46d0407585123d5426784d90a3208c47a7860900ea0b2417786c70e763a0c11a85290dca2b6c6e88dd30a8a13cc44e41498c4e19ac25a8881196e212a03ac5ff0bf615cc2f0848f0c1208c47a7822b046a14ec0668e83038214a430082f10d921b1c335873b00ea2af4145810f08d2321c38688f9054232dc16c81d91e9a3744566889c80eb18241188f4f05e21b1c39d85ff0bf617842478235045609542948075029223e416c887901de2b3443b8b07167e2d1c5a283f510dd21e67a5828282931b2433586270d8a1d9430489e1096a3d6405681491416079c4b940758c1208c47a782f10d861a4c36286b50cba17fc2fd85e1091e08d42948075031203bc3a4876903ca08ec479814905b22b341078877815a292c148c44d1129052636186930d92189c36287650c1212d416c820f015a292c4f78ef9150101d611a852901e2018c03a828b05060654087823b025e0a440a4887310ee399c43c428981da08ac6bb80eb0c1208c47aa8f4f046a14ec06684cf09b215cc74181c10a320bc4363873b05120b845028da105920274304852908d2321c38688f90286394c0aa8dc91ba23d72502c2c904623d3c0758235140a36861aa8e5506b5281630482f10d8e1cec364866b0c4e1b143b2809d0a5228146d08dd11eba23e26d0c6091b4239d47aecf5b0a8a13cc52b84a314953d6e54b84a31501368673a8f58940b18244f088f91b4237446e9888093c3182425a8f591b4227845028ef9142d3d6630488f7123e3be44a242898bfe17ec2f082891d170a2c0f1828300720a5404480ba91f31524745884c91e723e44798e67109618a447b4289895a3c7c5828f4b05113d5611a822b0bf606bc6c781c10a7615cc06684c30bb63d5c7aa868a9eaf01e477e828a9eab070478f828a9ea718342a44f5185b22522479c8450c5223ca47cc84d0c5223e27a7cad1034606744254f4d889a113c5024f4b820a094a7a4c5ff0bf6133c26885de9e8f109c7a34e25928e368450c437f86fe320235ec2d10bca1af46ad4da79b4e1b2238fc4370e3d376e7128596839f1d146ed404f809e073a50ac43b14293d1e211870c9bab38946ea4f4584c62eba7a1c1a303321ee27a0cc8b0b26323a79fc1ab097134462508eac80b7041400d405780b6015c0ea462f8c1e18ba219c6070af210cc6884f3d821a0f6279dc4a70bb933866628ce106662b9a791c2471e460b0a750cea109893ce6019807e8647062426140618646018273dc199023239ea6e9cdd11ba6113c2238a569e6f0c7c0304ead82ae38f2082c1051d5901d60b180748dcb11a464343438dca0d0a79ac60905d93cce26c83549e63104c1aa4e55863a118a66cc0cd077932863038609147d2ba63048ae880b7016c0ea4ad18356067c0d28842849339541244acd95a20cec1a08acc95a3328419e8ad0917f111c21d8a529143226444d842d114110de21b8439089e11145474437886e22e421588be95bf2b7c65e833319b1295624a849f14a93cbe56f8cbd067e33d2627ca3f034a22425bec1af098109866358b7d04c2313a6ebc1691ca51bde37b88aa8e1b375c38649e9826e04d44f44f2d911e06644894a15826e3bda4c6c15902ae2852045c57913190226045808903293cae01e80b29e5302540ca4f27886622c2792c84b023e21aa55ec247157a3c8e0c7829e9dcb3b9469e4f21801e005405d4dd39ba62a642228a669e3f00e478ec0bb0032049a78dc44d088e28e278cc4470c123c5278bc49502b21442776ceed09693c5616c811b09463a7a789c7150d913c4616c811b09323a7a787c1370af23bea786c05302893c2e28e89b70236238a77dc4471df5279e69489e69e130d3c1d0466d823619b2744c1350af63a22783c2d71ab538c671883509e0b2c142564e9f83320bb436286c90cba19ac74f4409826a15ec2044f0382c607ca780c15705a21bb277fc45d1bcd3a7e74f814c9dfb01a40934ef783463bda77dc11d0ac2102277cc4f31cd93bde08c82d71c71349e01c812683db07b412245eb8882069408d8d2716c1166e2dc815b08e5108e68a84228b2f166c2f585969deb12a4245462f83560b5c3174e3d9c7a12ca779c3d7091936c667a8cbd0662336237bca4b089e2a0a23ac4750dee36c2778c11d0236231a777c1a5026a3b8a776c725015a02f469e46f9819204e437c4d81826e36026a0c0631a811be618b857f0df13bae6458c7d066231ba774c11b02ed102620485949dcf181c25c473f88ae1cfa772c64109653b8e69384b29dc3091c2a042a382860a8a76fc1b113393b7609c840c9db7176c36d4ed99db63b644774edb8232046c4e64ed9823a24f276bc13715193b564a38441127d048e0918c0916ea09845e74e3d8c8238f2324c64900d93b4e16e8253050d39a62798e689da317ec30085a69d9f0b7c17182509d9b13540e646f98df20eca765c3c708193b267648a69088a2a6a764c44f088e2962745ce8b14ca113c5504ec788ae273a762c24715793b0e05684a11a7918a609a82908b47168c3144d3d833e0b4c69e44878916121c0b083d69d830b5473a462f894218ba75fc4a115091ade30386b69d7b046432d4ebb9a5e394235bc1a50d6d3ae630584b89d6f04d40a6465b8332196c0a64e6789e6399a56bc4a709151ade6ee844d0d6d1c7e38f8ad69ccf) (ReplayFast.packedGroup 6 0x78a49fccd119ca35ac57548fd958207ec55d48779d0621da47cc3b7074922e60fc8c3090ef01e46c7887700fa11a2450c395077a14ea43bc0791b1e11a428188769127224c10082071781224e58f81fb161121de03c8d8f08d208ac11a830b11f121be55f81fb156d1dee5228895088e293a340c1c10ae6138a0dfc1bf120e0b4c4fa4437886e228233ccf4f15a101e6741807885d7182c5e842c5833e3ab214ec60d16e63542107c49514e106fe16c82cb11f905c60df801a80f301e406680a882930b8416240a9845608d429d4079846a08ac11880750152018c0ec807900fa03ac0f08171041e14a44c18469062622e42348529130617fc2fd860105c22af42ef89e50abe1a040a4420f9e9e17fc2fd85290c0211a4688831302a6083c1648dd10d92189c33c85dd0abe09cc14e877b1bae21bc31a82ea8ef7344443b46798bb227c2107c1f10bfe17ec29485e3091e32947a7877b14c219e416c8e2082e302a407781dd00fa01e40ec85fb0c02379c2618efd08ca0a840b8820f0bb2213e7a582868b2f046c74f440982b2055c501420f9e960a020b8c07502a70b840a94149946628b448488851462278c302811b03321022054c235045608c403a852913fa0cb46238dd305920b8442785d904fe02a40a48913145e28e4251817082930b84164820e815307c42948f4f1ba21b2436386270e7602a40a485970c1e07c425c8e8b093e25d473c88a48b2f128424e893f109224f4226838e8293052475f892d141622ac539859712e505267ad8944815335c46e886c70e761b0c34986c10caa0954294814901520a265f58a8281530a240548e928513224c56d41499ba21b247a7828902922a04449c51d1929213e17082c9046a08ac11880750bfe17ec29485dd091e213c0b8820f841e285c449420f95a2083c627438f8c1638ba107ca1915a226143038e2f145a24244fb81570cd905c656889f9122628bc4b3888f147e28e40ab80ad0a3a079c0b8838f041d213e2fd85ff00ea177424782350462374436486c70cd61cec7728d711daa213c54180ad1c493b5656d8ed517d53b96118822b046a0cb42478dd10d8e1cec3648f4f05122a040a48ed58a523afe28e8f5282932c0c71088ab14e6046c0a44eb183462b326e9c07502a5285e78d8a16989f290c6e989e695a32b447964985947e313c650898497d722ac2238a72968b2d141038bea9ccf399c5a0820717cd3a2e4968e69924e11044234e6796ca32a4698c1fd189119e628e86091a6219e2144c2550a520a243bd86c10d861b1c58186550d261cec5418aa1015314740544e21925a388447f4ddb8c12376c1784a818c1229845818a81152e230478a8944988f27f411a822b00ea17ec0d78de701e2130c2538c469ca70b4c4fb4c4782a6176429d863b077a0d141a489f094c30b64165890293fb311c45f8d1114c1260e4c189fc9baf375c5334e2f8a3a34c2710c2cb160536a60f38c0e917307c445c4cf59d7213cc5e84a61988e22fc3724a0d89e6152a437c86f1506147455049f18382138a45fc1af01e1228645088bf14b610bc530497594ee22bc4988a0d12ea165e08d81e716ed0bae30482eb0d8a1d942cb859509e615ec4f84c479b522d1e2348d11190d22e64fe88b9168e2b446238cf50a3a28726ebca57123e292c78c889c9307260c6eb888293fb374c4fe4dd7930611244474dd3946614745214cf5968e311c2798cf49ba33d3c79a82889b5308ac076823500ea15cc2fd84c3094e379c2ff85df05c214ec31d8eab077a02ec74780131bad2ece5d983e9173936860ac84951c7d35ae0258e6a9a2337446e9889d116a110c4614acd8c1a0bc250bca17111d224e51e84411125213e76a884e8ea31d442a34a8f9b52179a520c101024d01d62938074942f10fc44449fd9126290c52081a51d62279a03ac235099e3a0c03a822b046214642948601151e2af40f88acd117201f428c84cf03e214a445c84d911f126165188915142e3bb44fd48b9917234444498917146629043bd89fd034a2612688cb4715a2181c6988c479462245450b89fb015a3b925a3ca3f12ce28944fc84f303ce311a566ca8f046a133c2b9822b0a7607042fd81af09862d1c34585db1d152a3e11a84cf09b23a0c11581c100ea08c428c8529159a018c03e8b4713cb279445cca8f1306210c447819f117127964f28893148629040d289e78c1634c24f2c9e515a222e43038d3113cd2d1e077822b046a14ec0668573038217ec26185db1ead2b360f181d5001e005402f80bb06aa2b4c50e8907015a2cca547c8931d6229024f2ca3f13ca39a45124a1990862214447887b033e261250bca31094224524c2c0ad1a21260e226844f144922e64488e6711051d4e0cc81708cf3182433c85491c421d4a33cca81128a260c50b80ad03ce2c6a2a2c5fb0c02382a106ca8f086a22e2054c9851542251c50c860d0a8a079c6b58215041a02a42738678940b15bc2d449ef9a6a1dca4f0c1e7184d01d6293807491f30d541ad8eaf08c523ce79388b485830b0478187688293182474f814890f3062c0c980f080eb08d47418f55046214642948f4f00ea21bc14448778c1e12e2437c6c70e7621dc437860f0a923afc4a442899e9e0a2243bc6c90d8e189c39d8e2f10df3d4c550428985d20bc43068f5080eb3d5411582350a76)))) (q (q (ReplayFast.packedGroup 6 0x3d3630b84ab0979222643f88889e931d142a0400d801a0c4a7a3c19f092a12da7a1c51d09421522796c61d08b2379a773c1a91dcd0a8e2c282a29e030c7471e47018a82075223fc47f06dd0f3638083cc969b069c16c80a31699353e6a780dc9b27066c0528da299b30b346a841cf839e15022a6c6c90dfa14bc0638d93018e1b2436386510e76037c6ef809d0a320e9a1a9c4a31e010ad60568dc8855b055c156417f856a094a071c0cd0a9a0c7443c8353072a336206ec0dd02fe038a038c6050d8a1b1c3b2873b00e2166278dc1350cc121fe43f8f1a91671174347487f84621e9c42480a30452215479688b51c9630ec2478495094221fc45988a505be3512796c22910aa08c43d388490dc230ec16f887e9e5316f436c4f27863a33623a8c7511a553c6e11988b69e3307bc78ac0911e513c0e2b785909dff160c2d644b9889612e25e8c60b17a2311a6cac60b198b36dc6234c3b8336365247ec87711f92fce5f98b668a4b0d3c3bc42438346149207dc0fb04852fce662838b1a092c9e599837f86fe31ba58acb1503ee2c9a53ecbf3187629f421788ae987710b422388a697e72294537843b14ed2d462c1829e9127224c61d8bf303f22d42776c1a3034e1eaa37cc5330df103c60ee80f09c33386470b40f781ee0fb4772c553079918ae623862b15993b8e0628c9c8e371c6c3884d49833e352276ac617094e12f26e3c4a906d905960b28dc69ba700cc6e946158c2a153a13bc2770585390e2348463063a390a25fc1af097d390e72183c09d6704644e54e9382ce2b5c5878e929d5b059c749c5bf05851d3e2c0845b0e9d3a2e11887bc998317ec2fc8cc09b8f058400d42ed9b8e0bb2741c3bb077a1804721c193084935ee2dd848c91e30eec1de85ff11e12b5e0b38d7a86c739b41b186288647185c253832315ad38f606683c09c5f0cb42344e25807602ca710c61d097937f61a58dfc9c1f185c6f34df38c2e12f26edc61b0b0216922c6c08f0b19375e00b81268a3f010420343678a3e0d9a05bc08f016d375622b868e816b03ac05a4dd3811e006a310c621097937463108758848715741214dc18a1e0d9200fc01f00d935f625386da9adf160c3014451889e11426b5c09906e9358e02f8326981716042d342bb857607d25f7c3e517dd1af61f48c0a847b08f435e4d2f8332066c3d24d2d8c1237541784d218b7a0b1a4dfc19b137d31b60648c6c951f183c5474d1d817a1b0c1744cf58c1a2a3e0d58a8e99db0bc40c286c50cba277a672c1a70a4a370266ec61319af04842d340e1834e0382668c57908761662660c31d0e9e064c1e040e19bd20382650c1370af2182417886c50cba1c4c3b28e511bc20fb42ca468d826e10ec3464c9584722fae06a853917d5277e0d089de98e734bc5664c4f8bfa116c626c56d1c85311e3058de2986b184c2ee4073863a36ea038c5f30a950006039800100e130be30e845d09792fae29f8bc18e86089a5dfc1a713c52eee0d382ee941b18145064b0183ce2c025c1cde901bd2dce0d38dda96bf14bc4f14b4d9ac6038a58fc0c71be501661948059077d2c76020831296130b8c3704b078c0a33d2580cc0f1b5e1bf43514aeb8c3a131256ecc6f0676322a0a4c5bd02912b6e0d08f428de31814650427584ea1bc256bc5bb15ad2b462998d7c9583008c0de4abf8c3a3bfa150c585054119ce0dc8672826704d409942eb85d63ae255ec2810bae0a1a54fc5db0baa0a2a54ccc8d16660e2c63748f38c0e12d245ccb33185607e45ec471787122cca106ca9f0e2e083454c47178e2e23ca450c8a1117127c655e89f08e3f305438f8b70957b08240ff8205160127c64f88b0703f62c724f8c20713e10cd655e8cb3066a330255ec33b065e337255dccbd07122d7a548c3e117620fdc1ee8bb493f327e454b4a83806a3bf2540c15114bb34bc174437b86f62d6a51fc49b09422a42241c097090605a2519c1f9186900c60188e0e94330fb45a64a17945a0b644934a0b805e1004690856a940733b466b833915b927f60d7868a93f327e445b88bd885222f24fcc4411d6515263058d2d0a9126164c28acc93ef2f840fd8c2e93eb10fc65c48a1914207ec6b748a191422c322d5c339009616aa45ccbe311722cea4f8c20104122efa4f2c1a51dc5278e3b989859a6a3d4a4b9cd1d06e5259e0d682e30ec524fe024804b177523f65bf8b8b07d22e0a47cc39b0bb922761458a41050521de43b840107d6324a43bcc7b07da31c2211c19f1c790a4652e842f113902c630585ea815f29145248a4f1232287444a86091e2101e66378ac5067e322a03ac291149d011e11580af03ba01f403a807910ee25cc6c78d11008e02c2057c2350456011c03a807910ee108c18580ae914308045e2471f83f23132057c0af06a5108e0e0807910ee25cc6c78d110456011c03a88770161054e02485aa81632d7c67b82010162054c0f840b1840e2f1a057c8f90a75011e03c80b1015e01d443b8d8f06f2035c300822b046a03ac0728d7712e6259c0ed81d704920754023805f06b2108c7a388a10e3e23f449f49738bf61804502496780ea01e405780b101d6039407685ff0bf6259c0ef897309a217722d5c0230b5606f24c1c3b70a7525ce4b9896691fb23f47358c7292eb07dc65649738c023d2417082491e963bf470649678382) (q (ReplayFast.packedGroup 6 0x4f62da813c87fb0ff45cc4cd7973210045964b6d99ae11a2037cb6d00dd2dae0d287a295ff15b47684af787d610045b54af395e62bfc1f48af69e4736ec6814e419c820ff41ff8c7a9c8331d42008c969c270fec5c343f387ee0fe41f98cd49beb2b14645833918f937965c38c9707da3242245c165091536c626e859098a7097462945718ae20a1a5becb7d1a21051600c81448b0f161c30142b98572065252bc5c70ba2180a233c2a108cd27ee48a82d313f5295652b8a551239352605680a70f75319e051890698cb31ac633859318c9106e1aa841b06b532ae05f8384987b2f0c2fe8e0a97f7104c6bd84ac978715bc30985de96df17f42fb85a68e430ce43904b5992420b645134b21880209a437144cd899a32aa585c04909ce384a573c0ed01ca065236bc6d715ce1e7c08f879a95cf046c08e87b28daf1e9c3ee81190f811ab66a482368913059424444cd84d22e3a0fcc6ad099a2d640fc8c3c899b07ec1038b20890b121430144778aa61b5a005c50f05fa11b42a98733099a1bac23b800a8e1f0814384c20316dd1ab65858bfb04022f0a354c16302be006a31ec09706e90cd619a8db08a230b7c3f38b0488e7112c54742b19bca33aa099c3ed15cd03ee12382dd0e1d01362dc819f089a23cc39187190c7a0bf40ac84730e4a02f435c87270d6a181c7208e3f05620abc35489dd0106045c08881331bea1444384804d0d5a377407d44c18c2e129c2604bb584361f9a5d9c33f0dc503be0778194973f0a845874b9997662e7c5da83fb17312e7e1f183e5173d2ece5d98bb89dcb16f416f85e09af3111c6bc4e7f8b06169a71cc58108b616b265bc9a505be2662176c19d059a0bb465b457d833a0b5c68e8f0687930f242be840c85230a44716c4290882226a529ca5714a610d444c4e27803207d26e0c0350249002e6e0800b1dc9362e12f8e26861338b46c58308894b004425249c5834638e2343c7290c9e3d722aec687114e1104537420f8aba127c107455d92561244493440f887e2d820f6c57f138a39fc207855d03da07326d6c0c71b593b762538d589cff15fc76e470f8e1e3c8c14f85f71cfd216e21e8445115519c62b786130b76107e29385dc84ef09f413b42c3858621542268980858710fc220885a827b19c409e841e82cf059c2df8b0505861f9c2da8ad69f33085c2f88d969f2f16ec74b4f958b0216a271cc1371c71360621d8d809f2731445ec825d17013d9e2508f669caf04d409b804e80bb017472b4f91814a34ca7c7c0a31ae93e3617185e09f1714bc28e89e29bcb37943974f8981a6006a7c3c2d91ae13e162508a948ce3273c12743198ce20c627a1c5bb0bbd3aee0cf8f428ecf10bc09b8ebb05d118460d0806b0ece283226ac0410c21013e26a804e9ed3076c113471b8e360f1a73ec4411cf9219e43382368bdf12542f74a8183462a021f8c46306b10f7e1f883de8e0314c47b444b9834a12e2315c05f0e0106ae0d5862a942b182450a4f3f84fe04a20bfc60f1e7d0426084817e9deb16ec77a4eed83563bb2099c1b902653be63048ef8947f128c51f4f3781a63cda783c19d1e0d26a63048e6c82b7056c4d4476d814e14743b64f7d8c163df26d2c6171b491aae0cf86aa9f071b241744e7f83160bda6e7c4ef03c533f60ff82051789311667e8c0303f6311267acd2105c92d6e1c0838d16b5332606380e09967069c5664b5f834e2d7a38dc71b18b128ce5198b40976f07ec6544bb18b76178256fc43d19e91c3e2fe85f905ba373c16143b3862e1bd438783b30be639fa56ac11b023a238a548c53906e516862ce85a10c0516961fe83eb19210f8630085fb0b490cde5d883e115222eda197cadf15aa0cdc1978ad895ab2b5419bc337067a32ca1efc3f507be33221edc3f107de0f6c6654f819c9a0ba27bfc1a318e639427bec1a91b452b2e69388fc90df21bc56543c78afe0f1a7bdcc0b08c216427bcc5831c17184c7054f778bfe17827bac1ad05ed1a2601286889ee7118c6434b3787062cda7b8c5fd0bc10ad60ac849b05b20ad22d1c5a300dd114630284f308a1165e30485969edf12ac1d04f6d83523b9c0538dca878f0f1c76e4da182323682740c1a51d01349619c840e8dbf349447944558dbe11526cac1a91b293d46767876299273d441fa83dd19253dae18b8ad09ed318342a54e019c022eea7b3c0a51c953d962c185a89ec7028c6e44f61840e2fa2344c68900dd28162fe85f70b5113b63098a04809f13b40274bb7976e0fac6844f5f8b4e17f42ef438f8a620e3a548c42715213d760d480de995f06a465784b68ddb0b6c3764549835215227adc52f13cd3d661048dc4960f11245834d0d88ba3d32683cd07199a0fa46864f579b8a360c60743c381aa0f0a5a8c24716a1376e282845b1bb528f6224843d14793d562e785c50c0535266a4844f089221aa6a4c9af089a217a67cc15709420b4c0568d488687182c2798449068532f624f8d48974f32f467c8401174d24e624984a1093a24e2651c5810a2d2bae0d78aea97273b64426811f10d90a8e1518b8d821a144a1bec37d19012a762208a9c8f2f1e5c6518b8d07ea2e4a651c3f707f2328a067c0cf012e0652557c619155d3d4663883df18f52e765cf83f11739032e06680cb06e509162aa82449e9f00ac368c4e70da12f865f0859317c9) (ReplayFast.packedGroup 6 0x2752353c6a7136d120e085848287c70fec1f18c0c998f029406e4b999a6a151a5a9c3e5198d1a9e4a988e7139a272c7b387dc819f1a9c0678a90899b13345cc8c0904ce2dd257bc37306f52bce49d80a310590af615e8e2704a528665798af714322d4a6ebc1911f3d0b2e1658e531211370e63783e91909326641180a312592de60fd8b7898cf004c739472b9a921caa5dbc5811d4d2b2620c85868a0f1d240df8b2e816f02dc27e80d389b6078a05bc4fd03c6034c28382350a7a02dc56445078a0e034e27e83790a7a078c56480d3046a38940478f6e971733bc1f58bac8887111422188ae8a0f08d405c4195915e214c44288470c12031470040d38a42034c0ca861b15fe153a22ac55308a90506633880080c3050403040d38a0e0652030c0d300c12dfe7208b7f1c262e2a564c079176d27de4fb8c98832b065456486e497a7064c5e9441b9caa0dca0cac5210835024e049819499ef1b8c5ec441b99ee106c54c4d31814e02b43e28e750f71346e2de82e499ef142420d832d0a7a2ede6458c6f18323d3c59940978e922c1404b441b8a122edc28481e3046608d420d81b319ed33f60cd87aa98ef06a40cf879a97c731bc0188bd897bf31d40188bde96872f8c67e8b42816f2a641be803b016d2b2663b8ac91586109c68d8ab10b020a4268dcc771a2133de0448e2498ef109c564835a8513228c56888528087010c1448441087e22ba564c5070a1234421b8c37105152b0e5648c7706822b0a564c33b067a2b22658c2831b860a2a529c00f06510a461488a5280b30164192438d991a32241c68b32988708dc21f844710d50df61be8c6e986f2b140a38b80986330c405680a70f8130c649380a31039304630b85db09792f066b18c1096ef0e7c05c425f84be31421e1c539078603545e04107820e06521fccb7716fe0fe463d4c1185420c92600c3cb1cbe1a140538e34973f14e45cf4b71980233dc0fd8c4292eb2dc44ba820503f630da5b8cb7118212e7e06a822680eb01d452541498ec606240a44b89801e375a5bbc3f507ee2e2a578cb8916ee08045784b1b973e37ea396cd3116362cea07ecd271c6e03fc07e8ae70e592f8e6188be298af10ac45a426584ca31825f4c21f03e52f1e6158c8d03f62f6212fcc8f04be2f625b8cbc703fe2fa25a2c2d51605279e29889e69543041412841ad835a187c17b47178e2e31ba378c93b14720b3450843f38de22a821f7c3ef07e52c561018b708e1f2d1465847098e122c543874c4b98ae09745c74b9984ca3d12266c4cd17cd2d8e2c08047166f184c6278602947f28fc49d4b2d980a2d8c1038d00962b08247b04b119622312c103820917cd2ade55b8bce94f727c458a4a61823e047442349fb9f3a157453d842f115527e629f8d1a891b187467984c282cb059424648bd94c227ea1fecb2d17320ffc1fe43838c3a3bfa1bdc383166e0dec7724485917a27e2083c485020d3efe30985a69f7b22644d5811912393e3e26b85909ed304640a74f6393962a544d14f4388f20f5254eca9d0fcd3b961c18b309dbb184c2f04e9d808e3d5265ac6051b25216e42d8cb5089629ca54ecdbb017d22f654e88bd11812a762178a9c9cfb15bc28a4d0987c6342249bc93b126e10d44244e2d945a29dc4528a6f1b0318246c04e0185b23e3a6b4c1a51cf910b60d1842c94ff0b5453f4d158a723da2627c4ff189d33ce01e8e9c827704ec6b44cd78c323b92666c6171db9103e303840e995711e41c9837500320f62650c07b00ee006a5dcc19b1c0110b62168ca0973b0b647b14597888e165a5cdc37919550df61be8c8c87df0fbc5dc43f397360fcc5ce4b9b999a334c1ff8b9a97730fd45dc4ccb98de2e042008c8e93bb055c4ee443d887a38b21fec3e707fa332a1c3cc8d18de0e1c6444cb590b6229255dcabb19e528f67a18514931328f4514843f1441217642e8eef1311108668a8420965b2cb466b8cb5173131362c08c4c809b12540264371850e0b841294097812e0dc22ffc3150d19178e2ff85e29ccf148461e4d79833235e26f5c30b06a9344e6f58b0f0b7d19662b6865899531d641bb45f78bee17fc2a74bd3831e026c6894bcb85a6237a165c2cb05b223fa53fc2cb05b22372345c01906e50176554868b00b924e61078a7f14e61264496420f9272083a5dbc46306b51c5e38b8c889687309c5db8bd28c4b17e43124043808629da592c1fb040e2c92034c0691a4d2c567338b1503fa080c5e54b1196ca301c1018ca88e1f2c443878b4298972c341028b4096372c6c0ff8b2e92eb25d46254c31986207dc6344fbb98562ccc1008c8c9f7326ec54a89a0995b16142314ab78aaa3022384ccad0e12304232bcaa70cae2ada7dbc23710c211344dd4fb5840e31e27d9cb33040e32325e4cb1304022f22698cfb3041234c27d9cc690402309a7a1cf4309593ec650e8a8f14953ebe0d087c49f5b02243964fab889a272a2ccc6050b313bc6778883f023e21425dcc3f317713ea62c084ec9e3318042fd85a8971b2e342a04cc399ee2b9419e8cc29d230cf463742b985723c622dfc5bf1d213e9e30f8e38828b00540a2405d80ba0caa7d2ced9172622da7a4cf490a253e8e20c84629f43028c4774e7f8c3e39fa7cfc05d0651174e2e485d28c6318c43f14f9d8aba29ca629cbe318a62e227cdc45b0655))) (q (ReplayFast.packedGroup 6 0x68c21d8d2c891b06bc4fe848d00f1153e22e889c8a47148c2a74611818a14c43084c33891e30ba606c60d19912e162178b84898b115c18e8cc1098a0f02070c1a100d6113c3048ced01c11d360e282a08767031c3a683b30c9517ee18e85fb0c02115c75046df889a069436f814c8017139c0054c0390b629125eacc0317a9301e1038bd898073ed459843e385760f8a5d5c9ef0e01178e2fd85e2974b345c06e40b783ae02da5afca59144229445af8812946329dc22788a493ab17cc73848f9892623e24d3c9bb13b626944768a3113a923e654a88f91f71252e24a89c8891b2afc24648f9934e0e3c4a5439d873a23e25d0cb7517422eac2d58ab49617289416c891e86570c9c22b832a93d32e946f2489b80422c2a439c4631e6211a209cc9e9113604e44394bfb9eaa12b420a8d7a97df081c6114ba38c2e177a2cccba30b310fae5c08c6f07d63212570ccfb15c2336c2d58c0297a7017c1a481e2979708ac6bb4bc99da60a2a5e2cc6318d60fa462f4bb799be2b9460385ab1a010afe67a82be970f31d42d28b8696a717442e38a5704462d4a5d3c33317412e6e16a82db120d263e5768b9f06490b3e167898e964b13cc0384b1384122c4a38fc71f17922c9438f425784ae2f3c5f78be696d719743898d611a821a32559ceed156606844054b4b833233f259fc7e714f52ace7768ab3111d03660c280d8961b2e6c450413d939e04f2243c48706dd2ace0d48b6a955f319c6934a7f9c9a210a1f3c3e718e128fe0d38de901b128ae09483fc9433187422e85ac913b142c2c8438180822272005c38100151a9e30486a6812f02fc04b414985be0522093c0ff024d279e30e8bb691f70b7c55748f381aa34520f6c13903d90fbe1f78ba690f7115c5fd431985f60c62005c3e5001519c625486708d4f111c788452d8a5614b433a42bd97d20af2345c4cd1cee2aca18fc5270069034618f80d08d0f28cc47945b583ba16d22b2c25517c512c659e8c6b03fa30ca167c2db14fe0b3c47d441b9cde064c6df43e397d2180a101c2db05aa244a085cbcd18f500d608581c10962080c26c841b006a133c1ad420389b60f8c22b8203176212c471b837509b2042c44e8035099e1592101c4b11c6e042c141824703ea02e410143e3821607041f1463197a60a7a1f1c3e3096200d420dc89d02150f8e26783e3021608a405c84d918ba03ec0f8820287c7133c33c80b909621364213810b04aa0cb428c83551bee18c44b9868b08360dec7218d3514560f8c547803119322d2a2b2cc5d0aca078a20dc4d908360d52318cdf7017212b471b841b15ae07d4101441b9c6e106a160c2c103e10af615e86028963042c24ec4db0515065e049814506e9042e094810b0dc222340858519046e08a43b186a710f618c40cb86070d0e127450c89e7118e1f2c77880a30c8a060c2584a33834a31da318c23710f6181c7db8631089a21044368d9310a128663f28f6d12b5223626d84cc8217136c08545b583be0d52085c4d90215164e0e8823884072c341018a3282170cb428c84cd111a2cfc5d88a1911fa16d41ec83d30216115c3b48593131f29fc5e5898e94332ec450c8a3e9763185c2538bb09433185c50c83fd0bc216ec79e4a19894e286259fc0b911ce1f744e689a31862066c30682d904221b8c59f4a3f8a820f4c47e4a19846e02e479e8a19066e115c60680a3147d2c8e47389cd136e268c4e48a318c1a0ad2446c237199628c231ec0a70f6508961128d1e812718f404983748927223424989ca945f253c4dd89bd1b2a1f62515ca2b145d27e60e882a090cb310c4fc88648407080c0fb8b22961b2c345e281fd17cd36761f48e169a17370c6474d0980e6118a683cf41190d0996647826517b133fe03b81d3027e3cda678c50319ab13641ad4cd383aa078a65ac1db054131761aa8e0503c5312e24c82ec97eb06346eb4ba597ea0ffc1f28ba498271ecc25087e2804f304c013802d1619304e5ba802915e930265ba8bff07da3022606c8e9108210b446f4bf5975e33c41f38cfe97e3004c7524107882e105408340d181a20f0237bc6f70892112c45744219c6e387421044c5831a13125bdc6171ab1022e2bd808a947f28fc3ee4631846e1f8c226879e84af312c131825716f509863ef86310f3d096612c826093f33eac11b468793f221ea258c687096127e64de89e7129d21ee11b895911da276c4dd8cb50fc51e5e30385948b2704a43cb456593f20d5224bc5930ac9083e107849710f5096e2098b0e84b309645bd826718b9096612c825b175d2b0e5618f2e97df09645ba4b99876e0d525a9c53b0c0503460688f8892e717ec7bb468b8bf23dc21b7c97306dd121e1e983d70d16121a582c44110c10c1e6ce8306947f1e7c3ea842d0fbd150e3028542946321944d182b1139526e620983d2927316ec1e946bd80e23ac21f1c6bd07c624e21efcf130d190f6e1ed83de92732fbc5fa46bd98261af45f844939392124c4db43db87b624e41fd8b5292730f6c6848cd2911b30344dc84911375222e5cc8acc90f7083c51f893890e32c1479e887087bf341c1ef8cd507ba342a438cea9057d20de438887b111a1c6c44547fd8ffa1fd441b871b106528ae5188f5b1455125e49c84970946250a65fc3e9197d34d65398a75145a06ac40e4cbb87ca32ea606c49d092e) (q (ReplayFast.packedGroup 6 0x3d4c4bb85f30a5203346f383c11e5a109c18a8ded12f1038e42a8c4b01c625c473a8321089625aa1acc30d18950c8611a897f0a3a312c42a81a31f1639d44f18977086a14a4780897881c70c84071896a86432154625844b1cea0c3616c88d281c7312c11a897f0c1a21540d182f10d92189c0718979026e10d44698c1d1dee25ec338895281c7312c11a897f0c1a21540d182f10d921bf4313807d08b60d6412980e3062a0c8418689770a5e18cc1d7848f06ba313c24588d31e8e25ea2ffcc4b046a25fc3068855034626042ff82f10d92189c6c78ceb12f917fe35e897118e625f442a8c4b130208d44bf860d0346147417889850d8a14a4297871312ee19242ff8e3c98ef0b0c5474c7393022154625823512fe18340d182f10d92189c67546bd90aa312c4c0823512fe25ac279844f0d79315e0ed84ef189608d44bf860d10aa068c17886c50d921b1c3b286270e76315c4c0850b12d631dc4be8d8f12e214742a34c57989608d44bf860d10aa33444bc82a112be26a4213844d1c1e25f24eec2d113b9312e118822b12c9192632484c5045625da324c22b12f1159e2b3804b0c9130e622b8de685f30be453d4c37844608e2557c5151a3617724d6c9051c150dc60518b328623185c4d642af82ae0aba124c4d30a4e12ac30b84dd0bba17dc2de89050a2a1384188830b1b1e3b7c17283710b2630dc124441b883608e21b8cedf0a4e12ac26e85150c2e17742de82e5155e13846c78c3918ce0dc261cc3a70e86228261bce6303c526b62ee85bd0a2a3b7c1724991846e26ac47089ad1322267c42f86090236312a606c3d908492abe29384ab09ba185c2ee85bd09c2363c5578e37151707d445049a38fba27344d18b1f138122ee14888bb088a10e454548bb98ae22ea2f7c1590bdd2fee40980a312392f8609c8a4d143a3dfc44a4bdd818e1a0a5e6cc37190d1bbe11d855f0ddd2e9e13d82f69737066c08c806b1b9a2e425c5c7d7136223844c88c3b12992de616d811f171d2dd60518920969706846b94b3f834636f2583c1991d6d2b5e0d281991259275658384f313a92ace05182db1cf5253e114894e94ff028c6e249df8dee04a45c7419d833a221237bc6f7114a298443046f78232046c4db40758dee01d24dac413155519a64d089bd136a30343ec42259b761f9c11246679736267c16c88e081b301ac32f865101b2277a0bbc19b02ee199c334865d0c9e03640a54039808200e41d5487b90f60d92525c1a118e6277a524cbe117b927fe26e83548487090c72840e781ce2b6c53f47978af61e5a4d3c41307ad0d6622d83588da7100436947378af61cda45fc413117d23e601784010aed22fe7a180191cb521ee23583d890f33c6c3b58e6c8eb72e9c55a42f98e861f9c7568f22817715a43ad82f8807700ec05d4753975a2de45ba472f82aa1d22330c23105c912962938e7c890705643a9441d893230e2071c07d01c5051630b814487530b7c7944293833e2d2a04ac235012907b60f6829285830e2c5c540d1801e034214cc56d186904be39186550e5e198410c812f1b7105162dd8f3a8287120c1d440e78332066c0ce87a2812b039c04a8e0e81cf149c04a84d701ce07842c8807d168d039e04a84d7099e335426c8ac31796164411587e7190e2c9c03a40958456051403e8143028a07cc0f0809509ae006430980ef18163c340734145828a07cc00a84cf03aa034a0a1c46902862dea0a2c14316f6135c26780ef195a135c2138d77028607c466b81f3012a3b1425284db0cf21f9c69b8527028a305c26688f9134d051643c829e8287133c6bb8d1f09ae05140f985db058202540a188bf00321f9c14c84d906aa171429384ad10f63bca14cc5db1aee347c26b814503e60b0404a8143117e173c5b6414383c201f4073814305323efc23241458bb607cc0f887e7058210740a281af161e2b5c29384ac883b07cc00c85db05821f9c20e8e9d049d107604a8601083a149c78a81af17f525a676d86e0901f27fc1188233149a203c3708a4b04521cac5248e4b12d1292648c86e11496127c52249ff8462203c164851905be1cac4ff8229046625a45268f7d02b6292c6be8a4895472cfc1d243ed87da3452341c1a91b0e2aca274c01d01662a8a199c6171eaa130a0e6c333039a13a4341429b8096381c18d413f827e0a6a085cbcd0216325a5e6cbcd197e32425e6cbcd197531ee6ca89ca8d130cf43444893827a2c3a38fc09118f50cc64168d71100908961dd8225077907e610d81e2824b1c7c0fc8331112503fe07f81249bcb18647ba49c585aa2712129c07d06b502260828f4b04a60a540444dd79bde2f8a54fca9f099a23f459146a98d521d22427ce7f109d05160a28f149b87187c7b24d938c1a15ec6f88cb29ad314047bc4a7d898a29f26b0c6131479353e2808b6e9a830a2c1418039148134d619a8e4f158534b61c58e6a8c5718ac5764d1580420d1e1348e1880ff00dc02a834700fd03be2c18fbe816f077405b40e781ce03ba67ecd4f19652ace06f8f5d1565094e00d81d304a533ee77682f099db08347b94a5394a60c4a110c2390442078a66dc50119832dbc2ee4c7b857608943014b918336028c5c845fb87ae0f6a1e1c3c3047113162fd84c498ef112c0bf4c3982b230e263acb25196531c609a8d68988704dc21c89de93fb) (ReplayFast.packedGroup 6 0x18346648924868f24c44968347070510de21c8137034615fc75886c50cba1c4c6928150868f24bc55f8919108e0d1c48481a31d621b1436486c70cba1bf439d8f2d125204dc21c815100c610dc277822b091a233c7b58924886f1c0411588ce870724b4498892f0f7a0e0c48c850b08ba187444e8e391252211c2b7892702522b545c24383868e24243068847086e110c67288f50a020e0a221c445124d10de42383471212109c22c8929026e292a1a3c847036208c411487bd0dc2233c16482df018a23fc0ad81e712561acc26086a308ba19445a58918852b3654146c229119d09ce62a8a9511d90116094804484a7046c08f885e8497046c08e88e0845f174c36c412d90c21474436410d834e38aa082cba51dcd03a66b78cd281531dec2218a30805b00b41a340339cc600cc79c8e9b01d21dd2027c251003221540824015825a17642b684e9002a3b3c3118b8d19d90056139812d002a137426884e904a6305c02782390b2627e45cf8e30809f04b42b684e9009e176431081d9054233b2027c12d002a1374268835a802b15b40968c8704e6005412684df0566176409685cd0bae22845be804e802b04b400a8437190d005609682730bb2161428989cf0b8604343a283d91aa60edc05485850b8604b44e782730a261d142ec810d07b2354c1db8327002a0dcc2eb84dd009e0eaa096c28d0b9a17646ac8537051a13a41398e3300fa04b426f8ae7052a09aa096c4d1051a01f42e685d91ab208d42748273025a15b44ff822f08c6161475785c2845f08bc172412d851a01f4274824b025a269c4ff432183ae2282096c2731c66176409681290566175c578827305be175c2ec828d00fa27fc1a283ab0c6a17346ac832114c219c2190c273051a17642eb807d13fe0d141d58635064114de2b68468851b137c13985d7051a094400c804f15150a362eb828c89d309cc12684df09d2175c15988a089d309cc7308e330bae2b9c027428d85662284027c4dd18ce2f5c05c85d9009e374c1d0404f84e622c463382df049e013c2c984df04d713440f1404f84e622c4633824f17ae02e416f82b309be027471985d90b9a0b242af853d0ada134446985c30a5214dc29a84dd154a0e840478dd3195213a40968d130816013c1aa89a706b5013e146837904760c9c5698893084e013c11b89ab10be25343eb899f11c22dcc304811b048619943688e571729013e027865f04d6047c08c88988cbf1ac4357866b0cbe1b1473d8f811105013e3dd8923108a247448388cd16e6047433286d1009e2e52469c4d10c4922c61398c6704a1215610e81ee8ce3124c33847cf9a2e311a3afc94d135e1f5c6ca89b08e9f087c0f8474b83f207c22e1c5cd0b86180a36cc61319b519c67dc89bb160a26da32ccb6f1db9193621385911a2119267008183173917fe17186d888f7131453744158ede2bbc20a847b0c05141622c861d1f2911ce0358b4b0c9a052a219c4d71f7d10c6225843111610db6569830d1a1e0c4a186cad3001a280a049c09306f50b0e0d38b8283e7078419a411188e625f4186896501c61f3c42a811112d6112c0f98c47086507ce03581a10e4e1ca432e864f02a207b60c28b4a822311cc4be82c3061a259407187cf10aa0684282842708b625e409b81f30966279439387250e261ad405e88d3023204444a980a31a7a25840f680fb12bd07ce21388d3091e21544bc81370586187c07187cf094212544b8897b0b760db40f980a31a26258416981571d7a254c2b78f8c8a0b234c42a82c30a0a254c094850982322e02282c56f113911ce18685ff12c90c3607187cf10aa068418682e90d8a1b2432e865108e614144b5806b188625e406e850912e202944694509858611647a64505858611cc07187cf10aa068418682e90d9230cc46982c301c61f3c7c88d0d12e111ce42a897d08e619244bc44738a0a254c42a897d08e625ac16185810586142c705450590aa038c3e7897d08e625ac307830d0a0a146432c89790a120b0c2c080e30f9e1d3c18e81930ebe25fc5df8529166d196642a8649886a2a3a282c633091e0b0c28286130b7a15b42ee450992ee031c70088d28a0b038c3e7885503420c3417486c90cd6258442a82c311a636844ee897b091e16ec14c43438a0a1962161c2c30c92038c3e781a7130218241618c7712fa0d0c17886c50a12215433886bd817230c459942c38586038c11c4671868626041248f4d084e115c5b58978858719c44bf88550bfe25f407187cf0586311c394864f0342260430288d30146037c0c282e31d02043c2b981c1051519c64bf88550bfe25f407187cf0586311c39280bd0e4e19744a98ab311a517fe07187cf1dbe25c405c8451814e2cca219c23312fd0d0e4b589810686113c42a43438bfe19c44bf898112d625f407187cf03522154234806b06860c54219845112f2273c4af443381c61f3c27981a9086519c62ff897d04662a3c4b24649846625922ffc64912fe2604119896501c61f3c2ff896a8c9325ac3248965130213cc58480e30f9e234c37082c912a63b7c4b8851d0a8e1d2c32e8b9b10fd192607187cf12d626042ffc0e110a90ebe45a8eb31275038e11580e286b306ec10543218dee249a071c5ff18ae0d64071897d0642363c4b84321989621540d1823512fe1dcc363873b0d8a1c4c30e851d1f16))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc5994005805617542678005190e383c326402b8baa133c00285910a42176c01a807d19e1001626c85d50056032c59e84cf167202ac29083330bb62cc40178b350162154c1f48b8100ba00d42c4845d0ac60c1c2568755000a11ac1e6405d80fa04a45538255017500be065802b166202ac29084cf0666176c2e785d5005e00d402e845701e100be59e8ed1181610545878b811652096401786d281e312b423c85db0056032c59780951bca21c459382ca819702ac26785cf0baa02e426c8e1b00fa032c1eb8c0b08ae21ca065c5db0baa02e40558e1b1a4e223403e8de51e4213642138521099e23f40658bb11c2a2c8c1aa80470dce0caa065ce1b1a4e22342478f6309b63502058cb3d165e2cc459a82670aa623e2055c4d90056133c2e785d516da0ccc2ed85d517621b84055836d01622cbc593808305b22872058ce1b07b22b2a055c5db0dc217545d883330c7612046b585068057109c29084cf0666176c2e785d5013a00ac60583e7012a379405584d908d22ec425d80af06fe032c240837501e21d2471b828b099a2642055c5d50bb60ccc29085cf099e00ac60583e702ca02c410980e3015601f422b84d910e623f20b2c07d063a3cca058c5d50bb60ccc29085cf099e00ac60583e700fa14ec7aa84191e6502ae04a85c50bb6115c78284ad0b9e17540948b891c6e011c74e8f01082a16141b98cb1007e0592015c4cf0baa10a407784270666176c247802b0156117405884db0d1502c60948b810b1202c40b68273035a0ed2058c4d9088502ae26785cf0baa065c5b6402b885217542678ed10666176c2e78255088a136420a80ab18d6318c5e28c5f0aa600ac2bb40ab8b9e175426784291da2111420a810f04aa03bc21385210666123c055872b186211740588083014e1f143da8eef0f3502c605180ad103e20943d28823026e02c2055c4d9013a0ccc2ed85d5012a379405580ad096207f450b8c41185102ae04e8083015612c40fe8c29185a154c1d944458baa176c24e444398d6282c62f4429813a148419985db0baa01741f3c0350e550176267846508c601f425d805d1e650f865648354876b18f404143b387d215da1c1c12918aa2e02199c4cf065a0e0c26c85db0dc217545d884ab1dd601e41c58dfd0a2e393c25d8419066614d41dc8a8309b62a7a1c1c38309b20e2e56e8c86870738bc19684cf0baa3efc26c8382832f175426c8197099e3efc1c1ceeb194601e20cbc4cf09b2176c37085d517621414255859101de148421384bb07a6065c1b688fd10ee3c7c5938be086db247451082d918c10d0e0948b8085e32e1c2d283e6857b3a345f1417b86923a3a0b5ca9302b22e7206dc17b0302060c03580db02d6052a15bcf15057904b630182b704a1022605c80eb09a600f400784e109ba136478e80b901ae08d40448def17422edc0968f0b1db1022614580ed01ca00f417081e301120a1a007c4d905e2003c677834500190bc61a2841314a5003e1a284e11b220034189800f0652104c5ae820717fd0b1e2908e0f099e37cc7a682c70b220b0a163c6170baa12f2161c5d50bb600d2151c4fd04710a561b68ad3061a0c4c655847d00263bca146caf5172e0e2c5d642538566391a125c24b04a6211211fc8a9078e229a0e9c1371d9502de27080b6838f17042e58602827f074c09f415d82ae079c7cc40f384760aba04dc137034201ac1d94083813624244238343010624a4216892681370d0c0418929108e026c47182310f7a0684119892f0c0a3c3c493409b9d1603cc584808312520d0c423843b052a24b2041c15d046a1ef404189190686026c48480e1108d057604d89090686211c30481a305e2020c48c844f164a24ba04dc09b1d1503ce119892e8137020c48c8343108e08cc49786110519020e1a18083125a026c48482b1108d026e1198847125e0d0c041892d07c21ef42268294810737541f0834312123934304884705e21b1432e82c301063b1c47a8b3f088e249a041c3e10f7a131449280c712120d0c4238609058628fc04e80830e7e06340c48e4d05e21b0432a86c90dfa1b2c22b878d0f1e0c5411f822d119e14cc3b08dad076a027c05081c503ca079c1ae809b194203cc15188f50af604d40e385f50c6e18b4238815c847f115c041873f031224241f08e4d0686182442382f10d82195436286b5098a249411f87bc8587115c041873f031224241f08e4d0686182442382f10d82195436286b5098a24943de8063047f13f4116835b119e14cc3b08dad038a07940f388ff047e13642fb423f86860b1c11d862911ea144c1518ed507b1020e48483e11c9a0d0c30482f10d8e1cec36486fd0f7a131449280c708161e343c7892f070614bc6ef8d5f17f23924161850f09e20c5418d80831d8e1b7411f88f50dd61cc42d98d9287c30d1c496884706860ac41188908868f115c7074343868612bc4238ad707c210a41a18347125e182c11882290f7a3314467442987c20d0c5478908868f08cc27e834312120d1c73a82c912620b5473388e2868f24c421384fd0c360d0c2d68581068e24a21f0ce6906850d1e2148926868724c44968347108e08d43de8343123201ac0d0861d07c2109c22c8929026e0ecc49284fb0a421d621f0c343123213f4221853507c2137469a44438a4218521a1c45d0a420d0a1c1c7bd125e) (q (ReplayFast.packedGroup 6 0x5fa168c9cd18f61f7214dc2f304710a5e1bc80b906f5024e1dd82970bb60ef40c88d37032606346dd84d9065a08e417185b501260de41828fad1bad024e05c809302550a5e0028972851308a4088410d846608a47d28d951de2044206fc19b142a030c06380af0af210ec6c086c50d920434574806b0e26037c22a868c84e7137426c814482fb0da479340df8e2a1944206818502fa037a127ced104e508fe270835a83a73764643402d87ca00b2068c42f03a5026e21c809a8123024442a40af83463cd200bc01701a102a605480ae847b0bec14d42118c263302107c05517a5041e0838aaa833b093c14b812c82ff028c3ec4173815a0ed2079c0a7015a1f22078cd191b89010e76186410d55009e0bf8895041e221401388ad114a010c56f88aa80872294021808301e6123c24c88a9028a146426c8b7b004e22b40bf8895041e221404182d90e0e1b1c39d819d0c1a1e9405c80a3169a151c108806306720cfc27784f30376078c5a480f1115d03ce1078885004e22b404187070d920b6407987a5014634ca079c08301e6056466688a881e7083c4428027115a020c38386c90cd60b640ce8617114a1bb40b98861021e03cc0d7c4271bcd03ce023820f110a009c45680830e0e1b0435c86c50eca0b6430b817f112a010c0d78b7b1e5a22bc77c88750b0a180c2e985b10b7a0a14079887c835f011c453820f110a009c45680830e0e1b2435f86c50e26185c452817f1bce333423288a9047e107443a85b11add05fe01388ad041e2214306817f0c2e020c16c87070d8a1b24389866b0d7e08f40d78e0f00fa30e466684c3084e229c45488a5091e3c1c0ac83c718b221846e4887510fa02745548ec4847b083c4428027115a020c38386c9033a010c30687a501722294051866b05b238046998b6703060ffc0b7417f847a083c44288ab01060b6414440438ae6083c4428027115a218416a804301063544364866b033a157c45281290dee356c5c788a90bb200541728d530b7e1f9c04c80bf152215b42e188af0aea388c53e80a88087083c442886105aa22ac6a686c90c4e010c11e889510b605fa021c20f110a218445580431d8104ae04181290255083e01388ad04621e940418d2f0172028c11488530a6230ec6cf887d0c960b7c32a86e11682083c35988ab091e07fc2a44289808639d211ec08305122afc455823d0ade2184452849f0462221416b8d70847b0a24118888505122afc455807d010608f467884271972229211ec083110a0b641448abf115608f443e85bd0c26177424783b316050a2611e887d0b7a020c3098027115a1e9414483a503aa05142ee88fb1152123c442815905a10a26041856f10c204a437b8289079b0b6c5c74289810615bc37b8129114a17641e6423d847a0a221e6c7a5010602e40518af9093e30bc45543a5851221f445583a505920b7c4428e750767109c44e43a5804e1e94144887d010616f445588ad1ac23b7428c848f0a921d4429884ef0146214c3b88f0500c60dfe26d81f8862f001476e4289810622ac452849f054a009c45682d31a961e94144831716c6259c4fd8b0311090c5e4ef80828513020c33088a511560b8c5b1888513f632e211ec1d5051205144548083157e34bc3d2845d02ae009c45688a5093208f44308b09110a0b463068b9c847b2294041823d10ea370c2be88848513020c2b7886102521bdc1688b8f0bb230ba107c027115a08c411487a51a5e1b8442980a311563df46c28519075221f20cac8fb03e90376125864a804f08cc44280271156183c11a87a50bce1b243138de3004e010c01388ab0aba03742b68dda81bb009c4558885112a216c5474027804e08d43d2822d0329009e27e802703aa189450c402789fa279c453889506fe228c013858310ea229421586f9045a214a013c4fd156213f44f388a7112a0dfc4518317046a1e94013822d0a420a2437f820f1cb203721bfc5211ba1037632980dd060f028c041420f88b2374419241d588ba0b1a09cc20f1911009e09c850b004e138409c84d903aa16445b78089069e2f0c170874b114107562b7802789c2009a095c6f71701009e09c850b0272009c1a78db0804f009c09584dd1cfd04ae09c8db1084e009c4598231045208cc0f181d5025613746f78a2e852b081c599402789ba134c01384d5008204e42c88b6f084e1174203825f1f7219c42478306804f37bc4d088611bde04e414a84d30b220dfc044802686ff0cb42c48591001e0d3c56c8ab91d6a2b8a14ac13900c62f34213845d151e26ea09cc4d306fe137466e837f09ba003c213830108b218743bc84d3001a169c5b785750b060e942478295112a04e45238a45081a1c4438584030236020a1d2c4d309ba2dbc26c8c3487472d745ff820719dd0dfe2698db086e7115c163436d811a3caa199cc8707ee2e02131cb8104c631a210ac53104290bbe177877307e50cae1fc8c86860f2e242444305874600141d242738c36148a133c6130a4e3e5a125c6550d72057210bcf9b064d07f62c18d7e835b04dc7bf4197867e009434282410daa1cf4182851d1c05007e32186cf003e029c18240f18c262bb42b68c0a8197382c0908f028177140461e40b18e1e02c458a8c148163081458940ab8a6203146418d83042d017628580ee805f092c7de40058a4e0ccc01580050e56) (ReplayFast.packedGroup 6 0x2a5c49e8017105e028c0cd811101be03146cf80fb0c96193c52c86550e52112c2398047026a1d843a689f281bf22dc5468137127a005c41780a303360444771815702b2284c549851105be3a4a06ec0d9127a005c41780a301722bd449e8017105e028c04280d901722a5c11a84a101ba04a42b782e3000a0e9206ecaf9025215bc1718d4f1db9036645b80850c263b642b782e3015f353c17d40858072095454d88b7015e02145848a3a810b185c30480e3097a182449e82d9002e20bc5dd86c90146066c21380d914b2115c546813701be03740c383ad02b20212057c8b700722a6c49e8a971d2a02bc51d82d91cf102be54b8607127a005c41782e3015e1d8c11489f30312044409a80c51eda3c5c11a8a9309523bd42028d4506ba2a245808a1281c724f400b882f091e129c0b5409b88c2321a042c017105e069c04286c50eca1c4c32e860905ce026c6f081370d1a27f4668814d01ee1c0c70840dd810a1b143b287130cba18246f0868d13fa3a14668804b08a901f600b882f0c3e0bdc49e82c905ba1c7406e8a12808f005c41781a90bda12dc7a3848f152616ec2938298802f01f449e8017046a038c0238e0f152e12147c24047916e038c5468137127a06640238017046a109c16c82e915021b14364865d0eca189c0a6811702c62a5c55f8a9b0c1205520b1c4a1199d055606b83670e423342071c93d002e08d40718a97028f128431940e3868e011a03ec2311475011e45b8a59008e109c2258ec915d62a5a023c2311476011c5478a96808f185c03e8047046228ec49e88b70346005c11a80e316f633342478a9302b2051c544853301920d7c23a83b1142604d409b85bd13e635945464147999a383c5bd80471c7a1b9c007863b000a2a6203ec231147624f400b8235139a18bc54b807d0c2e06ba03ec2d7116e068c00b823505d21b14364865d0cd602b473d403982523e945c04017846228ec49e82d90072363c54b8e75152e22dc242844b002e296201cca3b116e2a4c49e82d91b1e2a5c24a8d4d16061b242428e95089619ac52c8da116c6273200bc231007212a400b403981c628ec03e835d02fa2a240648533091e00e449e8a9705b2369c6a6407d895208c451d80e302fa2a2406480391aa624f445e8a971426353412586c0802f00e400b81628073115c25f40178462005c49e8155152d005e45b801700fa109c25f8e950b02051c5c080390841051e0a38ac682c704a47d28ba882bf16ec2ff415581c6084c0aa8a1305c235120aaca3b059a39d209fc31d06d223c207dc50b1f4d02be49e88b7015e284c09f8ee11dad02be07d815f14760b640aa821301c620bc05188b7034202bc364866b02de043c0ba848f0d821ae43288163152e05c454985e5093608ec11a8541050a2a34252855f13fa2a6a0b8c5731761058e10980e3105e028c2f78ec31b8a2a4c11a8d571511057e11480fb8222057c51d86e101f61d8c4b3893d152e284c0c4882f03ce031416980a304963d5c69d866315122a4c76184050469057e49e88b71ad2057c5098181027d057e16c8111054a079c0f88c26815f22dc0578d69153504fe76282e1116e03ec51d818f16a22a6c304816302be091c09f81711dc20a04546810f0876090a0aac15502ae3b1450941819536068c0c28181026e2a3415089f91dc216140e2811114260b3479a86c10caa25742f88218813704dc04d84391512292c51a43e796360ff21ccc399017106e647688e7092223aa0dac1b503722f3a18fc2c708ba0c7a1f2c22912990f1e1498a331f5d0e9630985011ebd0ad609486d7170108d61e38a45046a29cc35e8231004e28b41d28a8f0a16109c62689fa846b020c11a8a75078e291415a845d07ca1a3c51643e5878e291455f881d0c1a30cc32442b5810608d453a83c7148a29dc3028617004e066415a8a2d142e1c1c36286c90e260f9406b80e31bce30e46ac8bab199a109c5378e2d091e29c474f81370d1a056408b8e090acd0f9611a82b5142e28b40138a7514ee181404183c7148a20746188e01163e037c23d8a6a856b2c240954235846a20740418c31033608cc5168a1705d21b243288e5d05690f1e01383e7145a0f1c40e806b07ca29d43068b4d01050f1e1f28a7501c614c401383e7145a18341e38083142e0a7427784f314ee279c5378439026e10dc77b89ed1ef226da1f3c3e7046220721f3c0270452044406283e514ea0f1c5a5864b0caa1acc37081e705be28221e3c3e514ea29cc305802709721ca432783c707ce20745a580c505110f9e11883c7865a0f1c51643e5846628b411a881d004e0684035822d02221b3432786c7142e0ba21efc1e115890f1e5398c03151d0ef60ee8bd8877711647104391800a1c5a1b3c1a307be021215ac22d0221085e38386c70e761b0c34986c90de6194416c80a3163e183428e82b51d7e36644e98cc70a8e14ac0608bb315820d9c1c8420f971227620b2c37915ed04e65f88dc081d3187c60540178a4e135c03e8cf1099e04e45b78ed100fa136c26c83550c26133c03e8165002e08ac0744165841e085a09cc00516f6118c267816507760dbc1878138877700145bd84cf00fa136443943b59c9e133c6b180d28767149c48243a5945a29dc1588a7286731c4c0684305826a26a459f8ddd1136394217dc5df000a17820b9c3b502e6))) (q (ReplayFast.packedGroup 6 0x572066ca650082005c44f8441190e048401c85011c15010653480cd144e18244908017113e3b2408d842d0072090c5c08a5f026a27ac7708541140e29041388279059a0bb40208c5f07f631aa066ca69002e033437082e300710336532843f0dc902563f38cf480d30e04145405b99ba11a201dc5570ab21cd2011c28d08022fca000c00109c200ec64680eb158a000401181d7183201240ef8b3301ae31bc03c8d2c8077136c0004023800209b427780010046023c26d84e10002075c60c80eb158a035c637807906fa13da011c0eb158a000427781d71832035c0118c6f00f213dc1bc803a80471384000c0eb158a0004196822b0046322c0f180791bea0d04315805f1ac6321c066824701da00f4755805a8047091c0758ac517b2000404a833d190e0c0474684d1191e008c07280ed047606f433d873900d20de40a984cf06fa22fc6ce8c8480d30c0418480691995054e2678386812b134c637400197b20004630820503ee323404a8c2a8003091c07e80011bde00547c9400181d62b145ec824702a630640ed8c8b01fa03b4072802301ae06f42d5867d18fa191c0008bcd038a31bc26c8240838b0c045d989b507d5054e5ec80eb158a035c0e2815303c60954268821485030cec6374247848e2cca075c0eb16660774123c247042d099e66e8590848f025445c4241842e2f1c5e58b32806703ac0194181834e0602059c0810165049626e8124845b0acc027410f9176043c2188290816f08b405b423b84aa08560948dee816f08ec05b8214847735dc12082950475090605b8bd884771484646421997de2ef210bcc07191908562908bc6832f065c1e5419d819236a4350866e805f04a40178667171d040612a8def04be0994080819c83e331bc6858cf683df042c11a40d981b2083455d823483d33e843f241cf84aa04a20d8c0a511c106be5b48b550dd22ab205dc0bb19c1066e0948b81031f04341d74187838a08520c0c9ef0a8d00a6643838b1d220f7a003cc6f000e1364014822b09c204ba014cc6f000e05ac26c804106161384014407d846201f20b5cc6f000e13840b584d9163a0e6c588416b89b2137428a402996863994588400798de1364003812901fa09ec450821b1c6e0b840f7400b83f22f1a004c4d30b21001e637800b1832138479f84d3030e13640b581e3191e09c412a804117b2001c2aa8c5b03f6081c6128b2b01d60a9a003c4271a0e125c27381b70eaa1d743ab82410cfe114c0de84f5001200a40038675042607a428d8c491aee2d920b5c4e11e7e109c269818102d5061e2698c8a801731bc00584dd191d002e637800b030309c428f400b98de01040c08e1d025209ec2698c87036a022426c839b072a32246458c19190a32340058c80830331bc2708bd909b23eca0bec40704bd05d604e88a082e311ac1b0416d85160a1c16e8dfa82d71644683825f046d011e309804682c70cdc03e415586920892097cb431aee2c4208bc5bb1b8d02366468bd9178e081c0468b32821f10f445d410d9e4a046c08e88ec82072ccc0b68c6081f73e447c140f7811e3892071c2f11701036e29780da81bb14c406dc6050a9503662fd83db02060fba05dc4010eb5021649d801700fa021450886f101762bcc4e58a3919b21b243358157105a069c0b78119116902ee03e8a39002e0214508882d1276336436086b90d9219ac0ab86f10c1a069c2b780bb046a2bcc5ce816f091e043c06c80db0a4e30d206dc5c70db103662b78edd050a16c46c640bb84aa085a042c0850ade16f417083171785021645a801700fa28e430689cb19f61b24335893b02320b5c49d882d034e38045798d2280fb0a2410980dd00fa24ec06d861f002e15bc17180bb1a9e133c2f080d9019638e425680850a223a4a03ec07d002e036c06e82e711120f1c07180f705120314298860b05ce22244df8d951876146421a8a0f0ade23ea07bc01700fa036c2c082290222365421384ec81c7182c173888901ee03ec071891c81ef24dc6ca828881b701f406e812901b603dc08b8937021a2e0208bc0dd05ce222403e80db01ee04a45c08119138e10d408640f782520b9c07b888881b704a406e82e71112036c07bc93b0a12272a06dc07d01ba0b9c44483c7002e03dc114811101b604a406e82e7111203ec08b81190799045e168844b1355036e03e80dd05ce22241e382df002e04a406d80f781ee03ec48e40f78c160b9c44480e39d4636dc14440db8592005c2c082e71112187c0718f49039e1504213845b178208ec62387270e461ca432e86b90c9e036c0ab82af0b6217c430185390222031409740db85922654500811900d6036c5c840e385ce2224071801705ce222407b82e70a12222207bc60b02ae262c09a80a31876362464e81111356031c03989c081c714244ca40df800a335a03ec2890f82037441682b505c6005c03e80bb0a4e08d206ecedf0d7902164168c3b142101f62988eba808f0ecc2d44017927a01f451d82d9116e021401c8047002e20bc2b78505151a04dc2a78a5900d610e4540407d916e00e40238085002e20bc0d882290222031403e806b11662962023c039127a005c41780a3152e011c51d85ef152616ec30782d917761b2433580850c2615bc17d82e114263b0c1338234808f08a402340d98ade0b8c29383a4808f037445b80d9010a) (q (ReplayFast.packedGroup 6 0x2172142c67913a221ac3b389a484b300d42b6848f0db1092e0c78e7518a902be2b68613015d04365c9810d08d63654778424590d2043c4eb811b0146182c0b4422f89c22c420f7c23300f9069e2e181ee81bf037c47d40cd834e0332110c31f006908564b4803483ab075401a41f386e600d2012c4af096d007e012801e83df295c1174191865a0c3200cc0191479060e169824a82fb07cc1974167923e028c1ed41658f9e3d72049c37909b2024a083cd9507c904065bf876f0215034e17981b2819f033c2eb84db0a4e02e4599821502e5033e26d84d704ca149c05f40459dd6011403c40bb83c202ea05fc0b9020d024e12f82bc80b3016419740298a4e00a40028df280ef23cc1514057858e00d2022c055096100d62938019805201140f0801909ae016a00cc4d7008a01ec0ee801904aa05f46f74019808a00642c68b330a4201140f08005006a171c014834b00322a740ec817305c60b8411c81b30786033c243841706dd0066002804500f601dc0f080350b8e122c00c40358a42196401a401980322bbc26c80b903dd00662908029008a0d2c049832d09b207746f781f1008a0cb426c81dd1e7a0f6455e80191c36124c0b28bde808b133c26b80bf008a060c2fe85f90a4200a426c810108b603bc110823900fa015c06985e10ec612b40c48167032235ec28884db19610646587876f0509059e25680b90252059c1268259020f05cc59940d38a4208e42ed829b05c6041c515405781de06440c6805701a5088626d8229017e01140c185fd0bf2148411082fb0052011405f81830bf202e426c81b3020e176c0f7c71703dd040626d8101044702e4599410183c6148405f80350052136402281830bf2088c11c82e302e60114080422383c617f42fc81d107c1060e290843309ae295c01a4045817e133c29084d90c02135c57f803509b6078c5a98b990586131466b8b4f05c60bcc11180b906aa31741dc8aa1008a18c2079c32d18de2e045ec8b21191d02fe05c8b3309b231bc05f8389000a322205fc4cf005213642138079101e3ec2014c0b909b2135c2678f8f1666341c05f80290305036607980d8817f133c26b8d0701722ccc2908f8f09b20b0c05f837b01b30c1c1a940bf899e13641a88f8f0172091406c80bf1171036629082c309ae02e426c831d01b1091626c84d703ba077c2c8835b15862ccc6838183949e029c17641698c8a060c65740bb817631ba0a1c16908fa050a0a8cceb0e4e1d9435a844d0c0e04d431487970dde3a0207ac4211a5210aa036c6b50c52197409a81a30c121dac2bd814d02a23a247368595060a03d4024802109ce155403686430d3614b433a82450b6e17d2059c4ab0171000600080b2873300041cc41e9800207a227ac00117b9058e000816281ef000407b420f8002083a1e3c001078d0c7e000831e810b000404244ed80023a62274c0010ebd0ad600082b48127000404944d580022fea14bc001052d04e600081388537000414d40f3800203ca1b6c00106d905fe000817e82e700040b942a380020a8a161c001058513160008c368983000457944bf8002268a20dc001083512f60008c30897700045c540e78002039a25cc0010cd10cc60008330896f000434144b180022762252c0011e550886000822080ff000403f43c380020f0a251c00116bd0a4e0008292893b00043434035800200d224dc001182509860008260892f00045f8448d80021ff2244c0011a9112160008c6689030004519447b800232620a0c001028111d60008d3088e700045eb447180023892235c0010dad11760008c9488ab000456d445380023a6a225c0011cc5111e0008afa854f000415340b9800202e211cc00104711116000877e888700043be41b3800206ca220c0010f4d10f600087ac887700043c1443980021e0221bc0010fb910d600087d2886300043ea442d80021f5a215c0010fa110a600087de884300043f1441d80021e7a20ac0010fd1103600087fe880f00043d0440380021ec2200c0010f990fee00087ca87f300043f743f7800220ea1f9c00110250fbe000880087d7000440a43e9800220421edc001102d0f3600088328767000441443b180021f021d7c0010fe10eb60008830874b0004415438b800220121c0c0010ff50df6000883486cf000441c4361800220321afc0010fd90d4e0008826868f00043ed433780021f9218bc0010fe90c2e000881e85ef00043f942f180021f0a176c00110350b5e000879c85a300043ec42cd80021eca157c0010f550a9600087ae853300043f5429180021ee2146c0010f8d0a2600087b684f300043cd426d80021ed2123c0010f91090600087c4847700043dd4231800220f2115c0010fed07de0008824838b00043d141bd8002201a0d0c0011015066600087be82bb00043fc41538002200a087c0010fc103b600087a881d7000440440e58002208206bc383152a066a04dc10f013503360d08882808302dc0204047885e1dda020c041007215bc066861d01ca12ac0238d4f0bc1011e06680e51b1e20645ba84ab01ae2d6444f8921002e046c020856f05c214140238a0714be109c0ab81370cb5039606b8b59144e227c4908199002e293425180ad1a3a3ba206bc89f019a24840cc80170dc23b7c58482c905be29344d88a0706a6198c32a86b9046208a440c896d018a) (ReplayFast.packedGroup 6 0xe5c1c984a9016617642ea856d00aa0d2c09e820d194a026411482cf00f61aa204cc331072e17642ea856d0b9617042548393027a02646818be900e6161c114801a841b137c53d8d0300e6083209ec4df1545046609e81dd06620e5c25485d90baa046453d413d86620e4c1cb80b30bb217542b6835509be11a41aa87090e1a04f417c4331817217642ea84df16210c9625680b38bb2175425384ab1ad602cc075c4df14f502de05b80ea863f02dc25d401b816e006a0f4c0b703d1058e05b8162844302dc1104017816e005a042c0b7010900e605b8038861b02dc274429b816e0a6a177c0b705dd0c1e05b8fa4860b02dc25f42fb816e106a174c0b709710b1e05b84a2858b02dc4c142c3816e117215ec0b708790a8e05b88ee853b02dc4cd428f816e240a146c0b714350a1605b895a84e302dc42c4259816e28da127c0b71189092e05b8944848b02dc4604239816e0df2119c0b706cd08c605b8360845702dc19b4211816e0a320fbc0b710d907b605b8a4283b702dc42641d1816e261a0e1c0b7046106c605b822a835f02dc0fb41a3816e23620c0c0b7126905f605b889082a702dc4a4414f816e2a1209dc0b71379048605b89d682330894681409b89ba3dea03ec25500fa026a070c333011901c60d18acd01c20fa4279844f00e103860d18acd0d8a1974070891b023206146bc8a508233038448d860d1c0102366378ac503ba2b1408c84d917b2081c0468c211665046626c8c8c821b06c421640f18c1a2ee206ac153010602e41b8401b99fe14e406a81d11b7e14fc22e80990276006c6508503038607e2052c0b70471024e5e88eb90be6166202dc0f11c9100762b686131d2d00362b6800d0b22003402d825500fa0484255810c801b046400680b90149003600e814f08b20cb40be8b89065202bc02d80fd041e09ec13884ab001a15b404983aa82fb0074255814f08b202bc02d811909fa13bc00682c90ada08cc1d5851902fa005c0c0888882fb0ff458781df0ae1053e00e8f4d024302e408c80a588a2009a00ec05b001a095406584fd015e0b847d4832d03b605f422e8324801b134c02d825502320cb42c4809b00fa11641248313001a149401382730172003c00e80a707a606ba04dc56d0b21016e08c812100b6134c0138c6f06062124052822280b7026c08c8121004e02dc02d8459065a02bc0a785db094e0f4c642800d031f02e454c414f8c2615b42d381190242009c48280b909b21c5a090c56d024213f4127412181ce15b4309805b0956043427780390706222c28c8aae821b15b4293821080b7026c08c832d015e0b242b6810d029e048402d84ef031e123c2e9852903da0a7446041ed82320cb40a781a79a7e02ba0c7c03501f715b436c409b8ada184c2c88029140a17747ca832d013604a4073848f023202bc164802709a6063c42480fb1111063e2b6832a813707b404d4119823201ac2b683df0b2104660c7842700d60cb422a80af05920434065811914ba3da20c7c459016e063c2cf84d303c20cb40578239034e087c4c78e8c846702bc1708255049212ac1bc8459065a15b4019847301fa0ca40ed81df0db22af42d783e7061231ba0c7c56d031e08cc1228527095626b2122c0b91666029c1834233815e0b942de80bf03db15b430981ec831f02bc2b6861304aa0b942de818f03db12ac20f418f84aa02e459980a7025505de05b89148233053c065810d023201ac2138035015e0b242b686d9091e028c0bb414f911e222408686790196109c24f811f09661c9439480bd0c9e1d020a5c56d0c263e5c11a410d8cf2032c05782c9021a247c489824104aa109c425806b05d21b1432e818f029d043630980350ada032c12a8aaf091e19e421380af05922d14483829109661c9c394865d0c9e092c421806b03da052a065c427015e0b2403e80cb021a237c73a88ec821b184c01a856d155e123c33c80af0592043421089a5014634cc7c1410d89663e1c39484310c9e028c31f8422819701f42138035015e15b411982df0db2123c11480cb12b223b421089991876276a065c0af059215b430980eb033e032c259843507f61c8c16281e70d7205cc6b68f97021d03ae16688ef1b2a231a065c0a31a960b144cd407d80fa02bc170805d006a15b436c80cb0a8a077c075874f114103ae01a856d0c2602e407e8cf31f2e383479e88fc819701742b68d4f051e032a03ec4270ada00d436c80b7091e02bc17182c9002e0214075833080bb109c01a80af059201f4171805d01a2123c19880b7002e0214075ce751a96243202ec07d015e0b84171845b084e00d4164856d0c2601742858e0b01a2353c2ba848f021a3e5c1e9824501d615b43098b33073a03f447e42458cf2091447b890112861c6c4a04245896639d43938837121e0ce448840eb8cf2028c24684b31f0e1c9c0e281bd067203aa086c03501a2123c05782e3084e0b2405c8b3308ea11ec0418f870146054a068c56d09fe084203ec50b0c2615b412c85a70aea00d4108848f046601f405782e7084e08a408680d111da108465b89db18762562068c45b084e120425987250e5202f4327824501a221043a0841c848b1ca43278725017a10a43a088e881a3109c24084b30e4e1c4c2b6861301a202fc7cb824511d5096622d8427015e0b242b6805d04b2092c7b182851cea)))) (q (q (ReplayFast.packedGroup 6 0x26e400c848504a100662af8427053e095c11b806101c631d422b89aa801f033c1d5400d801e00342708bd901723eca007c00d031e0064007800702520cac11a4019800e003c6f9800d00aa02e4009c3850255003e0038129005e00a4006800f18de004c16082228027003c014800d002600641988634803300a40068e1b07b2129c1c34013801e001c094802f0052003405c802318dd003e0078007025200a400684e100022ccc00980191e7a13741e9812308ae043200cc0011666001c094801909c200bc00684dd18120e8c0188133156900c61038bad1a0a0fb4677401389ba0512007c02f00520064196830318de0c4c269800f0026064413983d8805f02e425e8b328053001c09540198056003400380b5027200646f987790051006600680190a4a001c09c80b50051006630b84c3031a1b6c24b844b000e04e40ee80b500c6003400c81450a2a24147228375025a0efc091838d05d1006626e8635025500360678007800a00c401e802f001a0c942ec848f0dc215b405c80a50a7e001c0418235004e035416c8597029e0d4c06c8b1f14d90036018803d091e00bc00c8ba305920b84171800d01ce02e402280a50a7e0b0c6b58320808b2ccc05680a7052206647c58210801b039c041823501aa0114282854f001a06bc185815d01ca1dcc0bc8c58801b00340518041081238a200cc019007a172402b84e100d1015e2818680803300f42e480af0b7a00c405c848f005e006426986e1008a0e1423f8d6b00ed011611a8045004d006601e85c9015e16f401880b9091e00bc00c8e37163a0dd41c28235004e1b840224019803207741454019815e006414584e100f202e454c80a8808b020c08d80d50596165c0a78353131a03c201ec6170986062c6f986db006200bc05c803d0776115c0228635015215cc11a804500ae26e40854057920a10947758aef0175011626e8313001e24140098c0c807b1b6c30b84c3031a00f401880b90ae639140528321044d00f607d80310172185c6f986db005e09546b58045003600f42af84d1166612f406c8057014e0e14270834515c22d6c5db405781aa009c04189fd0d4e29e201ec5150bba0aec49c8e37017200f2022c0fb08ca37ca01ecb3313d212f2018c24909560e841d58edf0c2e03f424280f7007a15cc018403d8e860b8405940319d0e24142ee828705f6338a017c323005e0e642b98144805f00146d2832305c21d0c0a2827d114100ae1de802f1702006c0ee8057006200ac1318c5304d20054682402b877a00ac031808d065a1b8a018c063011a0ef4196802b005e2e0410282070dc607ec12e8b3318a231841298c2a805f07745ec802b00c6023419681cf0dc500ae031808d0602006c64381dd00ae03841fa802b1936324c5f28e1f040e2cf2015c063011a006c64383dd01c2077402b832d005609fc12a8063011a2c4401780311c3e2f6a017c3791e3d00ae031801b0252038200dc1dd00362ccc00282168037006c0478c20803701ec00d802b073e0a9c5e3402b97b2006c1bc834f065a3c240678255006231ba00cc6190dc20062014ca99170208d404181030bb2332a00dc0b916660d2c1a780050b6a085a003c22f07090016003800509ae0882002c02909b2136c00d8035000e1b840528dbb019e00142678eea800b00d4370825518c22f8c00281bf06f2025c14b401b899e006c0158007006a1b84017402b89ae136c00384cf04aa006c141828b04b605ac18081f08037136401a80070dc202941da853f07322ccc00d84d70a4e05cc26d82648037001c26d8573008a0a2a003c215014a001c0f981d50bae00ac6dd853f076e006c2e385d10b0d00ae26c8007007a149c0f9802b020208d201ec1f306f202e4015809906f500b60e68bf6800f133c2eb802d000e0294164851909b2020403c803d131e104c20c8a570a72342c163403d800e13640408079007a0de42448222807b02940678255000e1364040807918de084c5628031007902060ee8033117100f65ec8c7d03ae073460c402d982200d2003c0a5099e0dfc26c81dd0bae112c0fa82b304be00cc2678c6f07222f645f18309008a332a000c4dd191e1384180800701120e6c01e84d900020a9c6224001807a136400082a70ea50006044839506f200f426c83ff010209a417f86770cf6132439c802d09a6000467481191a0100061ff801705fe000433b84c903f6146c153848510f630fa016c02d19090206044839506f2131c5fe850f027a2ffc23b846d0e0a1bac1b28081094904f62698c050112131c1ca803d08a60ffc00b8bfd0a1e0bf41248ef51e7a048c0da8ab70196163c3aa867509e226ca08cc0170ad615a46c586050b16132c2a88c5b0e8e3cf429781708017002c26889fe801703f400540f3983631e40e68c7e8017029408c80f3069a002a08cc32d09b202e41aa837903be159406740b39b66391a04cc5c7090d022e08e842f0359018611b83830116388a02ac4d1066215b41cb84a9016617642ea8119013208340e384df00aa0ca420c8d110e11017e21f83f280ab0cc4254856d0232026409e84df072e02cc2ec85d500aa017c030845f0e1a1c22106c3b7027b339c193409986620e4c04c835b023215b4059813d058a3e8c0e3413d8bb20cc4254839301320e5c05985d509be0d6c2b68a7b1a12340a04cc1190662) (q (ReplayFast.packedGroup 6 0x6c019403d9bde0052013c02708c500ee266828b002900a616f82290ec606246bb8748804f0da418e836b1d060f442818ca11bd5007600b8007048a007424f81da803b006400382450352005c013824f0c721ca432781db0032001c12281a901463e1c6cf801d02f9009e0038245015e0b246b8817d05c600e200fc0a70445007611482708033001c157801f003a071400c81a6803f0a9400e81c504f2001c15789f50881006600c80ed04f2125400382ae803b110415e8007055e182c13c801901da3d1c39186b902b2007420385b905a6365c00f401d800e0abc15e82790c1600640768f470e4a02f424a815905261bb400a80350ae623ea00cc00704f20af41578019004e3aec0a38531003e071200cc5bb08820064157803504f212a400e815f054a27d40e240198b760054157803504f20af4220846b02520064152801d004e02e457e401f84520b5a00cc56104aa047c24f8129175e095408f8129175217645bc4015800e066c00c801f070600541588042802b00540fb401f802a08ac0cd8229050a007c11b80290276029c01181f6805300540fb819b003e08dc00a822b04520a14062803503d20a8c01487230e4a060c05e829d0752123c25481210906005a014c40f002d008e0d48dcb19d5007e00c80ae802b00640cd80af046e005420e82b1070600f400f8019015e08dc0cd8015083a33ac394873b0e461bd432a82b1070611340d280290a3a0b442988a0d00aa0d1c5688c0f18da03246d481e51cae18dc3978434803f006405782370336005420e8ceb0e521cec39186f50caa1c9c38982b107061134014851d088a110c011851b0c1610a413081370d1a012c11483fb0a620374506803b09e21ccc18c86eb181e03246d782cd1e2e021a00ac019015e066c00a88671b2a007c4288229151e0e0a00fc19b003202bc00a8867188e1c9c3898d95004608dc03582b10706007c34683150452006405788670046018c01a830d07e2077c097401f8452255200ac023003202bc11b80290a3a066c2058049188e365439187290dea193c39d801500d60ac40328383129e015402b8e491b8a3d6406d8ecd040e0c6c208801f17ce138427540578452254202ac229003200d4186831d044a04bc1b584710e5900566ca81a9046e214400a886300e6275442f40159b2a214462387290c9e3d6473a8014809300640578864804700640578865003202bc11b8029033600d4011841d056233ac07a83830e461954024805700aa07940ff897503ba2b3a02bc023003202bc11b819b083a33ac393865d034a3a142144049803202bc11b819b083a33ac391865505620e0c07a802900922b3c0ff846300ab08a41fd81870541012600d81d908cd008e00c80af046e00a40cd80351b2a041404e8209009239d4567838303ba006c0f080230161012604e82090e12077427081df03ae2b3c64f8ca71802307a022c01b15ca36ec29f8345072e31bc599872d18022ed46114043815e08da014c0351919008e0cd82370d5a13cc0834019833600a4305802300320bd4164803505be011402a8049086a055c02182d106d2101408b8f970952015c187816109ba050c04e8cbd086d010e00c82df009210d401480230336126c0214057833600d40188237087e10da024c055003200a401182e70592066c01a8d4b0942127c0a582370092113444440498092066c01182c90052352c24f8d950221015600c82df033600a430580230592015c1648435021e055c2dc8f470e461ae46cb803c808b006416f802900460b240cd80550452011202bcd4b093e252a022c057008a0d1a02bc60b00ae028c6a580c71b8a125432589970306255a02bc435021e0fec7a380c903061c8a02ac01905be008c17a803500aa027405180ad02fe0d1c21a8f97095201241fd8b0106ba36aa02ac01905be00a40cd8023033e0bd4164803500aa0d1c21a852f02ae3aec1688031046e01241fd80c91b52060c0f3869d0e46198c348820b0d7633ac207816f08de0ab202ac19b0052008c1648d4b093e0154394864f1b8a270202ac19b00460b240148d4b094200d424f814b046e16ec00c82f5091e177426882df188e109c2248229063e011402d8315005613741ab4045932630ec4a840298046066c00c822900520a12017c369080a12a41878161027e0f5a014c22b018a07a40cf8d9f0c960b7c0c1829c80470a8c166801905920b7c46e8023005223aa011c01905be2374022802f02e63614011404984520062022c19b03520b3201ec22907f500be00c82f5006a00bc018c56d1f2d00be00c819b005e08a405b402f846e066c21f88e68053056c011c229118d0066164819b0706183c6a686c90c4e19441728d710032008c0dc8f47021e29fc4e1402383360e0c6b8848f1a9a1b2437e8d5306ba008c24f843701460c12011c2cd0546350c47240198592066c1c18d71091e3534364862705ca00646aa80be8033066c1c1860f03723d1c24f89c8802b08a41c1400f80562b12006c3cb009201ba003c00d049212ac00283ab0742023c007899d03123b7c003831105ca03dc61084d1002a0afc0fc8094801f001c1a1800d0956001c00780cf0a29003e00684ab001e135c6d9400f800e003412484ab015e003c7a68edf18aa11ac1838129133a06340c580e70a4e137c1d08da50bc636d404783770782) (ReplayFast.packedGroup 6 0xec58f80111265007e01a8bea8023011c00784270c1a00ec6ba818504862c7c75886c30d26046c0248a86801f011c21380510356011c007801f01a9003e029804700a219e405280110426109c0028025013a028c007890b122e0b241048055008a024a012c053008e014405280111a12182c2138025030a242c2f58a3480ab36ec1a283aa80a7011c21380510c1619e427a8f5b041200ea028c05103da181c02380a50022109c231807304b213d40518176808f02940088047046608c402982b10385014e119860f084e116c00b823900ba04744e24047814a004402381a100a6116c04283cd0116032a029c047034210e421d80a500220cb4213803507ee3ac436286cb0d6a118c150831700da3772023c04700a3109c54740478522182c213803500a20e2c08d8b610e4e19740238b0705420a62023c679008e06f2028c42705b239d2027c60b003239d427a888680930294008801b006a2e7c0aa81e506b207e201dc00f0076028c00c403b801e00ec003884a8077003c2138e751085003e00784e100760292007c00700921304024800f0146109c73a890c8093001c00780a70146020c050809f08aa02740528011084e00140278049151e05dc4858c470c1614bc6ae8f5b0df61c9c39182eb0a360d7438986f51c920e9c2728789065a123c254891100a2102c22d823d122e04c408986de80a31e2c3c4842708c6243c2c48137079213e2024c00f0146001c02780491265013e0528011003600d45cf815503c50126003800f0146244c12580a50022006c01a8dcf17f1003e0528011001e010e00d8056801f02740528011065a084c002803506920d340078a9917aa03cc103893f1a59010610e803f04f6034c0f5403d800a3eea01dc1df0022084c01d40338066004410981df000200ee0078005006a31bc6468c19032e322a019c1df03ba08fc008c03303be0774008803d158a321c19e8341055100ce0088c87007600cc01e8005006a078c031808d06762cb201dc03309a60784008803d000a2fb414a8cc2806700ec01984d1008203f472382b30095010601984d3006623cc0f08011007a0cbc2398326806700cc008803d158600f4019836d00b500ee01d81dd0066013a01dc03d002200ec56184dd0076004401e8009000a31940e98205149207745628c870682322a01dc00503be2c440ef804109a2111c01d4041800a2d0a01ec229009200f402082090012001c0b38e75087e1352020c03d000e010428e80090b120144021848f095219e456686c90cd618cc33c8a631616351c48f405180ea3ec2021c03d000e00240208605008601440668cb30a9a01c444b405180120f6c02f8a8e808700f4003853f1aae010c1ed83eb0bde08ea021c041000e19e456686c90ca20024302804314c62c2c48f81591b92126452a40438a3a06ac1588f5d19fa2ccc0618d390d1231ba01ec007008214741f780d5144a00f429f8d571446241c0a084951666352c1cb80f70f2900f60038a25001216244c4800700820fbc50f8a25018e05040b24011800e37fc004c0070022010c0028035001200f402881e3006613741408b2c80a300f400484270b22015201ec50100a9002602a8501001100de00286568013002403e80548013004400480a500c2015401a803d03c600cc2258037043e0aec028804b0b42321a028c009182e018201ec011006a04e40f140379172004627081df00c9002603080550086187c1798009006e00445d384df007e077c0748eeb17ea07aa008c011001203f445c4011806e002403082f300aa187c0218035007a134400885ad03c6328c19a401184fe16741f1871f002207aa01ec037000a138c01b806105e6015430f804303c200f42cf83e31e2a05ec746403d80aa187c7ca8f19006e010c11487e700b100de02a861f000e134c04d4009807a138401e806105e601540048037009608b4159809109a6213a01bc037006a09aa004c037007a015401a826b11720004004403780c20bcc02a803d0086001401a81dd03c200dc276807f0066112c0fe805300a21dd411482b902120494025403d80aa15b401e406984022cca01ec06903be01540038035007a0a842308dc2807b0184025803d05ba0bcc03581931e9501ae030804b00aa01a401e816d02c6167c30f82f3056e00145e48485114100f603481df007901a603082f300aa010c0748e7f00ca012c0848f9f1dd5019602181dd00f10186057805480b700144fb886f11420cfc1a08c6f00022dc202ac007168d013e0028b108087001c02a856d00b607840ee8055000a1644021804f041e012c01d807d182e2282027c05b00aa07842c8804303ba08a400280af00fa013c450405b80aa016c0ef856d04cd013e00a800511f60a6c027825e80b7015c280805480af00d40f1405594ce0bb40d480410c16015c02a8a5a80af34ac6db896f045218cc514405594ce127c4914049800a323201ac007006a015410d80a505be2d3a01ac04903ae00d45884055806a0192024c0b900c201a402d80570092176402a4069800a029410d806583ae2f1a030c061005238ec03081d70dc200d45a14061800a029410d81d71685016e26e805783ae015c07e803a80af001c0eb8057014a00d410d8bc680af075c07e804b05e612147a8405587421b6c01a404b850e048c00a404983ae00145da8bc68087))) (q (q (ReplayFast.packedGroup 5 0x64120845b084e005c1e3824b128e08a446b801b09de031430285310eda020c01c89330046028404f86a51c921e4449d840b0d6602ac34f823d0cba044c098814c804709041258d9f1b0a192c48086551b3600a200cc42708b6115c001801700360cb400c802702a6084401184ef0072020c7b682290345008e22d815304220c74205803500360cb421380230072020c05c80a71eda2d5c7668b188047084422d8153000a055403981a303be05d40114027884e0cb422d84570006005c00c83c70036182c01783b1048e08a4201838f0106009c1788491093a1c9c3b2803909de32d4736826c80730c746f5402f884e0cb422d84570006005c00c80731b2a0c74205832d005e001401a8c231d9a337a017cd950222311c3918719063a1474041802f044a235401484911196359c2cd835d078a3a0a00cc3c70452006475c87230caa1bd401c88d11b2a066201cc0451b2a00e446d40458806303c6d481e500520a2201cc40b006a36547248ecd0d6e0a8446440198346054c0c082111dce1c8c32a8c0f1b520794014828e802f08a4022400388ae116c213801710fe000c114801910ad00a6002802911f60b7c0754019803a230c302801901460a4c61d8d9f1b46220432580df00520b7c32a86b303ca137c4f840038032028c00e8d950c16127c0b281690ee2030c0608003022a0cb411487850f0e168a00bc04708ae0a4c22d80350036109c11482a1009a014c00b8057023600e43058b610e4e1c8c392865d0caa02f402a8c710092005201cc03900930b74002803500a1005e213845b08ae0a4c0238229006a0a8402680530c0e005c08d849f0c721c9c39187250cba195405e8b0700aa01240d84055893e00d4150822900aa01242004055884e365401a82a108ae0a4c1c7835f005201541fc8f5b00d2303a02ac49f006a0a8422b829308b6009c18e82f7044a056437681490029005e01a82a1002e04446ca83af056a0b740a8404d88ae0a4c22d840b084e0b4c0ab80550c0e19b467c80170222013411a8d95075e0e9409a819d004e0eca02ac0570236127c02a4057802e04446ca83ac80ab055c1698e3f0cc602f435c8725096a17a43058d9703a1014e02a811b00a6258c1468d950819015600b81111b2a0e02029c607093e18e4393865d160e1054024c0a302d1011e22b8047009101462de88fb0ec601441354049898208a40cd82e3000a01241698a11005216f406f8763162201460c482768093044459780291bf22784508404788ae046c5c0819b1c6e0b8c07e80050e5a2c4426f8194808b20fc0ed80191b2a212a012c0470031004675886c30d2600ec0248047001e) (ReplayFast.packedGroup 4 0x1b6403e848f01ad000e0038001014a109c00682c900760054170801f0006003c027801c800700d400080a50026137c006800705920054137803b03be00cc109800500360cb45628b39162e2cec5948003167a06dc1e5806709ce146c2aa81cb00221e643984015800200ec07380a50026077c01981bb00360cb42138015007a079410586950d321a5c32e86270cd61b1c00b82ef000639ec4894017804a109c0078c4700390036003800d0382005416a82db0406003c4214013807e0004052803304ea004c0008005000e06cc0938efd0ed20244396401384ea00fc052827b01fe001c17280411a41003601d80a500662cba001c035158a2ce458b80a5042600340108b808003000c01184af08c6006400180050c32009c00b81ef015e0b8c06881290002004c1a684e101de09340254013815e0b8c09481ef0c32001447e83d3006211e400940018252001400080b9090a00c41ea88fc804f008c25780030ada118a00bc023095e005a011c007002e142c03e819a80330b7c057401788c6000e213845b08ae000c00b80191276251c01180270452235a013c24b0c0a1e4c12083c7006a14c406282a111ee04d42bd887906c60f3c0e487370a863bec07c82ab0a1a156c33940238006115c00c822911ae008c0f281e700522402011c4570006)) (q (ReplayFast.packedGroup 2 0xac0018001000a077c11f4005800600d428181e2800700242c48b468003000c00080a50426006c0068349069a36ec005800f0022004c002803518de2ccc103802d0431004e00d8001000600341a4800b006d004600280a5042600d40798656801f0014586400d8086000e26f800103be001421380070006) (ReplayFast.packedGroup 0 0x70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22619 : (runProg 6 (evenMask 217) (s22619,get4 s22619 0) p22619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h76 h78 h84 h86 h88 h92 h104 h106 h114 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have good : Claims4 f s22619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4849,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1086 22),(R Z5665 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2156,(R (R Z7273 u40 40) u104 104),Z2156,Z2156⟩,(R u127 Z3257 127)⟩,⟨⟨Z194,(R Z4998 u76 76),Z194,Z194⟩,⟨(R Z1335 u92 92),Z5811,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2330,(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),Z2330,Z2330⟩,Z3498⟩,⟨⟨(R u65 Z440 65),(R Z5134 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1712,Z6902,Z1712,Z1712⟩,⟨(R u114 (R u84 Z2688 84) 114),(R (R Z7830 u40 40) u104 104),(R u114 (R u84 Z2688 84) 114),(R u114 (R u84 Z2688 84) 114)⟩,Z3697⟩,⟨⟨(R u15 Z731 15),(R Z5492 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1932,(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),Z1932,Z1932⟩,(R u127 Z3050 127),Z4033⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4871,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1161 88),(R Z5710 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2238 u111 111),(R (R Z7380 u40 40) u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u22 Z259 22),(R Z5019 u76 76),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5869,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2363,Z7694,Z2363,Z2363⟩,Z3540⟩,⟨⟨Z483,(R Z5154 u78 78),Z483,Z483⟩,⟨Z1800,Z6937,Z1800,Z1800⟩,(R u126 (R u114 Z2790 114) 126),Z3756⟩,⟨⟨(R u15 Z763 15),Z5533,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1971 u104 104),(R (R Z7138 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3109,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4907 u76 76) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1242,Z5748,Z1242,Z1242⟩,⟨Z2255,(R (R Z7468 u40 40) u104 104),Z2255,Z2255⟩,Z3341⟩,⟨⟨(R u15 Z302 15),(R Z5051 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1495 u95 95),Z6788,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2503 u111 111),(R (R Z7751 u40 40) u104 104),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3614⟩,⟨⟨(R u79 Z556 79),(R Z5179 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1838,(R (R Z6985 u40 40) u104 104),Z1838,Z1838⟩,Z2870,Z3799⟩,⟨⟨(R u114 (R u84 Z905 84) 114),(R Z5559 u106 106),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R (R Z2028 u104 104) u111 111),Z7192,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u126 Z3209 126),(R (R Z4761 u78 78) u106 106)⟩⟩,⟨⟨⟨Z139,(R Z4970 u76 76),Z139,Z139⟩,⟨Z1298,Z5777,Z1298,Z1298⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3445⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5105 u78 78),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u126 Z1533 126),(R (R Z6865 u40 40) u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u114 (R u113 Z2577 113) 114),(R (R Z7781 u40 40) u104 104),(R u114 (R u113 Z2577 113) 114),(R u114 (R u113 Z2577 113) 114)⟩,Z3649⟩,⟨⟨(R u79 Z657 79),(R Z5447 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1892,(R (R Z7018 u40 40) u104 104),Z1892,Z1892⟩,Z2981,Z3858⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z5594,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2140,(R (R Z7235 u28 28) u92 92),Z2140,Z2140⟩,(R u126 Z3226 126),Z4821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1096 22),(R Z5673 u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2162,(R (R Z7277 u40 40) u104 104),Z2162,Z2162⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z221 65),(R (R Z5005 u76 76) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1339,(R Z5820 u106 106),Z1339,Z1339⟩,⟨(R Z2344 u111 111),(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3517⟩,⟨⟨(R u65 Z449 65),(R Z5139 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1737 u50 50),Z6907,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u84 Z2692 84),Z7836,(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3706⟩,⟨⟨(R u79 Z742 79),Z5510,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1942,(R (R Z7116 u28 28) u92 92),Z1942,Z1942⟩,Z3071,(R Z4145 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4876 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5715,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2243,(R (R Z7424 u28 28) u92 92),Z2243,Z2243⟩,Z3319⟩,⟨⟨(R u22 Z264 22),(R Z5024 u76 76),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1465,Z6722,Z1465,Z1465⟩,⟨(R u126 Z2382 126),(R (R Z7716 u40 40) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3555⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z5159 u78 78),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z6959 u28 28) u92 92),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z2806,Z3761⟩,⟨⟨(R u15 Z767 15),Z5540,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1975,(R (R Z7154 u40 40) u104 104),Z1975,Z1975⟩,(R Z3120 u92 92),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4914 u76 76) u78 78) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1264,Z5756,Z1264,Z1264⟩,⟨Z2259,(R (R Z7472 u40 40) u104 104),Z2259,Z2259⟩,Z3359⟩,⟨⟨(R u15 Z320 15),(R Z5089 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1500,(R (R Z6826 u28 28) u92 92),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z7755,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3618⟩,⟨⟨(R Z586 u28 28),(R Z5190 u78 78),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1852,Z6992,Z1852,Z1852⟩,(R (R Z2883 u24 24) u40 40),Z3827⟩,⟨⟨Z935,(R Z5567 u106 106),Z935,Z935⟩,⟨Z2095,Z7199,Z2095,Z2095⟩,(R u126 Z3213 126),(R Z4766 u78 78)⟩⟩,⟨⟨⟨Z154,(R Z4974 u76 76),Z154,Z154⟩,⟨Z1308,Z5786,Z1308,Z1308⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7641 u28 28) u92 92),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3455⟩,⟨⟨Z390,(R Z5109 u78 78),Z390,Z390⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),Z6875,(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2607 49),(R (R Z7801 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3663⟩,⟨⟨(R Z669 u78 78),Z5464,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1899,Z7024,Z1899,Z1899⟩,(R (R Z2990 u50 50) u62 62),Z3863⟩,⟨⟨(R u22 Z1027 22),Z5611,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2144,Z7243,Z2144,Z2144⟩,(R u63 Z3232 63),Z4826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5689 u106 106),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z2215 u47 47),Z7285,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3290 u62 62)⟩,⟨⟨(R u65 Z232 65),(R Z5009 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5843 u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2349,(R (R Z7674 u28 28) u92 92),Z2349,Z2349⟩,Z3527⟩,⟨⟨Z460,(R Z5143 u78 78),Z460,Z460⟩,⟨(R u114 Z1757 114),Z6912,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u49 Z2707 49),Z7852,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3718⟩,⟨⟨(R u79 Z748 79),Z5522,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1947 u40 40),Z7123,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3083,(R Z4173 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4887 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5722,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2247,(R (R Z7432 u28 28) u92 92),Z2247,Z2247⟩,Z3323⟩,⟨⟨Z286,(R (R Z5036 u76 76) u106 106),Z286,Z286⟩,⟨(R Z1471 u31 31),Z6729,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2475 u40 40) u47 47),Z7730,(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,Z3569⟩,⟨⟨(R u15 Z513 15),(R Z5163 u78 78),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1821,(R (R Z6972 u28 28) u92 92),Z1821,Z1821⟩,(R u63 Z2815 63),Z3765⟩,⟨⟨(R u79 Z794 79),Z5548,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2001 u40 40) u47 47),Z7158,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z3124,(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4952 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1286 u81 81) u121 121),(R Z5761 u106 106),(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩,⟨Z2264,(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),Z2264,Z2264⟩,Z3397⟩,⟨⟨(R u79 Z341 79),(R Z5094 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1506,Z6836,Z1506,Z1506⟩,⟨(R u114 (R u113 Z2569 113) 114),Z7761,(R u114 (R u113 Z2569 113) 114),(R u114 (R u113 Z2569 113) 114)⟩,Z3633⟩,⟨⟨(R Z590 u28 28),Z5423,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1865 u104 104),Z6999,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u49 Z2917 49),Z3831⟩,⟨⟨(R u84 Z948 84),Z5573,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2122,Z7224,Z2122,Z2122⟩,(R u126 Z3218 126),Z4813⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4980 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1320,(R Z5797 u106 106),Z1320,Z1320⟩,⟨Z2315,(R (R Z7646 u28 28) u92 92),Z2315,Z2315⟩,Z3464⟩,⟨⟨(R Z401 u104 104),(R Z5113 u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R Z6889 u28 28) u92 92),(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨Z2652,(R (R Z7822 u40 40) u104 104),Z2652,Z2652⟩,Z3675⟩,⟨⟨Z693,(R Z5474 u106 106),Z693,Z693⟩,⟨(R Z1919 u97 97),Z7034,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u114 Z3006 114),Z3875⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z5622,(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨Z2148,Z7253,Z2148,Z2148⟩,(R u63 Z3238 63),(R Z4831 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4865,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5703,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2223,(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),Z2223,Z2223⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5014 u76 76) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1383,(R Z5848 u106 106),Z1383,Z1383⟩,⟨Z2355,(R (R Z7685 u28 28) u92 92),Z2355,Z2355⟩,Z3533⟩,⟨⟨Z471,(R Z5148 u78 78),Z471,Z471⟩,⟨Z1788,Z6929,Z1788,Z1788⟩,Z2753,Z3733⟩,⟨⟨(R u15 Z759 15),Z5528,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1960,Z7131,Z1960,Z1960⟩,(R Z3096 u28 28),Z4539⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4898,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5734 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2251,(R (R Z7446 u40 40) u104 104),Z2251,Z2251⟩,Z3328⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5040 u76 76) u106 106),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1481,(R (R Z6757 u40 40) u104 104),Z1481,Z1481⟩,⟨(R (R Z2479 u40 40) u47 47),Z7745,(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,Z3589⟩,⟨⟨(R u15 Z531 15),(R (R Z5173 u78 78) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1828,(R (R Z6979 u28 28) u92 92),Z1828,Z1828⟩,(R u127 Z2852 127),Z3773⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5554,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,Z7169,Z2022,Z2022⟩,(R u63 Z3140 63),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4963 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1294,(R Z5771 u106 106),Z1294,Z1294⟩,⟨Z2274,(R (R Z7615 u40 40) u104 104),Z2274,Z2274⟩,Z3420⟩,⟨⟨(R Z374 u24 24),(R Z5099 u78 78),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u22 Z1514 22),(R (R Z6849 u40 40) u104 104),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u114 (R u113 Z2573 113) 114),(R (R Z7777 u40 40) u104 104),(R u114 (R u113 Z2573 113) 114),(R u114 (R u113 Z2573 113) 114)⟩,Z3642⟩,⟨⟨(R u15 Z622 15),Z5427,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1869 u104 104),Z7007,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u49 Z2929 49),Z3847⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z5579,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R (R Z2134 u97 97) u106 106) u121 121),(R (R (R (R Z7231 u28 28) u40 40) u92 92) u104 104),(R (R (R Z2134 u97 97) u106 106) u121 121),(R (R (R Z2134 u97 97) u106 106) u121 121)⟩,(R u126 Z3222 126),Z4817⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4988 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1324,Z5802,Z1324,Z1324⟩,⟨Z2326,(R (R Z7650 u28 28) u92 92),Z2326,Z2326⟩,Z3489⟩,⟨⟨(R u1 Z423 1),(R Z5124 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6897,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2671 u20 20) u50 50),(R (R Z7826 u40 40) u104 104),(R (R Z2671 u20 20) u50 50),(R (R Z2671 u20 20) u50 50)⟩,Z3683⟩,⟨⟨Z697,(R Z5488 u106 106),Z697,Z697⟩,⟨Z1924,(R (R Z7075 u40 40) u104 104),Z1924,Z1924⟩,(R u63 Z3024 63),Z3886⟩,⟨⟨(R u22 Z1082 22),Z5659,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2152,Z7262,Z2152,Z2152⟩,(R u127 Z3249 127),Z4840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4850,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1093 22),Z5667,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2158,(R (R Z7274 u40 40) u104 104),Z2158,Z2158⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u1 Z201 1),(R Z5002 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1336 u92 92),Z5812,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2339,(R (R Z7663 u28 28) u92 92),Z2339,Z2339⟩,Z3500⟩,⟨⟨(R u65 Z441 65),(R Z5135 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1723,Z6904,Z1723,Z1723⟩,⟨(R u114 (R u84 Z2689 84) 114),(R (R Z7831 u40 40) u104 104),(R u114 (R u84 Z2689 84) 114),(R u114 (R u84 Z2689 84) 114)⟩,Z3699⟩,⟨⟨(R u15 Z732 15),Z5503,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1933,(R (R Z7112 u28 28) u92 92),Z1933,Z1933⟩,(R u127 Z3051 127),Z4035⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4872,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1162 88),Z5712,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2240 u111 111),(R (R Z7381 u40 40) u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u22 Z261 22),(R Z5021 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1393 u95 95),Z6713,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2366,Z7696,Z2366,Z2366⟩,Z3542⟩,⟨⟨Z484,(R Z5155 u78 78),Z484,Z484⟩,⟨Z1809,(R (R Z6939 u40 40) u104 104),Z1809,Z1809⟩,(R u114 Z2791 114),Z3758⟩,⟨⟨(R u15 Z764 15),(R Z5535 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1972 u104 104),(R (R Z7145 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3114,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4910 u76 76) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1259,Z5750,Z1259,Z1259⟩,⟨Z2256,(R (R Z7469 u40 40) u104 104),Z2256,Z2256⟩,Z3351⟩,⟨⟨(R u15 Z305 15),(R Z5052 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1496 u95 95),(R (R Z6819 u28 28) u92 92),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z7752 u40 40) u104 104),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3615⟩,⟨⟨(R u79 Z557 79),(R Z5183 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1843 u40 40),Z6987,(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R Z2880 u40 40),Z3810⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z5561,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z2029 u111 111),Z7193,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u126 Z3210 126),(R Z4763 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4971 u76 76),Z141,Z141⟩,⟨Z1305,Z5779,Z1305,Z1305⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7637 u28 28) u92 92),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3451⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5106 u78 78),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u126 Z1539 126),(R (R Z6866 u40 40) u104 104),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u114 Z2593 114),Z7788,(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3651⟩,⟨⟨(R u79 Z658 79),Z5452,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1894,(R (R Z7019 u40 40) u104 104),Z1894,Z1894⟩,(R (R Z2986 u50 50) u62 62),Z3859⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z5599,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2141,(R (R Z7236 u28 28) u92 92),Z2141,Z2141⟩,(R u126 Z3227 126),Z4822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4855,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u22 Z1097 22) u24 24),Z5676,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2189,Z7279,Z2189,Z2189⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z225 65),(R Z5006 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1340 u92 92),(R Z5839 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2345 u111 111),(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3519⟩,⟨⟨(R u65 Z450 65),(R Z5140 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u114 Z1750 114),Z6908,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u84 Z2693 84),Z7839,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3708⟩,⟨⟨(R u79 Z743 79),(R Z5514 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1943,(R (R Z7117 u28 28) u92 92),Z1943,Z1943⟩,Z3073,(R Z4147 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4884 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5717,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2244,(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),Z2244,Z2244⟩,Z3320⟩,⟨⟨(R u22 Z266 22),(R Z5025 u76 76),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1466,Z6723,Z1466,Z1466⟩,⟨(R u126 Z2388 126),(R (R Z7717 u40 40) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3559⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5160 u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z6964 u40 40) u104 104),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u63 Z2808 63),Z3762⟩,⟨⟨(R u15 Z768 15),(R Z5544 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1976 u104 104),(R (R Z7155 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z3121 u92 92),(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4917 u76 76) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1273,Z5757,Z1273,Z1273⟩,⟨Z2260,Z7481,Z2260,Z2260⟩,Z3392⟩,⟨⟨(R u79 Z328 79),(R Z5090 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1502 22),(R (R Z6827 u28 28) u92 92),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2518 49),Z7758,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3619⟩,⟨⟨Z587,Z5420,Z587,Z587⟩,⟨Z1853,(R (R Z6994 u40 40) u104 104),Z1853,Z1853⟩,(R (R Z2884 u24 24) u40 40),Z3828⟩,⟨⟨(R Z938 u20 20),(R Z5568 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2107,Z7200,Z2107,Z2107⟩,(R u126 Z3215 126),Z4799⟩⟩,⟨⟨⟨Z159,(R Z4975 u76 76),Z159,Z159⟩,⟨(R Z1311 u28 28),(R Z5789 u106 106),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2295,(R (R Z7642 u28 28) u92 92),Z2295,Z2295⟩,Z3456⟩,⟨⟨(R u88 Z391 88),(R Z5110 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),Z6876,(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2609 49),Z7815,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3665⟩,⟨⟨Z676,(R Z5466 u106 106),Z676,Z676⟩,⟨Z1901,Z7026,Z1901,Z1901⟩,(R (R Z2991 u50 50) u62 62),Z3864⟩,⟨⟨(R u22 Z1032 22),Z5614,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2145,Z7245,Z2145,Z2145⟩,(R u63 Z3233 63),Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4861 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z5690 u106 106),Z1129,Z1129⟩,⟨Z2217,Z7289,Z2217,Z2217⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u65 Z233 65),(R Z5010 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5844 u106 106),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2350,(R (R Z7677 u28 28) u92 92),Z2350,Z2350⟩,Z3528⟩,⟨⟨Z463,(R Z5144 u78 78),Z463,Z463⟩,⟨(R (R Z1760 u97 97) u106 106),Z6914,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u49 Z2713 49),Z3719⟩,⟨⟨(R u79 Z751 79),Z5524,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1955,Z7127,Z1955,Z1955⟩,Z3085,(R Z4175 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4890,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5723,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2248,(R (R Z7433 u28 28) u92 92),Z2248,Z2248⟩,Z3324⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5037 u76 76) u106 106),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1478,Z6731,Z1478,Z1478⟩,⟨(R (R Z2476 u40 40) u47 47),(R (R Z7734 u40 40) u104 104),(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,Z3572⟩,⟨⟨(R u15 Z517 15),(R Z5168 u78 78),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1822,(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),Z1822,Z1822⟩,(R u63 Z2826 63),Z3767⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z5549,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R (R Z2002 u40 40) u47 47),Z7159,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u63 Z3136 63),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4957 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z5768 u106 106),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2266,(R (R Z7576 u28 28) u92 92),Z2266,Z2266⟩,Z3399⟩,⟨⟨(R u79 Z344 79),(R (R Z5095 u78 78) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u22 Z1508 22),Z6839,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u114 (R u113 Z2570 113) 114),Z7762,(R u114 (R u113 Z2570 113) 114),(R u114 (R u113 Z2570 113) 114)⟩,Z3637⟩,⟨⟨(R Z591 u28 28),(R Z5424 u106 106),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R Z1866 u104 104),Z7000,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u49 Z2920 49),Z3832⟩,⟨⟨(R u84 Z951 84),Z5575,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R Z7227 u28 28) u92 92),(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R (R Z2130 u97 97) u106 106) u121 121)⟩,(R u126 Z3219 126),Z4814⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4981 u76 76),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1321,(R Z5798 u106 106),Z1321,Z1321⟩,⟨(R Z2318 u47 47),(R (R Z7647 u28 28) u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3465⟩,⟨⟨Z406,(R Z5117 u78 78),Z406,Z406⟩,⟨(R u88 Z1646 88),Z6891,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2664,(R (R Z7823 u40 40) u104 104),Z2664,Z2664⟩,Z3677⟩,⟨⟨Z694,Z5477,Z694,Z694⟩,⟨(R (R Z1920 u97 97) u117 117),Z7035,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u126 (R u114 Z3009 114) 126),Z3880⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z5635 u106 106),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨Z2149,Z7255,Z2149,Z2149⟩,(R u63 Z3241 63),Z4833⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4866,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 Z1156 88),Z5705,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2224,(R (R Z7341 u28 28) u92 92),Z2224,Z2224⟩,(R u127 Z3295 127)⟩,⟨⟨Z244,(R Z5015 u76 76),Z244,Z244⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5850 u106 106),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2357,(R (R Z7687 u28 28) u92 92),Z2357,Z2357⟩,Z3536⟩,⟨⟨Z472,(R Z5149 u78 78),Z472,Z472⟩,⟨Z1789,(R (R Z6934 u28 28) u92 92),Z1789,Z1789⟩,(R u22 Z2757 22),Z3735⟩,⟨⟨(R u15 Z760 15),Z5529,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1968,Z7132,Z1968,Z1968⟩,(R Z3097 u28 28),(R (R Z4733 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4899,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,(R Z5735 u106 106),Z1235,Z1235⟩,⟨Z2252,Z7451,Z2252,Z2252⟩,Z3331⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5043 u76 76),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1482,Z6759,Z1482,Z1482⟩,⟨Z2493,(R (R Z7748 u40 40) u104 104),Z2493,Z2493⟩,Z3591⟩,⟨⟨(R u79 Z550 79),(R (R Z5174 u78 78) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1832,(R (R Z6980 u28 28) u92 92),Z1832,Z1832⟩,(R (R Z2855 u115 115) u117 117),Z3774⟩,⟨⟨Z864,Z5555,Z864,Z864⟩,⟨(R (R Z2024 u104 104) u111 111),Z7179,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u127 (R u126 Z3153 126) 127),(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4964 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1295,(R Z5772 u106 106),Z1295,Z1295⟩,⟨Z2276,(R (R Z7616 u40 40) u104 104),Z2276,Z2276⟩,Z3433⟩,⟨⟨(R Z375 u40 40),(R Z5100 u78 78),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u22 Z1517 22),Z6851,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u114 (R u113 Z2574 113) 114),(R (R Z7778 u40 40) u104 104),(R u114 (R u113 Z2574 113) 114),(R u114 (R u113 Z2574 113) 114)⟩,Z3644⟩,⟨⟨(R u15 Z634 15),Z5428,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1870 u104 104),(R (R Z7009 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u49 Z2930 49),Z3848⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z5581,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2137,(R (R Z7232 u28 28) u92 92),Z2137,Z2137⟩,(R u126 Z3223 126),Z4818⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4991 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1331,Z5803,Z1331,Z1331⟩,⟨Z2327,(R (R Z7651 u28 28) u92 92),Z2327,Z2327⟩,Z3493⟩,⟨⟨(R u1 Z426 1),(R Z5127 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6898,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u114 Z2684 114),(R (R Z7827 u40 40) u104 104),(R u114 Z2684 114),(R u114 Z2684 114)⟩,Z3684⟩,⟨⟨(R u15 Z726 15),(R Z5489 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1929,(R (R Z7100 u40 40) u104 104),Z1929,Z1929⟩,(R u63 Z3025 63),Z3887⟩,⟨⟨(R u22 Z1083 22),Z5660,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2153,Z7263,Z2153,Z2153⟩,(R u127 Z3250 127),(R Z4842 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4852 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1094 22),Z5668,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2160,(R (R Z7275 u40 40) u104 104),Z2160,Z2160⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z206 1),(R Z5003 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1337 u92 92),Z5814,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2340,(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),Z2340,Z2340⟩,Z3505⟩,⟨⟨(R u65 Z446 65),(R Z5136 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1735 u50 50),(R (R Z6905 u28 28) u92 92),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2690,(R (R Z7832 u40 40) u104 104),Z2690,Z2690⟩,Z3701⟩,⟨⟨(R u15 Z735 15),Z5504,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1934,(R (R Z7113 u28 28) u92 92),Z1934,Z1934⟩,(R u127 Z3063 127),(R Z4061 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1171,Z5713,Z1171,Z1171⟩,⟨(R Z2241 u111 111),(R (R Z7416 u40 40) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3317⟩,⟨⟨Z262,(R (R Z5022 u76 76) u106 106),Z262,Z262⟩,⟨Z1447,Z6714,Z1447,Z1447⟩,⟨(R Z2369 u62 62),(R (R Z7713 u40 40) u104 104),(R Z2369 u62 62),(R Z2369 u62 62)⟩,Z3543⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5157 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6943,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u126 Z2793 126),Z3759⟩,⟨⟨(R u15 Z765 15),Z5538,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1973 u104 104),(R (R Z7152 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3118,(R Z4742 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4911 u76 76) u78 78),Z87,Z87⟩,⟨Z1260,(R Z5754 u106 106),Z1260,Z1260⟩,⟨Z2257,(R (R Z7470 u40 40) u104 104),Z2257,Z2257⟩,Z3352⟩,⟨⟨(R u15 Z308 15),(R Z5054 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1497 u95 95),(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2505 u104 104) u111 111),(R (R Z7753 u40 40) u104 104),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,Z3616⟩,⟨⟨(R Z562 u76 76),(R Z5187 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1846,Z6989,Z1846,Z1846⟩,(R Z2881 u24 24),Z3823⟩,⟨⟨Z917,Z5564,Z917,Z917⟩,⟨Z2083,(R (R Z7195 u40 40) u104 104),Z2083,Z2083⟩,(R u126 Z3211 126),(R Z4764 u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z4972 u76 76) u106 106),Z146,Z146⟩,⟨Z1306,Z5783,Z1306,Z1306⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7638 u28 28) u92 92),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3452⟩,⟨⟨(R u88 Z382 88),(R Z5107 u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z6867 u40 40) u104 104),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u49 Z2597 49),Z7789,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3656⟩,⟨⟨(R u79 Z659 79),(R Z5457 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1896,(R (R Z7020 u40 40) u104 104),Z1896,Z1896⟩,(R (R Z2987 u50 50) u62 62),Z3860⟩,⟨⟨Z1023,Z5604,Z1023,Z1023⟩,⟨Z2142,(R (R Z7237 u28 28) u92 92),Z2142,Z2142⟩,(R u126 Z3228 126),Z4823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4856,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u22 Z1098 22) u24 24),Z5678,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2212 u47 47),Z7282,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z226 65),(R Z5007 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R Z5840 u106 106),Z1341,Z1341⟩,⟨(R Z2347 u111 111),(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3521⟩,⟨⟨(R u65 Z452 65),(R (R Z5141 u78 78) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1751,(R (R Z6910 u40 40) u104 104),Z1751,Z1751⟩,⟨(R u49 Z2705 49),Z7845,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3710⟩,⟨⟨(R u79 Z744 79),Z5515,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1944,Z7118,Z1944,Z1944⟩,Z3079,(R Z4153 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4885 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5718 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2245,(R (R Z7428 u28 28) u92 92),Z2245,Z2245⟩,Z3321⟩,⟨⟨(R u22 Z267 22),(R Z5026 u76 76),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1468 u31 31),Z6725,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7725,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3561⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z5161 u78 78),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1818,Z6968,Z1818,Z1818⟩,(R u63 Z2811 63),Z3763⟩,⟨⟨(R u79 Z792 79),Z5546,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,(R (R Z7156 u40 40) u104 104),Z1977,Z1977⟩,(R Z3122 u92 92),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4918 u76 76) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1283 u81 81) u121 121),Z5758,(R (R Z1283 u81 81) u121 121),(R (R Z1283 u81 81) u121 121)⟩,⟨Z2261,Z7486,Z2261,Z2261⟩,Z3394⟩,⟨⟨(R u79 Z335 79),(R Z5092 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1503,Z6829,Z1503,Z1503⟩,⟨(R (R u49 Z2524 49) u50 50),Z7759,(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,Z3620⟩,⟨⟨(R Z588 u28 28),Z5421,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1858,Z6995,Z1858,Z1858⟩,(R (R Z2885 u24 24) u40 40),Z3829⟩,⟨⟨(R Z940 u20 20),(R Z5569 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2108,(R (R Z7215 u28 28) u92 92),Z2108,Z2108⟩,(R u126 Z3216 126),Z4800⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4976 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1314 u28 28),Z5794,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2300,(R (R Z7644 u28 28) u92 92),Z2300,Z2300⟩,Z3458⟩,⟨⟨(R u88 Z393 88),(R Z5111 u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1629 u28 28) u31 31),Z6881,(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨(R u49 Z2610 49),(R (R Z7820 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3668⟩,⟨⟨Z688,Z5470,Z688,Z688⟩,⟨Z1906,Z7028,Z1906,Z1906⟩,(R u126 (R u114 Z3002 114) 126),Z3866⟩,⟨⟨Z1049,(R Z5618 u106 106),Z1049,Z1049⟩,⟨Z2146,(R (R Z7250 u40 40) u104 104),Z2146,Z2146⟩,(R u63 Z3234 63),Z4829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5700,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2218,Z7290,Z2218,Z2218⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u65 Z237 65),(R Z5012 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1381,(R Z5845 u106 106),Z1381,Z1381⟩,⟨Z2352,(R (R Z7683 u28 28) u92 92),Z2352,Z2352⟩,Z3530⟩,⟨⟨Z466,(R Z5145 u78 78),Z466,Z466⟩,⟨Z1765,Z6915,Z1765,Z1765⟩,(R u49 Z2718 49),Z3722⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5525 u106 106),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1957,Z7128,Z1957,Z1957⟩,(R Z3094 u28 28),Z4413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4891,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5725 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2249,(R (R Z7437 u40 40) u104 104),Z2249,Z2249⟩,Z3326⟩,⟨⟨(R Z295 u78 78),(R (R Z5038 u76 76) u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1479,(R (R Z6741 u40 40) u104 104),Z1479,Z1479⟩,⟨(R Z2477 u47 47),Z7736,(R Z2477 u47 47),(R Z2477 u47 47)⟩,Z3575⟩,⟨⟨(R u15 Z518 15),(R Z5169 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1826,(R (R Z6976 u28 28) u92 92),Z1826,Z1826⟩,(R u127 Z2840 127),Z3769⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5551,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2003 u47 47),Z7162,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u63 Z3137 63),(R Z4755 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4959 u76 76) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1288,(R Z5769 u106 106),Z1288,Z1288⟩,⟨Z2267,(R (R Z7577 u28 28) u92 92),Z2267,Z2267⟩,Z3417⟩,⟨⟨(R u79 Z346 79),(R Z5097 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1511 22),(R (R Z6841 u40 40) u104 104),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u114 (R u113 Z2571 113) 114),Z7765,(R u114 (R u113 Z2571 113) 114),(R u114 (R u113 Z2571 113) 114)⟩,Z3639⟩,⟨⟨Z618,Z5425,Z618,Z618⟩,⟨(R Z1867 u104 104),Z7003,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u49 Z2921 49),Z3842⟩,⟨⟨(R (R Z969 u81 81) u115 115),Z5577,(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z7228 u28 28) u92 92),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u126 Z3220 126),Z4815⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4982 u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1322,(R Z5799 u106 106),Z1322,Z1322⟩,⟨(R Z2319 u47 47),(R (R Z7648 u28 28) u92 92),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3467⟩,⟨⟨(R u1 Z414 1),(R Z5118 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 Z1647 88),(R (R Z6894 u40 40) u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2669 u20 20) u50 50),(R (R Z7824 u40 40) u104 104),(R (R Z2669 u20 20) u50 50),(R (R Z2669 u20 20) u50 50)⟩,Z3680⟩,⟨⟨Z695,Z5479,Z695,Z695⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7046 u40 40) u104 104),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3018,Z3881⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z5653,(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨Z2150,Z7256,Z2150,Z2150⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63),Z4834⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4869 u106 106),Z35,Z35⟩,⟨(R u88 Z1158 88),Z5708,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2225,Z7343,Z2225,Z2225⟩,(R u127 Z3296 127)⟩,⟨⟨Z247,(R Z5017 u76 76),Z247,Z247⟩,⟨(R (R Z1389 u92 92) u95 95),Z5857,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2359,(R (R Z7690 u40 40) u104 104),Z2359,Z2359⟩,Z3538⟩,⟨⟨Z475,(R (R Z5150 u78 78) u106 106),Z475,Z475⟩,⟨Z1796,Z6935,Z1796,Z1796⟩,(R u22 Z2769 22),Z3739⟩,⟨⟨(R u15 Z761 15),Z5530,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1969,Z7133,Z1969,Z1969⟩,Z3100,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4901,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1236,(R Z5736 u106 106),Z1236,Z1236⟩,⟨Z2253,Z7459,Z2253,Z2253⟩,Z3333⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z5044 u76 76),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1491,Z6761,Z1491,Z1491⟩,⟨(R (R Z2501 u104 104) u111 111),(R (R Z7749 u40 40) u104 104),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,Z3595⟩,⟨⟨(R u79 Z551 79),(R (R Z5175 u78 78) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1833,(R (R Z6981 u28 28) u92 92),Z1833,Z1833⟩,Z2859,Z3793⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z5556,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7181 u40 40) u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u127 (R u126 Z3154 126) 127),(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4968 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1296,Z5775,Z1296,Z1296⟩,⟨Z2285,(R (R Z7617 u40 40) u104 104),Z2285,Z2285⟩,Z3434⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5103 u78 78),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1527,(R (R Z6863 u40 40) u104 104),Z1527,Z1527⟩,⟨(R u114 (R u113 Z2575 113) 114),(R (R Z7779 u40 40) u104 104),(R u114 (R u113 Z2575 113) 114),(R u114 (R u113 Z2575 113) 114)⟩,Z3645⟩,⟨⟨Z643,Z5429,Z643,Z643⟩,⟨Z1871,(R (R Z7016 u40 40) u104 104),Z1871,Z1871⟩,(R u49 Z2932 49),Z3849⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),Z5582,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2138,(R (R Z7233 u28 28) u92 92),Z2138,Z2138⟩,(R u126 Z3224 126),(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4993 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1332,Z5805,Z1332,Z1332⟩,⟨Z2328,(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),Z2328,Z2328⟩,Z3495⟩,⟨⟨(R u65 Z434 65),(R Z5128 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6899,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u114 (R u84 Z2686 84) 114),(R (R Z7828 u40 40) u104 104),(R u114 (R u84 Z2686 84) 114),(R u114 (R u84 Z2686 84) 114)⟩,Z3686⟩,⟨⟨(R u15 Z727 15),(R Z5490 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1930,(R (R Z7107 u28 28) u92 92),Z1930,Z1930⟩,(R u63 Z3030 63),Z3993⟩,⟨⟨(R u22 Z1084 22),Z5661,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2154,(R (R Z7265 u40 40) u104 104),Z2154,Z2154⟩,(R u127 Z3253 127),Z4845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4853,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1095 22),Z5669,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2161,(R (R Z7276 u40 40) u104 104),Z2161,Z2161⟩,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z213 1),(R Z5004 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1338 u92 92),(R Z5819 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2342 u111 111),(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3506⟩,⟨⟨(R u65 Z447 65),(R Z5138 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1736 u50 50),Z6906,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u84 Z2691 84),Z7833,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3703⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z5506,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1941,(R (R Z7114 u28 28) u92 92),Z1941,Z1941⟩,(R (R Z3068 u115 115) u121 121),(R Z4063 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1181 u95 95),Z5714,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2242,(R (R Z7423 u28 28) u92 92),Z2242,Z2242⟩,Z3318⟩,⟨⟨(R u22 Z263 22),(R Z5023 u76 76),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1452,(R (R Z6719 u28 28) u92 92),Z1452,Z1452⟩,⟨(R u126 Z2377 126),(R (R Z7715 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3553⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5158 u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1814 u97 97) u115 115),Z6944,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u126 (R u114 Z2796 114) 126),Z3760⟩,⟨⟨(R u15 Z766 15),Z5539,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1974 u104 104),(R (R Z7153 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z3119 u92 92),(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z4912 u76 76) u78 78),Z88,Z88⟩,⟨Z1262,Z5755,Z1262,Z1262⟩,⟨Z2258,(R (R Z7471 u40 40) u104 104),Z2258,Z2258⟩,Z3357⟩,⟨⟨(R u15 Z309 15),(R Z5088 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1499 u95 95),(R (R Z6825 u28 28) u92 92),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2514 49),Z7754,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3617⟩,⟨⟨Z580,(R Z5188 u78 78),Z580,Z580⟩,⟨Z1848,Z6991,Z1848,Z1848⟩,(R (R Z2882 u24 24) u40 40),Z3826⟩,⟨⟨Z934,(R Z5566 u106 106),Z934,Z934⟩,⟨Z2084,Z7197,Z2084,Z2084⟩,(R u126 Z3212 126),(R Z4765 u78 78)⟩⟩,⟨⟨⟨Z152,(R Z4973 u76 76),Z152,Z152⟩,⟨Z1307,Z5784,Z1307,Z1307⟩,⟨(R Z2293 u76 76),(R (R Z7640 u28 28) u92 92),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3454⟩,⟨⟨(R u88 Z385 88),(R (R Z5108 u78 78) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1606,(R (R Z6868 u40 40) u104 104),Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z7794,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3661⟩,⟨⟨(R u79 Z660 79),Z5460,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,(R (R Z7021 u40 40) u104 104),Z1897,Z1897⟩,(R Z2989 u50 50),Z3861⟩,⟨⟨(R u22 Z1025 22),Z5605,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2143,(R (R Z7241 u40 40) u104 104),Z2143,Z2143⟩,(R u126 Z3229 126),Z4824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5687 u106 106),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2214 u47 47),Z7284,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z227 65),(R Z5008 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R Z5841 u106 106),Z1356,Z1356⟩,⟨Z2348,(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),Z2348,Z2348⟩,Z3524⟩,⟨⟨Z459,(R Z5142 u78 78),Z459,Z459⟩,⟨(R u114 Z1754 114),Z6911,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u49 Z2706 49),Z7846,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3716⟩,⟨⟨(R u79 Z747 79),Z5521,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1946 u40 40),(R (R Z7121 u40 40) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3082,(R Z4155 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4886 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1216 88),Z5721,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2246,(R (R Z7431 u28 28) u92 92),Z2246,Z2246⟩,Z3322⟩,⟨⟨Z277,(R Z5027 u76 76),Z277,Z277⟩,⟨(R Z1470 u31 31),Z6728,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2454,Z7726,Z2454,Z2454⟩,Z3566⟩,⟨⟨Z512,(R Z5162 u78 78),Z512,Z512⟩,⟨Z1820,(R (R Z6971 u28 28) u92 92),Z1820,Z1820⟩,(R u63 Z2814 63),Z3764⟩,⟨⟨(R u79 Z793 79),Z5547,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z7157 u40 40) u104 104),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R Z3123 u92 92),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4919 u76 76) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1285 u81 81) u121 121),Z5759,(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩,⟨Z2262,(R (R Z7567 u28 28) u92 92),Z2262,Z2262⟩,Z3395⟩,⟨⟨(R u79 Z340 79),(R Z5093 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1505 22),(R (R Z6832 u40 40) u104 104),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u114 (R u113 Z2568 113) 114),Z7760,(R u114 (R u113 Z2568 113) 114),(R u114 (R u113 Z2568 113) 114)⟩,Z3632⟩,⟨⟨(R Z589 u28 28),Z5422,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1859,Z6998,Z1859,Z1859⟩,(R Z2906 u104 104),Z3830⟩,⟨⟨(R Z941 u20 20),(R Z5570 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2109,(R (R Z7220 u40 40) u104 104),Z2109,Z2109⟩,(R u126 Z3217 126),(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4977 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1319,(R Z5796 u106 106),Z1319,Z1319⟩,⟨Z2312,(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),Z2312,Z2312⟩,Z3460⟩,⟨⟨(R u88 Z396 88),(R Z5112 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1630 u24 24) u31 31),Z6884,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨Z2647,(R (R Z7821 u40 40) u104 104),Z2647,Z2647⟩,Z3672⟩,⟨⟨Z692,Z5471,Z692,Z692⟩,⟨(R (R Z1918 u97 97) u117 117),Z7029,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u126 Z3004 126),Z3868⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5621,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2147,Z7251,Z2147,Z2147⟩,(R u63 Z3237 63),Z4830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5702,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2219,Z7291,Z2219,Z2219⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u65 Z238 65),(R Z5013 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1382,(R Z5847 u106 106),Z1382,Z1382⟩,⟨Z2353,(R (R Z7684 u28 28) u92 92),Z2353,Z2353⟩,Z3531⟩,⟨⟨Z470,(R Z5146 u78 78),Z470,Z470⟩,⟨Z1770,(R (R Z6920 u28 28) u92 92),Z1770,Z1770⟩,(R u49 Z2719 49),Z3725⟩,⟨⟨Z758,Z5527,Z758,Z758⟩,⟨Z1959,(R (R Z7130 u40 40) u104 104),Z1959,Z1959⟩,(R Z3095 u28 28),Z4415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4894,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1228 88),Z5729,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2250,Z7439,Z2250,Z2250⟩,Z3327⟩,⟨⟨(R Z296 u86 86),(R (R Z5039 u76 76) u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1480,(R (R Z6752 u28 28) u92 92),Z1480,Z1480⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z7741 u40 40) u104 104),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,Z3578⟩,⟨⟨(R u15 Z519 15),(R (R Z5172 u78 78) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1827,(R (R Z6978 u28 28) u92 92),Z1827,Z1827⟩,(R u127 Z2841 127),Z3771⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,Z7166,Z2015,Z2015⟩,(R u63 Z3139 63),(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4962 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1293,(R Z5770 u106 106),Z1293,Z1293⟩,⟨Z2273,(R (R Z7581 u40 40) u104 104),Z2273,Z2273⟩,Z3418⟩,⟨⟨Z353,(R Z5098 u78 78),Z353,Z353⟩,⟨Z1512,Z6843,Z1512,Z1512⟩,⟨(R u114 (R u113 Z2572 113) 114),(R (R Z7776 u40 40) u104 104),(R u114 (R u113 Z2572 113) 114),(R u114 (R u113 Z2572 113) 114)⟩,Z3641⟩,⟨⟨(R u15 Z621 15),Z5426,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1868,Z7006,Z1868,Z1868⟩,(R u49 Z2926 49),Z3843⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z5578,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R (R Z2133 u97 97) u106 106) u121 121),(R (R Z7229 u28 28) u92 92),(R (R (R Z2133 u97 97) u106 106) u121 121),(R (R (R Z2133 u97 97) u106 106) u121 121)⟩,(R u126 Z3221 126),Z4816⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4987 u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1323,(R Z5800 u106 106),Z1323,Z1323⟩,⟨(R Z2321 u47 47),(R (R Z7649 u28 28) u92 92),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3488⟩,⟨⟨(R u1 Z415 1),(R Z5123 u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1655 u92 92) u95 95),Z6895,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R (R Z2670 u20 20) u50 50),(R (R Z7825 u40 40) u104 104),(R (R Z2670 u20 20) u50 50),(R (R Z2670 u20 20) u50 50)⟩,Z3682⟩,⟨⟨Z696,(R Z5481 u106 106),Z696,Z696⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7070 u28 28) u92 92),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u63 Z3019 63),Z3883⟩,⟨⟨(R u22 Z1081 22),Z5654,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2151,(R (R Z7258 u40 40) u104 104),Z2151,Z2151⟩,(R u127 Z3248 127),Z4835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4870,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1159 88),Z5709,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2237 u111 111),Z7348,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u22 Z250 22),(R Z5018 u76 76),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5858,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2361,Z7692,Z2361,Z2361⟩,Z3539⟩,⟨⟨Z478,(R Z5153 u78 78),Z478,Z478⟩,⟨Z1798,Z6936,Z1798,Z1798⟩,(R (R Z2774 u50 50) u62 62),Z3742⟩,⟨⟨(R u15 Z762 15),Z5532,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1970,Z7136,Z1970,Z1970⟩,Z3105,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4906 u76 76) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1239,Z5747,Z1239,Z1239⟩,⟨Z2254,(R (R Z7461 u40 40) u104 104),Z2254,Z2254⟩,Z3335⟩,⟨⟨Z300,(R Z5045 u76 76),Z300,Z300⟩,⟨(R Z1494 u95 95),(R (R Z6781 u28 28) u92 92),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2502 u104 104) u111 111),(R (R Z7750 u40 40) u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3613⟩,⟨⟨(R u79 Z555 79),(R (R Z5176 u78 78) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1834,Z6982,Z1834,Z1834⟩,Z2860,Z3794⟩,⟨⟨(R u84 Z904 84),Z5557,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7191,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3166 127),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4969 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1297,Z5776,Z1297,Z1297⟩,⟨(R Z2289 u106 106),(R (R Z7633 u28 28) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3437⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5104 u78 78),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u126 Z1530 126),(R (R Z6864 u40 40) u104 104),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u114 (R u113 Z2576 113) 114),(R (R Z7780 u40 40) u104 104),(R u114 (R u113 Z2576 113) 114),(R u114 (R u113 Z2576 113) 114)⟩,Z3647⟩,⟨⟨(R u79 Z656 79),(R Z5436 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1873,(R (R Z7017 u40 40) u104 104),Z1873,Z1873⟩,Z2965,Z3854⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),Z5584,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2139,(R (R Z7234 u28 28) u92 92),Z2139,Z2139⟩,(R u126 Z3225 126),Z4820⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4995 u76 76) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1333,Z5807,Z1333,Z1333⟩,⟨Z2329,(R (R Z7658 u28 28) u92 92),Z2329,Z2329⟩,Z3496⟩,⟨⟨(R u65 Z437 65),(R Z5129 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6900,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u114 Z2687 114),(R (R Z7829 u40 40) u104 104),(R u114 Z2687 114),(R u114 Z2687 114)⟩,Z3688⟩,⟨⟨(R u15 Z728 15),(R Z5491 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1931,(R (R Z7108 u28 28) u92 92),Z1931,Z1931⟩,(R u63 Z3037 63),Z3995⟩,⟨⟨(R u22 Z1085 22),Z5663,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2155,(R (R Z7272 u40 40) u104 104),Z2155,Z2155⟩,(R u127 Z3254 127),Z4847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22619 ok22619)
