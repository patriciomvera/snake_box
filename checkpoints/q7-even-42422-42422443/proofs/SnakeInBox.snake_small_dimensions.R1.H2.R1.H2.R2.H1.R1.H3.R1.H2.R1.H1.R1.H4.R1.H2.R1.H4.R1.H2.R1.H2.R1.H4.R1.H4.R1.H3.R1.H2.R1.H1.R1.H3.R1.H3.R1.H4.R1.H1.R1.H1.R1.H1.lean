import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s27047 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260771) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 85769960390684) (lf 1400995) (lf 1400995)) (node (lf 7047012421) (lf 990896932388569124) (lf 7047012421) (lf 7047012421)) (node (lf 13577380161132188991568) (lf 11006410788) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 92368171745412) (lf 107215269134360) (lf 92368171745412) (lf 92368171745412)) (node (lf 58827831877675) (lf 927841584031383596) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327135158293) (lf 909835982755938374) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599019) (lf 108863999754296) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170760) (lf 16107462768) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443187365) (lf 9298113878533520130106) (lf 16443187365) (lf 16443187365)) (node (lf 2105565) (lf 108860778528776) (lf 2105565) (lf 2105565)) (node (lf 1153058960071049406) (lf 9002902924058358759484) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 51131384569877) (lf 819740897712504856) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026797) (lf 120959097626716) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584161833) (lf 103363488743436) (lf 7584161833) (lf 7584161833)) (lf 3391789))) (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 105563585773596) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 1062954526829281322) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 97867675353126) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 927848736091652124) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723179) (lf 1135012667535654956) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 1044956072647655516) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 13556596804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 1135039060579942512) (lf 14161436819) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 8043744292016778559552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892547) (lf 9002839845076273135624) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1062960569982206020) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 105557411594264) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472891) (lf 1062924286098661384) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846266603) (lf 76971183210508) (lf 16846266603) (lf 16846266603)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 783718697226567720) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 15570821224) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549875) (lf 11409063978) (lf 16980549875) (lf 16980549875))) (node (node (lf 702640716170477700) (lf 13087211564) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 105564793733166) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 7748263089678137262088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653533) (lf 134153975529546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159251) (lf 819734300642869264) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 131955757547606) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852564549) (lf 891787498379329544) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 1044943972181082182) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 12482723864) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 1044940126306500620) (lf 1564855) (lf 1564855)) (node (lf 139104396091621) (lf 111060607123476) (lf 139104396091621) (lf 139104396091621)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 7822284270745919422504) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222074355730) (lf 990896933730746424) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1112522164304265398) (lf 990885382684442666) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745222791) (lf 107214598504502) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 864791192066850870) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718556701) (lf 738665110243147784) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 97861904138290) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 864770301345923088) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 981901275053113428) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 81373255860236) (lf 16040927463) (lf 16040927463)) (lf 3440927)) (node (node (lf 4362346525) (lf 1135020364117164056) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 1044940126843371540) (lf 581699) (lf 581699)) (node (lf 16175194319) (lf 7748542319452104507412) (lf 16175194319) (lf 16175194319)) (lf 3342675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923201055662114) (lf 7084369465202851627036) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7047012361) (lf 12819152934) (lf 7047012361) (lf 7047012361)) (node (lf 1153054011731837160) (lf 115459727441956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1006739467) (lf 10939727896) (lf 1006739467) (lf 1006739467)) (node (lf 102816082649227) (lf 864793387331960876) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 1062958370959122502) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 129754720993336) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (node (lf 16443220117) (lf 113262583201856) (lf 16443220117) (lf 16443220117)) (node (lf 876645) (lf 120955406614536) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 9002956967253887303740) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280076) (lf 85769960259608) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 666607518017028104) (lf 68723570860077) (lf 68723570860077)) (node (lf 131957033582820) (lf 9395896332) (lf 131957033582820) (lf 131957033582820)) (lf 3457327))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 113260167282716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 12819333180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880243) (lf 11140726822) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 107212853674012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 16107044908) (lf 59926403915789) (lf 59926403915789)) (node (lf 16577650899) (lf 1062977062656868447) (lf 16577650899) (lf 16577650899)) (node (lf 114852675792889672658419772) (lf 15570108484) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182981046451145187346) (lf 9663873040) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 135802102669491) (lf 116562057658446) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925283) (lf 8560136001704948105224) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 129749620490308) (lf 3244301) (lf 3244301))) (node (node (lf 8117288054694580748428) (lf 138546786959384) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 738667311078342668) (lf 12953559197) (lf 12953559197)) (node (lf 16040943787) (lf 1062926485121695756) (lf 16040943787) (lf 16040943787)) (lf 3178813))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 11274649640) (lf 31338833174537) (lf 31338833174537)) (node (lf 130855776862350) (lf 16375513183) (lf 130855776862350) (lf 130855776862350)) (node (lf 16443547861) (lf 127554758180906) (lf 16443547861) (lf 16443547861))) (node (node (lf 85771571798148) (lf 11678277678) (lf 85771571798148) (lf 85771571798148)) (node (lf 8781505959233624260750) (lf 7822347324439237607470) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139083) (lf 6051198663690790535176) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527037) (lf 15838576720) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429905047) (lf 1134986279256424464) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 14630715482) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443580645) (lf 9002902895471056437256) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 8560280150977884684358) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 12885426200) (lf 1319063) (lf 1319063)) (node (lf 11806208975238779568160) (lf 860277698713649172) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138554573168874) (lf 127553281785876) (lf 138554573168874) (lf 138554573168874)) (lf 3457353))) (node (node (node (lf 1122313) (lf 963877532305375248) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 116559507521576) (lf 128105521160357) (lf 128105521160357)) (node (lf 133605092909203) (lf 103360468910140) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515496) (lf 1044928579018293290) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 44531361882121) (lf 927848738104918074) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416606357) (lf 138550679928886) (lf 12416606357) (lf 12416606357)) (node (lf 14832853149) (lf 6567788562548890320904) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 8707755013380910923826) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 117657408552976) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 1080983765390327898) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 6272631652368769122316) (lf 16040911047) (lf 16040911047)) (lf 3260709)) (node (node (lf 10805813393) (lf 1080983764853276696) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 860280998322323492) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 8560280123490093989908) (lf 16040911055) (lf 16040911055)) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 11342749829) (lf 819740902141902876) (lf 11342749829) (lf 11342749829)) (node (lf 7047094281) (lf 105014769516586) (lf 7047094281) (lf 7047094281)) (node (lf 140753663525096) (lf 134151425392676) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 2885902347) (lf 89620667007004) (lf 2885902347) (lf 2885902347)) (node (lf 1053944579064422562) (lf 102262634922028) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14295916693) (lf 115461539381328) (lf 14295916693) (lf 14295916693)) (node (lf 9298289549712696230074) (lf 111063291478076) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 113262784872526) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520901268) (lf 131954281152576) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 106994141370981130044981282) (lf 6936777487219280986120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105597) (lf 909835981346619460) (lf 2105597) (lf 2105597))) (node (node (lf 103914386186381) (lf 864783491727163416) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 860285394489851912) (lf 68723839311901) (lf 68723839311901)) (node (lf 131957033566376) (lf 129751768203276) (lf 131957033566376) (lf 131957033566376)) (lf 3277107))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707719) (lf 10469965852) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 13289119814) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 7305757421183091310630) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 981891932425502760) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 113257751363628) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650839) (lf 6051162634893771505672) (lf 16577650839) (lf 16577650839)) (node (lf 139105067245789) (lf 115462009143366) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537312403) (lf 1134986279256260624) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 13825409102) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876069) (lf 909801896486141960) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 1098993765584617540) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615890572) (lf 11677319192) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1135012671898730652) (lf 860290892316508172) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613)) (lf 3408193))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999397) (lf 92367030157352) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434513) (lf 990896933328093234) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147447) (lf 7453331375972059414570) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239495) (lf 878304194132918326) (lf 3154239495) (lf 3154239495)) (node (lf 11289920813158002606098) (lf 9298113871936450363438) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 990912328639266970) (lf 7305577260705321746440) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9445872513900345131196) (lf 129756465823826) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31337759285257) (lf 8043600150440423374864) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 16912449656) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443547813) (lf 1098953083654373384) (lf 16443547813) (lf 16443547813)) (node (lf 3277083) (lf 9003002010946742485066) (lf 3277083) (lf 3277083))) (node (node (lf 1269903) (lf 13825064984) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705568800) (lf 860285395295158292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211051) (lf 9002857866071852417044) (lf 7584211051) (lf 7584211051)) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 1135014318145765392) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468516) (lf 138549740404776) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8929206032956583854226) (lf 115461539381316) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 108863597101106) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10035389081661512728584) (lf 105564055994432) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16443220147) (lf 105565599039546) (lf 16443220147) (lf 16443220147)) (node (lf 16980353237) (lf 765686708812726280) (lf 16980353237) (lf 16980353237)) (node (lf 2105591) (lf 909828284765208632) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 138548129792016) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 105012756471820) (lf 138001394393259) (lf 138001394393259)) (node (lf 15503777959) (lf 8560027917512914272268) (lf 15503777959) (lf 15503777959)) (lf 3211559)) (node (node (lf 1319057) (lf 92369446043676) (lf 1319057) (lf 1319057)) (node (lf 5839118407) (lf 860290893927120932) (lf 5839118407) (lf 5839118407)) (node (lf 1974385) (lf 6936723459416915230756) (lf 1974385) (lf 1974385)) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 7822257242551085383708) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 945860936517435434) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896947) (lf 1098968476817063972) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 878304192388087836) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898341) (lf 954868679756480556) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443482325) (lf 1044950569250971730) (lf 16443482325) (lf 16443482325)) (node (lf 68727732019261) (lf 127555966140476) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013723795) (lf 1080983764853276739) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 9298086860234290741312) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 8707664918298619166728) (lf 1876163) (lf 1876163)) (node (lf 2105537) (lf 1044943972181000260) (lf 2105537) (lf 2105537))) (node (node (lf 121506840682645) (lf 1134999473395925016) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900734477227884572) (lf 891787499385962504) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7315742763) (lf 8560136003903971360780) (lf 7315742763) (lf 7315742763)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 9298113862040845713436) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 778320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936103172250681428) (lf 1098969576328790054) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9887652997286160605188) (lf 1335340) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 96218744414351) (lf 138546787581996) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 6936606350433440595976) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 134153707094086) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1237015) (lf 8043483056850111528976) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 131955623329876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258149) (lf 1044909887320522760) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 1062977062656868420) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 981884780365135896) (lf 778273) (lf 778273)) (node (lf 516151) (lf 891789698409218060) (lf 516151) (lf 516151)) (node (lf 13429788193594314407980) (lf 93468420816916) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 878287698908119056) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378424328) (lf 8043600163634562908200) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 63228026216531) (lf 105015709040696) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 891806189405896746) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 13087719478) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 7822257256844736544822) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 9002677715489687502856) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 134155183489116) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10330428900450345598984) (lf 7896044212248988041232) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115288719529) (lf 981897976518230094) (lf 106115288719529) (lf 106115288719529)) (node (lf 7047274535) (lf 9003001974662858768392) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 9003002015344788996178) (lf 3473693) (lf 3473693))) (node (node (lf 855771900466610318) (lf 16107044888) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1153027620231151776) (lf 891794096455729172) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449960495) (lf 1044916484390289428) (lf 7449960495) (lf 7449960495)) (lf 3490127))) (node (node (node (lf 92918464454791) (lf 13086588952) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 11677319212) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 127550328922180) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 129754318340146) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 14228676692) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685090981) (lf 116560715481146) (lf 12685090981) (lf 12685090981)) (node (lf 1135028616763703452) (lf 97865662087176) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056431) (lf 1044938474622844988) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 963849493148254224) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 105015709261880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121032807) (lf 765688907030675468) (lf 8121032807) (lf 8121032807)) (lf 3162411)) (node (node (lf 352291) (lf 954848888547016732) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 891802892548751396) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577380161132323242088) (lf 8707628904894762926116) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293533))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 7084333436405832597532) (lf 1466531) (lf 1466531)) (node (lf 4765294601) (lf 1044940127917113380) (lf 4765294601) (lf 4765294601)) (node (lf 132507192107241) (lf 108862657576996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 92368641532038) (lf 1335320) (lf 92368641532038) (lf 92368641532038)) (node (lf 90068884532267570048622626) (lf 954863182198259756) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327672045637) (lf 945864779774967878) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599003) (lf 111063023042616) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662154376) (lf 16107724912) (lf 87970662154376) (lf 87970662154376)) (node (lf 16443187349) (lf 8043744288718243676218) (lf 16443187349) (lf 16443187349)) (node (lf 1810593) (lf 111059801817096) (lf 1810593) (lf 1810593)) (node (lf 8658067577) (lf 8117477222917199183932) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 837755296490422296) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 127556167467103) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121032745) (lf 9395798028) (lf 8121032745) (lf 8121032745)) (lf 3457325))) (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (node (lf 56628540137479) (lf 7822284264148849655836) (lf 56628540137479) (lf 56628540137479)) (node (lf 120410416439435) (lf 1098983323848310826) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 101166210285606) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 954870333855924252) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 13825065004) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248672278) (lf 1044956066809110620) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329235005) (lf 655428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 79167790186512) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9298122889031309770816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 846751501300236296) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 1098989367538040900) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730837) (lf 360472) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685107357) (lf 1098983321566609416) (lf 12685107357) (lf 12685107357)) (node (lf 15906726091) (lf 945832893065232396) (lf 15906726091) (lf 15906726091)) (lf 3440955))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 819747494782402600) (lf 31338833174565) (lf 31338833174565)) (node (lf 130855776895174) (lf 15839256684) (lf 130855776895174) (lf 130855776895174)) (node (lf 16443662549) (lf 108863060230186) (lf 16443662549) (lf 16443662549))) (node (node (lf 79174300680324) (lf 138549404860460) (lf 79174300680324) (lf 79174300680324)) (node (lf 1071961176664260774) (lf 7822284274044454305838) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 8117197971152999383048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653501) (lf 14093533264) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429642899) (lf 864770297587662864) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558553) (lf 14362280022) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564517) (lf 7748524298456525225992) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 1098987168514834502) (lf 3326229) (lf 3326229))) (node (node (lf 778263) (lf 981886979388424216) (lf 778263) (lf 778263)) (node (lf 1564847) (lf 1044912086343999500) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 9932767252) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 864783495485456424) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361361107) (lf 1062954527768805432) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440393785) (lf 1044928579018194986) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892706439) (lf 864793393975787578) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 9298023804341949300790) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567320846287716436) (lf 8707601867903835865096) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1007735) (lf 945853783786160178) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 9298023783451228373008) (lf 6107389979) (lf 6107389979)) (node (lf 67624059232307) (lf 981902374564741206) (lf 67624059232307) (lf 67624059232307)) (node (lf 16577798375) (lf 666609715228344332) (lf 16577798375) (lf 16577798375)) (lf 3490079)) (node (node (lf 2214797329) (lf 981901273039798296) (lf 2214797329) (lf 2214797329)) (node (lf 614467) (lf 1044916484390510612) (lf 614467) (lf 614467)) (node (lf 16175194287) (lf 8117477200926966628372) (lf 16175194287) (lf 16175194287)) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 100066027552796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094341) (lf 12819185706) (lf 7047094341) (lf 7047094341)) (node (lf 132507124990184) (lf 120957285662756) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2885787659) (lf 13087211544) (lf 2885787659) (lf 2885787659)) (node (lf 129205167055019) (lf 12482723884) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544308438262509879364) (lf 1044946171204460618) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846250203) (lf 134152767569976) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 16913031292) (lf 5570207763) (lf 5570207763)) (node (lf 16443023509) (lf 116561118134336) (lf 16443023509) (lf 16443023509)) (node (lf 942181) (lf 127552476479496) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 9003002003250161090620) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 1134992876326060056) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 738665112055087112) (lf 68723570860061) (lf 68723570860061)) (node (lf 1080992019110461608) (lf 115458116829196) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162419))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 116558702215196) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 12617244732) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 115459861659686) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 983084) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134423) (lf 1099005865245966440) (lf 14430134423) (lf 14430134423)) (node (lf 114852675792889672658288700) (lf 15838576708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981044251920580612) (lf 963849490866044944) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 117661569302606) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990851) (lf 8707709954294892953608) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 134148203872324) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615939732) (lf 819750793317302296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980123837) (lf 860280996711710732) (lf 16980123837) (lf 16980123837)) (node (lf 16846250187) (lf 1098955282677530636) (lf 16846250187) (lf 16846250187)) (lf 3277117))) (node (node (node (lf 738671712145571973) (lf 3408255) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 57728185999399) (lf 927833887449907240) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071970524325265550) (lf 860288695843356722) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1135041812513980628) (lf 129753781469226) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1171471) (lf 13087653934) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 7896161322331974303790) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 81372987424776) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 16375513168) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 963870385950048390) (lf 7822203192758487072784) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241445) (lf 8707773004689676255240) (lf 15638241445) (lf 15638241445)) (node (lf 3473689) (lf 9003056051943247773766) (lf 3473689) (lf 3473689))) (node (node (lf 1319055) (lf 981890277923356696) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601592) (lf 738671709124853780) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138554371817700) (lf 129752305074196) (lf 138554371817700) (lf 138554371817700)) (lf 3539273))) (node (node (node (lf 13745036271623) (lf 981891930814890000) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447385737) (lf 117659019165736) (lf 128104447385737) (lf 128104447385737)) (node (lf 8929206034056162730178) (lf 1044938474623066172) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950943288) (lf 8707908131370195288106) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035172900632860393480) (lf 981891933633462330) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443187379) (lf 954863184614424630) (lf 16443187379) (lf 16443187379)) (node (lf 139103053766869) (lf 93467615510536) (lf 139103053766869) (lf 139103053766869)) (node (lf 974943) (lf 1044932977064804402) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 119856431841296) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 9298239996915272777818) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911015) (lf 90169349013516) (lf 16040911015) (lf 16040911015)) (lf 3309861)) (node (node (lf 12953329821) (lf 1135026961187029016) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 11006369828) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 9003001981259928535060) (lf 16040911023) (lf 16040911023)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 15369314469) (lf 9297978754052024352796) (lf 15369314469) (lf 15369314469)) (node (lf 1477237857751449608) (lf 93464864260138) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1990771) (lf 8560136017098110894116) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 819744752848519196) (lf 5033385995) (lf 5033385995)) (node (lf 1053937981793255562) (lf 1135009369000722476) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134705007206611) (lf 134148203872319) (lf 134705007206611) (lf 134705007206611)) (node (lf 2072701) (lf 12617121852) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 981902379597906006) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476094877844) (lf 12885884992) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1892581) (lf 801715505026449416) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 108857020432452) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230797) (lf 11274616856) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570745373) (lf 846751500964691976) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925227) (lf 134149814779916) (lf 1925227) (lf 1925227)) (lf 3309875))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 138548935098396) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806795) (lf 13288333382) (lf 61028331806795) (lf 61028331806795)) (node (lf 2007157) (lf 909818389160558630) (lf 2007157) (lf 2007157))) (node (node (lf 9887652990688889487364) (lf 100066497314860) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026049810471) (lf 1080980466318344236) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108003719927611542) (lf 76974940848136) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245757) (lf 120959567364166) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537312389) (lf 6862891436130552741904) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418967) (lf 138552290541646) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315726437) (lf 74772159954952) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 1044956066809086020) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 954858784151683096) (lf 270363) (lf 270363)) (node (lf 1564735) (lf 76970377863180) (lf 1564735) (lf 1564735)) (node (lf 68727060930605) (lf 90169885884436) (lf 68727060930605) (lf 68727060930605)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 131954482479139) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 1134999473395957800) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 1044940128856637490) (lf 7583965201) (lf 7583965201)) (node (lf 7986798647) (lf 8117414162626811232298) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 864791194952532022) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 1135002771931463726) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1126020867820241050) (lf 666607517010395144) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345000124) (lf 134154512400466) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330320810210796666888) (lf 819734305072136208) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279021593) (lf 8043735292514105196622) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892455) (lf 8117513223126915891208) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1098993765584617552) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 14227767320) (lf 1564827) (lf 1564827)) (node (lf 869299194305118368) (lf 860288693830090772) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584211047) (lf 891794094777991188) (lf 7584211047) (lf 7584211047)) (lf 3342667))) (node (node (node (lf 1677860873) (lf 89620666875928) (lf 1677860873) (lf 1677860873)) (node (lf 1044928033423917192) (lf 8043708250025619996712) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929206034056095482002) (lf 115455096930372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710125199416) (lf 11946033202) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035389081661512712200) (lf 107215269593152) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12013838485) (lf 7822284280641524072506) (lf 12013838485) (lf 12013838485)) (node (lf 14832803997) (lf 8560054936911655288840) (lf 14832803997) (lf 14832803997)) (node (lf 2105583) (lf 103359462277180) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 7896161305839299887120) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109979) (lf 105013293342740) (lf 138001260109979) (lf 138001260109979)) (node (lf 9076870068535266164902) (lf 747674508521160716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260711)) (node (node (lf 1581217) (lf 819740897712635932) (lf 1581217) (lf 1581217)) (node (lf 127008023109831) (lf 105014366863396) (lf 127008023109831) (lf 127008023109831)) (node (lf 70926084186217) (lf 93469494558756) (lf 70926084186217) (lf 70926084186217)) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 30239321546759) (lf 8855274910680699322396) (lf 30239321546759) (lf 30239321546759)) (node (lf 12175328513094792527882) (lf 990896932791222314) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255332403) (lf 9003074047650059616292) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476770955) (lf 864780749122306076) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 963875879145439276) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832803989) (lf 1062964973599031378) (lf 14832803989) (lf 14832803989)) (node (lf 70926889558125) (lf 129754989428796) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 1080983770423492698) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 8043735284817523802176) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876131) (lf 828737102790721544) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1062958370958917700) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 95660598984728) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658900736126696652828) (lf 945830694914506760) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7449960523) (lf 8707709956493916209164) (lf 7449960523) (lf 7449960523)) (lf 3506487))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 8043744272225569259548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 14094426194) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316500) (lf 97867943788586) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86321394720907) (lf 1597484) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 7822239238048180518958) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 630578719186059272) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 13556645962) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691192343) (lf 9297861653864642740240) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 14228062292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852630117) (lf 1062924286098440200) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 1099005860212703300) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 100063611633688) (lf 221207) (lf 221207)) (node (lf 516143) (lf 909832137485139980) (lf 516143) (lf 516143)) (node (lf 13429788191944845590572) (lf 103364025614356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 107212047745040) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 819747499211669544) (lf 101716168335525) (lf 101716168335525)) (node (lf 102158438020456222141603906) (lf 101161445654584) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 909820588183814186) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 981891933365026870) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 105565330604086) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605909) (lf 90169080578056) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 129757942218856) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345582600) (lf 9297996761853464100880) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953526441) (lf 9298140911126400680014) (lf 12953526441) (lf 12953526441)) (node (lf 7449927719) (lf 9003056017858387312648) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 9003056064037875679324) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 983064) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 105013293219860) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449731119) (lf 1062930883168206868) (lf 7449731119) (lf 7449731119)) (lf 3162451))) (node (node (node (lf 92918464454789) (lf 100066497314840) (lf 92918464454789) (lf 92918464454789)) (node (lf 32438747504683) (lf 837769590141796396) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 129755190755396) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255266907) (lf 134152364916786) (lf 8255266907) (lf 8255266907))) (node (node (lf 720655664502898824) (lf 14362894422) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685090965) (lf 12483231802) (lf 12685090965) (lf 12685090965)) (node (lf 778331) (lf 101164197019656) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 1062952873400762428) (lf 2023663) (lf 2023663))) (node (node (lf 33537319477269) (lf 9298122862643030704144) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 105015977697340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8121032805) (lf 8707628891700623392780) (lf 8121032805) (lf 8121032805)) (lf 3244331)) (node (node (lf 417827) (lf 963856087935975452) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 909832139095752740) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577312605488510992464) (lf 97867541135396) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 95667980976156) (lf 1351717) (lf 1351717)) (node (lf 7047094343) (lf 1062954526426628132) (lf 7047094343) (lf 7047094343)) (node (lf 141303419347177) (lf 111061680865316) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 92368641532036) (lf 1597464) (lf 92368641532036) (lf 92368641532036)) (node (lf 90068884478223274941366282) (lf 963870381587218476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 990900776048754758) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980598971) (lf 12348686392) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 1335416) (lf 1204243) (lf 1204243)) (node (lf 12684927125) (lf 8855419042361449857082) (lf 12684927125) (lf 12684927125)) (node (lf 2105505) (lf 9127460872) (lf 2105505) (lf 2105505)) (node (lf 8658067569) (lf 1044938474622943292) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127537679366701088780) (lf 864776894657298456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311931) (lf 129755190755423) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789404841) (lf 108861046964236) (lf 132506789404841) (lf 132506789404841)) (lf 3359023))) (node (node (node (lf 1597587) (lf 3342709) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 864776898415689756) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053962173398212802) (lf 12819251250) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662515) (lf 103365233573926) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 981891931620196380) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 14227767340) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248573974) (lf 1062970471157170268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68726792364093) (lf 14093533252) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 46731190542357) (lf 819734300642705424) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9298239982621621616704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 846751502105542664) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 115454224498756) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730829) (lf 116553870049304) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091067) (lf 860268902083624972) (lf 16980091067) (lf 16980091067)) (node (lf 15906726059) (lf 990868890010025996) (lf 15906726059) (lf 15906726059)) (lf 3473723))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 837761893560320040) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813011087502) (lf 15838576735) (lf 113813011087502) (lf 113813011087502)) (node (lf 16980549861) (lf 11409162282) (lf 16980549861) (lf 16980549861))) (node (node (lf 85771571798154) (lf 878301994572759086) (lf 85771571798154) (lf 85771571798154)) (node (lf 1071961176664260750) (lf 9298023799943902789678) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439179) (lf 8707493781512778776584) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224522429) (lf 14764703824) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282159239) (lf 9664036880) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 138552827412566) (lf 66524816023607) (lf 66524816023607)) (node (lf 6778560549) (lf 8117459179931387346952) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 8560235114981610897478) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614215221262) (lf 102262634922008) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 1062954524816015372) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 115458653700116) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 927848735286345744) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 9298023796645367906344) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410819158163) (lf 1098983324787834936) (lf 120410819158163) (lf 120410819158163)) (node (lf 70926621122617) (lf 1062942977796112426) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13892968591) (lf 12483584058) (lf 13892968591) (lf 13892968591)) (node (lf 12685090995) (lf 116560447045686) (lf 12685090995) (lf 12685090995)) (node (lf 14832853205) (lf 6272640657369000624136) (lf 14832853205) (lf 14832853205)) (node (lf 1007727) (lf 1044932977064706098) (lf 1007727) (lf 1007727))) (node (node (lf 85232590957988797898440714) (lf 113259361976336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 9298140915524447191126) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257863) (lf 7748299120674179547148) (lf 15638257863) (lf 15638257863)) (lf 3178789)) (node (node (lf 4362346521) (lf 116556286296088) (lf 4362346521) (lf 4362346521)) (node (lf 680003) (lf 1062954525352886292) (lf 680003) (lf 680003)) (node (lf 16040943823) (lf 945837291111841812) (lf 16040943823) (lf 16040943823)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 10773348921001831055364) (lf 7822239228152575868956) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436383241) (lf 860288695306485802) (lf 5436383241) (lf 5436383241)) (node (lf 140753663541484) (lf 127554355527716) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5033271307) (lf 756694358065217564) (lf 5033271307) (lf 5033271307)) (node (lf 129204361715851) (lf 954865381221548076) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832804051) (lf 1062960575552520266) (lf 14832804051) (lf 14832804051)) (node (lf 16846250171) (lf 12617023548) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422773267) (lf 981897981551394894) (lf 3422773267) (lf 3422773267)) (node (lf 846777896962130068) (lf 117660629778496) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 827459) (lf 129751499767816) (lf 827459) (lf 827459)) (node (lf 8657969217) (lf 8707908141265799938108) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186389) (lf 92361929850904) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221912093) (lf 860280996443275272) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108541542568) (lf 120955675049996) (lf 128108541542568) (lf 128108541542568)) (lf 3195187))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 96218610196615) (lf 117658213859356) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 1564740) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 120957419880486) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 92369915838504) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865973856059404) (lf 16912449580) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16577650887) (lf 1099008064269221996) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672121417788) (lf 16375513156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182981046450943836164) (lf 981863889643962384) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 119860592590926) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990819) (lf 9002857859474782650376) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 1044950569250865220) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 837765192095219736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 12818939916) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846250155) (lf 1044912086343876620) (lf 16846250155) (lf 16846250155)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 954855485616783400) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965263) (lf 97862910771250) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 134151828045866) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 981891932828155950) (lf 3154255887) (lf 3154255887)) (node (lf 63225878470707) (lf 8855392014166615818286) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 6936642379230459625480) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 120960372670546) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13745439023113) (lf 7084369458605781860368) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953443865) (lf 16107110512) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443613413) (lf 9002920909869565952008) (lf 16443613413) (lf 16443613413)) (node (lf 3490073) (lf 1098989367538090058) (lf 3490073) (lf 3490073))) (node (node (lf 1564833) (lf 105561169854488) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 860280997248581652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138554573168868) (lf 134150351650836) (lf 138554573168868) (lf 138554573168868)) (lf 3162443))) (node (node (node (lf 1677795335) (lf 1080971122617221136) (lf 1677795335) (lf 1677795335)) (node (lf 128105521160329) (lf 131952670539816) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 108858027065412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 103366038880306) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035389073414974177288) (lf 12886237248) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12685041829) (lf 8855419040162426601526) (lf 12685041829) (lf 12685041829)) (node (lf 121510733455517) (lf 6936741458422261956616) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138689183988937637950) (lf 1098976173398556722) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 131951059927056) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 1135039055815180400) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781959) (lf 6936714439023520940044) (lf 16577781959) (lf 16577781959)) (lf 3326245)) (node (node (lf 1319069) (lf 1135039055815114776) (lf 1319069) (lf 1319069)) (node (lf 11953940565910645915652) (lf 12819136548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040714415) (lf 9003056024455457079316) (lf 16040714415) (lf 16040714415)) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 1026913085091496068) (lf 7084387479601361141788) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1477237857751433224) (lf 909832139498405930) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 7852679251) (lf 8707709969688055742500) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 878301993364799516) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578863022218) (lf 12885426220) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510330785941) (lf 134153237332048) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727732084845) (lf 115461338054716) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 117660831383638) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675118133396) (lf 138551351017536) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1925349) (lf 801715505831755784) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 945864778902454340) (lf 2105585) (lf 2105585))) (node (node (lf 88521223348365) (lf 981877083783626776) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658630518499585654812) (lf 846751503112175624) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7449976939) (lf 846753700323491852) (lf 7449976939) (lf 7449976939)) (lf 3326259))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 8043708243428550230044) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556295) (lf 13557555274) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867093) (lf 945847186716393510) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887652997286160605194) (lf 102265520603180) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11142328850567594852366) (lf 1135023662652096556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761493) (lf 6567671468958578475016) (lf 1761493) (lf 1761493)) (node (lf 139105067180253) (lf 127556637229126) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14295474325) (lf 7084252365015470014480) (lf 14295474325) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 117661971955796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852597349) (lf 945830694041976840) (lf 7852597349) (lf 7852597349)) (node (lf 3440913) (lf 1062970465587003460) (lf 3440913) (lf 3440913))) (node (node (lf 270359) (lf 864791188308672536) (lf 270359) (lf 270359)) (node (lf 532543) (lf 105012756250636) (lf 532543) (lf 532543)) (node (lf 110016824881924623630630956) (lf 738671707312914452) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 107212047581200) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 7822203205952626606120) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 1044932977064927282) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 8560136020396645777450) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 878307492667850806) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 7084387493895012302902) (lf 12550856883) (lf 12550856883)) (node (lf 1126020867820175514) (lf 7748299118475156291592) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513899808129212) (lf 127558113624156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330428900450345598996) (lf 7084387473004291375120) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526455) (lf 8043744299713359953998) (lf 12953526455) (lf 12953526455)) (node (lf 7986815079) (lf 9002956938666584981512) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 1062977062656868432) (lf 3391773) (lf 3391773))) (node (node (lf 1237135) (lf 14362001432) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151800) (lf 105013293121556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584211023) (lf 81369229721620) (lf 7584211023) (lf 7584211023)) (lf 3359055))) (node (node (node (lf 2751602697) (lf 107212852920344) (lf 2751602697) (lf 2751602697)) (node (lf 1044936279962468488) (lf 8043735271623384268840) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 120959097602116) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 115460666966066) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 13826023502) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443138213) (lf 864793391090106426) (lf 16443138213) (lf 16443138213)) (node (lf 16980353181) (lf 8707628889501600137224) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 945859281344299068) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 8043735258429244735504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 1564767) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1908841) (lf 93467883945996) (lf 1908841) (lf 1908841)) (lf 3309863)) (node (node (lf 303139) (lf 864776894657429532) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 90166329376804) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722695761) (lf 6936741473815424745508) (lf 62129722695761) (lf 62129722695761)) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 837755300651417628) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328519691862294538) (lf 1044940128319766570) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 6936741474914936373286) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 10940022812) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 1080969471201902636) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416725) (lf 1062964968028889170) (lf 16443416725) (lf 16443416725)) (node (lf 70926889492541) (lf 134153036005436) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12013756563) (lf 119859854639194) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 954868682172563520) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 8117396129536604045320) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 1098987168514752580) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 100059182366744) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559227) (lf 990866691188293640) (lf 12953559227) (lf 12953559227)) (node (lf 7181262891) (lf 891789696731480076) (lf 7181262891) (lf 7181262891)) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 8855419025868775440412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 14093639762) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781798484) (lf 101166478721066) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321394720901) (lf 119857706909740) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 7822257252446690033710) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626206978123) (lf 7453115184498247565320) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224719069) (lf 127556905664586) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838675991) (lf 756683905188560912) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 138552693194836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 1098953083654275080) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 1099008059235991620) (lf 3178773) (lf 3178773))) (node (node (lf 221199) (lf 1135007169977434136) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 945860934504169484) (lf 1581247) (lf 1581247)) (node (lf 13429788193594314358828) (lf 9932668948) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 878301992559493136) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 7822257249148155150376) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438002440724053245970) (lf 891817741928415288) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 93463857627178) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 1080971125167358006) (lf 11745222795) (lf 11745222795)) (node (lf 16308986035) (lf 7822284278442500816950) (lf 16308986035) (lf 16308986035)) (node (lf 51133398294557) (lf 6789140484234552836104) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 134155988795496) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 105562780467216) (lf 1269787) (lf 1269787)) (node (lf 105565532897448) (lf 1135020364117508174) (lf 105565532897448) (lf 105565532897448)) (node (lf 7986798663) (lf 9003074032256896827400) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 9003074085033454960744) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 16912449560) (lf 2214830105) (lf 2214830105)) (node (lf 1597507) (lf 945860935041040404) (lf 1597507) (lf 1597507)) (node (lf 16175194347) (lf 891794095449096212) (lf 16175194347) (lf 16175194347)) (lf 3227987))) (node (node (node (lf 79174032212100) (lf 107214597963800) (lf 79174032212100) (lf 79174032212100)) (node (lf 25841543503883) (lf 864791188308672556) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327135158341) (lf 129749620613188) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255135803) (lf 103366441533496) (lf 8255135803) (lf 8255135803))) (node (node (lf 79724123619464) (lf 14631067738) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443220153) (lf 138550948364346) (lf 16443220153) (lf 16443220153)) (node (lf 778327) (lf 103363220307976) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 1098981670956597308) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 1134986279257047056) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 12818571332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8121098345) (lf 97865930522636) (lf 8121098345) (lf 8121098345)) (lf 3260715)) (node (node (lf 1351843) (lf 981870486713892892) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 909817291058266148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323242064) (lf 101166076067876) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3514795))))) (node (node (node (node (node (lf 548875) (lf 3178861) (lf 548875) (lf 548875)) (node (lf 10773096719422698307588) (lf 6863008536317934354460) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436399625) (lf 1062939679261450276) (lf 5436399625) (lf 5436399625)) (node (lf 1153054011731837160) (lf 11006509092) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1138699) (lf 131954482479128) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 100063611633708) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 1044943972181205062) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 127555697705016) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 1597560) (lf 1812111379) (lf 1812111379)) (node (lf 16443220133) (lf 1135009369001230394) (lf 16443220133) (lf 16443220133)) (node (lf 17181671584) (lf 115457848393736) (lf 17181671584) (lf 17181671584)) (node (lf 8658067521) (lf 8117513251714218213436) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280084) (lf 10469212184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 860264503768612872) (lf 33539064438813) (lf 33539064438813)) (node (lf 132506789388457) (lf 111060070252556) (lf 132506789388457) (lf 132506789388457)) (lf 3408175))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 9298023790048298139676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 12819300408) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880275) (lf 11140628518) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 1080971123422527516) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 14362001452) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134471) (lf 1098999268176199772) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658419804) (lf 14764703812) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182728842672787832836) (lf 864770297587499024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 1135012667536113728) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 8117414143935113560072) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 127550328799300) (lf 3178765) (lf 3178765))) (node (node (lf 6936696433977169445004) (lf 8053424152) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 860277698176778252) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943819) (lf 1044912086343778316) (lf 16040943819) (lf 16040943819)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 864783491727196200) (lf 57727112241189) (lf 57727112241189)) (node (lf 130855776895118) (lf 16376127604) (lf 130855776895118) (lf 130855776895118)) (node (lf 16980549845) (lf 120957688315946) (lf 16980549845) (lf 16980549845))) (node (node (lf 85771370446980) (lf 878304193596047406) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664227982) (lf 116559910174766) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139091) (lf 9002641686692668473352) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527069) (lf 15570108496) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642887) (lf 79172890624016) (lf 14429642887) (lf 14429642887)) (node (lf 31339772715033) (lf 131956025983066) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906709733) (lf 8560181037701221892104) (lf 15906709733) (lf 15906709733)) (node (lf 3408153) (lf 9002956972751445442630) (lf 3408153) (lf 3408153))) (node (node (lf 1319067) (lf 1135009369000722456) (lf 1319067) (lf 1319067)) (node (lf 35738222010401) (lf 1098983321835044876) (lf 35738222010401) (lf 35738222010401)) (node (lf 131957302051044) (lf 120956211920916) (lf 131957302051044) (lf 131957302051044)) (lf 3424585))) (node (node (node (lf 7305658333200028598407) (lf 954870333050617872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 113260972589096) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605361377491) (lf 105015977476156) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 8707755008982864412714) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 12416606373) (lf 12214796342) (lf 12416606373) (lf 12416606373)) (node (lf 16980353243) (lf 91268592222216) (lf 16980353243) (lf 16980353243)) (node (lf 1007711) (lf 1062947375842623538) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 116557896908816) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 1135024762164019286) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257831) (lf 9002677717688710758412) (lf 15638257831) (lf 15638257831)) (lf 3227941)) (node (node (lf 4362346513) (lf 981902372551442456) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 1098983322371915796) (lf 1630403) (lf 1630403)) (node (lf 16040943791) (lf 1098959680724140052) (lf 16040943791) (lf 16040943791)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 8043600157037493141532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7046995977) (lf 860290894329774122) (lf 7046995977) (lf 7046995977)) (node (lf 140753663541480) (lf 129753378816036) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033287691) (lf 878294296783290396) (lf 5033287691) (lf 5033287691)) (node (lf 837765199679471754) (lf 1080966172666970156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443416787) (lf 1098989372571549770) (lf 16443416787) (lf 16443416787)) (node (lf 16846119099) (lf 108864268189756) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 1080977173353726030) (lf 5570453523) (lf 5570453523)) (node (lf 1098981675520901284) (lf 119859653066816) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 942187) (lf 134149546344456) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 9003056046445689634876) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230805) (lf 819747494782369816) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311917) (lf 12818907144) (lf 68723839311917) (lf 68723839311917)) (node (lf 131957033582760) (lf 127552744914956) (lf 131957033582760) (lf 131957033582760)) (lf 3227955))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 127005338443943) (lf 131951865233436) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 778308) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 127554489745446) (lf 16309182643) (lf 16309182643))) (node (node (lf 80999653353768227677749252) (lf 878304193193394216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 981897974504865836) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 5460866824533992112136) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245805) (lf 13288210502) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182981046451145187332) (lf 79172890460176) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 131955220676686) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929278100447367282850) (lf 891787497708224520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 1062964968028782660) (lf 3326221) (lf 3326221))) (node (node (lf 8117414155484147122316) (lf 864786790262095896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 860285394758287372) (lf 16980091037) (lf 16980091037)) (node (lf 15772246187) (lf 9002956940865608237068) (lf 15772246187) (lf 15772246187)) (lf 3375425))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 963862685005742120) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465169) (lf 105015306485810) (lf 5436465169) (lf 5436465169)) (node (lf 8121147479) (lf 846770192997908522) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 107214061633582) (lf 5301739535) (lf 5301739535)) (node (lf 11289668611578869858322) (lf 954858786567913518) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1126020867820241098) (lf 666607516205088776) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513900345131228) (lf 127557442535506) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18143619751945) (lf 100065222246416) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023593) (lf 138554572243056) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906676901) (lf 1044909887320621064) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 8117513259410799607882) (lf 3522841) (lf 3522841))) (node (node (lf 1269911) (lf 1135012667535654936) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601568) (lf 12819005460) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1957999) (lf 8117414150532183326740) (lf 1957999) (lf 1957999)) (lf 3244363))) (node (node (node (lf 1677795333) (lf 107212048367632) (lf 1677795333) (lf 1677795333)) (node (lf 828755251310133384) (lf 11275272232) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8929188018558074372242) (lf 111057050353732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872496543863466164280) (lf 11945934898) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10035389081661512728588) (lf 13087801408) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12685041813) (lf 1135007169977974838) (lf 12685041813) (lf 12685041813)) (node (lf 139103053766813) (lf 765686708007419912) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 891813885987291192) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 9664659472) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 105012488036360) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781927) (lf 738667309266403340) (lf 16577781927) (lf 16577781927)) (lf 3162407)) (node (node (lf 12953329809) (lf 756690502258327580) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 860288694903832612) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 91270471270436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 102265050841116) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 105014769614890) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679219) (lf 1062939679261229092) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 837759151358033948) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 927847081589604396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470319253) (lf 990907379560972370) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727732019293) (lf 120958896275516) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161191059) (lf 1080983764853276707) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675520786580) (lf 8043708263219759530048) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1990885) (lf 8560090965708674318344) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 990900775847247940) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914654638229) (lf 92367030124568) (lf 103914654638229) (lf 103914654638229)) (node (lf 11658900736126696767532) (lf 74773166587912) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7315742795) (lf 7305757406889440149516) (lf 7315742795) (lf 7315742795)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 954848890963263516) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197523471) (lf 1564752) (lf 61028197523471) (lf 61028197523471)) (node (lf 13724936103172250681444) (lf 1062940778772856870) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887652997285959254020) (lf 105564055535660) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11142328850567594819598) (lf 1135024762163740716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1753300) (lf 6789032397843495747592) (lf 1753300) (lf 1753300)) (node (lf 139105067180221) (lf 129755660517446) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 954848892909928580) (lf 85771570872336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 119860995244116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258181) (lf 990866690986770440) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 1098999263142838340) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 12214255640) (lf 270351) (lf 270351)) (node (lf 516155) (lf 76972189843468) (lf 516155) (lf 516155)) (node (lf 13429734148749317144620) (lf 91269397528596) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 734172510832263184) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 7084369471799921393704) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 50033618231379) (lf 1098983324385181746) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 8707709972986590625834) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 12215148598) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 102266795671606) (lf 12282388627) (lf 12282388627)) (node (lf 1126020317460381850) (lf 8117233999950018412552) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9335178535360133824700) (lf 129757136912476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10330428896601853558792) (lf 102264245534736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416639145) (lf 9298122896727891165262) (lf 12416639145) (lf 12416639145)) (node (lf 7047274567) (lf 8560280116893024223240) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 1099005860212703312) (lf 3440925) (lf 3440925))) (node (node (lf 1564815) (lf 14630469656) (lf 1564815) (lf 1564815)) (node (lf 9445602264933595545760) (lf 81370236354580) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584210991) (lf 990873288056537108) (lf 7584210991) (lf 7584210991)) (lf 3440975))) (node (node (node (lf 2751668233) (lf 10939105304) (lf 2751668233) (lf 2751668233)) (node (lf 1044936279962452104) (lf 9298113868637915480104) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 51132995625029) (lf 120952655151172) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 127555295051826) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520417976457) (lf 14228414548) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443138197) (lf 9298023806540972556346) (lf 16443138197) (lf 16443138197)) (node (lf 139103053717661) (lf 9002776794681489833992) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 990895278289092668) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 8043744265628499492880) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 105015306608690) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642343) (lf 6936741460621285212172) (lf 66528037642343) (lf 66528037642343)) (lf 3424553)) (node (node (lf 319523) (lf 10469343260) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 891817740586237988) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 111225898279995991999184976) (lf 8560054952304818077732) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3277149)))) (node (node (node (node (lf 1335435) (lf 3228021) (lf 1335435) (lf 1335435)) (node (lf 30239724199943) (lf 9297996768450533867548) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 1044928579018416170) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 8707628905994274553894) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 13087506460) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898317) (lf 105561169854508) (lf 33538124898317) (lf 33538124898317)) (node (lf 1098999269653364884) (lf 1098993770618060882) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329366109) (lf 13288128580) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 131954482544752) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 9298113881832055013440) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1044946171204288580) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 102258474057752) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187741) (lf 1044909887320743944) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040960235) (lf 909804095509397516) (lf 16040960235) (lf 16040960235)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1134992876326813724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 14765514844) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250566740) (lf 103365502009386) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 702640716170477700) (lf 10939727916) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384938639) (lf 837765196256067630) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694859) (lf 630578719991365640) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719037) (lf 129755928952906) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5838921751) (lf 92368640737296) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 119861129461846) (lf 1515577) (lf 1515577)) (node (lf 7315693605) (lf 7453376393276635529224) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 9002920943954426413126) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 864793387331960856) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 990896930777956364) (lf 1564859) (lf 1564859)) (node (lf 139104396091627) (lf 108861583835156) (lf 139104396091627) (lf 139104396091627)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 878304191582781456) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438020455122562727954) (lf 105015709139000) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 945849385739649066) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 100066497855542) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 8043645207327418089526) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 6936714436824497684488) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 134156257230956) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 7896071233846752313360) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 8855419056655101018196) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 6051198665889813790732) (lf 6912794663) (lf 6912794663)) (lf 3359007)) (node (node (lf 2214830097) (lf 981897974504865816) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 945837291984273428) (lf 565315) (lf 565315)) (node (lf 16175194343) (lf 7748524305053594992660) (lf 16175194343) (lf 16175194343)) (lf 3277139))) (node (node (node (lf 756683911430455428) (lf 105564055535640) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32438613270539) (lf 12214255660) (lf 32438613270539) (lf 32438613270539)) (node (lf 46734814781461) (lf 134153237332036) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599027) (lf 12348588088) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662170764) (lf 14631329882) (lf 87970662170764) (lf 87970662170764)) (node (lf 12416491669) (lf 954865383637680186) (lf 12416491669) (lf 12416491669)) (node (lf 778319) (lf 9127362568) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 8707755018878469062716) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 85764859985944) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 115461539487826) (lf 1548349) (lf 1548349)) (node (lf 66528037642281) (lf 101164465455116) (lf 66528037642281) (lf 66528037642281)) (lf 3375405)) (node (node (lf 1368227) (lf 1080949679992438812) (lf 1368227) (lf 1368227)) (node (lf 5436399685) (lf 945860936114782244) (lf 5436399685) (lf 5436399685)) (node (lf 13577380161132323209296) (lf 103365099356196) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p27047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8c20e441787c6105a22fc3e508bd37ae12f8dea94af0efc52b5039877a40e21edc1f307b541160ff9044a07b0efc81e501387d6411a7fac59d20253fb61f48fec9fc718bc7fa4fdb87d23f6a7d6c3df1f593f0629f8fc09f2b0fa47f14f8f87863e527c1c3bf1f1d13be2778f8285870f0c16142c987860b22147c201051d0a4e100829285230804148442d87d210b2213c3e9084d10961f48424866f0f0419b433b87820cea19ec3c1067911ae1f5846a86fb0efc1be4377877e0dda1bac3bf06e908f60ff823c847307fc11c423f83fe08fa14ac20105293dce04f8f7288e70fac239446d87d611b211bc1ff046d0ff61f383fc866b0f0419a433987820ce21cfc3bf073d0b8e10182e2852f080414b43fb87ce0fea1fbc3e707ed0fe61f383f888530fa4214442b87d210aa238c3eb08e10f561de83d487af0ef41eb43d3877a0f4a7b6c3e91ed9416e2a78feea04b080481243ad83d60eb27d7c3c11f5d16e60ff85b8a0b338442448e00a0af178c30750558202017411d4749905e1d22162c237047a15ac1624777905e1dda3f5c7fd0fd51e664178798a0a7178c30450518f86208a827c1eb07b141363a08822a09716fc2e0852e857f1c0415f81d8a093080c342867f05c5410e07080dd004d3cde009851901913cb66e38e9702fa3632237c3eb08dd3c261e180d91f2937ae0fe85671fe6002c11e4dd183c20e0c693c15f030d333624484811e59330e2a3858c8ebb1eec3ae4caf82c619f422b84c094af1a141bb49b58ace16324c8c5df0bba14ba416c82f1059263e4da8a5713220d144c74a5786a20d2c52b49b586a60d241a789b495c32b846618181030632ba661ccd702fa330a570cccd197205fc69349bb9bd63cdc23f8f5888df18bc23749979376265a531cdd11e1211fc77e4a5b9d5a373423f8ed288df048423749cda0862a7c1c18a9086f30efc1bc49bb93760d341a18a5a9377298c1a38ae0932f26ec4cb83411399411e08b8470a08b016411e456f8ade15ac38042d183f60b42821c387071a2bd2820c2ab1ad540fe1f5811708dd40f63428378a0772c4c518838315f540e638983d6a06f0fac237503580820202819c33b20630514040502f87ce15941fd502d9e3a3c8c2188f2aa05707fc2b38238a053033415b437b877e0dea813c3bf0d0a0dea812c5af014e0a52163c3c3058d408e1de81eb07a540866ba8d810542364280fc2c3203b17ac2f3852ea03707e4045828687b71c641ed501983fa096c19c823ea02f1c143555015806e4042809c1f9012a0a1a808c53d07d91f0e3fd87c28e831fec3a047438f5a1d0a807c51d0a3e1a427bdc5711ef540362a385671fcd402e06d8446a0130ef438c81f307ad401e38c81f307b1204641e883f1021401606c80fe875b0eb4801c71307b1400638383cc9fff07bc1ec4ffd8a761a842dd4ffb8ef21d927f2c1030e791e2e0f88fe4820720dc3c540fd8206072c07e4e1981b603ea70bce170a8614fc79e4e179c2e14ec70c4ff99c0209147134ff78a7614f47954ff5824211ca191c3b906453fce2a580c89fe3152c7f7c04701913fb604e84269fd71734013816703b11e1642487849fd336cc1228db68eab20fc3aa4fe78d0219fc2974fe581b2040210ace071c52091468240c983fa0852062c0c5001a032211dc1ff04753f8e04e84289ef707fc7bd4fe18b5610a4212801f0d0e14ba7efc3bd07b53f760de80ee9f1703947c54fdb813a10aa231c68708c6134a7ecc3b90432175c15b81c106493f5e0228111004d3f561df868d0bba1c027e9c3bf0d1e1c027e8c1f307b506c606c81ef01f106be0d781c703613f3e244810902593f3629c820c9f97178c3064fc98d0a1c027e3c8090ecd3f163f288490e893f0e34f84870c793f060fa80350552083a7dfc1a309f13ef60bb812c9f77166415185b69f73062c0ca81d89f6f0dbc0ec4fb58f7e202641388089f67066c07b80be9f631a8431e471f8e3e208431e4faf8cbe052419c47cd8f9a20dc3de4fad8a8200ec24483ec9f57181430187009f531204085812c9f4f150c1074fa5825a3e8e3b4873f901a1cfa7d0c13d0c9e3e7e0ac8f9d8ce23e6e3a687fd10653e662f0860c9f2f072c0e482c70df60cea7cac5e3058d3e461dc813b0ca20c943388797109220a2308c68309a5021604d80be8107021400580828b7b0fa47c845b98ace098c1958061047914262de85090b71182e30586f30c213e4e2cb85ba9f2316bc05384289f1f1a341bb4111822604440ec4f8d8f1620dc40e4f8b8bda111a7c4c3c305891b662f6844a8daf1b5c37786d8901f1bb42ff88471092203a6b7c8370f991de641b87788fbf1c7c3ef47918e3e1e4241cc7cf104e1f723b8c8390ee10b061e182c08fa300ac6b747238e461f423b7c8370edd3e1e3c7877b904e1dea39bc8170e6d17360a18147004d17262e685150b913e160a28141004d0f661de83d89f071a0c7c0c16d09a53dfe06680f09efb18342a3860e9ef7019411e439f873e07ac1ec43cf876a0f3a7bcc07900f6009a7bbcd750552392a7bacd6b1c1e0a8c6f94f7383fe0ae41474f718552364a7b7c1c9039e06b27b6c16902da10aa7b5c1cb03a206b2105c1f504153da647f845711f53d9e37a86ef02d60de27b2c4bb11fd3d8e02e806103b13d8615582a11ae93d7e15082a71be5) (ReplayFast.packedGroup 6 0x1bcc1ec839d2149451e14a851d047a002c0634759902a1d627ebc09b04023f5a8a2c09b018d450e1ad902883630ef40d8835b07b545061a5813b227f194419241b18e3206c289ecd8f0552383289ccd7f055237f23bfc82902be0e2c33c877e9ee30524259411f9c223dc476f411b823e046c0ec41b183de03640d8913907b23f7c1ce8355227a0b1c02c90450a3a0a540068080a27b036415d90a52277003400a8080a2733e2416086f30bd63f7c1ad83552089400e1d59002858b0d54162913780160054063513582d60e8c0d3513387820d644175131877e05ac0ec512f89d2141a896c16b06f544ae37786890d1a3df429750d380e6434a894c22b059143ae14985e521d5449e2f680e50891449614d8beca24737fc6c0829b1c7d42361c0827b211944861b5911d079d447e1b5911d8f421ec288dc09b2233169414947838526027c04d80fe8eff1e7c1b5459184f60e04156877f0f061e143da82b50dbe0f3a2c7c58f0a2616427eec1df0e721d6c7ee510b8bda442a88bc2c103aa0cf288ac07302b1444e2d682948f371d343cd50ffa1fe061a888c04100f943460a083348f3b406403e46ed8f3a1bb2239c473093d1f563ea87e521a210e2887d043058d44361f583e909a1442e07282c6a21305ac0d551079f16409482f50018e0a077c2d980ad2001441638c8506a2071bbc37984d52203074422350f986b23f7c37886f321f143fe3ad87a6a1fb1d243a84085808a021287dc75d0d5543de11582c305821bec87b50f984560b1c87bc1d50675417e072905ea1eb1cbc3e250f383da42d2863c3bf218d43c60209019004d43be0e88100a1db1d243d983d0a1d716bc22350e982da13a40d650e782e60de2872c0cb0e4906160928184a1c70f3c0c4875b0f6d421e3889086846b08d416f8026a1c3152c2c64fff8e2e3ffa86fc16702d23de286ec0bd1fd5436e0918154a16f057c85b50d980d2056286bc16702d2009a86ac16f03b142de1c590b6a1a704ec0ac500383de400a3e5c73b0f95434637484a4a08f160403a9046a19f1bc437b86d4a19b16ec865c72f1015432632b8700a18f1a241bc90c58c521c02861c1eb0ebf1c5c1ec47238e461d7a860c037016d42fe346837aa17b1a0c27386d48f8f0e4438383ce88271f1c20950bb8df20dea85cc15f216f19e41b550b58e2a141a859c5a5052142c638390aca15f1c5c30750ad879e1ab4855c80d0f6142a63ec8802a14f01cc07848458e1a2112852c2c1058e179c14a50a38e921cd2850c76d0f89427e3c28730a13b0f348328158a137034c21c50998d1e135a84bc12502a942561e7907501dd424e06b8100908b41e483385fc8ebb1d74422509183e2423e06d8100a11b058c33e836aa117016411d4fdd9fba0622844c5670475421e0f684f50a0d42162f080db0c1e3df482e8448a10701d407850818ae20ff207dc1d101f541fe33b84c2a0fb0aa47e0907b9f8e16ea300c125030d17ee30086df0bf541e60f090778e1a0f3a83ac7390f6d41ce06c8f88a0e30364830506f8a921632836c8150bfd41ae01f9069813a031a833c7b9103541963a687b6a0c73f8407850618bc63e2282fc5ed1f110ade2ed82b6a0bb15942c6504781e23f842ff50418fbe1f02819c24d1c1940a61de83daa03f07ac7ef501980aa015c0ec50118e421d7a806c1c51005400607785fd1fc31cec40d4fd18bc211227e7c0cf01e13f362f0860e9f8738042a08e109f6711f46de4fa78bc60b0a15fc3c3057d3e5e80c823a858b07fc1624f91878240ca7bfc3c3203d32be29d8fc2932f150c7d8498f86963e42428c4fb195d213e1539040909b0eec814484b931e265a424c1ff2019211e1da9000907f0f7c808483d8e2e183241bc1cd1f2d20be38a8fd0904f00e47d3481783ea3f323fec03f1f651fee1f48fe08fe700ec7e742cf83f60b3a103c1f5040d0f461da83d0856b0eec15a428383f20a0a143c1f9050d0a160fc8284883f0f8c20f47bb83ce3dfa192c3b9064908a60fb8228844b07dc112422783ee089a15bc3bb056d106e1f1841a86430ee4190420d83ea0832104c1f50411083e0fa820e85a707ec16943cd876a0f321e5c3b507950f261da83c887db0f7c1f6445d87ca117222dc3e508b511861f28460898713ec26147b98f761ee23cec7bb0f391d3e3dd874e8e771eec39d41c58ffa07123f1c7fd0fc51d6e3fe875a8fb31ff43ec47ad8ffa1fca39cc7fd0e711d363fe874c80131eb4004476d8f5a1db2397c7ad0e5d1e563d687948e431fec39047f98ff61fe2396c7fb0e59205640b88148f93205c3e44789902e1e223c1c8170f051f9e41787e68f8f20bc3e3480d907e20f23d0c83f0f411e0641f87808fff21243ff472590921c923f7c8490fdd1f9642487e48fab21243ea479f90921e7a3cbc8490f2d059640681649043203441047f7901a1fda3d5c80d0f551f3e41387ce8e53209c3944763906e1d8a38dc8370e351f6e41b87da8ddb2144376480590961bb2401c84f0dd9200642686ec8fff211c3764511900214423b1c7ff0a211d8640285108ebf200c28841c58ec607123a8c76103891c963af81c482cb1d440b240098e4a0022390c72100111c7638e80088e371c6c0044369876e0da21b5c3b706d5130627d84c0894713f425144a589fa129221cc4ff087110661f18418883b)) (q (ReplayFast.packedGroup 6 0xecc1de831d038a1edc4df89c5174f1c2c1e84a9387222a4a5c6c5150a4a192a261c56523390416261810517d927360bb80c684fb149428b86930b9504164e682ed04fa0bcc0829193185a2f3c61d8c291f62208c3e18fac939b0bd4623427d85ea311c6168c43020a09f45d649ab8cce40ea13ed18323260efc1de905b05e60bb4173827d179a30646068c0f00761224085850d1f5204ac0a88b8d04d6307433389cc8a1b1cfc3e08fac84fb309c614905b07be0efc1de8bcf187600ec2448615021609f41358c410cce273431d904d025909f65e78c0903ee0f041e18b8f009a054409589af0e7a460438d899d04fa26aa082c1050a8230b2082c4c323260efc1e08bd5188e189417182f505ee04145ff8bc908fe00ec29b853d0a62142c2868c0903ee0efc1e0862505c6005c17882f517e2300c5d38c05238e2fa45f9873d0fb6117422f84a1097246ac5fd80950e36014c8bb8bf697e704b40c091dd18012f565f982f518fd130e8c98c090986142c29885450a8614fc5da8c7118fe31ec17582f105ee18948e38c5918ce2f54608824300723ef414c91610eca1dac3ed874123fa11d423d91d118e947f622e812d0942060463a91fb893212da8fcc5990b6d475601e91d5041947de00e800f018547d601f807d002a030a8d3c03f234d47568ea8c08978f0fb47da85b6970f091410644c3978e2f3c60484c3048630b401e9193041a1dac3e18bad1f5a2e1c8f7c47f18752e1e604803d048608343b58741170d3ef608291ee970f00f410283bf07822e1c8fb82e323ea04147de51f78c4a311a8fac03f077e0f041718bdb803a031a5c3c33f1812085c1e083bd17b5130e6168bc7170e130a8eec6c70932192a5bac26d07820ef41ae44c3979e2eb42618c4705d6309a261c03d232647741078c3b16ea130a8eed1851816309c14c82e51851130e30a848102160f9460481f707661d943b587690fb61d04410845d08be3ea4095863b0c7a193c09e867709be05840ee87030ce23e84419804d0f5a071438d808f09853ec624086151f612f1e61682e9181200f45e388250eda08348eac243184d2f1e17791dd0a2e149430982f7232647545de8bc7176211f431e89970d26172c5e251d585de477408a82f7232647546238c290c2618f43518045187e068424d8136a3ab011423a91f5193e11dc8ea8ca6a3eb11d4022847d0906475464b4cad988e11f461d4bdb84de212a5c3c205185a2e1c1748bda992b11f431d4bdb881615d4604821704e22f6a648c6670c752f6e1e083bd1096317a5c3cc2d170e102c5ed4b87985a00f46048247102e1dac3e18fad181215d41028217077e0f046488bc70c4a103c1718b87001e005c1758271010132466489185182f102c60b4c91807a30241238817040a464c64a840b1921325660485590aea0efc1e0810b08fe103c2058cad05c632541758017001e302410b827101022e3a656c6130c4a0f7c60481f70eca1f6c3b1845f0b32167425c8cad2356323a8e3c3bf078616948e351f38552082a8f8c4bb083947067e385b6a30f0d848c34bbb975647045dd51c380b244428d7c60d0b11302660491c3185a0f041e1902b04ca46bc6188403171d47be08583bf0782464c1718625193d47b6186831323d715243659194a3d3123c81b51e78ef20a1a8f2c51d0b85470e8e18c08a3c7153432585250b85478628991df8a3a171a8eec3bf0782476e08a82e2a3b33e6c0aa51d7894212da8eac1a1026d474e2a691d18d8e192a8e7c8210c75473628e85caa397131423551c98c46045c24b9036a387470c62051c781360a5a8e2c08b0165470e61691af080230c28e0c3bf078646fe2d780a7052d46f63e2876d102d46ee2ce841aa373276c8dbcae706860d2c58951b58216185422e51b38b263e528d8c5430419249e27f80d3038924964928345124d46be1e083c3235b15c4032823ea357168c7ed51a98a7e083c7e38f92a34f01f400a80c0a34b1d943b587671ade1cb4404841b016611442db51a38342031a8d0c08d0ed61cb405b519f898a3f6a8cec4a72337016c1fe51998d9a06941d851978d960ec28c7c177231d2a261c58a88a32b188c3255193877e0f048c8c1210c5e0b8a8c7c6930761463640485b4a317081c8c4c7290165461e0008003050e3e1c16949af877e0f0c1de89bf135e09ec4d05185877e0f0c8bd5183877e0f0c8595181868a0d0c095904d0c7545fe04580b6a2fb0d842cc901a8e531ca43b3517b81360a3a7d1c03902563e8c106503f894e40fa8bcc4a722ef15941fe51758c3a043c22e517390421da28b8c6170c7545be3119012a2db175c2fe516b876e19e43ff51698f2e1eba84ac1e72129459e850820a88d3147c1fd8468a2cb08040ff82c288d311a425950c58c5a43128b1c6790d59458601c8206a2bf1c548aec1f10a0d456e3278668a2b3175c22985fea2af16942e151558c9e04f4252515382e61a3c269514981aa035c0135075a0ea0f42882c15f0cf20da285cc1f322090f6e32e833c827f195409f8324858b0e4c13d90b8836307bc1de80d903620f6c7c482c10de60f647ef83a906b60b12251c13d0c9e128a8a3c3a9200d0f6e0f780d90362026c8a49143077a401c1ed83a9073a0d548a35151852a0e74803514f859618cc18a514d849e38328a5ccfb1d0e094c6fe5149858e) (ReplayFast.packedGroup 6 0x315e02c808098a714e401a820e98a319a4416880080a3014438d4c4f8c2e18f2625c3531f41308e2cb87dd0fbe1f3c3e0841d000220fa38fc71f0f81308628991cc8c3318643e2442d814e16bc2164c1d875e1b4260dc82d0ce1306601e916707d9305e0958c15a09a18f2608c6d505fa1b3a607c33906760b64606c2330a5d301683687b4980742ac3554c01822e11b25ffc3eb1fc52fee2d1842497ef016c1fc4bf38c9e04f4385835107a21ecc3a487e7105a05645f8c4a517cf10243384be58d1e05cc1bd4be187220e2c4df4bdd8e0e19dc8564bd18b2e2f1e29e8bc6979b07fc0fe8270978b01948404bc1874a40f25dfc70f1f912ef67f282d29777046c8f440fb838e03ea113c053044d2ed604691f097630b4c7c3869c975f143c22f473f811a165c8d2472b8e7e1caa5d5c36d20492e963668b8097231a0c2674b8589762cda5c0c5a50b952dd62d285c695ff196c2974ad98b4610a255fc2930a3a08ea543c5af0855280e07480b893e7023405949c58e221b42493c6ed0649106e046859708351d867d8817d10461d047d4469d8b320a8c80d4699864e08f230dc06d025518663a1812a89271914368431f814a029c1bd42838cbe3dc213fc035005e32ea10dc10f05a609fc107417b898a404a048cbed020a024423a8c2d007a151410d8315063e2ebc5d28bb102f6042410787650ed61d9c3b681030e822024096818105062efc16984930c3a2ef218fcc29007a151423a8bf317e1087616987f3071618f210dcc2d01222fb410d8545007a11d45f9854523a9086e5f68c2d0a8a00f40488475020a30245e7821b043a314c5ba8b91048a0c7a10dc2fd0436311a1cbc3cd17d219b210dc1091812185c10d8247048a31045ba8b8e859b0efc1de9198850320a43384091812230b213fc1030ec9086e01c854304fe0832048c09117da04145d683bf077a086c1668bd1090a1224628828118ad0b3610d8545007a302416683970c321214241847717c22f9c5ee85490c46192c17e86930d922f4c5f28243053a166483d820c8c33086c166839706fe30241df83c1077a2f3c23f84890c32329c6508c970a92188c32582fd075e1b246308ca506360a7453d8a7d13e62a1c1b281e10e16438a30cc48908fe04241668545007a0f7c60481f70dfe075c30c820d0eca186c6558c9f06262dd45d1804d0e36025464784c5233e3fb4292846b094e112230dc47f05fa31048f68c3a8c3330241218c4705fa309a1cbcbcf090a12241cb81a5187d0e5e60482470a8a00f4106876710120dfc1df83c1077a0ec43498c4705fa1b2c3648c61194a0c6c14e85990b6a29ec53e89f30be60d941cac1e121c50b368c283bf077a2f3424284891836308c140c1a5232d086e10d8afe84ff0efc1de876b0ed21d04410812d231e18f210dc21b184908762058c4e84372f3c10d82cd188d086e0848545007a0f7c60481f7077e0f0c30b8bf3104e08341cb821b043a086455e827f05024042166c2cd17a230241cb831b05fa2f4a166c545007a30241df83bd059a0e54084839706360bf463186c9076205dc1d9c12d0e7e1f041f64397877e0f041e18ad9157609ec54143958a8a00f460482fd1896090c18fcbf304190c762a2803d041d0b3614e82218a8a087e01e8bf681230244614410d924e200a048cbed020a07340e9810d176a2ebc5d281a7007a1514084817b041e1d943b587690ece1db408187410f562024186831504420b4c3098091178a15348e9864b177e1a4c0c083988123040c08482d30c26143c167877907be2dc460481f7077e0f0c0488bab17763e4c2db86930c9614542a482971782021c2be871b043e2afa110c10907be0f041e183bd06c22eac5dd8283025a11fc2428bbd177e188c8e98bc51f260e14501822114110a0e1b08bbb175604241ef83c107860ef40c0838b07062efc7c98bc50d8e2b8c5628221859a30240fb83bf0786088410f87610e36164c043829682f70a641538bab23062f12086cbed020a0c7c61640918f560cfc0848c0907660d842cc817b05a60b3c14182870d3a1a6430c831d05660ac4048880317fe07140ee810c82f7042460483b306c21664141828705a60e5c1cc82cf0b6a0acc15880910c32186c386817b063a403218fc30d062a3094319831f138a2f3a002c00505a505962d185ca821b0d843d5839503ca1c1c1e887b70f5e07143ff810d012219dc0b249c5807a15145f8876710121da43d5876b0e821d940818779067e30241df83b3021211fc2428bfb05320d841678ff505a60c74287861305060a1c1588091138a2e043258549170a1a745ff8125072a07941e887b30f6e1d240e28159081e2e0a5ffc3bf077a049c1c889be970b0e6409289c697031a4c2dd49c5970227143254b818a2a15346528c8d233e326a4e2c33f0d260e64092817b138a2e043638b8497f7121423f803d0a8a2fc43b3880917f64614242847f0a8a306460d862317fe192c34986c7184216ec2c98597233e30525ffc549182e30725fdc2a7230a308460c8c1b0a9a188c8e84bf1841e0a6457f431f979e0c7c57fd18518150c7e084833f0a8a00f460483bf07820ef414c8361041e2b64579876b063e1d04096817b17e22bfa5fbc20f17e71dac3e183ec97e31c2c33683d117d31ee441a4bd585a61e543b04bc982061ea24e2cc09077e))) (q (q (ReplayFast.packedGroup 6 0x4b962cf85c4a5c705ac1d192e185aa0de290bc647242d4b7e0ff8203066d4b762d48c74a5b74b4c6525259a4b2055260ec6f90de6307296cd14903b143fe882838b02be43fa96bc5610b114b562be866ea5a7167c2e352d186b24852967c35524293ec62f48fb0a54f078c95352cd85ba0de2965c7030c6a19b2964c0130042031a963c6ff022204da962c4f5075e1b527cdcf9b1f914b0e0b58bc085030a0493f52bd86ae08ac95e52c18afa4a4295fc045026d4af616c8336a1f3080c1f5862f0a5d20de1ac90f9045620da95dc35b07560f5243cc87710f214ba460c8bf118214ba95cc00b002a4ade0c980c6a56b0b6419c46dd807e0202140c64f0fca0a02339c20103fe4832337c6730dba19ba959c64f0ce14ac61c286790c6a1aaa957c09f05254ab6355875d8eba061a955c00b002a07a40635235871e0d4442340b58ca248d405a52a998ea0a4c04f80f89e833d0479d84051e3941568459054a46334bc9188272a54f01cc94a52a586b6209a951d1d90cd94a861b68290a53f113c551529d85aa3eba72ece69081e397294dc1490679263e10c898ea5330ea48615297a43e42926d6c06904e532fe93580c68ddb32fc6d6840f1b41195680185c8827f0ee432a86ed027d4a2e94586d2a52b04f493f8fc59f8a0562949c357062d4a461a280b4a51f1134551528d83e24014843921f018d4a2e27884b6a51308ac1ab8270a50f3d04795527f827a49fa942c2d517814a0e0e7833ca50304ec8b3516983ca45a293fc3f10c9e129293ec80d105517de38485f6a4f7139c26a52798f320c9221cc1c10871498e2be9262a4ef0d6c90a4d5b9ab6076293ac03d07d949ce088814aa4e319441a58670a1fb43f40aa526f823a0762935c0db24d549b6328813b1f3d49ae04c809d1fc637b4222526982e605bc238526782b23e6c336526582920cea931c709131d498601e820ca4bf005c03e525d8c6a19ca2fbc57d0bed46368c68766844f157c113525b806a496c8e24001806a000492dc7290415124e37c86f30925056e33988330e9a055e0ad81b502ad49660dd8186a09f0ea482752578912088292ac3fb01c20b02929d24100ca17b46f452198a2a144c8029218a4a305bc7bc524f8e164272030c0610479486690c80fea13b079484e5237813248da926c0570965492e9179018a49303646505247967216cc59e524586ae08fa921c17306f94906032823a86570184195523f8b6629c27cec6511f3a434a90fc0dd243d48b638581e5245948f60f29220a44f0d6c2c752178df21bcc90b4d5b83a2489c1604d499a92356c2008d3c9bdb018c25783fc9bb337646998deca477194409d900c8b7316e40ec523980b2015c19e5237832202fa91ad16b105148ce7da883e86570cac11e523180ca0fea917c0990322031a901c4b507ed1f5e00692028827104c3eb522da28245a68b483cca4570d0c1a38a46a43707c428a85130f16486a914c02d19c1489e1b780a3214948961b78294a44701dc5235221879a306e60d87b2a43f026c160521d83aa03e290dc1012433036c2f7521789e21b3a90ac1ef1fbd484e0d280c4817307c407c40b58ca219c2000c0b9000202d2908c05b205d483e0b583788bef19442fb8671105a204a906c0d90581482e06c920983d20402903c09b018548165568a8b070a2a52901c01500f948061bd912d02e2031a8ffc03f018547f60f481a6a3e7016c1fd51f18c2e042416951ed83d203e28f4c109193d47763ff88290cd944ae00a829298cf0f94633421b8c3a086a648c6f9225508d61018234940714d464847618a761d82015c02b140544f689e8edaa1a7078c86951d5806a47ca8e8c03904192efe1df8bbe9f2714f47c9517d854245f2142c2a30509465e1329196a2df1c5c7ef4d47828a351a897c38d20f109fe01e827ea20b0e2c882503f892240fa874c1ed225d1f1e0f087c6a02b07b4874482f87be4052413c3bd105d07d60fa88269fb30d243288fd8a037010c80d4497892e45ba7e8c0db1fa147361ad83b0a38f071c0e880fea34b00440098990843f1514242821e850b022c2cc8284a333131421551978a9226d28c0c5610ac61c028b3c65106454586137854b04e9453627490f2a1c7026c04b8f88a15b1bec37c86311321420629085190b1141b603183f888d3073c0e481a88287005c0a184689e2709b40414de98ad20fea6a7c05f03b1351e118833a9a8309548a64d3983d2035c0ec4d33890612246f44d2f9a5e34cc6a784091a8d34ce6978d411a66101469c4d2f9e2634ba793c26701053c4e6a78f131a8d34be6a08d2e9e27353c2088f129a8f351c7934d4f881a353a7a0cf4108020ffc7ab4f419e96102c7a14d4f881e100c7a04d478822101c78c4d419a8e353c2008d409a8f102c1ff8d46a09b0ba417281aaa03709ac7f94fe5981209145c74fe381b607627e4c1e502a93ef60ff83e70ae23f9a7d8c5e50a5d3e9628381c70396135437c84469ee318943254cab814a132c2154ca781360a52652c6f30df21b3a650c1f101fd327e30b82d09937067c0424c9780723e941064bb58fca20a25d7c4bb175e2ed2647c267010118ee240863a991b164c14a4c7fa2e6083263dc5250a2e172a63ac09b05252e1623b8b8498e304d40624c67821e18745ea4c639ade106a630c61d06360b4262cc5a50529) (ReplayFast.packedGroup 6 0x4b2499f8c0d267614bc96c864104221b441bf936d26874d0c9188a94a68748c44d189f7155629fc0ee894ca4634d0c918536d9a0a3a8c9b3c4031d5d4d267558eb708063432946ce0705523622918ceab1d6e0ffc7644cbfa69201ec65f85ed0bd647cc9468265258d392e7259230a6931e2c65f53459c1a392414e8edaa687390c1ff932b9c820a747004e439c060a7472152199d923a8c7228ecb1c0e3b0c14e847d044132fe05c88e1197d1e0e2d48782997f486403d8079197e37a49a292c7a6e23d7e7518eaf08023b1a65fc5e9197d392e7af8e4b0532383a962ce3f05463a6a7b0c29f1ec2392a918ce3f1d360a746ff52198172238490c4c118df21bcc608521983e24bcc87786ff1fc603f499f9345018e08449a14c058e1a301483c5201945e113451450ad83fa08440134e57874a0dea4c4cb13161628844e48b1115b61c2409281dd06964bda479c8f3131136666cc82a91c2538566cd8e5705363852547c383071a2a2a114c70b04520f4250dc38715e127fe54789ff0702286a542c64f150923ce1a888f29d9f004400f80c69d7b15f42ff48e18df21bcc962487d8dfe17942f48fdb24d611140638ded001e4d22202c87d11c102e62cf84050bc602e42e383af0df21bcc32284f50da53ad638683d0817310142f180b90b3e171c0f8921891030d141a889b690fb21f41a888808bfb1c342fe40b99d6a03dc20280d90bc6167c379850709e202e436686c70b8e01ec109831704c24a3275ac59f080a178c2e385ed0bd6084c2a39230880b421c9b385e10bbe4db48f985c100f6180c96386f324ee167c37d81f10a0e13c436686c709ce12dc212840513574bac99544058de6141c27884b70bc21be496480c7265e480400f933f095642b49b789ab080a3aa476e8ecf1d7a3ad423e8431165126ae7498ecb1d8e26ac742536f85ce4dbc9b8c40526e13ece7d98dc4880b10142058e9ea6e33aa41ff8eb4a6df39147498ecb1c0e3a8c6e1829909122a929b6d3670c064d0c97980fd0422031c0f8933ea6d7151c2e353678b3e4d9c2e383af03d24bb437f86f90de6146c10985ef0c8a486406d86d30176064c0d0810103b23de408c8314a6d3045409b53678b3e171c1098547268601ec2f78513197d4d96743840b1cfd32fe37f935d03e232fa9a1c27304ee03f41ab913726854b7e2068e6290f70d441a2887aa56b20542fc525b8e1a17e2607d06720ed2a3e1c68383151d30361ab92df181d2c1e1ab92df0292499495a8c0c94230a6c92d475d8cf2057c3ae86ac931328441a1898891c323844454a1d960e0e141c88a1c960f28fc1c18b0697d324cc4b1422997d219ba029c0530451055e0398156926b04d40d7460189c21802499c933126a0e2c4aa536389e21b4a499c385072224ca9a8c6f90de613c49a85331889e2c22090c12108e1258627386ce92a70b549988378929b19441a29220925f00fc03e4925925e24941a8834b129924be4b0892f0686254a9b0c4f321e54d7e0e38506a6030e44910498186ae4c02479c985068a260243ec881068a21f2470c8f306862382937c11924dd49460b89250a6bb07c49adc0db01fd0f3638683cca6b304e419d53578672098419e411d840604747bc53558e160f32976c3e725d94d4e08b8136a6a3191c36952ed87d24bb406d8444a4431c2c910406781ae019a91ec70b24794d3e2d48296a69b152496b534b8ad20fda90ec1c9243917be28985ee9f2f3e5c13a534982ea3f8a979c1c925e54d1e2a392d6a68b1bfc37c86f323024b5c2f7c5150bdd4bb629092eca6871bfc37c86f326694d062d384289aaf15f46ab8f4908063cca99fc6ff1ab7026404b81d8857b1bfc15d82bd1ab54cf637f9317255e3eda99dc05f07f510e632783f10872129295bc099256d4ce62d48292a66f028c0ec53358ade08fa999c2ed06f94cae259932b004614b423850ef838e43ba998c1cf06714b1e2ee829105260e9405192c6a65f0114063932d803a04da995c1f10bbe178437d8ca1238e03f40ea80d523e612cc1f592d98bc21bfc37d89910b9a050c96c532989321234856532789e6457a992c35b0b194c8e27a915ea64313c48af52eb83924baa5f8c35117e1235637c86fb08ce235298fc35125f1427684e8744a63b00541fd531b8756401a98cc13906794c5e2d48290a62b0e3409284dd24b14c4e00a80e121494c462f192d2a3b34764338530f8e060774092930d8c6a4bda985c35520514c261d1920ea60f0b941768276a41f0b7490748d585ba18c2440c88106962352982c85d0696215288bc20103fe080c88b53038df60524981828307ce40740ff820306794c0e2f385eb0df60fac87c901d03fe0cf2980c6fb1a8e3ebc0a48de921f212ca97fc5610b154a1e36385ca9e833d0494352fd83fe07f413752fb83c20e444238be9259542760b0872497e304f432781e50e160e44423909d0f661f9c4168bf0a4b3077492c83cca5f304940f2839109c2211c92cc7b30f6e1d243ad9258a5ef04ec32892a297932f241cc50e785ba439a97acfef0192010c07e52f383aa0402975c1d501fd0b8637c86fb05c24bac19e52f18276194408652ef838e0f62963c5dd0df20de41bd820305ba0a4c0108990a55b138495640b983e24b1c022807b01714bb629385eea5d7073c1be52e9824a4a8a973c57d0ce1)) (q (ReplayFast.packedGroup 6 0x4e747538ed90912371a93dc4851d4906ce33c81b2a3cb144c8f242479d0e091c6fe4e138542384a4ddc4db0c6a26ea932c3fd00be111a60dcc1b07a1494e7538ecd08fe371a926c5d5089a17fa890c6f90dde18223c3c6f90dde18320d9c38104f61c342eb81b3056a06dc0de912083671e1c3c287a10f5e0dac0d99076825f16142c38fe68253151423f810b1f45000e09780030251492e2b2858aa483072c7c74ee382160424771521782fe060c6dd520f9b1e0a6c724476180661d828eac1a1264534963888d24935716c44d54e578d0a395a8d2c68324f5439e3019346a14b1a24907509b8e264aea823c65925793ece1a592809eeb1a3c8734c8d8bb6426a0a1c65702852f5629f91d491c31a2498447838cbe49922f5c5712481124e0fd8bd48243114c82340b980b64932059cf75024202e437c86f303e2238485285612036323436784e70df21bcc7ba86d1074a17ac81c812101721a4c07386ff0df644ec6fa924b016605d497580ff203203647d98783067617bc24950a58bd640e405c9030a0fb3a1c74084011cfd40c63208c569c2b00fc70a4c8d8c8a1632059cd551d1237f473f8d7f007a41f464680b29eef38bc1218e0c8ad715ac9294f75817217ac09090650de63dd2679ccf314d13dd60f8915d1a4a421c36686c71cba0c3c02093689cbb1b343638316848f091c7114e15a10e031a62bd3651d0919069bf8c570c822c4a62bc34f06a62722320c34d13b517ae2f581210172178c9d3939b0df6315c32286409beb003c00b808098af1be43798df50da217ac2f18df5017204849d38c568c8319048d2938b20620d726fac5eb0242180c6bbc5df0bc230768f992c698231b348af487d9ad238522f7cf75270e3ddc14d8d908bd702e409093730bde17b42f586450c824bb47d845eb8bd630442f78c1d0df21bcc36883a501b607c4273887d26b9315e1d586fb1cba485c25b45ef8bde048432385eb017212dc80186410c8a0d740a49303274e4e5a2f7cc570bde02e497f812125724b1a62bc0b902421be437985eb0da20e9406c8c572276429405c812100b207c47d94c57807e315c94b4d6d84ae1ddc3d94d699ad235b2547ca95151e27da6b4c2ab05420a9c6b44d6d9bea35b414e8d769beb0aa46fa4d998bea36629b9c0110032020295cc05b1bd14196021939e8bd74ae49d280b9024217b42f591f326e64b1a1e4c15920ca0f229d3c05926f14e962cf85c726ba17ba9d1c4a7258d4e862408da2a4632c2c1c68a2a9f6740149bc4a5ba4623ecc52d539f8a9e03229ced39d1b9a120c6de539d890e121475652b9824202e401f8081210e44da925c12101ee1bfc05c803f0102406437c86f324964ae4369524b824202e401f808101ee1bfc925539b87563ffa090c12101f94e66397880b0a114e5e37c86f30df64e2c19e82e50da14e56173833ca72707c470c538ba7160d729c8c56b04714e3e16a8a56a71b33ec743824d1c4535ee1528d7aa7170bac19e5259824a49629c4ca47131a0d4452853879eea0a747bb4df585460aac6fa45fd8bfa41da8ddce871cfe103c67d506789060fb27a5c40f08063d2a5f9c1e517e517f683385fc953b02548dd49ff93fe2a729c2ca9913f20e0c5465383823640da9c0cd6b1b6605fc705503983de0eac81c537f932629bc1a88a5ea6fb093c673537b862e4da41874327862e0c9c18a53798ad608ea9b3cedf0912372a7e1c49126a535567e185430a8a3ab266ccd55199e335423e8cd89aab4d9c244847f1aa94d9e69e84811a694c8e022849526a548ae8198d0b2456336a819d323206637ba991c253048a38ba96fcd0b04a2336a918ca5b090212247524bdb801e2f6a915c253048e339a90dc6150c7948666868cdb053a33aa680cd011d46486467f4d01a43648641ff8d00a4374d9c6825219880e103474f4121a4364d0c97985612646400c05c81210b19124e4d1922b14fd048696f85e325ba15842ba86f90de61bec28b854b092619141bf83af0d9e44dc11d9219091a139c2358e5d0241486690c84b3246229244fb8a95154e2aac0f0864f069e48829bbce2319f609146fe521ba68602e42b0921b0b154dd6764829d1c894b7e2f092df1bd20ebc89b42298afe08a2991c6ff2646177c2f086031a5e4cfc9558de8a6e715842a3858aa6e3392474c82991c194d0e9a1936f9a0a3b1c9b6c40f1d454d0e9a1840b082233fa9a1cd0b081a3aa299fd2f321de04047f1933aa64707c42cf86ff21de4bcc3c58fe30bde171a96fc5e107ce37a400c92d8a593191496452d98df21bcc3688493259319044c84e5d86ba0b9494d4d2589e2141a679c5830b022d32678cd2519de33cc2058cf09a4b397420892de997f32fc6948d230816349265fccbf0822103c7794cbf9df2103478240b39c7a02cc6bf4121a026048465f507b855241ea954c62f0241462e045829b2315433601c8cce9e1b14fc1064cbf861a1b2c18940b38b320a8c04590cd016526ae29e8e16930334ac786840f1df502e605c8cbf0bc2177c95491f300f6178c2ee86f324ee1bec0f8932322be4c8427384b70c161e0c2ba8587203626044d584b70df21bcc76792c9018e14bc99f864109561b4490c837f26854aa665f85e3017217842ef85dd0de649dc37c86fb03e24c8c99092a9096e182c07e90ef25e604042ba85871d9e) (ReplayFast.packedGroup 6 0x19045848b0f15b610845dc4affa1722e6c01484ff16522cec4e98b0b276a0d441f98aff0b1201cc8af896699072e6c6248b5f18f22c2c59d89d306a2320a644cb9b1656109485c896989fa2c345a189d506a22bfc0348073212225a2643c475096d2cae27f84fd165532161a88c791907103457f4c6d86a22dc2617c489090e31da5efc58f0b1a15949d94bb98cbe2c1a5b8c6eb0372070c37091d896df12d427d84cb16c2278c58d835115fe01a4039909112e9116e03b845a96bf328c2418c7888b70d4c57f4425884a13ec27e8b3f084a139462484e708b52d4e5cd8c8707fe31e222dc4fd087f2cd45a28635168510965cd802916be10fc22d8b53084a10ac0508c7916fa2dbc22485030fbd2dbe37986f90bc24d1a5a9c43f16be029222dc43f16be140c22d80a5814a10aa57fc6eb0372070c3708f9e88b710fc5af842508b6129c57f81d70dfe112257fc45b09562d7c0ec80a12331116e21f8b5f189213ec22d849b084a2bfc23e8b3695ff2dfc64487df895e10f40ec445b989210fc5af845a899713fc27d84b516a5116e27d8fdb0856028422d8bdf091212d459b445b8a8211f422d87df0f82132c01b83ec89972dc40ec84af07fe2ee221fcb5f1736312426284c9099630bc6428423096a140c28084e916de326423e845b0fbe1f046478b9b17060fa40148c6d190617340ec843d087e12cc9928afe99072e6c0208c81881a2e7a5b7c3e90052320c6368c07190201045b793470bc21c025b7c40d16dd32066368c070b9a04dc25981150aca3202641c3e90052312464e84891f5a23dc3de83ff180e1f6c22d8b7f190610ec3804c9d97be2dcc23e934711ee17846038700991f3eb45f14c8987fe320a642cbfd18913206318852e98db00440118136987b00349964c23880e31b2603c5630cae14ba5afcc4916be10845fec4ff096a139c5948bf9966618d45984b5f8b4e16ac28e8b5f0be22e6c0148c4909f612d42808589170631e438084a9166e11f464c4b5f96be169c2d1851d005214048d74b5f8b4e168c2d58b9b189213ec5c184b50a02181c3808b5f0952326423e8c7897b3129c24684c5233214942354ba9975240fa5e5c5a30a5d2ea628f919c883f13fc27d80950b3a107a5d0c5e120152e762e385cb0bc21c3c34187010cae2bfa5cdc40b185d2e660218c8e8fef129c6434531802e04da014c0291891106627f84fb083105ee24a817a88b713ec27e861508b500a628d85190a62144c27d84fd0fee30bc206840b07fe2e7c5c18c8723e637b402d919b094e326423e861508b61f7c3e08b9901b60fb47d68029006e2f8c5e18b89180d2e6603e802907d91fde3fb8c2e971702740134b899ab603dc49747f7881a0ffc5d0854b0a2e144c27d8ba917162e6401e8bcb173640fc2538b8907fa12247d680170f8240dc3fb848d17fa2e725e5c4fb09fa2f625d4c54b09f613f45d48bf9007a2f2c6418bd988fa1854820883e979700f428b85150a622f2c5dc82a9063a088439f8475090612246408c8502f62f625e5c4fb179620fc3de87c11ade1fdc20b8c81233e32145fec69f09c52f2e2418489190a47545ec4ba98a9648445d485132336129c61e4ba980b6146c28c853109f613f423e861508b61f7c61187c107da3eb44178029007a2f2c5d48bed17fa027421e807d180f009c07b81109743152c2a385310a2613ec27e8c89180e2e848cd803d094e327423e861507da4106820845aa78b025c04e8446882f13fc27d8597082d10660468418a787045c01353c186a24a8a168c61d05a14efe38983d4883b165c20e53bd8d4214ec2da5317a62e46fc2234c4b83c601c462553bb8e2a41c49248fcb1efa1e2c8718e1517012a1e0538a86a227019488953b9875e1b5a9dad3b31672114c4b3915d01b61bcc22453b38e2a178428381cb08914ebe008801f0185444e2b883fa9ff73fec1074f8f8e2e178c8899053200e40a41aa835b07560e7461093af18b24ed2161c5e31f1e4ecc16153b78a3a14542c65113a226144c28a8587276d16e62dc8f8ea76f401c81485e306aa0e749d78295276b0b0c7c480e104794ebe00a80dd047a3e3a313c62b0c4e1c02992c6570e0218ac2595113a0521c5c1de911323024c92889d0070bc640a49d793ab1f1e03741b89112a767037414a53b18ace08f29d7d3ab05854eb6310861f0e014eae13189b4a7531a141be53a58cee136c353539f83ce0e3c1e7508383ce113c841497b826204cc821495992f60e144ac42b781a60ada973c64f25cd4e7675e86e90ce14e6e2a385889fc3114c38687bb1fc245629cbc3d103821ecc3a49114a717079c1a190ed21a541d60f3907501e14e1e2f092098e2a183a88ac1e3222913be0f480db09de03fa8d5c01f085513be90480db1fa21784223870f0c1a183c8d58565233a13ba904c0db24114dfe38b81658bc2036c7be860d02ca111a9b4c5410fe6185c60a4f77874644b2123c2471eee09441258deea69715b43805347a3021622976d2ed0b1d4c8e2b3826ea613100c7565303978a0b1c2f6934aa1534594013904300b20b1a03fc011003201fa7acc5db07e219e48548c8c9d7b1c2475e481989b6115c7ac44398baa1c242be85ff102620643f387d908714bfe7518ec5090a370a976c26f0ace162295ec51f0b114aee68085650b114a0628f933a9b8f)))) (q (q (q (ReplayFast.packedGroup 6 0x187c32d8aff1f324d1a212c40d1845107e052806f1f9a1f4a1ebc0a50396141c03780db03ae11d401484fb088212b49d6870123a61ac432585490c0e1fda1b9c41f190231e2037c0a501b6075c0e58475005218cc37586e7037e06e40e186e106e64eb4874850709ce13648e9864b0a92181c2128443095a3f4c03784c907ae24dc2298a2e884b10f45a94373814a110401485e106e5107e2058411172d106628d852d0c9502960148425083e029487486330dd61b9c0df81b903861b8420c8447088a1784253873f087e136421d84c907ae28bc229857d126e116c391d27713e113264ee89c1130e27641c5857d202e49f4334443b83721b843ee89dd1382261c4e489d907164ac48559076883311d4212841f014a43a43758419089212b421d84c90fba27744c389c909c24bec44083c10e451f7601486330dd61b9c0df81b903861b841eb8a33142e28841a883850f9f499c208923c89930ef485c84c90e010f5e319812525460cfc1a8834b0f9e2ba458a83d71f5d1f3e300837f07164024578460189c243ec3004425814a139c3e784248af304949e0441f814a43a420f857909ce1f3e28381c70c22129c3e74579814a43a420f802908ea15e426c850722ba073420c93ad0c9615342a48607169a114c4b74579814a43a420f857908761f3e20c8448887712b421d8fd28af30294874841f0832112425684a708ea15e4391c029275a192c38085490992328c2058c768af300a41de8b7f16fa11fc5b9903b06122dea20fc445084a129c39f843f09b201be4ed8a3116a201bc57d40a589f6029422384450bc2129c5a48029269a13ec20f857d168d107e01486330dd613ec0dc81c30dc231e43348c99081a20cc23f874d02a6275a20bc57d18d502961f4841708ea00a40528471094e008c2248fb10a922d4a1f9c5490c950f5e0f982f107ad029620c844907e6029220cc0290bc210ec1b9d34d16a5029623a83e90052112425684af06e60f0438085ab014a106463c8c99081a1c8a20cc549181a1632052c449095a0f0438085ab07ea102c2088c73172e107c05287de86e711241fa8419081610446398b9706e6107e28181f118ee01f423d804117ad0dce22484ad08162df438085ab0aea12bc20b8475005213ec28387df23a61ac43038c7d0d2217d4898837313d22da451e8aed16d6107c9874419889212b420b802908322df463c85790e01106622484ad08ea105c014840d08321c042bc8c990e472e7c23f847717c6328c02085030fbe04442bdc18f026d15e62d583e90a92235220cc1cd1706141c2a4858923a63e6220bc4170832118627d8b4888331b840e181b909f61bac01486230c4a18cc20c8461275a178421d8283083e4a8c4eb441f883e0d4c1a8834b15be2964576927708a62542230c6230c4a184c27d84fd18122dfc5bb8b73021e118418187e116f21e54630441989f600a431285250832275a20fc33f1f5e26e41a283491396265493b8827125a114c4f44419824613ec0928419067e0d441a58faf15be407c5074419805218cc37584fb0372070c370866d10661d340ac911500d2103420c89391fb64e4a20cc1ed1fb63db462d82fd034d105e7c584470bc2145c96b87cf0c2613ec20f891712322da4205857b0af2106463785970e46105a20cc51725ae10643e7c0290c46189430987ce883300a431186250c26106220fc0290c46189430987cf0bea10662058c4d083e13ec27e8c6f18e62edc08784611072106220fc4fb09fa1f746378c731826043c2308839083d1f7688d8c448f9f13ec27e8c8b18aa326408784610fba1f3c20b841f083232a460f911b17852bfe1f4854d179523f61a58f9c91ab46ac29747f792d6114c5a347d38fa613fc27d8453165a036c4b547d389f62d1a3aec443088a1bec0ea84b28e7f133c26886f9220101be092806e8c631cfc7e0443f82e64262037c1bf0372070c370838b0eba061c3ab874902a61034037807718de2f5c6348417060a1f4c5fa876d1e1910963888afe805300a462484fd084a18c427384e5087d18c627d84fd167d109601484fb09fa2cfc212863122063e92318cb2b005310940148c490c621c443fb88d511fa2bfe273935f234923f627f84fb11fe2cb447e8443088e12b41f981d71fce1c023fbcaff1736312463c847d19320ffc3fb48d589fe13ec96b90e70bc232945fe8b2c8c6300a457f84251736312427f86310de6140438a8b5f0b1215942218bf88c632bfc2128b9b0052312427f84fb03722d2c8748b711662276c482890714622d4409284e1173a1bec37c8fb111aa119c3188afb059643fa5cec443088e129c1f981d10d0e135a5b8c4ff0c6a242c4ee8b331466116c0928a7116e20d2c57483c10292197c606868b0bca1c025a5cb490c6a2d2a57fcb9d15fe140428184b517362cec4e9845b14d20d6c93b916f12ce114c59c46878d0e1a2c2974b9d95fe12d45cd8b6f09ce13a459d8a2b8dd606e44e98b0b167a28ac1a8930095ff12d459d8b9b096a42e457f89d3190a2c2a212c425191212d485c8c830052312457f8c2f17720fa427f84fb13ae27444ed8883084218d44ee87110d06141c36781cd17392ee685c83e9173600a427f84fb0372070c3708bb916922cc4589890508422f7c6038c8f21da0552647c343160e2b9a5dcc3e909fe13ec5b8834b06a2) (ReplayFast.packedGroup 6 0x25de38487b30f6a20b440a939c92eb073c1bc49738e0e058426f839492d30e0c83c815f223d257e38b83d492b31a2496649518e2e485249cc5cf056924b69c8902b0c1d24ae1478919813e4cda48bc3550f0523b6121824519f5131e9be8e2288d7131c23546318a7e18c246ad2a90505221647788ed004d20e64428883004d0b467d784b6821f043c16847f78b4610aa202c40511de241c47c890b11b222140f2870326191f8e93981d88fc314a428d85ca8fbf148c28d85888fbb1f74556838515151f761c7838115f9125e9548497061d1f4e10085ef11711ca629e85370a823d72057c035041e1ca40574631806a0aa431847cf8a3a14542c4472b87861c542f187008dd70b5c19a46e78df20de2370c70b027a3e6c95940b7806605f405b46258a7e47045ea461190163ff2300c3c1077a15e653f8a95068a2aaa282c5990b75132e90b8d6103023602264c0491fe507e60fc808b0e3504ae395812a8917150c63f921a88c3042c240845b8c2a117a20bc7170c110f3635486e50bf1070e0b681ed09d206aa0dfc4db10a106e684e815480df2644307402989fa1b840e181b9037e13ec27f86e70dd600a4319806f082e2d5426589df16b20f3451a92e9067e0d4458b90b90fa640243658b5a879b13fc20b806f09f62d644ef845b14e60f3458b8441875210ee1ad9008879b13ec03784ff082e421c5ad8b5913be06e41a883cd106a1ee491a8aae88470bc47d7441f8aca0fda20bc417096a107a20bc41700de00a421181ed210e43a40b6843b0dde135432585151f2a405418481a88847105c85c806f005218cc37584ff0372070c3708a2913a22ca458485791661107e0378b2a882f13fc03784e91452139c272841700521b840e181b9037e13fc37386eb0c6601bc4e88b2916661f4c598441780de00a431986e709fe06fc0dc86e109ca2c2459989d1083e2ca21cbc4e70c210dce01f8b8a80df01bc38c871509fa0dcc25a8969168615f45a0437386e601bc28091030846141438c87110e2a0e5c37a86ef005218cc37381bf03721b843258549082e11045a984a722a6122c41c8461169e2c44517931f13b1122e5a889db16262cec50e8601146111862be883918f2328c23b8c98888300a403786ef0dea0e5c1b987150e22140428291030846105c325854902da1f7c5a944178c96152427e8b4316822cd420b844102da3e048e49037177606a400780db0185105e27e8b4509c215f4651437380de11841b98719082e12d43f0441780de1c64388871506e60cfc2308397005213ec32585490a0213243fb87cf1f5e4a7495482f1161e13ec1a8848b13d627a41c2841687af07bc1e943cd805218cc37586e10cd90dce27d84fd167e01bc38c871108c20e5c01486330dd613ec0dc81c30dc212d4336864b106a15243dc83cd06e6272a1e6c1b90dc20f421cbc4fb079a2d24014863300de18941e687110e320e5c27d83d7067e3ebc3e7c7cf06a20d144dc47cf93960d2c56f43d780de1c4401486330c4a0f3438c8397096a1fdc38a851f0a2e162428084fb161e188c27d87cf16d60f5c4f547cf8dd61b84319866d106a1ee40dc935506fe188c27d92fb071e0e1424590a513f9122e27d89c3160a0f5e2be8c6d193211ec65143978dd613ec0dc86e109fa2d945908b6307ae1f841cb43d789f613f41bf8391070a28ec7b38b02879b01bc37780290c460f5c8a98f810f9e1bc437581b90e2a1c4438c83cd146628bc4c38a17144228c42be8351070a48821e6c51f0a2e1624014848b0c4a14ac29287dd1f5e2c1c19f87e3079a2cec4ed92f916250f3601486330dd606e4370866d106a1ee446a89d913922f841e648d5805218cc37581b903861b841b9d26700d20dca3f1c9dd16a2116c53847dd805218cc0dc86e113121f7459e89dd16a22ba4092835125ed1f7601486330dce06fc0dc86e107221f8c3ee8b3b0c02276a3eec6eb0fba20e23f1cae515ce4c7c4db448b89fa2cd45a1848b14591f3e321802887af1404037c0290f9e12641eb806f09fa2cd21ebc8d508a600a43e7849900de13ec59b87e31672139c1de83d691ab1f3c014849900de13ec46a89e312ea2d8422d8a7524ee1fde27d8b6113c600a431986eb0372070c3708b1b0fee2dba46ac7cf09ce43a4037896713a62cec41c927714d2116e2c1845a9073274c01486330dd606e40e186e1161628ac3fbc3510822499a3e7c06f22ba1f3c25a89670f9e12d485c806f0fc700a431986eb0372070c37089d316162cec03987e28f9f42e48ae80290c661bac27d81b903861b8427e87cf12ee2c844f380730fc62d8a3e7c507038e42e48ae806f005218cc37581b903861b8427e87cf161a27540398b430fc70d4493347cfa17200a431986eb0372070c37084fd12e6257c495848f12f218448a9835112b21f3a3f0c4fb09fa2c841a889e68fbb0d1497d47d3824a1804951837f067e402239fc3552011132601485490a260dcc8cd8b5289172c345a2931f13a9110627e8a2c887718843118f8087af17849d683d70c9510960b9868f06f101be0378c86883f0e4430040a58aca466a037c4fb00de02945a443d78a9a152430340a587ae02940e5850709b2038c06d81d703aa00a431986eb0dc2107c2ba866910661f8c212843b07fe30ca21dc5490c66122c5cb845500fa12cc3ae80110dee)) (q (ReplayFast.packedGroup 6 0xfac1a8891a92430b14323813d07d62264489891b9f92048c278849e92270b1480188ee91330cfc1a8903911dd22560ae816311322f0494282cb1f662252487d09b11dd13ae2758b5a91bb0b1427bc4f707d6191c5a5485983ba078c42c48d19c7a37f414e8e88918b38f46fe829b1afd221694c88ee90d31c5c80f43a9842e0ada162c2c5121621a446e84b5113e07c446883eb168e04d4279849f0752231c31988851206231448388fb0ebe15f43278c5091bb0b14434801b00260f9c840807d1a5d23463828703123d231e1d1910887530ed41db83bb01de23bc1d488c6918b13f427d8912915f15f447e44bb87ce0fac6a284bb1a8521a64348863264e227a434c0250036008400988390b8a23d443e8869120d21f625a88fa90d301cc0f19295067e0d4443442c5921605dc0108013018e146429385cb096a009400d80210a4e004c483883911f622ec38181dd09fa04f43278bf1072603bc477829311960eec43e839d11ce19e40af82c5021a1e8447a88050b8a1d7c481487da01221f41ad8f3691571c5430648a7878a03bc463835506b6234445782192281223e1c58d26821b176c08643a982d60ea2443c0db0895221633c867711d521d614985ee8bff1c342ff4733819e03343994871804a006c0108013107121b61228cf890d707840b081868b3b023401a8545053616741f691e70f7921a681488ee90cf44748824395815a0e523cac54524c11e362a08617021e1e544128c948ee30c6c087878d0ee2014a169c36105a63e1c7fa47cd8f9a106a047c16b06e90146047805090cb151460c485f805e14fc8e0820a90bb02cc839485b8b2e16da42ac2d5066e0cd437b8974907b1514105475f8bae1754399c8cb168a23d2029c55f00a51a6637b86d08d2f0ee41dd88c48bef191c36b45c587ce0fa459f43ad89ce2d6a15fc5e3277503be07781b1110903be47780ef1f1e4c6c2fb8b45075a451c45088ab114e1c148a182bf111d0eb68a38874857f078c090c0cf0baa0482077c8ef057e03bc45d8f8f0bee02b40bb8021002602fc26c8b450a32149c2e28697106e0eb46c885b312150eb628c85270b8a02b40bb83e907d6243c49088dd07261a6448d843f07591a661dc80cf09fe077c0b081890ea61c9409d88868d2f05dc0108013017e3cdc28c85270b8a00848a885ee81df23bc07782be830b0a0c46c40ef8bee2d147c788bb120602b427884e703be1364012801b0042004c47c88ff11ea0584067845101de1ccc3aa8185107117de38c8f8f0bee413c42c45f7a00e17dc1d588708bef00840098177017e216c80385190a4e1a4c2e2839d075b1c640f980210a4e265414a8f370bdd0b0e17c85ee857f23bc15f8f8f05850e7e1d593be85872d14432886d089a21bc84082c310ce12d421c8868858721b42be8865089a175427f83e707d60b0c1f888690506217432883b90afa1c2400d801307ce0fa41f5930510aa01f42fb92710276355c41487970ffe459c33a86970596133c4388b5510d619f442f42c387ce0fac7a48f1908ee3d1215fc8ef057e0eb42208a7516620f0c295801b0a4e148434c85e30e2e0e7c34882c3047a0cb438046999216240c59885190a4e171434c85b311751a661f483eb1d7e3b447b28ed6857f23bc010801301820afa1d0c7090afe312a15fcb33107a14642938b5916b6171c389801b0a422d4c15f83a116aa257c3af869924810afe012801b0042149c29082c3052a05d411e9061039607547ef832d057d2d4e01085270d0a1adc14a8b530ebd2d6e1f483eb17212d6628c85270b952cce5a288f5107a227c7c789030baa11440678f371176213c05690011b020eac485483d966620f428c85272136172a5a9c1cb20c120f648185e310792cce5998b5296ab1c4c1d092ef20792d4e84d890a96672d1445d88f5113e033c22885d52001228e59988a2969704d424f4b4985aa0c3a5a3c4e916612216012801b0042004c4424b458bda0f9c1f480e508952d060e781c903552cfe2f08442966721d400d801310b201f40398b33166a34dc23f8cd6966b11ec23b8cce96670fac66a8d53090a34d2598c16d22191b6607286d8965b059c09881aa875307ac1d481aa96573dec8854b2186a60d3c4e74b1ba21637a416346b58d821ad438044718c4e11c258bc60d0c1e15946614b0f95fe0cea582c2d506792c0e3878c2095ff15b432f919a95fb1adc61044138826323257dc38522c5170e35785c295bf178495c459f8b3e168438043d995be0f62576c2b921aa31622f3d0d703d2076407f80bb1f090a3614685e720e52ba688585bc94b3169452c4adf83960b1a557cf71061929d61d4902294e7438c0634a718de21bec307400586c200141434a5998b20a4404f82c6947b04f47e29154947703641634a3580fa010c1384a2b8b4a329a408c8110bf1283e1bf8f612041213e4278e0f054a364249eca0f127a01dc4914a0f80ea01cc4c649fd8cbe4a6a4f5cedf1b260a8c726468d8d1a0df24f4c30105ea3eba4f3c51f0a2e16224f1cf0b09123bda1fac5e107ea11224efc28f01be4c5a111c10303ee185c08487630e36088c64f49cb8a4a11c24e1c51f0a2e16324dcc5170b8521162268844932b40a48e683d8931307c404e900b0dfe17a4935497984ca439c16341b783d206aa079c041278503b607681b701e5) (ReplayFast.packedGroup 6 0x6e41f383eb075a0a0c0c28163120e020447388f9087e236434283a709f60ee4328813b0696227c0ee812509ba05840aa90fd0e8a1d1c3cb87550646061c165837f06f2073c25986fb07ba23d406988cb01de1c2c98a88ba83730f9c1f583ad050606144838081058a13d447c843f11b2218c42c889f09f60ee409d834b0e6604940dc42c58036004c03e82c5030a058c040802511ce23e443183a700e604dc1f48b35024a335a1f4c025002604dc45143a78d0a1c441d384f5258607b40b586d305ee06aa162c3ad030a0f9c1f483eb210e1d7447a889f010223e4012801b0042004c41c8137024a0b120c2c90b087e101427589070c6a1c0c27b84ff086614ac28c80810c960f9c1f58677274a12ec22b8c93107610d40c24405880a13ac26d843e880b10142e2852b0a320204325843309d6241c31a8c93097613dc22b84350e0613fc1f383eb0d5620ec0c2c1850ffd115e1f38f42880b13ac483863508ae0dfc00d8521080a03bc477823f201214ac28c80810c9610cc25d859709d6058c1f383eb1e563d0c7a98ff71c7211fc0fb855f1bce0ba46338eec880b115c1e2890709d618d4219852b0a32020432583eb1e563d4c23f840488af0f9c1f5828308ad171633b843f82c60fa41f588e7087e23fa27bc4eb0a561464040864b120e0f9c48588f50c6a17148408f4088af13ac483860709d610cc29585190102192c1f58f530bb23da2219c08111f2176427b867b005214ac28c80810c96241c1f383e907d6242c47f87030c6a19dc34b845711f60a0c3ae88d911ea21c41dc8651069610cc8ee469787ce0fac1ff8f4689ef058c1f483eb09ee241c303852b0a32020432583e707d20fac8168f3111fe115c47a875d11f519ee29585190102192c48383e90cf6181c791467b8a561464040864b07d219ec1f383ff1e7d19ee48386078c6a242a2ecc16307d20fac27bc43f11cd12ee1f48f4c88b319441a2866c876f3bdc23e8f0684530d3c11441bf816618320b1c90709ee1c0c33c852b0a3202040b1864b076e0f9c1f58459168e23e447f863509f6136c2ec828311f6193c40c81bf0fe21fbc3d68501105a20ec25d88030cd21a9c48185cf0aea16c430345d9810223e427b8459120e2d1c47f88d90ca2136c27d87030cf20edc438834b259620a441587ff101a1d7c95888851205149e19f902888b3116444f410d89fe043222cc1770a56146404081630c96241c012801307d6116427c84f711fe23e409b89ba89ef058c485445982c6116433c890a88b305dc010801307d20fac27b86f709ae116406391c689ef11640bb80210026031c04083e707d64bac25984b688b3057c29585190102058c325890707d6242c47c88630e060e2c31a81df255a048c52d43ad810212da0b1c3ad02c50e5638488ae82c723fc843816321720e54477436b8e160daa1cac9070e160204012801b0042004c47c889f107213741c1836b86a249620b1d08711fe058c33e8711120e136422c84eb1206227c2e288f5072a232c2ed80d30a4e23bc27b88bb070e09ec1b587a50f1224e4306452782c619f427d83b7004a006c010801307ce0fac38581e10706149c47d828311b248ec41c4395a10e227c07782bf0e160e0c43183951175149e38588510fea1ee41e744eb810223e222cc08111f2421c44f88ff120e116407784ea89ef1b3480344eb8e1213640b1867d09f60edc012801b0042004c1f383e907d61d7c46584bb0f5a214447d82830eba20e446c88f503ba4bc225dc70907ce0fac3af8803030b193c328818511f511661c184d9004a006c010801320f21edc3ad8dd1024a20e2162c3e707d20fac6f08de50862377a040c2c5010223bc27890b88103020429585190a4e148422c8081111613dc43781e3097624445a288cf0b8a247c83b845300e61edc39c87ba8977020427b886f11160b14275891d0036004c1f383e909e212d448a807d00e60fc425d8d3e88b31164460459b816628ea27bc2270589116604082c5071a13dc45444378fb645d2040c08110f90f761f383e9110d02060408870844f13c40bac71122b9020646e82c509d60fac09e8647010222940ee81750e8a13c424f8123044e05520bac2c509d6237404088a503ba04f427e87970fca05d493f890d168a23341dd872502ba057c47592851782236c165834b22cd089e1a98351121e22c20bac2c50102032c32384eb0a320f9c1f484f124fe24342e292db089502061628647027a237432784fd07ce0fa434b808110b205d41da870b06a2493c0ac8a3d06fe1d143a487970e2213c49a886d30cea1a1440082270e4a032c21b844b11d20e0c450422782c222520bac859027a23bc1d581750e8a056419f93be81031a5c1628899122604f432784fd0d2611d41ee83b50e1607940ac9267147a3e843a287490a6a155c3f284a308b2486c40e88210ede15f42c184010102144499088528103006c00983e90cf620042cd85d91a623bc4113808104c238ca34bc8dd0c9e0b1448d87450e9a1f9441991550d2e2264489870b17cd1a5e3f291550c9e05d4385835117cd05d642c87970c8e04f427e84a109d6009400d802107d603bc47783bd0e260eac27881f32012127c36983550d0a1a5c0ba88a70fc6058c872491b858a191c09e88dd07d6248442c891b11de0eac2789009093e0cfc86d491b8c8e))) (q (q (ReplayFast.packedGroup 6 0xec2467cd891c0e0a6c72241a983520ec244ec10b02fe00cc44e873d025904ae019812b13e523360b7802686470c8c2038fa091970d0c1a88ae6919334e489b48c3a58e4ae49a148c18426172a45ed33f1a0122ee2b28dec91730a240b890bb1f1122d62a3924a8fab151493a45b98922404a24ac4951801134e30a80808853159c1ee86050faa14bc32c870086df178c38b83bd03de3ffc4a880d91e120dbc0ec85b90656105c289851d0ade1adc2e5436fa0e23ffc38b836f0146316414a93b720a5109e21484270b56134a459c6fb0ada402c1fd48b1a57a192a104c53f041122be6a092de915322241fd4107820e05e409648a7a1ea3eb2452c05904ca4222451d18918a502be0be82a5015d157e2af87629143185c18d91e91f1a280a44fc9590a5d22766b787db175d226e7d687bd0206042430b91e90a823eb430c87c10696473a44cc29d0a09225e18d810e83730d840dc48958a86313a449c617003d18667d6803b0c3122463ca8545214249d227bc5250a2e171a20cc1e50832253409d82170aea36b427b488d89ce4572430cbe113060e144c2442385fa108a38fd2890456411c10882130c3a1fbc438423ba0aa4aac11d445d83ca1c2c9364405867e254442543af946a020a08ec6170a761a842cc863d103a1de40818004817f00fc497802701ee356a040c10b08fe117200fc54109061a7c38f883e8023218403f8405075e227445c8405023a2394056807f080a0ebc00f8011017e10fc10080809117079c4a6469782760f22202c405003e004405f8696880b07f410093af1172421c20246978fc21a5a444c0631a9d221e0569094910b0e747ff45af814e16bc149487d817a47f243dd13701f121e62f58f8b2225117e085845e90e7078c03990631d79179e2b4934a8027004c2f348718026443a079c01301e50dce00983728d0f004c343486f8026301a037c01300dd218e00990a890b3004c86e48578026435a097c013025d214e009897a90a3004c964484980264b62423c013181920f60098b069077004c856483980264942415c01321bd20660098fb09003004c99447f5802645223f8c0131fad1fbe009901c8fab004c6484235802608d23e9c01321e11eee009904a8f4b004c4c8478980263dfa3afc01310911d760098fea8eab004c7f3474780263e122e6c0130b991cfe0098f78804f004c013452f802614ba399c57d22b51c4e34f85088927042430b8492879307941e446eb86ba212c46246ab8df2183a28dc51b0a461632353c70715f517fe2eb85fe8d2f07f43e9467b8e124b9a295c0cf21050af615e852a8ce700f441e446b8c5611aa336cfe517d90fd607183f48c3b05043754607874a4e3a014c0291871176600982af087e410a2e2c3b9247516a601a918a8a5b0f14479452b8b524cf2294c3512479148638592c0827f13f409f45198e0e4ac227dc70324b913de1a8924e88af188c5dd44338696434a20cc34324590f9e3859290879700946f78dfd0492336a159d3751c0d06a609a81a88433086467341639aea0a646b5407f80fe421c0b1424390f6090c46f407f80fe0acc1f3889080ff080c100816314ae0acc44b843f03fa146c294807f0832226c7ff88911d9e171c6b4827b07951066101820102c6295c22b407f840608040b18a57056601fc22b889a80ff0acc42b82030402058c52b8897087e07fc804873f06b601fc449887308322232159c8b902c63b3c80382030402295c15988e308ae10ca25dc7112179106610c807108320d846744419887e07fc100821900e233921f3cecf08650f2e0fe82011af637e2159c3870865058e0b181fd04021f84725424386860d144444163a00e080c10082431186058c25d839106ea05ac44841638796230c12181630a5a146c294852310f20d5c45988bf067e1c1c0fe81e50566211a1e5c8771186090c10181fd117e0d4473e830d061e0e4420c813511210ace1f387b28487401c45b4163a00e22dc4568163200e14b40fe851b0a5207fc29188c3116a12ec3838e25185637fc12183cb0f6e1ebc15981e510f112ee25d88b6856710fc1dd820303fe08047128e3f1cda086415982b106ca22cc8b581c50c9a4c620b1c909040608041ba816b02c62242275c03722fd058e8038163072222da0dcc61d230e086a0b1c43f0372058c10c88ac837313ac459416383fe07f46f88203040238741ba816b06ee19d40b1835f200e22dc45688bd11220d0426f81e112e606e45ee80350a863fec34e44eb840607fc100837706ea1bdc94144db848a33f2265ce7306c23912263c707273d12ee1c288b488af115c44883831169115e1c0838d112d10fe46480198ce645940ff82011f4e1bec88b80230032007c00888611202235c4828395107110d60d290f2886707f41009122880b1f842f7416382e6058a08ec20304020e9452b40998026036c1e081490cbe4d5c7f1811d013203fa1f5c3f10fa90fa600980fb017a435a1f3c65102761d243cc882d02aa3ecc3368123229d0f762b3826520890eb62538bc4874f0de41ba85ad18e90c8e9598bb522a90b162a285371c1906e63838c03079506162658f2c82c7080c100868f06f903be1ae82f91ffd034e0698d2308123be2069c403080234a2040c27b1ae9009647684c680431eec84f884c80371be43694013804a006c01080131072) (ReplayFast.packedGroup 6 0x1d545984143909e37fc6c082a91d3502fe0a182bd20e202fc0b881fd008e090c917897b25e6182c464854f05f24c1c5b588c1184214945bf86f100dd090e0a1898302e302fc0a182bd20e205c413b827321de4bcc3058b6b042e30244648c21248905c60b88605028602fc979897b21de161c46482430b96168c2cf88b31a01090e6088171817e05c42c28143057a1e1c4bd90ef04861c5c3878b6103d222f2121d2f321de25ec46487871f3229646804171817e4bcc877826f042e302497e85850b0e050c15e9071119208fc0b886050c060cc47d78bc51a0105c605f826f0b0a0af4838823f25e6161c45586fb0bba211a05fc143057a01e405f901b0d5605c45b58435166502fe15e8143017e090c1ad807b028648bc15e80bf0486182c355915f034a1b345b0424381ea03dc03d8079179a2544138821718121aac3059071245e0764121870f184208fc1978b468487085c60486ab0c1641c430787e100260cbc48440bf828601ec2c3858504861814301915f034a1b34166922f16663b3c05f875e848709b44a882bd20e222942c3814311a2457c45581a511ae232c76782e10f4906fe38781be828703f45af807b048607f42a7901b05da1c54650915f26ba183c03787f51002050c25b4b6b8e1e02cc307424384861c549ae8afd9186183a56cd113258d2316605912517591f8610b8c09047e2bf499a424396be0af4838826d114a254446282431942457c06a86cd0153471c03d8ad90fc202a430e88ca848709b44a8858525d621fc30186050b0e3f445d0935b014a2c3c2d181e904862dac2974b799c82360c1518eaa96bf03f415e85ef2036182a19cce3d1d120a8c6bf42bd857a0ce415f911a96b72724589915516190ce607e82bd067209847848b5a86e300ec6d9433981fa0afc03c8b83057a42cc19c8271074a2d7a19cc5a525420dc48c1820125d60ce4581c23f16064cd219cc33916f21bc437d8f7c97070af42d2860301fa099451d92af19410af615f82bc96ff3e5c13b4b7da05e3402465d1b9119622044e448cb919646da5b4c0f716d10af65bd8ca103e222ac0ea82bc96f74b744554b798cba0ce25bbc5470b952dce99983b096d72dac8644b71a1e603125b7c0a324491866244861896d7161c2c286f7025e1a241d84b6196c20ec21edc9b507b523b62a393b70b1a23b42e546718e1219c25b4c0f502221cfa5b2cd191dd2100c7734b358a8215144d58e1a932b167c2e346b78a8e4e6c8f286c30d6e4d1a094c151025124261be88d685170aec13740bf8c0a44dc5ed8ecf0b0e0a2c8af82cd127212c405f428b8c0a44dc76785870b0a25ec877828b147609bc88d82e512122cd2344c3bf0e023f543444909825e24223afcb07074a2e0459a82d513290a2e30285870b0a0a2c599875f12110a2e5838fab10de197c11f828b20e12d8e80d897b21de4bcc4648047267e07a481793c5018d260e023901b12f64bcc8af81a51305195e38786570e012d86172837c96bf30843f0854f17022c1c0b8485981761f8442c4b5ba23203546504b59817621625aac39d051d0dc62d6837090771a3c921417185da0df40b8816f10752d4e6ad80c6823305bc0ec811906f92d1e1e081cf03aa4bac009911b168d26ee00a89ba8caf179c1fe86570f752d2e8d68faf17890dc61b88290968f0df41d84b45839a075c07c4b3596663084583837c96670ec48e689508d571bbc35546c591120ff235cc6b90d892cc632e8700847b017411e433d86760b9419e4b1f8bc64822583c5a10d131a24297465ba192196c2974afb808e481a576c47f091236ba53acd631ace11f46b246c58d8a1c02465c8cb06962b6a52cc5e707f5197632e86590a5d16ae2d5870094af14943304a398a2a329a51ac489090e3cd24f9c5a50a5d26ee00e814a8fc7076425b87e30296046c24f49958e020df4862866093230abc21f83c3052a17347db4983818e07c46ad497b839a075c08040a98e7e1fd405449758b462e824b9cc150259179638886d285af34bc12d8213235a2f1488980651f5e197c41e85e5278a0b5c41d467f8b9619fc29749599b62103c6d446098e2a18224aac9550712258a2b9c6d30dee15cc3aa49398b3e1ad42e5492181f647f248fc49b265d247604d83a7051d246e571834b139d0cc610b8c09218a0cc42cf852e913f01fc109889e922b07440e581aa922706740c981d890c7218c1c7838d1471218e58f839314450f762f190e3007e218c1e1807f14562bb40b7874702320f741bc86ef0c1d244602d91131635243e9d690c5062924360a581d89217153494344298a8e1694132842922760a52484d0c90f75241e35d93ac920b12bc1fc48f38c0644642d28a59014623ca481cc2123e52406610823e91ff180c47942df807e016463a809b0a3a0b7c14748fb8c0a03dc01f9211014a12bc2568ba11fc6167c7b6906891f3151c8ef858891eb356c06148f380fe16142a38605218e14ba16fc07f004e08fc0b782df074d23c634f86a51d3922767028e0b1c1222746b548efa51a3b22476c6b72301234e7038d89054a3a4a43fc1cd03ae03fa121c24311e221fc1a588d291d71bc437d860c91d3005c49748e78232052a472c8e300ae01f2471c33b0ac6162246fce431d6d23767058e47053a3b5a46dc54323a1236689c8e8890eb21d42bc48d78166)) (q (ReplayFast.packedGroup 6 0x4321a0cdff09b6389211cc5e3272103be07780b3048203bc38782390782183c3068f7d0a364edc32e86b522bd03be11c83c10682177c077885886df15ac68040ef86821bcc11c92cf048208e41e0915f03e203bc01f92b7131503be0f8824126e637d489d823906821bec2f193a701de004c1e092eb238e2c1419e87d323fa2aac4d18aad152a27dc3ee931f06650d069048241276e2ddc45540bd817602f401343339bfe088474640efa6e644ec021874701de3e4216fce991b0237fc71f808b0dd5091e08080d716f908e611c824703623ffc1d580130aea29e44d18aab155a29fc381898e848f08e41208405048e004c1ae82df03e233ec742899d066508e61208405048e004c1a087171ffe48541b782f9075608e49158d77215d08e69c882391842105a1a0c24106ba2a7c2c18e86828f051c5ac4247848207c40098341078a0d7415f8715125a26741238e850666090407e8ff126ed0cce9088af31d01091e120860b0666091a57bce811d0a2bce1ff8e7e944f37d43e9499da6b63f44513908e86830d341a0899c940328041c88ab895270e0c54946d58df21b5255bc9a9070a267a4fdc9fb07222ada4c1c1310266009a47dc70b0e0e2ae2479c48909023bd2375c035114515be604856e8bcf179c36242dfa4462682009c01311e60b7c199c54f25e90b86579838714450b7e479801305be0b8466185651a010b869a182df91e60b842e0870f00260b7c199884f0dd6180c6618563100324e48af46eb8e1e10a630783dd8bc2230a199c2df15ee3a4c1998e8d08164dc2170c01305c223cc6108cc286672bdc6148e8d1d26200447988fb07b90b869a182df0666213c1ee88f3007e308417092c700b618b2199c2df15ee0ccc9b842df87ba03dc57b88f322360b7c78443dd81fa23cc57b8163057a01fc009842907ba1c3c57b898302c50f764798af702c60af403f801308522bdc7ff91c702c61aac479801318420f745d0913b204a4b84375498391e6004c82b913b223110a630184291e12260a1f4c07f035a06bc0208856835701fc1f481aa96f70e041c68a168c97153432544d78d1e135a194d1fd035e074c3638e5d0d6a0c54194835c921b406448643fb87f634ba457c8af22952cce9d6864a95ef2ccc57b934296c700ec6af44d789aa135c246903696bf178c9d34b479c220a6c7264b3396662bdc6bb4b3395ee4822375c8f300261bac8228f0922312cc67fc8cfe95ef23cc57b8b31033e02ac0098605012223b2598c8f30c0a004c598897b11d92cc657b913700261b72581cd831c020a6c7204af791e621fc302801311d923ce479860a95e32bc41538af1053a3952077d39501dd0df61d882d506f92bc67098df695b3144c28f864a942b237c50a82b29317406436e48f38026262c7f888f315b20acc90c840d11fd2b66479801313163fc415988ff07fe237c513c05b0db928561ff88fe91e7004c9db898b057e31d246bc8f311ae28541c48a2694af0a846bc4a1f809e013471845ad8b5a1c02507ccb719ba0aa468f498b81fa406c2f78013057e260e07e93b722760a4a4bcce7d1bfa0a9c7444905911224140ec4975975a310c1548bec9213103c6864901941e4b1481048ffa6563aaa46bc381071e287a464c86113151d7e3ee8af107122c52009c75f25e643bc4bd88d71192004c47f854f1202172c2d18ba116fa4d0a480c8d700261d7c5b580b30b0a2d8c68048ff8026235c3af92f321de182c2c2897b1192340481785e116c51d7e46b801304d601e43058b6b258e2b7c30786f5008e1d7a479c38d07260e1c57b48d7802603f4135860b16d6153c2e58975002603f4135860b16d60b82462c291051e147498e48c18e1e1b42459cd8f1b0610046c248a588023a62009c8a500264d0a452c0130b0a22764bd885983e222f23f0ccdb081a380205fce93017e33f218fd1131a0102fe2068e8c8153336c70184031c01004e03d8079017e02a418f801304c2182c784911b26e22dac199884f0c161d7e61082e10c5b03d407b8fd11742466c42c906887bb0b84305433386663a4a009c0a9063e182c07a80f700f601e405f807f04e2085c60482df07ba004c834862c87bb41c410b8c090c161aac58142df87ba0b7a199c40b1d190c7e05480f501ee01ec03c80bf00fe161c2c2826d04ca0c7c30286030ebe0f04009878302e22d4c2e5859f0666457c25b8499061d1d7e18f86030c0a02a41328f09223616142c380f501ee01ec05f807f0fc2213c8af92b7127207643af84b114ae172a427cc0b05322fb23f0ce9318523a343f0921110030ffc74747e191f63f4218fc2651e1202a405f8b7b1c9502a60548357017e050c0b1831f015209c411585af0c5b2e8456c431f84ca3c2447940a9817e058c054826d04c20c7a0b1d12302c60a9414f8df2863f3c245b581430b5e0c7a197c89d1b650c7e5d082e198423072054c87f017e050c03f80a90dde1be42d086ab1efa161429793ad059b18b418740a9817e471c0a1807f01520364784822f12f230745d09107063e0de416d873e815302fc0a1807905c20b3405f824310fe050c7ff807f0b0e09947d5832f19420354054875f8b7e4c8443784b6865f3f445d080a50b4621ba170c0bf238e050c03c85a5216623fc166c27116d6240215ed1831189090e73e8d7f054a37f20b8c5bf0b82) (ReplayFast.packedGroup 6 0x3ad2064c0490191228e2d985fa913b0364957489ba47e29b22bdc49b0af5206640c844291330ddc1bc828911990e2e44c8af507162c9a431c863156a2a641c889f88307060c6d281811ac5226650e8a248307060c0be8dd68f132a1c7c546dd839e1e22057c083015e1b7402d80130b1e4b1a446c19b03220762443c3c124de43422e1c0130f7617222cfc54d0b3e170a43fcdbd08ee37122d3c5a708550db62f7836d028516ae23f8890864f376443f83268b4f169c2d54885910a371a3fdd3410ff522162628a5a88db131423645e997ee466c2f4900a900320042d747d3807a1f4a43fcdd91a6612147ad431da00e0d72103c31d0fa6081a3fdc7fb0e0121de59591268f7702cc35a40af815e40a43dd486f979e309442cc489113520f682f90250db1090e01e82428f771eec2c780af2061200689385bc8fdf00dc5b147d3806a00e46b146c380b62e6211dcdc3090e3b2a073c05b258d02be04180e700fe37d4057823b00861fd4650423b810601fc43f823b238e37d489d87bb0b1e050c0f887d31002268c4fb883d024a37222d4ce9d1b76122474640e78106039c89d87bb0b1e1b0c17d82fd05f202bc42c83550fde16a242cc35d010607c41e080e722761eec2c791c725d640642d4828f157e2c1457f92c68b5316a423a8a5b274612da3f7cb5506b916a62f785a88d87492404145a9907a16a46c18e4101162162303ca5d14c20e1453b45a9844235ac7088df31b6600dc45391c48b1736dc713847f1c550cb62a3858b0a3a4daa057c0af0106400c43743298fde0b1a121c0371ad502be83280af0d861eec320824314922aa4555858f0afe3a1a193cf3b090e3cca16fca2f0afe28c2057c3270d860d7404187bb227621bc0598a3b2232181c057903506060ba491c89fd0de21bdc94540af82c6163c07382df01660ca481d89ff0afa37246c78e0d1c9205f404580af0b5227d44bf854303ca08a2193c35d065a016436183c10f7621bc81a832710e3153435d89948d871eec04185c90d9a1b0c8ae486f8f76172242ccd831b7a380401988a2909314944dc483d9d5208847064801955229242bf8aaa8f77004c04147898392069a3a3c02f170d1cce1c6888688bb0d4422e471f86ae1c7a028c3e100a1041e01981068e2f14fc44c44598e161162375c7090e651b868b288708d4f0d4437044db8e1a136a21cc44d08711a1e24493688cb7197c41e462f80321e2206ec0dd117118b6388888c8c4b17042df8013002214ba2b7c2170add13d600a8b8889df0aa431244db8b024932259c07f10911016247919487b736cc6dc829b1ac10c8e5898b150c6a2c2a186ca01153d0afe4fd8a9a8507380475582a91b050a066d98dcb05523582122c3db0b1908ee0f491c701fa47f489d8a26837f01fc3fa416585b60dd20aac07b0e7e173408d84b2821b342471682451c1503be08d847080df1c542144013821a2544077801300de05940aa857927121614059840510ee22fc1a888b682ab01bc0df816502aa1614037810d0c06457c0f893210d9a13bc16b84b700fe07fc62f8c2d07fe31720aac0ef002605545218a51021a2544523870b131a05942ba806f0e1e42145258281149e13d43c14155802603bc4c68a51021a254452381e502ca15d4037813b08ba0f9c4a68069106620a41bf874d0f2e05547d9812305960c4418686471fe22934490909713dd07fe2e0870f0f761d54864416596d601be15f810d12a2004c0378aab13460d4454a406f821a3a14086806f047607c438a816505ae07fc4a8801306462a520ffc3c10e2a07c43c1865f1f5e12d414181ff0ace4154954862f0b0e1a1c3d287008647004c4d181e511f62aac037857506462a9a11dc10d12a2004c2bc8e85021a25440098a9500261c540b28aab00de07c416b810d12a215e44d1857514fe08ec22e42d7a05e4844849423b881a101c777406f80de08ec08684db04ee0b5c07e44db847607c438a84db15f908ee305806f0c5a03f4610823a8c5b182c0378c21211501be305810d0c5a09c42a7810d179a1c5463d806e8c5b04344a880ef0026291c4c68a5111f6004c086895101de291c1a881e514e23a141e88e870f661d24316833b148604ec20881588c5b04e486c92f28ad70b643d245198cb61c02086c10d0a32098c13093428a33043427ac1f1057e1c544ce90550ace2bf2277cba126b6423c277906a880b0f0438781710c190436202810d0a3209b42c380b30e1e25ec0df80fd0b7e457c99084f5127212dc767886e8a33400c1ae801301de22b49db83c101661c3c0df8f7d0cba2002086c4050aea0cfc086835506ae03bc0098a5314a21c0c4c68a4722be07c426c899d14960a0452781490cbe12d45828a4d148a13ec93e8518821b3c24202810d0b0a09b444e451b95720e145484417956e2682202cb6b03e2101484781010c16308499d8d2e880b07c45b5840506ae105a26dc4db26b5105e03480ef002629445298703131a182c2d88a71067e0d5452381e522be13641e887b30f621d2440681590d4e04e45828a44880b3c2420b810d080a136e305807b00f22e842f090690c1e13bc37a8c210c59105e9ad840591864822086c0ef00262904077801306ba0434801937f1495043600980ef131a290c09d83bb14a20d74328888520064a645228a5313de19e438181dd02be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ac0b844f7806a082a031c4af00c50f769a1835b06ae0f742e491e1210e13dc43892c71e4e016c8cd919d222212d452d8aa5246229aa27bc4f723c2198425692c687bb1aac538871507ba1c02495c42518511e6e219879b1f6510664a78929083225ba491c05b2221226e4a18941128e1064491469780e61a5a1e5c315121e0b8c1e590271841094e6b58cb304a6363a07cd21d01f20364495487b9136292206bc0d710f524267568d0f081e3b720dfcd2d1dfa103c78741ad92123aaa099c1e9035a04c409981be948301fc3888a40848f4d0c84881f1048d14a629484191509289604d90ea86f747948ab837a8d171a2c59383931449052e55f8ee080c7018c0a541b3967a2a945858b39158e06cc57c4b4d96a216cc5a64b638812237a5aac69f243523c625593828d471a8c4788ede966b3b5c3508ed895d32ba46de4b2b95122a820dfc1a3037e063a368c6f30df21b42580c6e30cd52bf629f907b17a92bd62898fee90df309c4378c46883b023420e48d591aa3eba579ce951d2e3a345c28e9095db2cd470b437b80fe0dea394c2ab19bd14e618286d68a6b14e468645338e5214cc79d853b1e7114ce29985351e792bae2018ddc95d337242078cca8b7714ec2dd8fb51f592afe55f8d170816344a55fc411081a3b921b9d19b0bd2148c1b94a3f808e031a500cf571cd23d54775811d1e09167e37b86ef0b3d1a2e500838f071a28fa33ec67d12d106e62cc81b8899f454c81282950d16133a369c5c923c21b4a55bc2ab1ae12abe5538aab155210e45514a9b838203aa161c2c31201295e52b8da895333b8c64b453999d633f4687811d19f10b161628e010a723aa2547d20f1c19213e4278c28909b08ac88542b7856e21344b248f5818a011447a4a37890611dc7694a2399fe03a46c149f38a9a2cca4c8c3df07c23c4221bc4a1086d16766bf8dfd1c7a3a0c2ce8e7e84a33b1c70382511d0915be2b7823e8af73b3423e8ed885332abc18b41b9853206e2089c1130af51d1e388936286530064194471f8a861d1a276c0190e3d0476150811c88cb13b42324975857a25d24bdc357015d22f610089f2913325ec45e433193220a4a0d5c1e90355080e101833090e7114c439469786861a5a16ec2dd1131174e2e885d30ec5256e4ad8e0094330e0450c401b80364b924adce8d054a360a49dc85703591e260c08e92884b109454742c98f120b22499cae90b5d211e11587828997132c749437b960e0dea1a2ca0d146e0d14511465d8cba211a37fcbe91266256c1c1893a83af075c37f844689af072c26b423b84763b12071cf8b0bd6038a53bc6150c2e39d253ac26d015d29b60cb818d2031003e007925e817302e425b4a6b9676274c585841915c9298675188651c0d297675c93091a1d271e4e38d828c5f18bc8d64a5389062242528cdb3044236f2527cefd1e02100c696462fa0be18ba070d30301c203941fc462f8c5e444c289925488e712d42394a4b84d2163a35dc6af0d764d1a2ecc5d9058111e67528ead08f23a9a401d25308f649ea360c03100763322222c7bb0d82292a221c18f0a61038e222844301c64de2317d05f222618bc94082c08fef381c76382531a091d562ec8f888333175c40140df8892037c3fb401b8de6006a0c7c199031e076235ac5630d691b4e3aa86d2876f0edc785462b97ca4aa41bb83750c5649a24f1c9e31b9d13460b684d08a63002c2984a4d97ca13e2525c6f70df61bf428c48f5832a23d2523cd491e963c742048f3a943729d42f3caed274236aa26bc1d103ae179a212cb7b1436288216dc173084a0b6c26b4a458b32165c7284a439d4e34242018eb294831d543684a27895a2532259c70f0966183250ecc2d186e10345c748b9a46614221e5d0c7117108262848fc7041105c60b882750795261654a89a313ee2ab4552931f15550f2e4ff83ca8adb2b4413d8b00879746ec0b8c3cb143a16144c290290a8e180c38a80130022340446583c10f0605c42b683fd0b9631ec2108818943b26144ffd0290c810ff620f83fd002a038c3fb8446879726141e589fba052232c3c184b693f32bac1a18b1c93eb0d2c1a88adc88bb117453f456b927e01cc4c943cba0520f2c38a88eb0c1a09bc2b5898487970f2c81484b514de297c4c98bf314d527be1ff8cd0879709044e18715002600441e5860d0a961e924bfc49912fd2066223881901c60ff24e7ce9d1d361a7c74b42cd859a25424c5c5991315271e6c7840f196526fe6e58db9054635824c2ce7f130a33ea2d6d1850b5a329a4c2c40d1d0914b6056852d141226141a58a24937316645e340a1814210aa4cec943128e0d444914995a18a4eb4188495592aa0e3c4ca456b8026004446582130ad60cda4cac9630702256a3afc75f240911962328f80916f22dc4e78389137d263e4e88c8d1361263627885f6931714fc8e0820e92ff4eb41f94951861e476c18b494da4ca107a464d18d0415218643088c9139e0e0c4e3438b943a0e2a1a4c349136d24b60d080c49243444c2b648fb87fa4c0c89546c58aca1b12466ce071a0a093c74248bfa30214ba2b6c78307ee41b42b6833a859317b407282c8917342fc2974347868e2b9a45bc38f0702271a456c39d036245ea455ceab1d1a0aac6c1463f9a1a336c1548cb28c73044495f450b8c7e142c31c48a783ca) (ReplayFast.packedGroup 6 0x31430186050a0e004c00885470b0a43cc0e680c3096e037c0ff90b9032a14642d286ab02c626120cac5470cfd037e3028507039a030c2c281c7217243cc30186050026004425b81ff13e6151c1d8835f160e1a2428c865f095216942d18b7316c21a3406282ef14b6232c2ce40c3802600443028507039a030c37b80df036631ec25a80c301be004c00886050a0e073437b81b3032a11d487985850a8e22f435580c502c60cca0cac6050a0e07340e381db217243cc2c285470c06004c00881950a5e22f485f8424832b15d48628659218e065446b838b0dfe218409182bf0af201cc3538fa10e062a820d9c5bf0e8d037e2c281b3096a181428381c70a8e180c00980110b4614bc23180de8367030c25a86050a0e071c85c90f30b0a151c0d984b50186080c30186050a0e072c223837f0c9a07240ed90b90aea004c008865d047e232c58689c916264a9c584423f919648844ed869715cd080e3028507038e0dfc0e490b921e616142a38013002206cc32e86ab083225720d9c6f718f62e041be8660832b4eb418a82691329030e00980110c0a141c0e686030e02151c06141319f5e080c3c140c9835e27da061c5850cfd023e06281350316068417982ff060a0c2c008808f0992097c35580c90186421c5b540c3a772030a064c131032a062c37a804510a61b843f885d88187408c80d891d074e03240618145939e1a8c59a40c3828a3a3474e8e970186120c55a4145882e01cc4aa89488193342429a8d0f090633fa061ce3f1d1a3a7474b84830ad9023e022808f0185025e0a28334811f0bfc18290090dea0c2c18282ff05e606840c58195026a023c26a8d5b013a025c1d3891d036609d482d80c92772145c47884d108f22bcc3038b870a6a09549c641b3811e1bd4185830505e606840c58195026a43cc6ad8097074e08fc28f91e111e24ee423c81b2847f023c00a82ff05e604d4168823e89ab062c0ca86f5008a1e7220bc8b7082d023e00881950dea062c42981d9026204d40d082f305fe0c141858045204600649dc86e10fe2009c0478755013a1be426a86e709563002373c75f15e51b867b193130dce1b825c4c49b18792e1e73b8edb1c92047476e46f58dea07345c3850703424cba5c3c6f5039a126c283491f8342247a336c241015e19b25c2ce0b1b1a0aa476b4b8382122dfe0c08b7d890a0ece01d83b28d7724bc02c88868b7f15342df86ba96f7003c49792bf00ae01547dc4b6b8a8e47942c44b51a69a152431187a48c3b036430e4b339e5e3cf42408dda95ff150431e4ab78d420e624ddc9bb123118ee30a863a869f1c2c1a78c1a8feb01dc0f2870d0b0235b43fa43fd8d8e126463d91d281bf0ff406f8bfa8cff168433f4129849e04a2557c5490b112a162c789b502e129c62a1802f049e0832535caff066d28de0208fc29457421c2e44a15802624f2317cbc51f5e18ba4fdc023010525e62628a8692e7152c134905c8f5709a47f8477d84ce02ba130c261015d1af613382468b4f152424c86bd07e50e668be83610efa1eac1cc44718b4e007423848bf811a3e4c86590c08d331bc434c46bd8d7a1ac49d688be81d7079c07548c18f0e2302355c2690d55253e18181709287004c4da8907810605c2464c53f119123464e98b391676259c16e8b0a915f25745608b1316221fbc4e445298a520fb22bdc8f103b111e623c8a370af5221e13880ae828f01fc0a38f6e89ef00d48d084f690db090405788ae8d5f1b1c4f945bf8e1e152435785bf0c06241c45f412f8a921c040978b328d5b36642fa86ad156d153e6fd886d1c410b7622987d28033153c00c905b008e23444438a2b0b4a026c34283a505ba166c06142dd845a08bc16e852e91a3011c2a788d121c6172400980c291a3178c9724887808e153c42e91f726221d52439c1a10c7119762df85c10cb9219e30b810912e51fd61a683d08fdf03342eb88728fbf085c48b47d383c601cc38583510ebb4e5c83a43eb819e3f3c1f587308d5b0a9c6cc461d815e04022ffc2fb02850a1e2cc82868a531f4c3f7445d90ce1f1a08ccc0f0bfd0446244889081ab39fc4328dfc814b1c1c35640238046328406a935d24220444057826d2052099403c826b00f6004c3e787df004e187406a920d00264dac43a8af68047008c057898904ca09b4814857500d2004c3e7936b014a1172011c0af0026008c3ef873e804702bc13580790232008c03d80c701ea02ac0f884f3034212dc048875c823307c428386f501ea044437781191c2a1fd4057826d04ca221c011902900f209ac03d8575014a2f6c3af8aab13462a543ae85289163152445847f5802638542e4411183e202bc136826504020cc43fa80f504d6004c46883c314760444937934d062523463fa80130f9e31d23fac0130b1e1f7c198801d0f9e07c48028292866301ec3fa873f01363282052c1f10026163c135807b04da1f3c4a180a501ea12dc4a788d112f2026c198494f8026163c132826d014a27ea4a3d02911950296009858f0f9e09ac4a184b5014a285425a80f503e2004c2c7807900f609b43ef87cf04ca461404d8c75194e009c0638a3b1072221c279934d0fc5250e0f88ca1200a4abc2f749419d5a2194708445d80262abc55589a3152a1e0c22e46d58de61b523eac4770fa921c62428890817302e403e46ab84be)) (q (ReplayFast.packedGroup 6 0x185c0848cef09ea04741b082d3090e33645d886111a6234dc2628cbb02ee1a22046c50d0b36052c084877d05f20c0417f808d016e1a8423086870cb111860bb862515c102de69e8d590a7a2dfa046c50d0b36052c084877d06020bfc2308d3d0a7a1464663817d076633644bc8d4d0556023405b87270e5e35bc405841b092e11346a845198efa0c045d1852915f618943d585130a2a22744898ded148d1186286814b0efa166c17c830105fe185c29d86a108c2207431e84750912336461689790c061464302852915f6238428a8661913a0672301cd3104b632ea230c50d02961df42cd81030fb647c41af860508c232ec3b086611a691186350861709122bfc2b68687103e0e1c4048f93197a2a1c4bc84b908c23302286c14b0efa17642cd82f9060235746958d3b0c0633d4346850d0fe5180e18085d90efa35742cd8d3b0912052c30b82f91a560d8430191f1198a1e4c08180470e8220743f98aff02ee0e4c16990691a951a360bb817d0c4a3312330c97904b634c228cc62519de13d416985191a611966350853b02961df42cd8d37090e19621bad2b706ea2a2a312c047228900ce019817d10cd181651c852882971df417386610602176417c8d110c4a052c1348e7b0b36344c7f886048cc30b9c0a589731cde100c738462582960b9c3be85d912e62d92302c4890d4218943028cb482970b9c3be866102951a260238fed013a42440604661957e3bac2078abf1a2911b6246846d003a2f6232ec02d10cd18465e491f084b70aac2cb808d1ffa432c05b421d84b63dea058c489043901ae35086170c7a207440f8103101247c41c3850880133a8467f8d8307c602342cb86110e861cbc093800900d602c232cc68710ce00b467f4627943605f44798a6283d707ac0d34625996a0aac68c460f8a76150477d46079e36396455b8d9c899b36840be8ef282cf059c26689cb1ed918162b6850f0b75180e0be80330212185c1b08bbd0259180608e82d31e4108762a081090c2e08722f2c3bf125517662ec826720c917669a189731a0116969a188b51a0116760be8c288b371df49a182ff14ea25cc2cd8dd51ba6101c667459b92e629d417f859b081a2baa2cdc9ef19a515b629d863d20a220ba2afc26921c114d6350853b0b32141440380058ef2040c30b80048a532bec35e8fee8a33011c83444fd87c2157a27acd23054233ba274ccb10e52338a26bc6db1601134630a8a02837314fc0dc44c9a00621ea258c1090c2e305a169c1090c2e0b4a0cec19d11e2244a254c6f516d1125e29e885a88f31bd447a44638dea13d221bc6f50fe10e2e388838a82df1c547cc416582de0592218c3e31321028e00980a28853008c472441983d22d621edc37d162d0f2e03f893a876315944a642db9eea0b6a1c5c68312c10df630780b90c190aee48c8292814717240f880a30c3a028c2cd80a3048e01ec06c81f114560aec53980fe857b381c4488ea28147172485983a5057a028c85986850bc9028e1be85a50526028c94290b286fb16948c1829306fa07c44dd437da306169414987bb096207c448c42bd8a9a2dd213ec27912d1081e12080ae84070d6c05741ff875e09d20ebc567198506ce12e80ae8263151c87385890d6a479208ac70f017210a2061c013210e031205cc0c3022a02e400984f30189045605c80ab01861aac009892d0122484c2c285470c06181400886af096e07fc49c80c523ee172c32f81930b4a0f2a05cc0c30d56004c0988115143a1bf424d8f130082003c09b80b9034613a424b4115818604c424d85850a8e180c3028013002206cc8628115117a189449c867f03ae0b8c7bb82ef1499075e32f84b68367180c30280c30262126c35786ab0b0a151c009801103ae14bc45e86251272080c0d984b7095a3404789830e8367068c0d942039f0620ec7df41d7818604c424d84b7002600442c2860303fe31ea0d9d2a50761058e27284b68263030c355854702c604c45818ba512b504c60b181d70d56180c30281311c020904103876910424eb4313824114b62504309854304fa18f20b1c0c30d5609040b181b28263075c06186ab0b0a151c3018605002622f4101813083670ff46b08d6b0222364a0b1c1d701861aac2c286030c0a004c0b182bd0263151c0d9838b0d9a25fc2ba80111272251455585cb18f62ab42d1870302620c4c4d1835711fa29fa098c2cb15561c0c32682e506fa04c487b82d510322a9c53c8a8b154613f41dd8f5886fb0df4555438b87fa2514555831525260b2c1beca7f0f36268a15ec54701861aac0eb85850c06181445e8ba5121d06ce4678ba511a5058e0eb80c30d5616142a386030c0a09040098011057a19fc49c83fd02c614bc45e85a307b62d1c7d687bd0f8a35bc3b688db1c0a37cc54e8431144e380a0b1c5250c4e31ec8648a5b0d9a06cc0b184d711f50af60eb86ab0b0a180c30282410026080c31393ad218a25140748d5514b614a411081b30f7a38246fd8cdb086e466a101c0c30b0a151c3018605002600442978939128a168c94f8819095a2cfa0ebc6ab0b0a151c0098011057a080c29785a303ae30dc15fd29f1289080e35582bd185a0904101862317da219411fd1ef179d080e00982031e262872101c601185a2f4c5f7925718c906ce448819587fe380a06fcea71122382a061d0f30026) (ReplayFast.packedGroup 6 0x1c13482f90066040c8f48319063900ce046804f07c2166c068806d0d42052c308835f000e14ec134802d021207ec3d48807073616d41e2859306ba0c6464f87930e42021c14a402b800e0bfc180859b029601b4068808d0a761a843d58973005a027408485d905f20cfc6d28bb717663674015804f02ee219c23a8a1b009a367c2cb8033024e053c0a68051100e22ac2da405187c2185c08481fb02061c6c028876309fa47a404987510aba49e2019c53b0c2e07ec39e810309fa47a46b983191bd500ae00387ab00da0344350853b0a96052c2cd808d005a176417c830105fe00ac23a803280571a8429d802d005600ce0358866805730b43508481005600cc519812513b900ae31385e71e4a0aac9cc802a80671b44281850109ce271452080ef0d021a142b3809f052e0f642124009985a166c0a5808d005a01b4068809d0d4214ec2ec82f9060239840048d790ec2096c0198e5f1cb611d4262804d09f21404368869908e10136003854b04d20be417382ff0dba059c0f5824506b900263d5800782960344036859b011a00b4004804d0a761a8404a840f000e02c443381770c4a3902003c6a10a76185c15083610b3247c4002878f100e20743bd85b50c6e0a1c2bb8007092502c6058808d012a103c72040b18b3603442408475011a013404a840f185a002417c82e705fe189457d86050a52004c35e81e902d64b0c47083a70a2621ec46380d9049a244c0ce832b1c69025604a8ea8813b1a8429d84870302219a04ac06d01a20134350800902961df42cd84890d0e04740bb862519e10136004804701a2052c2cd8095009a021c04e91f10f261d044e687f2813b00240a5806d011a17641af83610c0a103c735404d81a2166c036808d005a052c08485d90806027402680b1020647a48f8831906c202dc1af8604816f399c10e8e1e81631224016873d0c3502761ef810903f61c6c38e873d103a1e4405840958bb20c0429980090296034430b81fb0b360bfc79c81c523e21e4c3c880b7146a2ccc04a8193013a04fc8cc8f1b0b26155c1f085108327166c046802d029604240fd85d91e420f8c390804d009e38dc1d68f1a812b0bfc18085d9166603442cd8a3508ea02340438a3f032602542048f1a812b176417c82e7027e129c790846b012a0de40df40b78b3603440a58009038a47c408185d9060214cc03680b701190716036814b0bb20d7c1b081bf8c0a399205bc0470c2e00b4084873d103a04b431e81770726189473290690c0100262ec80090b36052c046806d01a20c0429980b71e72104479440b792b205f405b400980da034435085d9060214cc046814b0efa166c17f8009037e05f415580330732096c3438ccd064e398c4bc8f1e837f369c20686ec801301b406886a10bb20c04299814b011a166c17c8009037e103c6bc8a5706c216640028611100e4ef42fa84cc837f1a840be82ab0ec200cc1cc8687090e397c73081bf04b6396a0dfc13f0812181a09fc4a708d9002603680d10d42052c2cd813f02fa0aac308835f204a04fc03680d10d42052c2cd817d0d0e0aac046802d021207ec3be80088307201c9de413f80da03442ec83010a66052c2cd808d05fe0cfc09f81798912360a09fc6a10c2e00b408481fb10ce12c431e840f0306053440e881f176e2ecc081880923d247c41b18387027e368c4bc8d9f07c6165c9de87630be6174c2aa8559124d04fe3ed861703f60f9422d917509722a1c6cf8597277a1d8c2f985d30ab204fa068c77d060224244b98a5c80db01b417c83010efa06fc18082f900da1df44b98a4e80db02342cd814b0bb20be4068860f02f23a3430b802d02121224417856d0c320ecc3de87c10d36040c41091e923e245c41ef840f00da49c40fc877e82f302343be85d905f23bec0bc898081a30be42ec80d10efa260417c85d901a21eac6cd4179880625cc77f40d185f2166c0a5861702f20234068897302ee0714134854b0a7600b408481fb044626d42c78553143e004c02386250182021c04e8a4508624042111c55f02f107166ca84031b2d05e617c877d197d0346068859904f205e417c8e8c82f314ec0a586170b3602340fd85d905f20b9c18083df09121fcc39e840f081a1d8c2a9855f140103460a5859b01a2166c046802d029604240bc812d0e7a040c8f8835f05f236543028e4e82f3166c17c830105fe11d4243848113c630b46ca8e4f1dea14a457d86250a2a145c33040d18a7602de0848489076502362cd814b02121df42ec82f906020cfc286808d1a5a2e545c9860f1a46122405b8279011232e4312817707650226244803b07be185c084856d105e18641d9869b0d2a1ef43e081dd02f2040c41091e923e245c409d90b70ca21e8c3d387a10f32071440283250112165411140b78efa0be40468d230a1a0c04696859b0076052c30b801f09120f7c2ec860f17262e5408481fb067e33b42cc8fad0c320ecc3de87c10f7e07743bc81030ec6208440491e923e218f48b8813b06ce0d9434d80b7031207e47dd828501a2174c2e240b78ca61d5c3a987990ffe156c192408d8efa0c0417f82f90b36052c286808d05a634f40848cf705ce02dc1b082a10a7a0ecc23a8cd90c562a2a05bc2d302fa331c67b8361021202dc150804706e90b4e30b86a105a600ec2448aff10461f0c41f42d38d42))) (q (q (ReplayFast.packedGroup 6 0x7600980b5001a00744d98acd03ca0d340578eb521221ed4564881509b500760f8861c801b02d4563800d01ba0074009813902aa08bc55791ba82ab004c51d934d04e904e6009813914764d340028272827308bc116826321220fea06ec0dd04c228ec88580231185037600e802318ad00761e2828b010d003656380b5087e003406c8ca10f16008c00e813904c2097406e8989122241f206ec1f105a6037439f41398f1601e406c8ca103e228ec58d921f0df6055425b401d801a0f1419f878b01b232845ed833121ee021a006c01d03d2036400692972009003600681e901b208ac116920b200a098412e8285033e0a5c473831281bb0a7c189400d803a07a400680d900260a2c06e8217045a0d8c05d816923da0fa40df826104ba04e41878951059618a4126814315662a0c4d2870d068645a419040dd81b24a5c9898b1b1d1e47b401188a51d19007606c816b003a08b41d180dd065500761d180d905820a2451d86f902d607a41bc829f0e7e091a006c0d9078a0dfc006832510c61f7406e836300f2091a006c37f01b2004c115822d065207a41b08363001a007414680bb02d20f2c8f6826104ba092c4a882cd0a2e0d9415889c486cb0dfc4248143151a0e1455a4363865620ac1234361865208b41bf80d901ba05ac195c1e9130621f4082829f004d0ca61bf83c510c60c9c342885d01462712193c3c5270a0e3450c432581b228ec16080a30da10c661c785fc816b0c644e98b0b0362450c52a835300262b342bf8709015e400c5689029200e42441aa839d15922aec55e84ff0baa02d2145c0d90456411c1ab84ed14760b0419480230a960a2a18ec0af1a150c6658e81b1159d0be6364807f05f10c562bc852d1249057e0af836880a301445bd42f980a216fa098c05102610b9e028887285c7014453642d780a2169a097c051025d051e02881468267014409942d380a218e215dc05107b903e602880f88567014422142b180a211120c7c051031d0a8602886c4853f0144937429780a21062143c0510b3d0a16028888c84b701443fd424d80a2170a0aac05102a9092e028890c84930144482424580a21ae211fc0510fc5088e0288b52843b014435b41fb80a223b20fcc0510cad07ae0288a5883c3014445441df80a222220ecc0511fc5075e0288d3883a701448c0411b80a2046a0e6c051203107160288700837f01440ec41a780a215ea0cec48f1161066692980de816f121405b419383c6429a0b3c8d702cd060e5f284bb202a059e4fb8a931655053e4e4807114bd053613181d682972c4c4ae88fd15b504fe0f089c88257114c22689648133026484840c982860614064412782122df2092c051094e115a08ec241015e48ac092811d04aa09247174125a456339c685824b023b00149c64105862a001418840ef977e16b2068cc630ec902de2418dcc8163008c07e40a580a20aea04ec0730e9a1ce454d9114812b17841d88b3e8127137c33b816103c21edc3d8875b0f5a2034435818920fe1304052810b0b6604aa048c0832685023626b86a881170eec0cc406d81b601b4889808a810f021c4fa89d2810f27e44f2406d80da03d406d81cb01160b5c99d808715e9022e07a8d00810f1af413a406d80da227428e80f503962262036c0f5056648640368411268901b607a92190566036c0e582d7080e237a028cc2d00a2102c61b405180da01446168c09077e07340e983c1078630a460591bf186a42cc8c28291051e310c5d685930a4a007429e82ab05c63094045831b184e021c15583bf077a0bfc3368bed09ee2bf41c88a8881170aac1df83c1077a29ec53e8383070a22fa036c05100da022c0468c4118522f3c0028c2720362e3c0a889af078e02444d18c09056230a41df829f0b222702048c3bf0786266c1c089ac811b022c13c8051039a074c048884f0119022e13c8051185a0ef437a80930cda213c5f68bad0ce6022c3b5872d218205dc2f2409380a20bcc37a8c09077e0f046148bad184a001414f8361184e0c6c53d406d84f201442d8806d0dea2404049830b05e630a462385351849024e03686f5024619b42d8805104f224046168bed00562eb2036c5b104f201440e681d300da0244725808d8156021e0d389f70b3a2f3a036c00500a22f3c6148c2700da30948c9810505ea30ec3b08c4680db30a460483bf07820d8418d8ad680a301445e78c41010e02ac0368c2d077e0ef48c982f1187632b4623810b0a823eb43e088210766463c90d406d979e30b40368bed12ea495c110821f188e11d411f91eb187d01b60368c2c810f30b4082809100db0c1c002886e80a31bd46208051185a30dc20683ff171e248c618402b8a8a00dc105876b0f8620bc3b388090e5a1d943bc8a11005613aa035c04109360132028c0231689013e24488a0809b003c09b40338026241a015c1df1f760a1434e84eb0a0a1384382888f0eb24562004c4a7083d001e03a80771251001600380050bb23aaa003c5d9000e09a42a58005011a100c2c685651d6d00160038269000a17c42c7400581a201b40a580090542166400281828013166c0a5808d01a201b4350800704d2185c004848915fe1a1c40e810323e20e1c50a858e8013166c0a5808d01a201b4016809d000e00244b9802b02fa0aac3b0825b00663c5c78889791e2900ce2cd80d10296) (ReplayFast.packedGroup 6 0x47e428485b708ea1a842c984b705f614bc0b78e53076e3c0c233842c800702e40288ed704820004339876b0f8600f419580b91dbd000602886ab0056090410d8003018603547538e0119fe360c29f817f000203a475140d581723aaa061c00304360144355802b0b0e02e412085f11d4e38047558cff0a7e082c061840501aa3a941168e7e81ab3a9c06a818105fa3a32105ce010a7e048c158820b0ed22084756869f195e143c46440d59c02048c20282eb049a2a62001c21b02460144355802b0b0e02e41208013050603147538e011d5633fc0bb90870a7e0a9c7468191033603549d58e7f02a24744116876b1d4a1d042028dc700050356700853f02ee33fc091817104c61014178824d1dc60352131ce010a7e05dc7538ead1b8e1a7c826828484371aac05c801304c6086c14188ff1b7a011490342638d56380210dc0510d5600ac05c816f1b7a073c0b883031d562bb40b8824104c609fc1058767101217c410d8ea684c709042f882fb19fe051401791a9119246cc750421b8e263ab20f0c02f219901460158d01017201442c280be839b0c9452841139d4a224470440d5992e0ecc70040bf82de480a028c71506fa035402880b90a0605bc0158585002602fc680902f07ee129c0f0800b0226296c4b3812f889e2ca206ac013210e031438a80b902de02fc009837d1f961aac0158d01205e005499c85ef057d02062c38013002204bc3879194805702e4475826504da004c040833b1a8e098c497802a810309b404081b904d6086c18b4081802602e4136826b0482009c040911105c614c423a9029039a0352040c013004e0dfc136826b017215d41978315104e004c040889a865f09ac05c88ef04da3a14413857881030204197888b089e05bc54b432f889e05bc5584081889e05bc540402b8d5602e412085f1065e00ac0408d831d56380427781b90b2e16646e38a5b1d4225e472040818d56122404081b91c21020605c833709121aac1588315048217c42a291d10ece20244c580810372393219bc1b926cd020623a82410be2082424b869301023b044428a8680570cbc18a86ab017209042f885751b7a372c6d98d6109de06e401585971b8e296c6dc89791b810cbe35582b1062a099435580b9048217c41978d831d563804277898b0b2e39044998ea0865f099435580b9048217c44328e0f17a226e470289331be50c5613286ab0172090418a85ef05020a0c49981b9023e3eb424487bd112235bc6b58e051c1e106c21792111c060ffc05f4315802647d210dc26d0026010410d807d00b62bda10dc0b904da209c4758013043502fe35580b90482004c7038315017e01041978a6126ea481c477432f84821aac18a826d1d0a02fc05c88eb002611d4888853104360b8c81140bf9d46381c6e1889108ea122405f8eca862b1aac70380b91d9209040098315054e4dd447780c5240e3a4c02281a525fe0af218acd0501723b243558e07048217c442f85970b323aec722816f0b790a667648e07054e0bec749421ba222351c46541eb9c0e16ac6e141cf817205bc88982651a0106e60dc81cf017209ac05f849d0932004c8fa80c8839f06e405c826b048202fc23a8a750026009c81480d5119629d405f8475093206e4120826b0172004c247849d004e03548cb8585096a05bc3eb919b05e20cd40e78427065e224414c41cd8af20c5414188911ad5009e008803f0fae48dc3fe81cd11d2009a06ac8d901a906e62a48a75128502fe53a854912861c54009801106fa2144028408187e6187c009801100a21c54097405187e618843098549232a3dc405c86ab04821bcc2f085e300a209b417e8303096e128415880bf1a0207ac00a831f03721e5419b87651d8602046e141b99d5639bc752853f054e06e410d8e4106be4d3a19bc795081a1d946838ccb01031f6c040431f8fc2381a0cac65b096d01462f08549232a3dc4355824100a20c2418f826515be2bdc0ca82999cde3a9471387711d3d065614c81951c0d0a6644887950b161d943b7829907fe014c18d8e7285333ac423f8dbe80a3178c2f083f30c3e2e342a48f7101721aac009895f05320d1c18f826500a20cdc3eb8874863f0c7c0b843479d0a39fc57b840d15be33ea198d34d0f9e279c16b432b8a82419a194d10713bd0c966d98dcb054e36ea045c27104ee01642b740298052022a044c02901110c86014900c862700a440742d380521c92166c0290ffd0b0635f86b303890ac615883711c010ac601e80391b790a3602d8274851709c48e182768513224470342859b7a3ab432e8e6e84e702e447c426380ae4442126c80310fe494a125c25d1c0d08be7a88f4f236a378a116c151021611ec7d1422b894e12da0aac2f916d504e609c8353069104e61a389da824327ec54240dd83be0fe200ecacf001a252c00e8ac91366078c09c8acd0e12048416e8a5501ba2b0a09ccacf136600344a58073003a2b24067844f0272064c39a87490fce1ddc219927f15762b2c8998a550b060d4c3ef825682732b3c006894b003a2b2422789b30fa62b0a00ec01d159a178438a800d06fa020c080c3db1a010076006894b003a2b0c0808a5500ea17c42c78acf0afa081c6854101959e0376814800d12960d6455d839513650076006894b159e0b744d9400d801a007453440b58baa2112036c06d0201)) (q (ReplayFast.packedGroup 6 0x381c00085671d4615147d18489155e3b2a029c0191c52097c9a14019867e085c00c827522c2000495d40199ce6085c19f8241003209c4703831b1d461e543b2876f0206014c0878eaf09863b0a00cce7304d63b1c00c8211060e3b2a00cce7300323b2c108c04f1d4500662ba833f042e09d413881671d2600642ac8e730636042412084991d4600ec2008eaf14d62a0c1088225055e08ec3c982cf06be132c4ef88c4847700ec3a0812d071a401c56e421182121dd43b987410f2204b41c382ce82cf0064135804308ea3a8c23f8ec30c464b1c02d919d094e01f42b491cb20162fda00cc12325fe099c742826b1d8e09747148e7304763b1418d8123060e3a4c0c08019210e191c1cf89f7141a21541084019860e3a4c12e8e2904ce3a14739831b0032215419a826d1682059a00cce8500322bbc5098441137a0d4448d4019860e3a4c2a88ec51d0a1a94764828b003227dc1c783891412281c1e9895f038e0dea00ccec5060e3a4c3528ec9126a022c220801922360a1c2bc837709960e3c56a428b941a022c8f1423b82463b2c11d88a0850b093c67e426d86b20f541e986f103924d5a131c2fb00fd039e073807c84b7151c0e7422f8e7e03d414f4197845e4e6a0c6c18d032e06fa12ac03d0d81093601d80392451001e003856a8467147428a81ce83a7403c0e9423183a6073a117d3230b1d08b6385870716d908ae1548e048437005c81b4211864e0b82105c68b0619073e2c680010b1106ee4f08b1916ba2fcc5ab416b9c220884756415f927a33f20aec56501bb2abc000906e806f00dc018803d1961022e19f88690116004c4ce80dd03ce078c4d040dd867e21a40458a95210e0cfc434816b01ba057c2d8808b06a2267c4d4841702b9057e06e85b100260cfc434808b133a421c0b589a715722a7c548851b03c6057633c90b109b243ca06ec15f0c15022e0ae815f03760cfc0b584ed0026022c1388277046224bc3eb828f012f2c0c547840b119d022e0ae81bb067e073c04582ed1f5e025c009801102ba057c108885703da4e1c03e80dd1a5d022e0af833f0116057410981bb0026004418882d90f4a48220e7c33f037604d417982d082d706ec0af816b22424b8a0b5c16b0376022c0ae833f07464b8c42a8b490b4208cc44f41bb867e21a4465408b82be022c304908718f64d84325408b8bc205740af8013067e073c25b808b124227a421188d50516070a045c1cf0bc61be4379815d02be0cfc045830b0375073e00980110c8619243d241bb8376178c0ae86f90de60cfc434815f210e022c0438551232a09320ddc5dd02be242c305417f964226641a88a6482bf00040aec33f10d21902019c0010065025e118809681ab0b2c0af40c3827a078c03980c2817300043054099946202e406c8013126e261c0f18099145a03544f88071147a0fbc95385831452312c9d98703096e13c4519412987e2113c20940d981aa27c416f80df130d035606a8a21130e28c404c8bf3145903565188987025224dc06a8a2f01b2282c41b87ef140903564c3913301a904a64c3871925a2035606a8a0a817302e42938a20817328c41a88986813328c405c8a210e160364505865f0292261c0f2835107a21ecc3d787490eee1e7c04c80130e2a24dc03987d3222a113c0dd8a290bc2071433a812913e2160c12b821713fa2c141658a17084a0da2094c0990e2a004c49b8a31017228844c387d3089e28a42f0837c813302e45108a31130e0d4438581e507a203645058a2f0afa0b744bb8937240207c404c8a31145e15f405c8a21130e0d4406c8a0b0cbe05244f8858f00ee1fd410b833d160a02bc2128d2881bf163c03b831c817302e406cc98701ab28c4328834b01aa28bc2be9263072a19c410b89371062205406f8a0501b20b1c88585cf24023af206fca310696035451786510afa19c441a87b9114e288438c88290f2e1e141ca89371fb21c8a06aca3102760ee400989370866078c3cd874505961e1406a86df0e161c0c5108a331f1e28144fb80cd056a0b4c13c827b02ba4ea450b40d59462004c49b84330e961cdc9c588fd144215d47c78a05019a4e1c0c9844f1451030e22783ea811b1c1405f882d011a19ac42186e9256902fe382881310820f3205cd30b141502de76382551a09015e02a8057056502067428d051b863a8c0948ec280a3331465882a7197100ae0008013051a07fa001c4d5234d000600080030056073c4a74001817223ac0408051000209041268891016d0206001801300222d4424780808007014435580b90482004c00180bf170a23747058ed7054e3a5c64d8dc701bd02fe05b8003017200043558241017e294c08f40bf80a2004c5b840b78d5600ac18f40038be202e401586ab0002000c05b8cdb1c1e384401887131f6a0caa05bc00300a21aac70540038002090406a86730006030c05b85f10ece202424b87650fb6014401585870172161405f849f096e1c540b784a1045e290c256902f002a096a05fc0010482030c05b80b900a200ac2c2817f017e290a0bfc051005612dc2538a4281ab01440618dc6816f02dc43240c38006090400086730ece20243b587c3005617c406188650e261f5423a8a5d04563b4a061c0511db200ac02881cf02e21aac2f88241000219cc3b388090006125c05c8aed0b0e1614009801110ca) (ReplayFast.packedGroup 6 0x3e60c280f881b306140d780d881f306bc04c405180a213a415482a51a5503ce01f9069234e03cc01192c681e703dc2f4803f095e088a06bc3cf20ee08b2068cb1108a6257205bce0119b6103c70640a382d629440518e0f04423aaa051c087044207d475080d11b05021e6b58e051c021f344174037806e09fc3e88ce080fb04ac597844f12d901de02f902880c720e42e681be80bf00140f787190406018c02f824124560d5482781b101ae08da031c013244d017e02f835b1491017e803805f115a0d6c057805f014607bc0a1839d01f1017e1ad820300be004c2c78063099206b49a2406380be004c2c793450406486481981b10bd62d8a02fc0130ca9014e2f593910891013e34f84b909c500ee28e92ae803301f400c402d891a40fc28f8ded22f2017c1594019807600b400c848d1b86018c0278e8500a601dc237404f9b86013c703806304823a8c09287950ed61f0c0438fad1d95021e031800100320bf403f8330809f018c01d826906023b1c7658ea30912021a00cc04f00fa370c031803b25fe021c763800104be09a47148e85016e0062027c04f00fa370c762848700c6090415e40818a8e07aa03ec02d092200ec25b8077894e3402031c02d024a018c2b284a707ee163c12d816e80c700ec680404f809e3b2a016c03b01e611d403b8ecb005a15440438ec700c62a1401d80f300ee3b2c24e8dc300c63a1401682f500a5018e002802d8076341407980771d9612746e1802d08ea01f476387f700c501f607980771d9612746e1815d010101de03e81031d86185431980f30076043c6e1807726dd043e01d936f09363b1401d8d051c0e29c47428ea3005e1e5400f8215029a3b22081c11d0eca040c31980f308ea3b0c01d80871d8e01dc0878dc2823b1dac3e180f308ea00ec6828e07005e150c1f68ea281e73b0c01d8d05009e3b2c30a80f31c0e00bc2a1811d1b86042c24081370eca1dac3b487db0e82208422f812d243612e40bb84df0d2613e47624137823a370c0798e07009e3b2c01d88db00ee1fda08ec11d024b3b1c01d936d1a09047601d8d0501e6381c0278ecb1d863a8c23e811d1ce60494714871f0eca1f6c8eb9174824b03cc0278ec31d963a8c23e803b0ace0492099c547047504967518e0711220884466825b05310476761804f1d963a8c23e80f300760af417488cc821f0bfc74280491fe60bcc12f8e73112e38a2079c04f1d9601f601d8ec31d4611f404382251d8d013e01d936f02ba340201dc07d1b8600ec1038a75015e3b1c1338e070072018c23a84b7007601f46e18a751d4611fc9d18ec280773a1403e8dc31d4606540798ec7021e39cc01d8ecb009e06cc714403b80fa370c087819501e63b1c0578ea3007609040b38062821f01f46e1819501e6043c17a8eca821f3a8c03e8dc3032a3b1c01d8489040e018a03ec041015e01f4011810f1d9601e409282631d4604dc42b811d09063b1417d81a125d604ca08ec11d1c0e01f405780231d4600f4763824100c504de08e8e0700fa02bc011810f1d963a8c01e8ec7048228dc761847d00c5049608e807d004603ca08ec0af00fa008c0878ecb1d8e06cc1338e291d0a3a8c963866705e639cc18d878d17523b0a087c303061603ca03ec04100fa02bc02d810f023a381c0208017026e421c02b8ec504823a8c44892c708ee120c0008ec3033a3b2a087c05b015e11d4751810f023b09ac963410f815e090414440578936015a079c0f3268602bc4438bcd00b24b1c8888571222637b406d8ca108c612a2079c251021e370a05bc54b023a340405b80f2823b065408e40f38a96159406e80f300ee04761798dc281e7129c5ff90f923220fdc176842105b502de68088bb11c5021e7518d050aea00c40028e85016e018e751857500c6370c9a1840f258e03cc765811d1d0a043c33381fd040a010c057824b1c52050400c825d1d26016c05783af07ae045c043820b00b6089c1d7411790ae07a48fe80bb045d03ce2ba8ea300c6370c9a192c700b614dc079800505d60bf47038e731d26205c0848765192e1f6c0c0817d1d8a24bc24c80f701ea12dc09284a122ea3b0a079ce85021e081417a80af0496006471440638aea4d0c96389230aea018c7658303093a0bdc185800d110e0abc5a592c680c702bc03c8013008215d475181ff1d0a2f3433392c704c2381c125830505e638a47398a6b06361e34761811701e63f0c031846302d204ca130ce850aea081440b88870ed20eb441084d11d8507fe00282fb05d2381c7498e73102e185c3b48821112a265c34981fe823b3414130811c83ff1724764411d8aea047475184891a0a1b0c15e41418aea0474682814112f6043a0a0cea308023abc361805b0aea1e0c0578b0f03fe05041b992ea84bb3a8c02782ed1ce505f66c4817d05fa3a4a040c1951a0101de761819501023b2c0028ea3032a01dc751847f057901de0858d0500ee186211dc1eb1a01020609180811c0e089668082118a9607ae2b281ce832b06540578ea31d8611fc120826b0579065653a8e850046004409181eb0a9203740dc848f0a3a15842b184050662163c843909b05823b1497f81950f120d120f5d01b040e381c75181111d95043e9a1810f1d46048c7af919d03d63b0a087cf5f0ae2221a029c0191c5239cc19f8109048234140a8805304ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2a9400e8b0b0052079406f8b39001a175c59e80ef0631007600e807712cd007601480f1003a037c59c87ef167503c606f8b3900ba20dc5728b3b01d70e5401440df8026259c02e800101be113c9c38b2881bf004c4b380df161600a43e98b3a81bf004c4b3802903c601cc02e8001104e44cc9c3833f15ca2ca4869844f21463f3a02ec01900ba004c4b3812f01be01742f080af0201037e38a805d99e629a406f802880a721dc029402b805602a2029c23700ba014a01ec9fb0046035c132910b00461f5c13580eb11f208cc14985ef007903ae01191f481af01f400c40d3894e086c8bc40c9815e057a054c00501d6034c054800114ea035c0098575127a33f468680c5155a03243508d0e81d703ac054ca75026615d405488c081af08cc53a90c3210e0004002801316ee0d740698787127a4b8c3af8cfc81a7392c0a182330f0e31d4475872a8153032400085f10a9203c434980fd219e1b5406e93ab0aca0bac181800501ae02bc06980a904124d22069c0d30a9d035e06b8e4a81a70d04598810d01a63fa40848b7f043e14f470740fd8e1e15243588230819303c406484b30e1e15243598230819303c400089c30606001417e80c909320fca078c0f105fa0bac00283fd06063b547548e991cee37241628b8281e3153411982f90b9503be9238aa4803735840bc8d92800704d425b819f00fe06840c58003003602ec0eb89828007000c23c8c71096e12bc68040eb84662dda06bc70f01dd03562a58005150902f603981930f96105201ec0bd005100c6018803d19b5034e66d8cff1a12087c66540cd828a2ab205fc2fb05fa127a05ecaa9128a29e43f78aaa816b0b8c298406b804601aa00dc1c90035025601e81e080b3077409f4057860a0c1c6e6404d80fe1b4a020c30b0a7100ae13981fa803707540a3400f801e0c1404a80af2222016444380010439003e888800f061602bc109802b00b6015c00d85c9061602bc1358213238600443888572801f470c01580b5012a0104443800f009a151c2148b6b093a0c3c82487468057470c04a80af000200ac96340b5a222015c84390f30b9102560578a750575024e8cd8bc502e10236056896d0b6625c2036c06d01f900a601489d3016a277404a89d9134617242d98093132616044ed858f0c6a3d7425b808d03e602f4409882d09f60cfc09c8423201102364ed80b513ba02544ec85b3139219041c7808c817b02544ec89930b0202d44ee85b30e0a228c2fc84530bae24a430e89b08127024c05e837f087502f604a89d913b615f405a89dd0052274c31a8093134616cc293808c812702d44ee809513b2268c2d9802913a61c144e4838f13b618d42be80bf105a19a437186e910221aa2014c019016a277404a89d91106114c226892913a207c406d80771392024c04c84f3096a45744ea86ef0de6402c22483ef178a02f4543802906fe0e1489689c0817b05b47c0846503b2077c24880bd08d100a64ed864f076a02544ec80b513ba1c144eb82c90cee26c401485d70fd60b3425287af036a035a049c09513b2114c49489db089a274406d8475016a27743e383910f66024c3f3882d13ae13948ae86f10de612d4224852113aa0fbc5e289b70c9e19ec252833f26b102d604a89d9016a03342298227125103364d1931b139202544ec9087013244bc3da88150f6620b41c6813f016a12d44ed89d50afa19ec21c8ebd110217ec08c864113a21b942e785b1136226341d280e5225209f44e040b593a60334843809901a6136426e89d7071616c40ba809513b2268c98d89c901320e3405a89d1225e1ed440a87b10f021c344948453020645b413c905f1361034e4d1931b139202544ec9087013244bc3db838d01a624a422980ad1fb9034e843809901a6058431689d681a7268c98d89c9012a27648438099225e1edc3ad838d027e061c09180b313464c6c4e4809513b2421c04c912f0f5e1e7c3d9882d071a1c4406684b702ea276c29089b70cbe071412286750d0a041406a89c0819b421c04c89a32636272404a89d9225e1ed440a87b3105a04fc4ed86450c661c342be86eb045219a429092d513aa264c37489b7067e108c32d8ebd0bf24a744f4884704661ab48bd8af0812b004c494809513a2113c00c4095819a4a9404a84b707ea043c06692a5012a12dc00980070106264c7c789b12112245c10c89b6812b264c4ed85830026001c04180cd1f1e26c40f98929096a275409489d10bc242d49a181630466025465580a105421122066c0cd01a64e1c4e840d3802624a406789c913b61c2c06681e7089e03ac1f783f113aa268c3998099210e12d44ee89d3098e0e3c31a87b30f6e20b439c845901e226dc03480d30846291a075c9a3002624a422780cf085e27244ed870b0e2a03343998099210e277426387b70fb2415c4c740cd939200043208125002624a40f389db174e1edc39c87b30eee264c2ba8007023a09644d880cd01d6004c49489c903ce276c0008641174e264c06687af0f0a15d41a786e9056a0a6c4d14125802624a40f389db174e1edc39c87b3105a1ddc00089930aea1c54003852b04ae274410b85e1229a02641a783e70c9a193c4db81c51fa627544fe868313820b2c22e89dc823b1edc39c87b30eee264c0098929000e14ac12b89d1042e0b22087c0130121040e1c680ad0559) (ReplayFast.packedGroup 6 0x37c998409d8232034408c864101ce297c0148b13096a00348438323162a1c0c0f680eb0cbe01e438a914d0b06113c27d815b161220cc09185e1270e02740e28233138602ac06b41198c82297c0148b13096a00348438b1500f2160c087883509f5045e08a807881d703ac5888065022d03ae56d807901d62c4a08bcadb10960d74014813b00f2078c07381590e8a1e5c0578b13072a44fc588821702e104562be8709021e206c41a939c821f1cec3a7819303824452086cb79137e12244f540d58076035201bc011006d02060088080821300440b740898a76022204ec1e30139039e0a7807881c300ec07340c981c220f202dc05b019902d605a80cc8177026455580ad017502866aa8e011d5a33fc31e917314e1018600888f880a309c401d8274806f00dc17d80a8806f00044fd81710ace011c2f881cf0a96018423a849b0142001c4ff8037141e347c6908d1b00a23472050c0f300c300044fd81710ace073c2a58047096e0184050804526f6068487940a180020284030c56705de3ebc9d88061047a063429840a1a0521c542b381cf0a9608cc000816f11d618343c38fcb02860324889823912a60a440c188d4812b13140bd84950a4a12ac8cc80a1031e2e2202ec255012a0172081d0870085009e08180272685040e0218103007a000c0d280471b8e06440cd800d096a0a846804103886a010a028c69f1171004e009805081a3004c0684101802647fa064c0130191003e009800e81ff004c15b408d8026023207bc013115d009e009802681eb004c0a5407d802601f2079c01318e1023e009808e81cf004c35d408580260212003c013000d036e009920681b3004c3eb40cd80264442060c01301810316009893e817f004c49840bb802625ba041c01312f901fe009896c80f7004c4ab40798026257203bc0131289019e009896280c7004c4b8405f802625aa021c013018900ce14e80330e2d004e0098246807f02bc67e403b8026020c135804301cd008e02291a2802700ec0118005007e0bf4009403f81e603d40f8803b004602bc03c80bb05fa01fc39f829723f62cb201dc023000a00fc01d82fb002603dc07a849b05cd004e00c801d002500ee011801d000a02bc00c807900f600ec03f8105022e03cc009c143002500ee011803f00be00ec0d280f2807f008c057807900f6001400e803f01ee03d4031897b00ce0bec9178dc7037e003405f84ab047d019e36b8e4b0199018e01f80f501ee02bc03c8201086e026c6e3873f0236019a01fc02300be00ea009c01315524d749474023803200fc01192c7124201dc06c403f81b607c401192c726ba02bc01f8989179a08bc0318a250c5e29ac07f406381b6441c03180e081ff251c011936481fb39e46be82a31c7503ee18482808173004400980b9010503c609e8b42812300442e440818002414a032c0b90023004c008801d0e2a01942a38001046202bc048867e80cb4b1c00e8081222605c404080651205037e0009386810302049c340658026004400e85c101e2178406f817100ca3ef40fc40f1803a444c0b880df822a02ba06ec0051cfd02c600e8196807702c401d935d258e248406cc01911964d9201dd35d0032037496380d922264d0c6508a3b23e600ec03640dd80264a3c55440d983e215a495c933b01f6092206bd087226a1a42063c53f041d02ce33186650cce0c4a036c01d0585019e24f800c80a30314028405d849a36d2023c54901ba08cc28f85230ac20b5c05980130046163c0aa824100ba011c181826921de06dc0f8817500da101456c8475013207340cc81810665011e059815d01ba159c2b085230466147c16b805d0026163c01180b125e609bc0238067061606ac0f88222816702cc02ec2fd00ba0c1c2a4803d25d902ce06e85670a9202cc18181210616017401e826e816702cc06e85610a4608cc28f82d7018e031406c40c781520172059c0dd210e158429182330a3e0b5c06381af016605740e181ed1fb6231c22581d30e2a035a063c49d210e2b62059c0dd0ac2148c119851f05ae07547b584791229017606e856700b902462b38170801300242b3825b00121c3c306800116be0dba02ec1b902e100ce7e3820e801300cc53a801d0e1e18342ef80dd11820bec387860d0bbe03746528f991a0213c4004804d94b60032015c001163d0076015804d00ba151c15d801c80bb172412380b300ba421c805906b26b9017602682470a8e144c60e404da5a6171c2d1804d2016478412388f91839013602e85c9210e031402686c706060362026c5c900ba1c44026801d02620aea02ec5c90b8e4b4c38886cd0b4605d428381cb088e035a00ec01d00560cb4048402b80de1c54015401d815e004c2d2400d81be0074468801d161600345529231071e421c59e400d818e06f400e8b0b0052079406f8b3920ee1ebc3cf87b70eb603c42268b29001a0abc0f8805d11ee2a9407e90870c5a05d40598099166e1364805908d031216bc57c80ab1cae20e470c40fd803a2c2c01481e501be2ce483b87b5102a03c400685d701de172492d840b1d55031e47b805d01e2037c59c844d165200342eb801d161600a40f290770f5e1e1415a8279154a09ec57c80db03e203fc848803f13121cfc06383a302c903c606f8b39001a175c00e8b0b154a03c48438099246230142be8b3a81e3)) (q (ReplayFast.packedGroup 6 0x360c6c6830505de0c24121811f112635f2008c5b1000200441828309002a2e1405384cf003a124403a401d860a0a0c241811e802316c41828309023e0a0c1218b85003e004430985b880230c14177824314ee007a002c0050b62007400880210066122401d8cfe8023001423a85b1000200940a180b50021009600e8305007600bc67e401d800a16c40008069003a0044012830511550096002847d003a11d400080690022012418280251b02362c350800b26a500961558cbe802316c40a182830022120c6b58b8500de068c04c401d800a16c4014801d00430a042448282803b01a4574848902a20372002cd930b62047c1558e9d00520014745805702a200ec68740179bf60aa46be400f8456361a000c0170002003c081801d02862e14141800d0906121407d811e803b000400780410002040c00b80f9001a0c1c6e34017896a000400786470e221b3c34085f7074a421c0218015052203240158018802b01b42f7830505da0ce44df89eb01fa21645bc400189b2421c27884e7008600a404c800d002a005c8038001071a0dac05d8d80802f003484380990086003c3658305021a006c13c80ad07560e94029807900f619f402f4015801e421c0218019028617bc1d283290055003e00a800f05f2002436386c9003a038407c401580c2003c00e800901c200ec06c8317074a316404b400f801e0022005d087228e002c00a808300722c9c386807308a6005c01c808308a601cc19f834d068629bc577802516ba213456985d71fc200842ba821700a1009601c808308a601cc0f180c31f9e2d9c39888470f061e141d48ad2802b002c8a39087002a011403387ef072a114c5628ae3022a0cfc0bf8847109a06ec0618b22802f07943ae4015a10e018c00a82dd00150056843803c8017421c02580bf08a60062004d343001200740098047006200dc01a805b048234044d5831f00ba08343b587f90016034c026400b8466016c23a84b522ee107c0058015002e10bc4488475004a13cc27280c108560a0c05140259d5a11d40098ea7009e11ca004c029006200640048047006233ec6878ccb1a0233fc244821119b600b400988590442224467c82a7243209040128285175621e2004c40d1b7a054473f4007800e002203ac00701dd01be003808c80cb001c5a6405b800e279a029c00700fd012e00389ec808b001c592403d800e2d3a01cc00716d900de0038a4a806b001c2c740338076332a018c061044a004418f402f855632ca016c007016100ae003807c802300ac0168d0f00223ab2016c047268500ae009800300563a9c34f8cff005e081429d801900663904016804501b500b61418a2300ed00ae0018cff123e360c1028283003203a403b40038006247c0018013005611f401680310022341c04a8d02806318c400c402d9b1632cc20189c7005a3612015c013040a2244110863f0286093c17d91388007000c006848300223422001c20508ea126c248802b000600c40798205002614ec1f682210f820aa45c2882116aa362a001c205002614ec3198cff1d4e3a94017869f0c2a028431e8e7f104a1db40638003050500ae248849b08ea004c057824111223a9c752869f091600d40798d828027001c01b8d0d005600dc686801300b63adc2008eaa8007000c022808f05f6451472540138026343401bc0111d55004e003803d015e09046e58edb0076383c01c91bd002500ae01e8eda80273aac6e58fad1dbe011c76d840b003100462068018800f02e401b8019000a00ac03280110212004c003863e806f006401b80650172014c0719029009500de084803700260062029c0b902e1012e0038001005233ec1a68a67089e031201bc065006e0354037403780de00ac00885ef009616f440090250b5e2a1c21e868f1f1e05cc023833f0aea019401b88bb06ba06fc16a81db020a1cac1bf864d095a001c0008029244203c41e4404b817200ac032803700ea029c2de8801204a16bc2b281710096024c02982351f5d01d601580110bdd00ae03280af004e00ac054806e80b3383c6ff86a11c2100ae021808b19f601940034013a53e01da004caa908a601da000c029162601e40098b0d01862c240008a5f0b060e846258b110e064e1c0048b148003004c5868079162600ac349908701320164014813d00022c4403a87e90fda1f9439b87c9102a1d3c414807301a215f475e86eb01da10540a985fb0ba202b42dd40758056004c58680291626128c22a8075072e2d6c1f78001162201e407b80c3072a2c2456d80e50bda1b64543912880eb00ac0e380751a4a003203ac013190d00060148013161a01e4000938701862c22015c013161a01e40158001270e2c24061802880572c4c58a870300262c34588802901ee10e42be8b09109a03d2009c0130056026402c80eb0292197c03c802900e601d438a80df01022c24560844f01ad01d600980d101cd004e0148013162203445898641022d004e03c80eb0cbe05240158a5f015e0044589801302122c22009c5830052190403a80cf089e064c08780bd0e6a20d43a487770cde055c12b825924ae085c102833d002500ae04e80ab0056039e5888b13005203ac03c80f7022a0cfc423402b813a02ac03c802903c603ac0a4865f0056037c5608b0900e6035e2ed8fcf0e621e1407f821706ae0cea055c07901a2) (ReplayFast.packedGroup 4 0xa0c12185ef04f2004c8d88d6b17d6022406682808037009414185ef04f2004c00480af0482006c08f8035067e00b40178017050204446b58beb011100d601288d900721f044108037004a00e43e28743002600240578035001a006c08f824102860a0c12180010d3e2e1424d848d0502044c00a806f1f5100e601a80250506090c41f8012806f00d4012801b023e142c01a80250036047c0048013050614f42f78667227a313c00b80d904660db414a4035804a006c08f8009028611d405a8020803700240128143050617bc009800106120a0401a847508fe12145c68b8500362dbc1548e090c46140c0d34035815e09040068033804a050c18482810506090c009853d0bde12642478b85107e22443de8d6b270238246b787db024e042c5d780171756003a018c025002618cc01080310009004601281430506004c001882f0f7a35bc5f580010612047c5c280110d3e003c043803d00c6107403285d508a212f4059402f804a17fa016c02505ca050a015c0250286021472540258076002200fc2b90149006e00d80470076271a00dc0470b62050c6b5800305fa360c6b0886d10e22e1424c800d08fe362c45983ad110e271a00ac0030036360c6b58891048202bc01a8252800716c46c1801509360c241828d931ad602d400140158b62))) (q (q (ReplayFast.packedGroup 3 0x740084005804a050c0098015001e047c0d1800d006201ac0024015801e009408f80210019003e012811f001223640a185ef0036027c06582830486004c29e83df08ea20fc3de87c50f8235bc3ed8743104200b41408859002e0db45d582951ee6003c2c9802f091a00541548107083a2fac6f78e0903ee185490d810b1f52134c31d84bf0ec61a6c30c81dd027a193c2ad8320805f006c01281cb03a2050c00090b9035100b623a8025001223640a180130006126c1548010801300240128143002629d401682fd000900b601282070026050c1728017067e0a0c121883f0f8a1db401682fd023d00b600d8055004a) (ReplayFast.packedGroup 2 0x8c0a2800a8013004c000800900e900360028013054e3a34448824100e200fa004c005004a0c9400985a9054e4162002c0270007000401281430bde006c00488d90006011c436800508ea00ca002c09f03aa072c5c682f1003e0a5419a8271073a212a001c025001223640a18013002a000c1548005170a)) (q (ReplayFast.packedGroup 1 0x26c0808009008e00940028013197e0a9c05b40098006010c0028025001211d4009800b00b216cc014800d00a500260018025000a392c04d80090056) (ReplayFast.packedGroup 0 0x1000e0062000c0010122001401280031c96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27047 : (runProg 6 (evenMask 217) (s27047,get4 s27047 0) p27047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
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
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h76 h86 h88 h90 h98 h100 h102 h104 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27047 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3771,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5086 u86 86) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1821 36),Z6218,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2885 u24 24),(R (R (R Z7205 u24 24) u88 88) u98 98),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4080 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1032,(R Z5344 u86 86),Z1032,Z1032⟩,⟨Z2146,Z6571,Z2146,Z2146⟩,⟨(R u127 Z3152 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4610 u38 38) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1329 90),Z5692,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u112 (R u108 Z2492 108) 112),(R (R Z6797 u24 24) u88 88),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7704,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z690,(R Z4908 u76 76),Z690,Z690⟩,⟨Z1502,Z5939,Z1502,Z1502⟩,⟨(R u36 Z2666 36),(R (R Z6948 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R Z5139 u38 38) u102 102),Z935,Z935⟩,⟨Z1911,Z6342,Z1911,Z1911⟩,⟨(R u113 Z2943 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4160,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1085,(R Z5372 u86 86),Z1085,Z1085⟩,⟨Z2189,Z6690,Z2189,Z2189⟩,⟨Z3195,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),Z4728,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,Z5738,Z1362,Z1362⟩,⟨(R u113 Z2532 113),Z6828,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z7746 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z715,(R (R Z4941 u76 76) u86 86),Z715,Z715⟩,⟨Z1530,Z6023,Z1530,Z1530⟩,⟨(R u113 Z2731 113),(R (R Z6994 u98 98) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z5193 u86 86),Z970,Z970⟩,⟨Z2022,(R (R Z6390 u24 24) u88 88),Z2022,Z2022⟩,⟨(R u90 Z2998 90),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4308 u86 86) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5455 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,Z6725,Z2318,Z2318⟩,⟨Z3217,(R (R Z7545 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z550 79),(R Z4786 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1399,(R (R Z5804 u38 38) u102 102),Z1399,Z1399⟩,⟨(R u49 Z2549 49),(R Z6849 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7779 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6090,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2790,(R (R Z7087 u24 24) u88 88),Z2790,Z2790⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4014 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,Z5261,Z1004,Z1004⟩,⟨Z2109,Z6478,Z2109,Z2109⟩,⟨(R Z3068 u124 124),(R Z7449 u98 98),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4464 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R Z5606 u124 124),Z1274,Z1274⟩,⟨Z2367,(R Z6754 u98 98),Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R (R Z7590 u98 98) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4857 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,(R Z5845 u124 124),Z1452,Z1452⟩,⟨(R u113 Z2621 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3463⟩,⟨⟨(R u15 Z761 15),(R Z5035 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6158,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2840 127),Z7146,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z886 u26 26),Z5116,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1828 36),(R (R Z6238 u24 24) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2907 u88 88),(R (R Z7209 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4114 u76 76) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1063,(R Z5352 u86 86),Z1063,Z1063⟩,⟨Z2156,Z6595,Z2156,Z2156⟩,⟨(R u127 Z3163 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4618 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1333 90),(R (R Z5717 u38 38) u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2510 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7722,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z695,(R (R Z4919 u76 76) u124 124),Z695,Z695⟩,⟨Z1509,Z5959,Z1509,Z1509⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R (R Z6952 u24 24) u88 88) u104 104),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3540⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨Z941,(R (R Z5157 u38 38) u102 102),Z941,Z941⟩,⟨(R Z1920 u102 102),(R (R Z6358 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2953 113),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,(R Z4184 u124 124),Z244,Z244⟩,⟨Z1095,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1095,Z1095⟩,⟨(R u108 Z2218 108),Z6703,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3199,(R (R (R Z7528 u24 24) u88 88) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1371,(R (R Z5789 u38 38) u102 102),Z1371,Z1371⟩,⟨(R u113 Z2536 113),Z6836,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R (R Z7752 u98 98) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z719,(R (R Z4951 u76 76) u86 86),Z719,Z719⟩,⟨(R u90 Z1538 90),Z6035,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2739 113),(R Z6999 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z978,(R (R (R Z5199 u38 38) u86 86) u102 102),Z978,Z978⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6399 u24 24) u88 88),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u90 Z3011 90),(R (R Z7408 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4334 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1181,Z5481,Z1181,Z1181⟩,⟨Z2329,Z6731,Z2329,Z2329⟩,⟨Z3221,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z557 79),(R Z4798 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1403,Z1403⟩,⟨(R u113 Z2569 113),Z6855,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,Z7791,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1627 u24 24),Z6102,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7092 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3656⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,⟨Z1011,(R (R Z5278 u38 38) u102 102),Z1011,Z1011⟩,⟨Z2125,(R Z6495 u98 98),Z2125,Z2125⟩,⟨(R Z3092 u44 44),(R Z7471 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z366,Z4484,Z366,Z366⟩,⟨(R u90 Z1317 90),(R (R Z5624 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 Z2378 112),Z6766,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3241 63),Z7603,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4870 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,(R Z5866 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2632 113),Z6902,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3493⟩,⟨⟨(R u79 Z786 79),(R Z5048 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6174,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2849 127),Z7167,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z904 90),(R Z5125 u124 124),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1837 36),(R Z6310 u98 98),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7214 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4126 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1071 u86 86),(R (R Z5361 u86 86) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2166 108),(R Z6630 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3175,(R (R Z7514 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),(R Z4644 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1337 90),(R (R Z5722 u38 38) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u49 Z2524 49),Z6807,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7733 u98 98),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z705,(R Z4926 u76 76),Z705,Z705⟩,⟨Z1516,Z5978,Z1516,Z1516⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6957 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z951,(R (R (R Z5163 u38 38) u102 102) u124 124),Z951,Z951⟩,⟨Z1978,(R (R Z6366 u24 24) u88 88),Z1978,Z1978⟩,⟨Z2961,Z7344,Z2961,Z2961⟩⟩,⟨⟨(R Z269 u38 38),Z4236,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1141,(R (R Z5395 u86 86) u124 124),Z1141,Z1141⟩,⟨(R u108 Z2225 108),Z6714,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3209,(R (R Z7533 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u90 Z491 90),(R Z4750 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1382,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1382,Z1382⟩,⟨Z2541,(R Z6840 u98 98),Z2541,Z2541⟩,⟨Z3392,(R Z7758 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z723,(R (R (R Z4957 u38 38) u76 76) u102 102),Z723,Z723⟩,⟨(R Z1550 u86 86),Z6058,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2753,Z7034,Z2753,Z2753⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,(R (R Z5206 u86 86) u124 124),Z985,Z985⟩,⟨Z2040,Z6434,Z2040,Z2040⟩,⟨(R u63 Z3025 63),Z7436,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4424,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1259 u26 26),Z5493,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2343 u111 111),Z6739,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3225,(R (R Z7555 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨Z579,Z4833,Z579,Z579⟩,⟨Z1413,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1413,Z1413⟩,⟨(R u113 Z2576 113),(R Z6868 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3446,Z7814,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),Z6118,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2808 63),Z7127,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3668⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,⟨(R Z1018 u88 88),(R (R Z5284 u38 38) u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2134,(R Z6546 u98 98),Z2134,Z2134⟩,⟨(R Z3096 u44 44),(R (R Z7492 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4546 u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1321 90),(R (R Z5654 u38 38) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u112 Z2386 112),(R Z6786 u104 104),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3249 127),(R Z7644 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4875 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,Z5879,Z1482,Z1482⟩,⟨(R u113 Z2636 113),Z6914,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3500⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5064 u38 38) u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u36 Z1770 36),Z6190,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2859,Z7177,Z2859,Z2859⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z5131,Z922,Z922⟩,⟨(R Z1893 u38 38),Z6326,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2927 49),(R Z7256 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4144,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1081,(R Z5366 u86 86),Z1081,Z1081⟩,⟨(R u108 Z2174 108),Z6663,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3186,(R (R Z7519 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z446 65),Z4699,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z5731,Z1341,Z1341⟩,⟨(R u113 Z2528 113),Z6816,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7738 u98 98),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z710,(R Z4936 u76 76),Z710,Z710⟩,⟨(R Z1525 u26 26),Z5995,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2707 49),Z6989,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z965,Z5177,Z965,Z965⟩,⟨Z2002,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2002,Z2002⟩,⟨(R Z2988 u26 26),(R Z7382 u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4278 u38 38) u86 86) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1167,(R (R Z5417 u86 86) u124 124),Z1167,Z1167⟩,⟨Z2295,Z6720,Z2295,Z2295⟩,⟨Z3213,(R (R Z7538 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z512,Z4763,Z512,Z512⟩,⟨Z1390,(R (R Z5799 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u49 Z2545 49),(R Z6845 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R Z7766 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),(R Z4986 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6067,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2777 u38 38),(R (R Z7068 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z996 u24 24),Z5242,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2095,(R Z6454 u98 98),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R Z7444 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4436 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),Z5591,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,Z6747,Z2348,Z2348⟩,⟨Z3229,(R (R Z7563 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R Z590 u44 44),Z4843,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1425,(R Z5830 u124 124),Z1425,Z1425⟩,⟨(R u49 Z2598 49),Z6880,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,Z7839,Z3455,Z3455⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5026 u38 38) u76 76) u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1656 u88 88),Z6135,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2821 63),(R Z7134 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3686⟩⟩,⟨⟨⟨Z173,(R (R Z4060 u76 76) u86 86),Z173,Z173⟩,⟨Z1023,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1023,Z1023⟩,⟨Z2142,(R Z6559 u98 98),Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4596 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1325 90),(R (R Z5673 u38 38) u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2399 u102 102),(R (R Z6793 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3254 127),(R Z7694 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,(R Z4892 u124 124),Z676,Z676⟩,⟨Z1496,Z5907,Z1496,Z1496⟩,⟨(R u36 Z2655 36),(R Z6936 u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5081 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),Z6199,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2881 u24 24),Z7200,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5091,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1822 36),Z6222,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2886,(R (R Z7206 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4086 u38 38) u76 76) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1045,(R Z5345 u86 86),Z1045,Z1045⟩,⟨Z2153,Z6579,Z2153,Z2153⟩,⟨(R u127 Z3153 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4612 u38 38) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1330 90),Z5693,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u112 (R u108 Z2493 108) 112),(R (R Z6798 u24 24) u88 88),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u63 Z3265 63),Z7708,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,(R Z4909 u76 76),Z691,Z691⟩,⟨Z1503,Z5943,Z1503,Z1503⟩,⟨(R u36 Z2667 36),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z5141,Z937,Z937⟩,⟨Z1912,Z6346,Z1912,Z1912⟩,⟨(R u113 Z2946 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1086,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1086,Z1086⟩,⟨(R Z2212 u44 44),Z6691,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3196,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z459,(R (R Z4735 u76 76) u86 86),Z459,Z459⟩,⟨Z1364,Z5742,Z1364,Z1364⟩,⟨(R u113 Z2533 113),(R Z6829 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R Z7747 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z716,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),Z716,Z716⟩,⟨(R u90 Z1532 90),Z6026,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2732 113),(R Z6995 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R Z5195 u86 86),Z972,Z972⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6394 u24 24) u88 88),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u90 Z3001 90),(R (R Z7402 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4310 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),Z5457,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,Z6727,Z2319,Z2319⟩,⟨Z3218,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z551 79),(R Z4788 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1400,(R (R (R Z5805 u38 38) u102 102) u124 124),Z1400,Z1400⟩,⟨(R u49 Z2550 49),Z6850,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R Z7781 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z737 15),(R Z4997 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6091,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2800 u102 102),(R (R (R Z7088 u24 24) u88 88) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4016 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,(R Z5266 u124 124),Z1005,Z1005⟩,⟨Z2115,Z6486,Z2115,Z2115⟩,⟨Z3075,(R Z7450 u98 98),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z344 79),Z4470,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,Z5607,Z1287,Z1287⟩,⟨(R (R Z2369 u38 38) u48 48),Z6762,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3237 63),(R Z7591 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4858,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1454,(R Z5855 u124 124),Z1454,Z1454⟩,⟨(R u113 Z2622 113),(R Z6891 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3465⟩,⟨⟨(R u15 Z763 15),(R Z5037 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6159,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2841 127),Z7148,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,(R (R Z5118 u38 38) u102 102),Z887,Z887⟩,⟨(R u36 Z1830 36),(R (R Z6294 u24 24) u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7211 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4116 u76 76) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1064,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1064,Z1064⟩,⟨(R Z2157 u44 44),Z6619,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4620 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1334 90),(R (R Z5718 u38 38) u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2511 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z7729,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,(R Z4920 u76 76),Z702,Z702⟩,⟨Z1510,Z5963,Z1510,Z1510⟩,⟨(R Z2696 u100 100),(R (R Z6953 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z948,(R (R Z5158 u38 38) u102 102),Z948,Z948⟩,⟨(R Z1922 u102 102),(R (R Z6359 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z4188,Z247,Z247⟩,⟨Z1096,(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),Z1096,Z1096⟩,⟨(R u108 Z2219 108),Z6706,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3200,(R (R (R Z7529 u24 24) u88 88) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R Z483 u26 26),(R Z4745 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1375,(R (R Z5790 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u113 Z2537 113),Z6837,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,(R (R Z7753 u98 98) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z720,(R Z4953 u76 76),Z720,Z720⟩,⟨(R u90 Z1539 90),Z6042,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2743 113),(R Z7000 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3602⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3882,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z979,(R Z5200 u86 86),Z979,Z979⟩,⟨(R Z2029 u111 111),Z6402,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3012 u124 124),(R (R Z7409 u24 24) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z300,(R (R Z4336 u38 38) u102 102),Z300,Z300⟩,⟨Z1235,Z5488,Z1235,Z1235⟩,⟨Z2330,(R (R Z6734 u24 24) u88 88),Z2330,Z2330⟩,⟨Z3222,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R Z562 u76 76),Z4806,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1404,(R (R Z5810 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2571 113),Z6861,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3436,Z7795,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z744 79),(R Z5007 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1628 u24 24),Z6103,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7093 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3660⟩⟩,⟨⟨⟨Z146,Z4032,Z146,Z146⟩,⟨Z1012,(R (R Z5279 u38 38) u102 102),Z1012,Z1012⟩,⟨Z2130,Z6523,Z2130,Z2130⟩,⟨Z3093,Z7486,Z3093,Z3093⟩⟩,⟨⟨(R Z374 u24 24),Z4496,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1318 90),(R Z5636 u124 124),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2380,(R (R Z6779 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u63 Z3242 63),(R Z7615 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4871 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,Z5867,Z1471,Z1471⟩,⟨(R u113 Z2633 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3495⟩,⟨⟨(R u79 Z787 79),(R Z5050 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6177 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2850 127),Z7169,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z905 90),Z5126,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6311 u98 98),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2912,Z7245,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),Z4138,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1072 u86 86),(R Z5362 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2168,(R Z6649 u104 104),Z2168,Z2168⟩,⟨Z3177,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),Z4676,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1338 90),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u113 Z2525 113),(R Z6808 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),(R (R Z7734 u98 98) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z706,(R (R (R Z4928 u38 38) u76 76) u102 102),Z706,Z706⟩,⟨Z1520,Z5985,Z1520,Z1520⟩,⟨Z2700,(R (R Z6958 u24 24) u88 88),Z2700,Z2700⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,(R (R Z5164 u38 38) u102 102),Z952,Z952⟩,⟨Z1980,(R (R Z6367 u24 24) u88 88),Z1980,Z1980⟩,⟨Z2965,(R Z7354 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z270 u38 38),(R Z4262 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1142,(R Z5400 u86 86),Z1142,Z1142⟩,⟨(R Z2241 u111 111),(R (R Z6717 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3210,(R (R Z7535 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u90 Z502 90),Z4756,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1383,(R (R Z5795 u38 38) u102 102),Z1383,Z1383⟩,⟨(R u49 Z2542 49),(R (R Z6841 u98 98) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,(R Z7763 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),(R Z4959 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1553,(R Z6061 u98 98),Z1553,Z1553⟩,⟨Z2768,(R (R Z7039 u24 24) u88 88),Z2768,Z2768⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3962,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R Z5207 u86 86),Z986,Z986⟩,⟨(R u36 Z2049 36),Z6438,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3036 63),Z7440,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4426,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R Z5508 u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2344 u111 111),(R Z6741 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3226,(R (R Z7556 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R Z587 u44 44),(R Z4836 u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1414,Z5818,Z1414,Z1414⟩,⟨Z2594,Z6870,Z2594,Z2594⟩,⟨Z3451,(R Z7822 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),Z6122,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 Z2811 63),(R Z7128 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3670⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4050 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1019 u88 88),Z5287,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2135,(R Z6547 u98 98),Z2135,Z2135⟩,⟨(R Z3097 u44 44),(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4548 u124 124),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1322 90),Z5656,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2387 112),Z6790,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3250 127),(R (R Z7690 u98 98) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4883,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1492,Z5883,Z1492,Z1492⟩,⟨Z2645,(R Z6922 u98 98),Z2645,Z2645⟩,Z3503⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5075 u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1808,(R Z6194 u98 98),Z1808,Z1808⟩,⟨Z2870,(R (R Z7188 u24 24) u88 88),Z2870,Z2870⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z5135,Z925,Z925⟩,⟨(R Z1894 u38 38),Z6334,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2930 49),Z7292,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4146,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1082,(R Z5367 u86 86),Z1082,Z1082⟩,⟨(R u108 Z2175 108),Z6666,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3188,(R (R Z7520 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),Z4700,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z5733,Z1343,Z1343⟩,⟨(R u113 Z2529 113),(R Z6819 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7739 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z711,(R (R Z4937 u76 76) u86 86),Z711,Z711⟩,⟨(R Z1526 u26 26),Z6007,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2712 49),Z6990,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z966,Z5178,Z966,Z966⟩,⟨Z2015,(R (R Z6378 u24 24) u88 88),Z2015,Z2015⟩,⟨(R Z2989 u26 26),(R (R Z7398 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z275,(R (R (R Z4280 u38 38) u86 86) u102 102),Z275,Z275⟩,⟨Z1168,Z5436,Z1168,Z1168⟩,⟨Z2300,(R Z6721 u98 98),Z2300,Z2300⟩,⟨Z3214,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z518 15),Z4767,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1392,(R (R (R Z5800 u38 38) u102 102) u124 124),Z1392,Z1392⟩,⟨(R u49 Z2546 49),(R Z6846 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R Z7767 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4989 u76 76) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6070,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2778 u38 38),(R (R Z7084 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3988 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z998,(R Z5245 u124 124),Z998,Z998⟩,⟨Z2104,(R Z6455 u98 98),Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z7445 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4452,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),(R (R Z5599 u38 38) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2354,(R (R Z6750 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u63 Z3232 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4848,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u90 Z1431 90),Z5831,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2607 49),Z6882,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,Z7850,Z3456,Z3456⟩⟩,⟨⟨Z758,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z758,Z758⟩,⟨(R Z1657 u88 88),(R Z6142 u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2826 63),(R Z7135 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩⟩,⟨⟨⟨Z179,(R Z4070 u76 76),Z179,Z179⟩,⟨Z1025,(R Z5340 u86 86),Z1025,Z1025⟩,⟨Z2143,(R Z6562 u98 98),Z2143,Z2143⟩,⟨(R u63 Z3138 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4600 u38 38) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1326 90),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6794 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7695 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z683,Z4893,Z683,Z683⟩,⟨Z1497,Z5911,Z1497,Z1497⟩,⟨(R u36 Z2661 36),Z6944,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5082 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),Z6202,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2882 u24 24),(R (R Z7202 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z5093 u38 38) u102 102),Z864,Z864⟩,⟨(R u36 Z1824 36),Z6226,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2896,(R (R Z7207 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4088 u38 38) u76 76) u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1046,(R Z5346 u86 86),Z1046,Z1046⟩,⟨Z2154,Z6587,Z2154,Z2154⟩,⟨(R u127 Z3154 127),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R (R (R Z4614 u38 38) u102 102) u124 124),Z406,Z406⟩,⟨(R u90 Z1331 90),Z5699,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨(R u63 Z3266 63),(R Z7715 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z693,(R Z4910 u76 76),Z693,Z693⟩,⟨Z1504,Z5947,Z1504,Z1504⟩,⟨Z2680,(R (R Z6950 u24 24) u88 88),Z2680,Z2680⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,(R Z5146 u124 124),Z939,Z939⟩,⟨(R Z1918 u102 102),(R (R Z6350 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2947 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4172,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1093,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1093,Z1093⟩,⟨(R Z2214 u44 44),Z6694,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3197,(R (R (R Z7525 u24 24) u88 88) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z472,(R Z4738 u76 76),Z472,Z472⟩,⟨Z1366,Z5751,Z1366,Z1366⟩,⟨(R u113 Z2534 113),(R Z6832 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R (R Z7748 u98 98) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z717,(R (R Z4945 u76 76) u86 86),Z717,Z717⟩,⟨(R u90 Z1533 90),Z6030,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2733 113),(R Z6997 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z5196 u86 86),Z973,Z973⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6395 u24 24) u88 88),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u90 Z3009 90),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4320,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),Z5463,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2326,Z6729,Z2326,Z2326⟩,⟨Z3219,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1401,(R (R Z5806 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2551 49),Z6852,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,Z7784,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5000 u76 76) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,Z6094,Z1606,Z1606⟩,⟨(R Z2801 u86 86),(R (R Z7089 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,Z5267,Z1006,Z1006⟩,⟨Z2116,Z6490,Z2116,Z2116⟩,⟨Z3084,(R Z7451 u98 98),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4478 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1315 90),(R (R Z5618 u38 38) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 Z2375 112),Z6764,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3238 63),(R Z7594 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z643,(R (R Z4868 u38 38) u102 102),Z643,Z643⟩,⟨Z1464,Z5856,Z1464,Z1464⟩,⟨(R u113 Z2623 113),Z6895,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3488⟩,⟨⟨(R u15 Z764 15),(R (R Z5040 u76 76) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6162,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2846 127),(R Z7152 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),Z5120,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1831 36),Z6302,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7212 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),Z4122,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1065,(R Z5356 u86 86),Z1065,Z1065⟩,⟨(R u108 Z2163 108),Z6622,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3165 127),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4632,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1335 90),(R (R Z5719 u38 38) u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u49 Z2512 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3273 63),Z7730,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z703,(R (R Z4921 u76 76) u86 86),Z703,Z703⟩,⟨Z1514,Z5970,Z1514,Z1514⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6955 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z949,(R (R Z5159 u38 38) u102 102),Z949,Z949⟩,⟨Z1923,(R (R (R Z6362 u24 24) u88 88) u98 98),Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,(R Z4190 u86 86),Z261,Z261⟩,⟨(R Z1100 u24 24),(R (R (R Z5389 u38 38) u86 86) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2223 108),Z6710,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3201,(R (R (R Z7530 u24 24) u88 88) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R Z484 u26 26),(R Z4746 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1376,(R (R Z5791 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2538 113),Z6838,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z7756 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z721,(R Z4954 u76 76),Z721,Z721⟩,⟨Z1542,(R (R Z6046 u24 24) u88 88),Z1542,Z1542⟩,⟨(R u113 Z2744 113),(R Z7019 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,(R Z5201 u86 86),Z980,Z980⟩,⟨(R u36 Z2036 36),(R Z6411 u98 98),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3018,(R (R Z7410 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4352,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1248,Z5491,Z1248,Z1248⟩,⟨Z2339,Z6737,Z2339,Z2339⟩,⟨Z3223,(R (R Z7553 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨Z567,Z4827,Z567,Z567⟩,⟨Z1411,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1411,Z1411⟩,⟨(R u113 Z2572 113),Z6862,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3437,(R Z7802 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5010 u76 76) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,Z6110,Z1629,Z1629⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7094 u24 24) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3661⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4040,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1016,(R (R Z5282 u38 38) u102 102),Z1016,Z1016⟩,⟨Z2131,(R Z6535 u98 98),Z2131,Z2131⟩,⟨(R Z3094 u44 44),(R (R Z7490 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4518 u38 38) u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1319 90),Z5644,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2381,Z6782,Z2381,Z2381⟩,⟨(R u63 Z3247 63),(R Z7617 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4873 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,(R Z5872 u124 124),Z1478,Z1478⟩,⟨(R u113 Z2634 113),Z6906,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3496⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5055 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1737 u38 38),(R (R Z6178 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2852 127),Z7171,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u86 86),Z5127,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6318,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u49 Z2920 49),Z7246,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4140,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5364 u38 38) u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2169,(R Z6650 u104 104),Z2169,Z2169⟩,⟨Z3182,(R (R Z7516 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),(R Z4688 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1339 90),(R (R Z5724 u38 38) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2526 113),(R Z6811 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7735 u98 98),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z708,(R Z4932 u76 76),Z708,Z708⟩,⟨(R Z1521 u26 26),Z5987,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2701 49),(R Z6982 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z5167,Z960,Z960⟩,⟨Z1989,(R (R Z6370 u24 24) u88 88),Z1989,Z1989⟩,⟨Z2977,(R Z7356 u98 98),Z2977,Z2977⟩⟩,⟨⟨(R Z271 u38 38),(R Z4266 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1153 u24 24),(R Z5402 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6718,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3211,(R (R Z7536 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z504 90),Z4757,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1388,(R (R Z5796 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u49 Z2543 49),(R Z6842 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3394,(R Z7764 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z727 15),(R Z4980 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6062 u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2775,(R Z7043 u98 98),Z2775,Z2775⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3976 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,Z5215,Z990,Z990⟩,⟨Z2083,Z6439,Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z7441,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4428,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),Z5587,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2345 u111 111),Z6742,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3227,(R (R Z7561 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R Z588 u44 44),Z4838,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1421 90),Z5823,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2596 49),Z6873,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R Z7830 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1654 u88 88),(R Z6130 u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2814 63),(R (R Z7130 u98 98) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4052 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1021 u88 88),Z5293,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2136,(R Z6554 u98 98),Z2136,Z2136⟩,⟨Z3124,(R (R Z7495 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z380,(R (R Z4592 u38 38) u102 102),Z380,Z380⟩,⟨(R u90 Z1323 90),(R Z5661 u124 124),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u112 Z2390 112),Z6791,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3252 127),(R Z7691 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,Z4884,Z669,Z669⟩,⟨Z1494,(R (R Z5899 u24 24) u88 88),Z1494,Z1494⟩,⟨Z2647,(R (R Z6932 u24 24) u88 88),Z2647,Z2647⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z6195 u98 98),Z1809,Z1809⟩,⟨Z2871,Z7191,Z2871,Z2871⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z5136 u124 124),Z926,Z926⟩,⟨(R Z1896 u38 38),Z6338,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),Z7296,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4154 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1083,(R Z5370 u86 86),Z1083,Z1083⟩,⟨(R u108 Z2178 108),Z6667,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3192,(R (R Z7521 u24 24) u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z449 65),(R Z4704 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,(R Z5736 u124 124),Z1355,Z1355⟩,⟨(R u113 Z2530 113),Z6825,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R Z7740 u98 98),Z3323,Z3323⟩⟩,⟨⟨Z712,(R (R Z4939 u76 76) u86 86),Z712,Z712⟩,⟨(R u90 Z1527 90),Z6015,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2719 49),(R Z6992 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,Z5184,Z967,Z967⟩,⟨Z2016,(R (R Z6379 u24 24) u88 88),Z2016,Z2016⟩,⟨(R Z2990 u26 26),(R (R Z7399 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z284,(R Z4294 u86 86),Z284,Z284⟩,⟨Z1171,Z5447,Z1171,Z1171⟩,⟨Z2303,Z6723,Z2303,Z2303⟩,⟨Z3215,(R (R Z7543 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z519 15),(R Z4768 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1393,(R (R Z5801 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u49 Z2547 49),(R Z6847 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z7768 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z732 15),(R Z4990 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6078,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2779 u38 38),(R (R (R Z7085 u24 24) u88 88) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5251,Z999,Z999⟩,⟨Z2107,Z6458,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R (R Z7446 u98 98) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4460,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),Z5601,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2355,Z6752,Z2355,Z2355⟩,⟨(R u63 Z3233 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R (R Z4850 u38 38) u102 102),Z618,Z618⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5837 u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u49 Z2608 49),Z6883,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,Z7852,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1659,Z6146,Z1659,Z1659⟩,⟨(R u127 Z2834 127),(R Z7138 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4072 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1026,(R Z5341 u86 86),Z1026,Z1026⟩,⟨Z2144,(R Z6563 u98 98),Z2144,Z2144⟩,⟨(R u63 Z3140 63),(R (R Z7501 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4602 u38 38) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1327 90),(R (R Z5679 u38 38) u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6795 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7696 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,(R Z4903 u124 124),Z688,Z688⟩,⟨Z1499,(R Z5915 u98 98),Z1499,Z1499⟩,⟨(R u36 Z2664 36),(R (R Z6946 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3522⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5083 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1815 u100 100),Z6203,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2883 u24 24),(R (R Z7203 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3810,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u26 26),Z5115,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1825 36),Z6227,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2906 u104 104),(R (R (R Z7208 u24 24) u88 88) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z194,(R Z4112 u76 76),Z194,Z194⟩,⟨Z1048,(R (R Z5350 u86 86) u124 124),Z1048,Z1048⟩,⟨Z2155,Z6591,Z2155,Z2155⟩,⟨(R u127 Z3162 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1332 90),(R Z5707 u124 124),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z6800 u24 24) u88 88),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3268 63),Z7719,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z694,(R (R (R Z4912 u38 38) u76 76) u102 102),Z694,Z694⟩,⟨Z1508,Z5954,Z1508,Z1508⟩,⟨Z2686,(R (R Z6951 u24 24) u88 88),Z2686,Z2686⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,Z5147,Z940,Z940⟩,⟨(R Z1919 u102 102),(R (R Z6354 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2952 113),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4180,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1094,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1094,Z1094⟩,⟨(R u108 Z2217 108),Z6698,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3198,(R (R (R Z7527 u24 24) u88 88) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z480 u26 26),(R Z4740 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1369,(R Z5752 u124 124),Z1369,Z1369⟩,⟨(R u113 Z2535 113),Z6835,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R (R Z7751 u98 98) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z718,(R (R (R Z4950 u76 76) u86 86) u124 124),Z718,Z718⟩,⟨Z1536,Z6034,Z1536,Z1536⟩,⟨(R u113 Z2738 113),(R Z6998 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R Z5197 u86 86),Z974,Z974⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6398 u24 24) u88 88),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u90 Z3010 90),(R (R Z7407 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4324,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z5474 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2327,Z6730,Z2327,Z2327⟩,⟨Z3220,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4797 u86 86) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1402,(R (R Z5808 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u113 Z2568 113),Z6853,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3433,Z7786,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z742 79),(R Z5001 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1618,Z6098,Z1618,Z1618⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7091 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3654⟩⟩,⟨⟨⟨Z139,Z4024,Z139,Z139⟩,⟨Z1010,(R (R Z5277 u38 38) u102 102),Z1010,Z1010⟩,⟨Z2121,(R Z6494 u98 98),Z2121,Z2121⟩,⟨Z3086,Z7459,Z3086,Z3086⟩⟩,⟨⟨Z353,(R (R Z4480 u38 38) u102 102),Z353,Z353⟩,⟨(R u90 Z1316 90),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 Z2377 112),(R (R Z6765 u24 24) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3239 63),(R Z7595 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4869 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,(R Z5862 u124 124),Z1465,Z1465⟩,⟨(R u113 Z2624 113),Z6900,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3491⟩,⟨⟨(R u15 Z766 15),(R Z5042 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6166,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2847 127),(R Z7157 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z889 u26 26),Z5122,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1834 36),Z6306,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7213 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z207 1),Z4124,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1070 u86 86),(R Z5360 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2165 108),Z6626,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3166 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4640,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1336 90),(R (R Z5720 u38 38) u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u49 Z2518 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),Z7731,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z704,(R Z4924 u76 76),Z704,Z704⟩,⟨Z1515,(R (R Z5974 u24 24) u88 88),Z1515,Z1515⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6956 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z950,(R (R Z5162 u38 38) u102 102),Z950,Z950⟩,⟨Z1977,(R (R (R Z6363 u24 24) u88 88) u98 98),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z268,Z4208,Z268,Z268⟩,⟨Z1129,(R Z5392 u86 86),Z1129,Z1129⟩,⟨(R u108 Z2224 108),Z6713,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3208,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4749 u76 76) u124 124),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1381,(R (R Z5793 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u113 Z2540 113),(R Z6839 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R Z7757 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z722,(R Z4955 u76 76),Z722,Z722⟩,⟨(R u90 Z1545 90),Z6050,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2745 113),Z7026,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,(R Z5202 u86 86),Z984,Z984⟩,⟨(R u36 Z2037 36),(R Z6422 u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3024 63),(R Z7434 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4364 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1256 u26 26),(R Z5492 u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2342 u111 111),(R Z6738 u98 98),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3224,(R (R Z7554 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z576,(R (R Z4829 u38 38) u102 102),Z576,Z576⟩,⟨Z1412,(R (R Z5815 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2574 113),(R Z6866 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3439,Z7804,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z747 79),(R Z5011 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),(R (R Z6114 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2806,Z7124,Z2806,Z2806⟩,Z3665⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4044 u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z1017 u88 88),(R (R (R Z5283 u38 38) u102 102) u124 124),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2133,(R Z6539 u98 98),Z2133,Z2133⟩,⟨(R Z3095 u44 44),(R (R (R Z7491 u24 24) u88 88) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4520 u38 38) u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1320 90),(R Z5652 u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2384,(R Z6783 u98 98),Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z7643 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,Z5875,Z1481,Z1481⟩,⟨(R u113 Z2635 113),(R Z6907 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3498⟩,⟨⟨(R u79 Z792 79),(R Z5057 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1765,Z6186,Z1765,Z1765⟩,⟨Z2855,(R (R Z7174 u24 24) u88 88),Z2855,Z2855⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z5129 u38 38) u102 102),Z917,Z917⟩,⟨(R Z1892 u38 38),(R Z6322 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2921 49),(R Z7255 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4142,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,(R Z5365 u86 86),Z1075,Z1075⟩,⟨Z2172,Z6658,Z2172,Z2172⟩,⟨Z3185,(R (R Z7518 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z441 65),Z4697,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1340 90),Z5727,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u113 Z2527 113),Z6815,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),(R Z7737 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z709,(R (R Z4935 u76 76) u124 124),Z709,Z709⟩,⟨(R Z1522 u26 26),(R Z5991 u98 98),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2706 49),Z6983,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z964,(R Z5176 u124 124),Z964,Z964⟩,⟨Z1996,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1996,Z1996⟩,⟨(R Z2987 u26 26),(R Z7360 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4270 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1154 u24 24),(R Z5407 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6719,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3212,(R (R Z7537 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4759 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1389,(R (R Z5797 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u49 Z2544 49),(R Z6844 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R Z7765 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6063 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2776 u38 38),(R (R Z7054 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3978,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z995 u24 24),Z5236,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2084,Z6446,Z2084,Z2084⟩,⟨(R u127 Z3056 127),Z7442,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4434 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),(R (R Z5589 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2347 u111 111),Z6744,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3228,(R (R Z7562 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4840 u38 38) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u90 Z1422 90),Z5827,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2597 49),Z6878,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,(R Z7831 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1655,(R Z6131 u98 98),Z1655,Z1655⟩,⟨(R u63 Z2815 63),(R Z7133 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3683⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4058 u76 76) u86 86),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1022 u88 88),Z5297,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2141,(R Z6555 u98 98),Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z390,(R (R Z4594 u38 38) u102 102),Z390,Z390⟩,⟨(R u90 Z1324 90),Z5662,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2393,Z6792,Z2393,Z2393⟩,⟨(R u127 Z3253 127),(R Z7693 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z4889,Z671,Z671⟩,⟨Z1495,Z5903,Z1495,Z1495⟩,⟨Z2652,Z6935,Z2652,Z2652⟩,Z3510⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),Z6198,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2880,Z7199,Z2880,Z2880⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3845,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,Z5137,Z934,Z934⟩,⟨Z1897,Z6339,Z1897,Z1897⟩,⟨(R u113 Z2940 113),Z7305,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4156 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1084,(R (R Z5371 u86 86) u124 124),Z1084,Z1084⟩,⟨(R Z2187 u98 98),Z6670,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3194,(R (R (R Z7522 u24 24) u88 88) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),(R Z4724 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,Z5737,Z1356,Z1356⟩,⟨(R u113 Z2531 113),Z6827,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7745 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z714,(R (R Z4940 u76 76) u86 86),Z714,Z714⟩,⟨Z1529,Z6019,Z1529,Z1529⟩,⟨(R u113 Z2727 113),(R Z6993 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5192 u124 124),Z969,Z969⟩,⟨Z2019,(R (R Z6386 u24 24) u88 88),Z2019,Z2019⟩,⟨(R Z2991 u26 26),(R (R Z7400 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4306 u86 86) u124 124),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1174,(R Z5452 u124 124),Z1174,Z1174⟩,⟨Z2312,(R Z6724 u104 104),Z2312,Z2312⟩,⟨Z3216,(R (R Z7544 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4775 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,(R (R Z5802 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u49 Z2548 49),Z6848,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,Z7775,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),(R Z4991 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6086,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2781,(R (R Z7086 u24 24) u88 88),Z2781,Z2781⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,(R (R Z5259 u38 38) u102 102),Z1000,Z1000⟩,⟨Z2108,(R Z6466 u104 104),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z7447 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4462 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,Z5603,Z1273,Z1273⟩,⟨Z2358,Z6753,Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4853,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,Z5844,Z1447,Z1447⟩,⟨(R u49 Z2610 49),Z6884,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3460⟩,⟨⟨(R u15 Z760 15),(R Z5031 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6147,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2837 127),Z7139,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3703⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4078 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1031,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1031,Z1031⟩,⟨Z2145,(R Z6566 u98 98),Z2145,Z2145⟩,⟨(R u127 Z3151 127),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4604 u38 38) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1328 90),(R Z5691 u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7703,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R (R Z4905 u76 76) u86 86),Z689,Z689⟩,⟨Z1500,Z5931,Z1500,Z1500⟩,⟨Z2665,(R (R Z6947 u24 24) u88 88),Z2665,Z2665⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5085 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1819 36),Z6210,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2884 u24 24),(R (R Z7204 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27047 ok27047)
