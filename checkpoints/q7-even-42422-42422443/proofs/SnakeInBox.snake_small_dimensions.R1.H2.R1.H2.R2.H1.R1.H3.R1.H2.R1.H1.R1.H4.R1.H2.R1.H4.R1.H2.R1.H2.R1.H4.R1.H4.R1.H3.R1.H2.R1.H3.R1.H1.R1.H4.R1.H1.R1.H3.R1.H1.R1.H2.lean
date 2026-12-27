import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s26359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138546786926627) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 138550679928886) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48934106488855) (lf 747672310840082440) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846250203) (lf 11946262578) (lf 16846250203) (lf 16846250203))) (node (node (lf 1138699) (lf 109960827043856) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 117661435084876) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 11945787404) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 14093582418) (lf 3285391) (lf 3285391))) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564855) (lf 1004403881905946644) (lf 1564855) (lf 1564855)) (node (lf 6912811049) (lf 9932996628) (lf 6912811049) (lf 6912811049)) (lf 3211577)) (node (node (lf 10805813397) (lf 16107044904) (lf 10805813397) (lf 10805813397)) (node (lf 1663051) (lf 1004418178778546244) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 828753594659717158) (lf 16846315699) (lf 16846315699)) (lf 3473761))) (node (node (node (lf 1335431) (lf 13422362659) (lf 1335431) (lf 1335431)) (node (lf 32438747488267) (lf 8043681241621995257920) (lf 32438747488267) (lf 32438747488267)) (node (lf 1549304248486510664) (lf 7305739390291907379208) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 17249050845) (lf 891813888537444408) (lf 17249050845) (lf 17249050845))) (node (node (lf 9887797105876965343236) (lf 864776894657396764) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925158) (lf 131955757547606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 945866977925742604) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 1761431) (lf 105557411659816) (lf 1761431) (lf 1761431)) (node (lf 1663171) (lf 122608834625572) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 97859890659364) (lf 8255283307) (lf 8255283307)) (lf 3195205)) (node (node (lf 1319055) (lf 109962840309806) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 1564760) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355885498596) (lf 9002839861568947552294) (lf 136355885498596) (lf 136355885498596)) (lf 3244397))) (node (node (node (lf 10000343173) (lf 1117010366271782998) (lf 10000343173) (lf 10000343173)) (node (lf 1433745) (lf 136352327729216) (lf 1433745) (lf 1433745)) (node (lf 1810525) (lf 115457848393736) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 1098979471933669432) (lf 2023663) (lf 2023663))) (node (node (lf 11745222791) (lf 7084369465202851627036) (lf 11745222791) (lf 11745222791)) (node (lf 94300641436780481776877608) (lf 9150666047623862812768) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1990819) (lf 81369766330388) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 101165137297544) (lf 864793387331960872) (lf 101165137297544) (lf 101165137297544)) (node (lf 47834058006599) (lf 122606687289382) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 891813885987192868) (lf 1957999) (lf 1957999)) (lf 3342667)) (node (node (lf 4362346513) (lf 1135012667535654964) (lf 4362346513) (lf 4362346513)) (node (lf 120960038027460) (lf 747672307484426248) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577650871) (lf 828760191729549354) (lf 16577650871) (lf 16577650871)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 1116971880478474256) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 9150512912042392404040) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053766861) (lf 2818867212) (lf 139103053766861) (lf 139103053766861)) (node (lf 8657838145) (lf 9002956971651933814852) (lf 8657838145) (lf 8657838145))) (node (node (lf 1543675923) (lf 7600959364060951412764) (lf 1543675923) (lf 1543675923)) (node (lf 16845856923) (lf 105015306240012) (lf 16845856923) (lf 16845856923)) (node (lf 909415) (lf 7305712375291212873748) (lf 909415) (lf 909415)) (lf 3359023)) (node (node (lf 14698111115) (lf 13422362664) (lf 14698111115) (lf 14698111115)) (node (lf 4899528773) (lf 1099000916571226162) (lf 4899528773) (lf 4899528773)) (node (lf 8657969261) (lf 108857557303332) (lf 8657969261) (lf 8657969261)) (lf 3178841)) (node (node (lf 29139809902597) (lf 1080987063388209204) (lf 29139809902597) (lf 29139809902597)) (node (lf 12470512453668972421186) (lf 666607517547266056) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140754200477880) (lf 101167015591986) (lf 140754200477880) (lf 140754200477880)) (lf 3539327)))) (node (node (node (node (lf 90119) (lf 113260637044788) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 105565599039546) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135804116164807) (lf 9127149576) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 1098976173398622258) (lf 2072701) (lf 2072701))) (node (node (lf 2885804043) (lf 9150485859658302554128) (lf 2885804043) (lf 2885804043)) (node (lf 93694038668630720082395158) (lf 136353133035596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827023) (lf 1098979471933243404) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 14764834908) (lf 3350935) (lf 3350935))) (node (node (lf 1243022085866012676) (lf 8265105201110486532124) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1441222253865320504) (lf 14966489108) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8121098313) (lf 1098959680724369428) (lf 8121098313) (lf 8121098313)) (lf 3440955)) (node (node (lf 990879889489084564) (lf 1117010363385823272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99739700883462732043010058) (lf 13288333382) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727597867061) (lf 7231925408891845099558) (lf 68727597867061) (lf 68727597867061)) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 13691805772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 9298059838636526469184) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357961290) (lf 7305793433487435923464) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056879) (lf 9002920936257845018680) (lf 1056879) (lf 1056879))) (node (node (lf 1171471) (lf 10469310492) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 131956025983066) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 720908) (lf 942183) (lf 942183)) (lf 3195157)) (node (node (lf 14429642887) (lf 426024) (lf 14429642887) (lf 14429642887)) (node (lf 97926681079912863791333380) (lf 1826852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 344100) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 1269903) (lf 117659421818926) (lf 1269903) (lf 1269903)) (node (lf 42336231399437) (lf 14967079004) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 108862791794726) (lf 8121147479) (lf 8121147479)) (lf 3285391))) (node (node (node (lf 1105927) (lf 7084252365015470014480) (lf 1105927) (lf 1105927)) (node (lf 1974417) (lf 9298140903429819285568) (lf 1974417) (lf 1974417)) (node (lf 68725718605901) (lf 134149546344456) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 891820485607211076) (lf 1958079) (lf 1958079))) (node (node (lf 1187857) (lf 7084387479601361141788) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 1004400582565707784) (lf 136902151184567) (lf 136902151184567)) (node (lf 958565) (lf 6789149498030877360148) (lf 958565) (lf 958565)) (lf 3260709)) (node (node (lf 1946378259) (lf 900825483422728232) (lf 1946378259) (lf 1946378259)) (node (lf 118211393167559) (lf 778282) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449731119) (lf 101160975794212) (lf 7449731119) (lf 7449731119)) (lf 3457359)) (node (node (lf 15100813469) (lf 1080973869248479284) (lf 15100813469) (lf 15100813469)) (node (lf 43435743043599) (lf 990866690986311688) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131097) (lf 12348489770) (lf 8121131097) (lf 8121131097)) (lf 3187075))) (node (node (node (lf 1122313) (lf 7084369458605781860368) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 131954818023496) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709890863261) (lf 108856349065228) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249018097) (lf 909835983628353606) (lf 17249018097) (lf 17249018097))) (node (node (lf 5570453523) (lf 9150485866255372320796) (lf 5570453523) (lf 5570453523)) (node (lf 2072763) (lf 122608834625548) (lf 2072763) (lf 2072763)) (node (lf 6912794663) (lf 101165002326036) (lf 6912794663) (lf 6912794663)) (lf 3522863)) (node (node (lf 15944730714125) (lf 1135017065582231592) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528713) (lf 12819300408) (lf 4899528713) (lf 4899528713)) (node (lf 7986913395) (lf 111057922768932) (lf 7986913395) (lf 7986913395)) (lf 3342681)) (node (node (lf 88255274414891845003001860) (lf 8265006136212335362102) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102158438020456222074355730) (lf 74769609555976) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615707) (lf 7305793456577180106802) (lf 8389615707) (lf 8389615707)) (lf 85766403588124)))) (node (node (node (node (lf 286739) (lf 12215148598) (lf 286739) (lf 286739)) (node (lf 31338833174537) (lf 112162668904506) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108007568553853078) (lf 7453286321284087955464) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227619436) (lf 107764488110136) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 111061010333835) (lf 117657408552976) (lf 111061010333835) (lf 111061010333835)) (node (lf 101717107957927) (lf 9298167931624653324364) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095537184) (lf 945863679390810124) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3260681)) (node (node (lf 10537312389) (lf 9298167905236374257692) (lf 10537312389) (lf 10537312389)) (node (lf 1581217) (lf 1099000914557960212) (lf 1581217) (lf 1581217)) (node (lf 13282196226605658701896) (lf 882796790993436708) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3375425)) (node (node (lf 221207) (lf 1117015860944044072) (lf 221207) (lf 221207)) (node (lf 129206509478091) (lf 1099000917913403462) (lf 129206509478091) (lf 129206509478091)) (node (lf 13724918087124272316468) (lf 801732000385220646) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3178857))) (node (node (node (lf 2483101701) (lf 15033172003) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 9298077853035035983936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139091) (lf 882780301003620360) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 12348915768) (lf 2105591) (lf 2105591))) (node (node (lf 5301739535) (lf 1134992876326158364) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558569) (lf 136354475212896) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 115455969345548) (lf 1925349) (lf 1925349)) (lf 3326229)) (node (node (lf 12416376969) (lf 131948911951912) (lf 12416376969) (lf 12416376969)) (node (lf 112713432342661) (lf 134155384815652) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792478797) (lf 882803388063301668) (lf 68726792478797) (lf 68726792478797)) (lf 3260743)) (node (node (lf 1564823) (lf 138550143057966) (lf 1564823) (lf 1564823)) (node (lf 59929625468997) (lf 16375513183) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712130803) (lf 115459861659686) (lf 16712130803) (lf 16712130803)) (lf 3506545))) (node (node (node (lf 4764803079) (lf 8855139796094808195088) (lf 4764803079) (lf 4764803079)) (node (lf 63225878437907) (lf 9298239982621621616704) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332555702301) (lf 990866692060708872) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067569) (lf 8117477227315245695044) (lf 8658067569) (lf 8658067569))) (node (node (lf 10035172900632860393480) (lf 7600923335263932383260) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1531963) (lf 14966390792) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 747678909252026388) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 3959644171) (lf 963875879145439272) (lf 3959644171) (lf 3959644171)) (node (lf 118210990497927) (lf 1004403883919212594) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194287) (lf 891820483057057828) (lf 16175194287) (lf 16175194287)) (lf 3195219)) (node (node (lf 15100813457) (lf 13825065012) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 6124985639985762959368) (lf 113813078204559) (lf 113813078204559)) (node (lf 8120901689) (lf 1098986069003108394) (lf 8120901689) (lf 8120901689)) (lf 3416479))) (node (node (node (lf 9740205152082650513412) (lf 102264245534736) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 8265123239698251857992) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008927827197264028) (lf 7248052236) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17248952513) (lf 134153707094086) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161191059) (lf 8043699236229295472668) (lf 14161191059) (lf 14161191059)) (node (lf 2072733) (lf 115461539381260) (lf 2072733) (lf 2072733)) (node (lf 16577781927) (lf 7748515297854340235284) (lf 16577781927) (lf 16577781927)) (lf 3326259)) (node (node (lf 10477894764999764770828) (lf 1008918473160097832) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5973286921) (lf 122607895248952) (lf 5973286921) (lf 5973286921)) (node (lf 111830139851395719213236274) (lf 884772) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3539291)) (node (node (lf 30239724199943) (lf 8265042165009354391606) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605361344659) (lf 9127100424) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255266875) (lf 108863597101106) (lf 8255266875) (lf 8255266875)) (lf 1008895937198424092)))) (node (node (node (node (lf 1204357) (lf 1008911876090257472) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 136351925076026) (lf 3825541157) (lf 3825541157)) (node (lf 66526426882121) (lf 8117369107938839773192) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599029) (lf 9002893914660080746552) (lf 16980599029) (lf 16980599029))) (node (node (lf 15944059559941) (lf 138548129792016) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669479) (lf 136353267253326) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709958095008) (lf 909835981346619404) (lf 123709958095008) (lf 123709958095008)) (lf 3244301)) (node (node (lf 5838921751) (lf 11677319208) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 105015708942372) (lf 614467) (lf 614467)) (node (lf 13282196226605658472488) (lf 91265370996772) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3506497)) (node (node (lf 778263) (lf 105564793733166) (lf 778263) (lf 778263)) (node (lf 8634058124478226456770) (lf 1004423676739420234) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104933028069) (lf 7748461264554416341030) (lf 139104933028069) (lf 139104933028069)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 16107462768) (lf 4630618117) (lf 4630618117)) (node (lf 16040452239) (lf 117660629778496) (lf 16040452239) (lf 16040452239)) (node (lf 8191345281055680184474) (lf 891787498916200456) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 9002956965054864048184) (lf 2056439) (lf 2056439))) (node (node (lf 9731956871) (lf 900805692213329948) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023605) (lf 138555109113976) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 828743699055018004) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 12416458889) (lf 12214255656) (lf 12416458889) (lf 12416458889)) (node (lf 918844288368394372) (lf 1004411579695415334) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13429734148749317144652) (lf 97862440861732) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3162443)) (node (node (lf 1318945) (lf 900825483422728244) (lf 1318945) (lf 1318945)) (node (lf 121509793849541) (lf 134153237332056) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880279) (lf 134151559610406) (lf 16577880279) (lf 16577880279)) (lf 3277173))) (node (node (node (lf 10134560903) (lf 864770297587630096) (lf 10134560903) (lf 10134560903)) (node (lf 837769598262853778) (lf 8265060189303468556360) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839366271999406604316) (lf 747678904554258444) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658034785) (lf 120959433146436) (lf 8658034785) (lf 8658034785))) (node (node (lf 1224996691971768328) (lf 8265006121918684200988) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11585104751532957909018) (lf 105013292728332) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778560549) (lf 9932455956) (lf 6778560549) (lf 6778560549)) (lf 3162411)) (node (node (lf 14698127515) (lf 1116998268757737512) (lf 14698127515) (lf 14698127515)) (node (lf 8486466154191170060422) (lf 14966734898) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911023) (lf 107759387836452) (lf 16040911023) (lf 16040911023)) (lf 3342675)) (node (node (lf 352291) (lf 16107044916) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 7231790284410349322248) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140754200477940) (lf 884778) (lf 140754200477940) (lf 140754200477940)) (lf 3383707))) (node (node (node (lf 9731907717) (lf 8265006115321614434320) (lf 9731907717) (lf 9731907717)) (node (lf 11363716797751741530148) (lf 9298167929425630068808) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1135030266232406172) (lf 11140382732) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3187075) (lf 13556875338) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 8043708243428550230044) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 134155384815628) (lf 516151) (lf 516151)) (node (lf 7584145481) (lf 8117459186528457113620) (lf 7584145481) (lf 7584145481)) (lf 3408183)) (node (node (lf 10478164982626875768844) (lf 1135020364117164072) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 110514207752328) (lf 1004413780731969604) (lf 110514207752328) (lf 110514207752328)) (node (lf 16443662515) (lf 134148203937828) (lf 16443662515) (lf 16443662515)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1089990970752647314) (lf 1098953083654012936) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599003) (lf 9002920932959310135346) (lf 16980599003) (lf 16980599003)) (lf 113260637044776))))) (node (node (node (node (node (lf 90117) (lf 138546787147816) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 9150593966940080570422) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 65426781003847) (lf 8117315064743311228936) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250171) (lf 134152364916786) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812045835) (lf 7896107262643771342864) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796951) (lf 119860458373196) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843423) (lf 882806686598234124) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 14764703832) (lf 3293443) (lf 3293443))) (node (node (lf 10182836931262867980292) (lf 131951865233436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564847) (lf 1004411578487455764) (lf 1564847) (lf 1564847)) (node (lf 8121098341) (lf 134150351650836) (lf 8121098341) (lf 8121098341)) (lf 3277113)) (node (node (lf 121506840682645) (lf 16643981352) (lf 121506840682645) (lf 121506840682645)) (node (lf 50033081294923) (lf 122608700555332) (lf 50033081294923) (lf 50033081294923)) (node (lf 16309182643) (lf 11140415526) (lf 16309182643) (lf 16309182643)) (lf 3490145))) (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 8265042170506912530496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1549304248956297288) (lf 101164197019656) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 16980549853) (lf 9002902921859335503928) (lf 16980549853) (lf 16980549853))) (node (node (lf 9887797112474236461066) (lf 900805692213231644) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 9076653869361651925142) (lf 136353804124246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 990902974870536204) (lf 876645) (lf 876645)) (lf 3490065)) (node (node (lf 12282159251) (lf 109955995041832) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 516132) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 101158828195876) (lf 7315742795) (lf 7315742795)) (lf 3227973)) (node (node (lf 1564833) (lf 112161863598126) (lf 1564833) (lf 1564833)) (node (lf 1679437) (lf 778328) (lf 1679437) (lf 1679437)) (node (lf 138554908754148) (lf 107763280150566) (lf 138554908754148) (lf 138554908754148)) (lf 3260781))) (node (node (node (lf 13221568645) (lf 1080987066810892384) (lf 13221568645) (lf 13221568645)) (node (lf 1974447) (lf 138551351017536) (lf 1974447) (lf 1974447)) (node (lf 53332555817037) (lf 9127526408) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023647) (lf 7453376426261984362564) (lf 2023647) (lf 2023647))) (node (node (lf 13892706439) (lf 7379517370382741323804) (lf 13892706439) (lf 13892706439)) (node (lf 11511308765289750364200) (lf 9298276037806919712880) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8929278100447367282850) (lf 81371108507668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 101165808402568) (lf 900822184887795752) (lf 101165808402568) (lf 101165808402568)) (node (lf 98531217821735768226848834) (lf 1099000915765919782) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211023) (lf 909828284765110308) (lf 7584211023) (lf 7584211023)) (lf 3359055)) (node (node (lf 6509830161) (lf 13422362676) (lf 6509830161) (lf 6509830161)) (node (lf 14765629636) (lf 801715503818178568) (lf 14765629636) (lf 14765629636)) (node (lf 2039929) (lf 11945787434) (lf 2039929) (lf 2039929)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1134986279256391696) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579237) (lf 117661166649416) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733389981) (lf 97859890610188) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050873) (lf 107759388000324) (lf 17249050873) (lf 17249050873))) (node (node (lf 3422724115) (lf 109961632350236) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998078618) (lf 122607492284428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 974951) (lf 97866467393556) (lf 974951) (lf 974951)) (lf 3440943)) (node (node (lf 14698373275) (lf 1008916274136809512) (lf 14698373275) (lf 14698373275)) (node (lf 40136939708425) (lf 1004410481391730744) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723052) (lf 108858899480612) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3211609)) (node (node (lf 55528894308389) (lf 7379562420672666271798) (lf 55528894308389) (lf 55528894308389)) (node (lf 12470404365078690807826) (lf 8117233999950018412552) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140754200461496) (lf 7748461271151486107698) (lf 140754200461496) (lf 140754200461496)) (lf 89619861667856)))) (node (node (node (node (lf 155655) (lf 1335348) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 8043645209526441345082) (lf 31338833174565) (lf 31338833174565)) (node (lf 1108007568553951430) (lf 1098953083654062088) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084845) (lf 1098976173398786098) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5033517067) (lf 9298059812248247402512) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855654) (lf 138552156323916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 891820483057057804) (lf 1843297) (lf 1843297)) (node (lf 3457287) (lf 16375513196) (lf 3457287) (lf 3457287))) (node (node (lf 10182836931262867980292) (lf 8265123215508996046876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11806492703664705568800) (lf 1004418175557320724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121098281) (lf 91262283989028) (lf 8121098281) (lf 8121098281)) (lf 3506491)) (node (node (lf 270363) (lf 1135024762163740712) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 14966898758) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13724936103172250681444) (lf 97867675353126) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3195235))) (node (node (node (lf 1089541) (lf 13825761358) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 112163071557696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 104576584825608357357961242) (lf 107761266884616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 115461069619256) (lf 1007727) (lf 1007727))) (node (node (lf 1140973579) (lf 963856087935942684) (lf 1140973579) (lf 1140973579)) (node (lf 35737953558581) (lf 136354072559706) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 14764703756) (lf 942187) (lf 942187)) (lf 3227925)) (node (node (lf 14429905047) (lf 117653515960360) (lf 14429905047) (lf 14429905047)) (node (lf 11953940559313576148996) (lf 122609640030244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 5905924132) (lf 16846250187) (lf 16846250187)) (lf 3162439)) (node (node (lf 1564827) (lf 123156980039726) (lf 1564827) (lf 1564827)) (node (lf 59929625469003) (lf 1564780) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121147447) (lf 891803991590617126) (lf 8121147447) (lf 8121147447)) (lf 3375473))) (node (node (node (lf 1006706695) (lf 7379400270195359711248) (lf 1006706695) (lf 1006706695)) (node (lf 131954281660560) (lf 8855446067257749012544) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398229021) (lf 945830694444744712) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445859000902036996286) (lf 9002902928456405270596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9346855575561) (lf 7379535384781250838556) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 1004410478170505224) (lf 16711622839) (lf 16711622839)) (node (lf 827461) (lf 7231871355800711905300) (lf 827461) (lf 827461)) (lf 3309861)) (node (node (lf 3959660571) (lf 918839882200645672) (lf 3959660571) (lf 3959660571)) (node (lf 127007486189767) (lf 1826858) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194347) (lf 990893079265738788) (lf 16175194347) (lf 16175194347)) (lf 3490127)) (node (node (lf 1319057) (lf 13690830900) (lf 1319057) (lf 1319057)) (node (lf 12322848423038629232654) (lf 74774038544392) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8121131065) (lf 101162317971498) (lf 8121131065) (lf 8121131065)) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 7379517363785671557136) (lf 22541129293831) (lf 22541129293831)) (node (lf 64324987412517) (lf 136352864600136) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103322218653) (lf 111055640756236) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018081) (lf 13288276038) (lf 17249018081) (lf 17249018081))) (node (node (lf 10134659219) (lf 9298059818845317169180) (lf 10134659219) (lf 10134659219)) (node (lf 16980074653) (lf 1564684) (lf 16980074653) (lf 16980074653)) (node (lf 16040911047) (lf 828743702544842772) (lf 16040911047) (lf 16040911047)) (lf 3162419)) (node (node (lf 51129237069837) (lf 13690830888) (lf 51129237069837) (lf 51129237069837)) (node (lf 5973286981) (lf 14966784056) (lf 5973286981) (lf 5973286981)) (node (lf 7852679251) (lf 14093533220) (lf 7852679251) (lf 7852679251)) (lf 3359067)) (node (node (lf 10773348927598900822020) (lf 9150449851752004452406) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 133605361377491) (lf 801715503818375176) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 107764085456946) (lf 8389615675) (lf 8389615675)) (lf 89620667072540)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483584058) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 119859250413626) (lf 3825541159) (lf 3825541159)) (node (lf 9076798001593970114710) (lf 97865662087176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619420) (lf 882806687940509752) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944059559947) (lf 123154966773776) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957911) (lf 119860592590926) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695200) (lf 990899676335603724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293449)) (node (node (lf 85771907383428) (lf 95661001654312) (lf 85771907383428) (lf 85771907383428)) (node (lf 2105537) (lf 122606686879780) (lf 2105537) (lf 2105537)) (node (lf 13282196226605658701864) (lf 891803990382395428) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3408193)) (node (node (lf 221199) (lf 1135030259721961512) (lf 221199) (lf 221199)) (node (lf 129207314784459) (lf 13556768842) (lf 129207314784459) (lf 129207314784459)) (node (lf 13724936101522781798452) (lf 9002812839971183280166) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3211625))) (node (node (node (lf 4630585349) (lf 15033720928) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 113262583201856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003542139083) (lf 9002893888271801679880) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 134152767569976) (lf 2105583) (lf 2105583))) (node (node (lf 3154239495) (lf 95667980976156) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023607) (lf 138553498501216) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 120953527566348) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 10805747849) (lf 138546787024936) (lf 10805747849) (lf 10805747849)) (node (lf 125907571875973) (lf 1004400584578973734) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930661) (lf 891810587452260388) (lf 68727060930661) (lf 68727060930661)) (lf 3293511)) (node (node (lf 1826967) (lf 864791188308672564) (lf 1826967) (lf 1826967)) (node (lf 51132458639373) (lf 16376389748) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130791) (lf 11140792358) (lf 16712130791) (lf 16712130791)) (lf 3539313))) (node (node (node (lf 4765048839) (lf 79168327188496) (lf 4765048839) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 112163608428616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057693) (lf 9003001974662858768392) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 909834884116725828) (lf 8658067553) (lf 8658067553))) (node (node (lf 1224988445433233416) (lf 105563585773596) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 32439015923739) (lf 1004418174752014344) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 9002758786880050085908) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 6107389979) (lf 981890277923356712) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489772093634) (lf 1004410480989077554) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943823) (lf 909834881834975268) (lf 16040943823) (lf 16040943823)) (lf 3227987)) (node (node (lf 15101075617) (lf 14362001460) (lf 15101075617) (lf 15101075617)) (node (lf 131405532684431) (lf 666607514460258312) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643749955258445950812216) (lf 1098987168514752554) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3506557))) (node (node (node (lf 9740205152083120300036) (lf 7379562399781945344016) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325255864341) (lf 9298140907827865796680) (lf 64325255864341) (lf 64325255864341)) (node (lf 1135030266232520860) (lf 134148203511820) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248821441) (lf 945864779305205830) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013723795) (lf 8265060165114212745244) (lf 12013723795) (lf 12013723795)) (node (lf 138551351525532) (lf 122609640030220) (lf 138551351525532) (lf 138551351525532)) (node (lf 15503777959) (lf 882786898073387028) (lf 15503777959) (lf 15503777959)) (lf 3375413)) (node (node (lf 10478164982626875818004) (lf 1117004865827602472) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12101460469257547055112) (lf 1098983324787834936) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577896691) (lf 16375513124) (lf 16577896691) (lf 16577896691)) (lf 3244381)) (node (node (lf 56628540203047) (lf 9150485880549023481910) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089990970954113218) (lf 74772696563720) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255135803) (lf 891810588660383794) (lf 8255135803) (lf 8255135803)) (lf 1008892084880957468)))) (node (node (node (node (lf 1335429) (lf 1080969471201902627) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 138550948364346) (lf 2751766537) (lf 2751766537)) (node (lf 66526963769417) (lf 801715507710803976) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980599005) (lf 108863999754296) (lf 16980599005) (lf 16980599005))) (node (node (lf 42332338626565) (lf 85765396955164) (lf 42332338626565) (lf 42332338626565)) (node (lf 100617327796375) (lf 138552290541646) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564941984) (lf 13288128524) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293453)) (node (node (lf 1237139) (lf 1008901980485435432) (lf 1237139) (lf 1237139)) (node (lf 680003) (lf 122607894986788) (lf 680003) (lf 680003)) (node (lf 13282196226605524254760) (lf 990883183660941348) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3522881)) (node (node (lf 86441664369572614215221262) (lf 8043645202929371578414) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8043708269824413548682) (lf 1099000918181838922) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135043461982863588) (lf 828753596807315494) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3342697))) (node (node (node (lf 2483200005) (lf 16107044931) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 119859653066816) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 8117459179931387346952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 101162318233656) (lf 2056431) (lf 2056431))) (node (node (lf 13892722831) (lf 927827290380206108) (lf 13892722831) (lf 13892722831)) (node (lf 66524279119913) (lf 8265123247394833252438) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892515) (lf 882786895388770324) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 828750302433935496) (lf 1008906378532012072) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1026930679425286276) (lf 12819152934) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429788193594314408012) (lf 990889780730806308) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3244363)) (node (node (lf 2214830097) (lf 918839882200645684) (lf 2214830097) (lf 2214830097)) (node (lf 120960038027460) (lf 134155384815704) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880247) (lf 1098969576328855590) (lf 16577880247) (lf 16577880247)) (lf 3309941))) (node (node (node (lf 11208302727) (lf 900799095143464976) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376620322978) (lf 9298077857433082495048) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709890977997) (lf 882786895388639244) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034753) (lf 13154222148) (lf 8658034753) (lf 8658034753))) (node (node (lf 9731956873) (lf 8855301932278463594524) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957843482) (lf 14965571596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547845) (lf 1098959680723828756) (lf 16443547845) (lf 16443547845)) (lf 3195179)) (node (node (lf 12550627475) (lf 1135012667535654952) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 1004418177570586674) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 1098986069003108388) (lf 16040714415) (lf 16040714415)) (lf 3359063)) (node (node (lf 417827) (lf 16643981364) (lf 417827) (lf 417827)) (node (lf 1071978770998018190) (lf 7305577260705321746440) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153058410315284664) (lf 16375513130) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 3408255))) (node (node (node (lf 13490004101) (lf 8855301925681393827856) (lf 13490004101) (lf 13490004101)) (node (lf 11363716797751741530132) (lf 9298276015816687157320) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 794719) (lf 1098969576328445964) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 134153975529546) (lf 3195139) (lf 3195139))) (node (node (lf 14161436819) (lf 8265069172313467502620) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 122605478903828) (lf 516143) (lf 516143)) (node (lf 7584145449) (lf 9002902902068126203924) (lf 7584145449) (lf 7584145449)) (lf 3424567)) (node (node (lf 10537361557) (lf 14362001448) (lf 10537361557) (lf 10537361557)) (node (lf 110514207752328) (lf 13154902084) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577880275) (lf 1098999263142838308) (lf 16577880275) (lf 16577880275)) (lf 3375457)) (node (node (lf 88859811120682653817520134) (lf 123157516910646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 747672307753074696) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 115460666966066) (lf 16980598971) (lf 16980598971)) (lf 1335336))))) (node (node (node (node (node (lf 155653) (lf 11678277678) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 9150666024534118629430) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834326425623) (lf 747672312182259720) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 945853784188928050) (lf 16846119099) (lf 16846119099))) (node (node (lf 2885787659) (lf 8043681215233716191248) (lf 2885787659) (lf 2885787659)) (node (lf 65424767508531) (lf 123158993305676) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827035) (lf 12348489740) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 884824) (lf 3318163) (lf 3318163))) (node (node (lf 1243008891726479364) (lf 136349911810076) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581121) (lf 1004413777510744084) (lf 1581121) (lf 1581121)) (node (lf 7584129065) (lf 990873288056700948) (lf 7584129065) (lf 7584129065)) (lf 3359035)) (node (node (lf 14832378013) (lf 16912449576) (lf 14832378013) (lf 14832378013)) (node (lf 50033081278475) (lf 122608700719172) (lf 50033081278475) (lf 50033081278475)) (node (lf 2007157) (lf 1098969576328478758) (lf 2007157) (lf 2007157)) (lf 3514795))) (node (node (node (lf 1335435) (lf 13690830883) (lf 1335435) (lf 1335435)) (node (lf 10994736881380318601250) (lf 8855337980866691924032) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1794139) (lf 828737104132898824) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 111063023042616) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9887797112474035109892) (lf 918820090991149084) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651826838) (lf 138552827412566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 111057922768908) (lf 942181) (lf 942181)) (lf 3522833)) (node (node (lf 14429642899) (lf 112155286732840) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 1564708) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 108856349114404) (lf 7315742763) (lf 7315742763)) (lf 3260741)) (node (node (lf 1826977) (lf 113261375242286) (lf 1826977) (lf 1826977)) (node (lf 51132458688581) (lf 1826904) (lf 51132458688581) (lf 51132458688581)) (node (lf 138555110105316) (lf 882796792335859750) (lf 138555110105316) (lf 138555110105316)) (lf 3309933))) (node (node (node (lf 13221666949) (lf 1117015863829921888) (lf 13221666949) (lf 13221666949)) (node (lf 1581201) (lf 8043744292016778559552) (lf 1581201) (lf 1581201)) (node (lf 68725987057755) (lf 120955406614536) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 108864805060676) (lf 2023615) (lf 2023615))) (node (node (lf 13892968591) (lf 100066027552796) (lf 13892968591) (lf 13892968591)) (node (lf 11511308769138242388008) (lf 122604673597448) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1876069) (lf 747678904822841364) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 101165808386184) (lf 12482723880) (lf 101165808386184) (lf 101165808386184)) (node (lf 98531217785703672605851654) (lf 122608700391466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 12348489764) (lf 7584210991) (lf 7584210991)) (lf 3408207)) (node (node (lf 6510092321) (lf 963880277192015924) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 882780298318807048) (lf 1695823) (lf 1695823)) (node (lf 8121147481) (lf 1098976173398310954) (lf 8121147481) (lf 8121147481)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 95667175669776) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579221) (lf 119860189937736) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103053766813) (lf 101158828146700) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050865) (lf 1098986069003272260) (lf 17249050865) (lf 17249050865))) (node (node (lf 5570207763) (lf 8043681221830785957916) (lf 5570207763) (lf 5570207763)) (node (lf 1581243) (lf 107764957872140) (lf 1581243) (lf 1581243)) (node (lf 843847) (lf 801722103438393364) (lf 843847) (lf 843847)) (lf 3457327)) (node (node (lf 8043618171440365453450) (lf 1080973869248479272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5973286983) (lf 1004411580903374904) (lf 5973286983) (lf 5973286983)) (node (lf 17181843694) (lf 1098987168514752548) (lf 17181843694) (lf 17181843694)) (lf 3277145)) (node (node (lf 10773348927599102173218) (lf 105565330604086) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12470512451469747699730) (lf 666607518889443336) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056315) (lf 8117396152626348228658) (lf 2056315) (lf 2056315)) (lf 10939924496)))) (node (node (node (node (lf 548871) (lf 117658683621428) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 109963645616186) (lf 22542605918217) (lf 22542605918217)) (node (lf 999917328870719638) (lf 7231925392399170682888) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366109) (lf 7305793459875714990136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624270987) (lf 112159850332176) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 8265123241897275113548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695256) (lf 909834881834975244) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3178761) (lf 134148204101720) (lf 3178761) (lf 3178761))) (node (node (lf 1243022086335799300) (lf 9298140883638609985564) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1441222253865320480) (lf 1004423673115541524) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7583899689) (lf 801731996492808228) (lf 7583899689) (lf 7583899689)) (lf 3522875)) (node (node (lf 270359) (lf 1008926169741606952) (lf 270359) (lf 270359)) (node (lf 99740291233316286277107722) (lf 1004418178912763974) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 112434676557187077582389300) (lf 801731999043043366) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3309923))) (node (node (node (lf 872488965) (lf 1135020366734786638) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 8043699256020504772672) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 882780299661443080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 12348751928) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140973575) (lf 981870486713860124) (lf 1140973575) (lf 1140973575)) (node (lf 31339772813353) (lf 138553095848026) (lf 31339772813353) (lf 31339772813353)) (node (lf 106994141370981130044981282) (lf 884748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077)) (node (node (lf 10134659209) (lf 119852807651368) (lf 10134659209) (lf 10134659209)) (node (lf 11953940561512599404548) (lf 14965997604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930667) (lf 134148203560996) (lf 68727060930667) (lf 68727060930667)) (lf 3211591)) (node (node (lf 1826971) (lf 131953073193006) (lf 1826971) (lf 1826971)) (node (lf 51132458688525) (lf 884831) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986798647) (lf 9002902911963730853926) (lf 7986798647) (lf 7986798647)) (lf 3457393))) (node (node (node (lf 1543577607) (lf 85771570872336) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 9150593972437638709312) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 74774039166984) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 111063828348996) (lf 2105473) (lf 2105473))) (node (node (lf 18143082815497) (lf 102265050841116) (lf 18143082815497) (lf 18143082815497)) (node (lf 16711688377) (lf 1004411577682149384) (lf 16711688377) (lf 16711688377)) (node (lf 827429) (lf 91269397528596) (lf 827429) (lf 827429)) (lf 3326245)) (node (node (lf 6107144219) (lf 927847081589604392) (lf 6107144219) (lf 6107144219)) (node (lf 113812943986823) (lf 14965997610) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194343) (lf 101162317971492) (lf 16175194343) (lf 16175194343)) (lf 3539279)) (node (node (lf 1581217) (lf 981896874993221684) (lf 1581217) (lf 1581217)) (node (lf 12322920488879339945998) (lf 1098953083653816328) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528305946681) (lf 1098979471933243434) (lf 66528305946681) (lf 66528305946681)) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 100065222246416) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412501) (lf 138551887888456) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053652125) (lf 294924) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249018049) (lf 120959567364166) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 1581213) (lf 778252) (lf 1581213) (lf 1581213)) (node (lf 16040911015) (lf 7305793440084505690132) (lf 16040911015) (lf 16040911015)) (lf 3195187)) (node (node (lf 18143888187405) (lf 963882476215304232) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 1004418177973239864) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852679219) (lf 720932) (lf 7852679219) (lf 7852679219)) (lf 3391835)) (node (node (lf 1368103) (lf 7527172402059630149686) (lf 1368103) (lf 1368103)) (node (lf 120410953375891) (lf 882780298319003656) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332443) (lf 882803390747803698) (lf 8255332443) (lf 8255332443)) (lf 864776894858919964)))) (node (node (node (node (lf 1106053) (lf 12885426211) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 123157785346106) (lf 2751782921) (lf 2751782921)) (node (lf 53332287348809) (lf 7748434226463977652232) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020102025499227553884) (lf 8117450199120411656248) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 42332338626571) (lf 131951059927056) (lf 42332338626571) (lf 42332338626571)) (node (lf 135802102669491) (lf 123159127523406) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450662432) (lf 107759387836428) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3326217)) (node (node (lf 1237015) (lf 819750793317302312) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 14965620772) (lf 565315) (lf 565315)) (node (lf 13282160192310947151912) (lf 909818389160312868) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3440961)) (node (node (lf 778267) (lf 11677368366) (lf 778267) (lf 778267)) (node (lf 120410282221707) (lf 14966931530) (lf 120410282221707) (lf 120410282221707)) (node (lf 13724936103172250566708) (lf 7231952430489609371686) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3228009))) (node (node (node (lf 1409392645) (lf 15033172035) (lf 1409392645) (lf 1409392645)) (node (lf 11745419407) (lf 8043708263219759530048) (lf 11745419407) (lf 11745419407)) (node (lf 121510733373595) (lf 108860778528776) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 8117513249515194957880) (lf 2105567) (lf 2105567))) (node (node (lf 5301985295) (lf 819740897712701468) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 136355548954736) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876131) (lf 747678904554389524) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 12416458901) (lf 864791188308672552) (lf 12416458901) (lf 12416458901)) (node (lf 125907840311429) (lf 1004403883113906214) (lf 125907840311429) (lf 125907840311429)) (node (lf 68727060930637) (lf 11945787428) (lf 68727060930637) (lf 68727060930637)) (lf 3342663)) (node (node (lf 1564815) (lf 12214255668) (lf 1564815) (lf 1564815)) (node (lf 59928551661581) (lf 122609640079442) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130775) (lf 120957419880486) (lf 16712130775) (lf 16712130775)) (lf 3539315))) (node (node (node (lf 79187223900077411688054791) (lf 819734300642836496) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102816619585683) (lf 7896125307828606435400) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718491165) (lf 1098953083654602760) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 115461874925636) (lf 8658067521) (lf 8658067521))) (node (node (lf 1224996691971784716) (lf 7896071240443822080028) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11584834533905444192282) (lf 122604674023432) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852564549) (lf 801722100888190996) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 10537361555) (lf 1008911876090232872) (lf 10537361555) (lf 10537361555)) (node (lf 7896134315035445444742) (lf 1004411580500721714) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943791) (lf 13153894436) (lf 16040943791) (lf 16040943791)) (lf 3277139)) (node (node (lf 303139) (lf 14630469684) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 6567707497755597504520) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775554745) (lf 720938) (lf 136905775554745) (lf 136905775554745)) (lf 3539325))) (node (node (node (lf 9731907719) (lf 105562780467216) (lf 9731907719) (lf 9731907719)) (node (lf 64324987297813) (lf 8855446071655795523656) (lf 64324987297813) (lf 64324987297813)) (node (lf 9298167940976811278492) (lf 801731996492808204) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9482761497348356702400) (lf 1098987168514900038) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14161207443) (lf 9298077833243826683932) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 14965997580) (lf 532543) (lf 532543)) (node (lf 1108016365720617126) (lf 9002893894868871446548) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424565)) (node (node (lf 10478164982626875817996) (lf 13825065000) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 110514274869385) (lf 1099000916973879352) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846332147) (lf 120952453791780) (lf 16846332147) (lf 16846332147)) (lf 3277149)) (node (node (lf 88858040197222780681601030) (lf 112162400469046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981902380672499858) (lf 990866690986508296) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599027) (lf 9002902918560800620594) (lf 16980599027) (lf 16980599027)) (lf 105564055535656)))) (node (node (node (node (lf 1138823) (lf 1080969471201927232) (lf 1138823) (lf 1138823)) (node (lf 3825541129) (lf 7527172407557188288576) (lf 3825541129) (lf 3825541129)) (node (lf 1549291054346977352) (lf 9002812823478508863496) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 141304224719069) (lf 891813887195267128) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 42333143965709) (lf 819740897712603164) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968418983) (lf 119861129461846) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564941984) (lf 108858899480588) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326221)) (node (node (lf 1237127) (lf 100059182432296) (lf 1237127) (lf 1237127)) (node (lf 1614019) (lf 107764957872164) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 91266713174052) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 1319067) (lf 8855301942174068244526) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 14093639762) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135043461982863588) (lf 8117396146029278461990) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3178861))) (node (node (node (lf 4630683653) (lf 16644333688) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 123158187999296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029609626) (lf 9002902895471056437256) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 990893080339775544) (lf 2056415) (lf 2056415))) (node (node (lf 11745222795) (lf 10469408796) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023593) (lf 9298167939321234718810) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990891) (lf 891794094777729044) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 87970997764232) (lf 1116992771199516712) (lf 87970997764232) (lf 87970997764232)) (node (lf 1026932878448541828) (lf 14966636582) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788191944845590604) (lf 97863783039012) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3260747)) (node (node (lf 4362346525) (lf 12885426228) (lf 4362346525) (lf 4362346525)) (node (lf 13758972100) (lf 666607512983797768) (lf 13758972100) (lf 13758972100)) (node (lf 16577781975) (lf 9003001991155533185062) (lf 16577781975) (lf 16577781975)) (lf 3342709))) (node (node (node (lf 13355786375) (lf 9664004112) (lf 13355786375) (lf 13355786375)) (node (lf 1089971177395601554) (lf 113263120072776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103322218715) (lf 9932275724) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969249) (lf 134153572876356) (lf 8657969249) (lf 8657969249))) (node (node (lf 87970662170760) (lf 9298023790048298139676) (lf 87970662170760) (lf 87970662170760)) (node (lf 12550824091) (lf 122606686879756) (lf 12550824091) (lf 12550824091)) (node (lf 16376438980) (lf 6789203541226405904404) (lf 16376438980) (lf 16376438980)) (lf 3309867)) (node (node (lf 14698111123) (lf 918844280247222312) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 122607492595762) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 909835981346619428) (lf 1974385) (lf 1974385)) (lf 3424599)) (node (node (lf 1368227) (lf 16912449588) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 7453151213295266594824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315284664) (lf 7231952437086679138354) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 3473791))) (node (node (node (lf 13490069641) (lf 9150449830861283524624) (lf 13490069641) (lf 13490069641)) (node (lf 11363716797751741415444) (lf 113263388508236) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 778331) (lf 828760191729549324) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 945866979670638666) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 122605478952980) (lf 1581247) (lf 1581247)) (node (lf 8121016393) (lf 111060607123476) (lf 8121016393) (lf 8121016393)) (lf 3473719)) (node (node (lf 121506572230805) (lf 14630469672) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490503816) (lf 13154115652) (lf 13490503816) (lf 13490503816)) (node (lf 16577880243) (lf 134148204101668) (lf 16577880243) (lf 16577880243)) (lf 3408225)) (node (node (lf 100617059360903) (lf 131953610063926) (lf 100617059360903) (lf 100617059360903)) (node (lf 1761367) (lf 7231871349203642138632) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 11946098738) (lf 16846315739) (lf 16846315739)) (lf 123156241842216))))) (node (node (node (node (node (lf 286725) (lf 105564055535668) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 9298276005921082507318) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215052822) (lf 9002758780282980319240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298289549712696230074) (lf 990889780731117618) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5033271307) (lf 8265042144118633463824) (lf 5033271307) (lf 5033271307)) (node (lf 65424767508503) (lf 131955086458956) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827031) (lf 101162317971468) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 16375513176) (lf 3326211) (lf 3326211))) (node (node (lf 1243022086335799314) (lf 138548935098396) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1441187619047669792) (lf 9932890132) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6778593321) (lf 1098959680724205588) (lf 6778593321) (lf 6778593321)) (lf 3391803)) (node (node (lf 14832345237) (lf 1008923970718318632) (lf 14832345237) (lf 14832345237)) (node (lf 99740291233317385855918146) (lf 1099000917779185732) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528306159669) (lf 6789203551122010554406) (lf 66528306159669) (lf 66528306159669)) (lf 3539297))) (node (node (node (lf 1335443) (lf 13691543628) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 9150485886046581620800) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133398278219) (lf 8117396129536604045320) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 909828287046959160) (lf 1056891) (lf 1056891))) (node (node (lf 9887797112474236461060) (lf 927827290380107804) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9076653868811560468630) (lf 123159932829786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 14093533196) (lf 876647) (lf 876647)) (lf 3178773)) (node (node (lf 12282159239) (lf 113254932578344) (lf 12282159239) (lf 12282159239)) (node (lf 11953832472922519257092) (lf 778276) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7181262891) (lf 111055640805412) (lf 7181262891) (lf 7181262891)) (lf 3293509)) (node (node (lf 1269911) (lf 8265069182209072152622) (lf 1269911) (lf 1269911)) (node (lf 59928551710789) (lf 14764728412) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023543) (lf 9002893904764476096550) (lf 2023543) (lf 2023543)) (lf 3342701))) (node (node (node (lf 107762072748165) (lf 702640709391581200) (lf 107762072748165) (lf 107762072748165)) (node (lf 1974465) (lf 8855419045659984740416) (lf 1974465) (lf 1974465)) (node (lf 53332555816989) (lf 9127690248) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 891820484265033796) (lf 1958111) (lf 1958111))) (node (node (lf 7600842263877932630150) (lf 9150404801462079504412) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953526455) (lf 1004393985495842824) (lf 12953526455) (lf 12953526455)) (node (lf 893029) (lf 6567788569145960087572) (lf 893029) (lf 893029)) (lf 3227941)) (node (node (lf 1269787) (lf 1008908577555300392) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 516138) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 945857082320945188) (lf 7449927727) (lf 7449927727)) (lf 3440975)) (node (node (lf 1319069) (lf 1008916274136809524) (lf 1319069) (lf 1319069)) (node (lf 61028197556295) (lf 9126903816) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147449) (lf 882806686598234154) (lf 8121147449) (lf 8121147449)) (lf 3539321))) (node (node (node (lf 13356032135) (lf 9664102416) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864371) (lf 123158724870216) (lf 64325255864371) (lf 64325255864371)) (node (lf 139103322218701) (lf 107756703219724) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050849) (lf 990899677409542212) (lf 17249050849) (lf 17249050849))) (node (node (lf 5570256915) (lf 8265042150715703230492) (lf 5570256915) (lf 5570256915)) (node (lf 1532061) (lf 122608700391436) (lf 1532061) (lf 1532061)) (node (lf 843815) (lf 801722104780570644) (lf 843815) (lf 843815)) (lf 3506479)) (node (node (lf 1286173) (lf 1117002666804314152) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 12348547128) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990771) (lf 13556596772) (lf 1990771) (lf 1990771)) (lf 3293529)) (node (node (lf 10773348921001831055364) (lf 8043645207327418089526) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12470512453668770955282) (lf 9002677715489687502856) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615731) (lf 828760195219259442) (lf 8389615731) (lf 8389615731)) (lf 85764591607836)))) (node (node (node (node (lf 155659) (lf 138549404860468) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 8265042167208377647162) (lf 2751782949) (lf 2751782949)) (node (lf 1108007568553951382) (lf 7305712368694143107080) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419804) (lf 7453367412465659838520) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13624369291) (lf 113259361976336) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 9298140910026889052236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12986944728738600517664) (lf 13153894412) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211529)) (node (node (lf 10537312403) (lf 8855446047466539712540) (lf 10537312403) (lf 10537312403)) (node (lf 1581241) (lf 122605479493652) (lf 1581241) (lf 1581241)) (node (lf 8120770601) (lf 828753594659684388) (lf 8120770601) (lf 8120770601)) (lf 3350935)) (node (node (lf 270351) (lf 1080987063388209192) (lf 270351) (lf 270351)) (node (lf 120410416455883) (lf 122608834773062) (lf 120410416455883) (lf 120410416455883)) (node (lf 13724936103172250681396) (lf 8117369124431514189862) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3342691))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 9150503900445091135552) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733439179) (lf 8117450172732132589576) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 120958627840056) (lf 2105595) (lf 2105595))) (node (node (lf 3154255887) (lf 1008892084880736284) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136309) (lf 131956428636256) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892581) (lf 16375513100) (lf 1892581) (lf 1892581)) (lf 3293461)) (node (node (lf 12416376981) (lf 123151745187880) (lf 12416376981) (lf 12416376981)) (node (lf 125907840344261) (lf 14966161444) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129722712141) (lf 828760191729549348) (lf 62129722712141) (lf 62129722712141)) (lf 3227975)) (node (node (lf 1237135) (lf 136351119769646) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 1826924) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986667575) (lf 9002920926362240368678) (lf 7986667575) (lf 7986667575)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 8264843985735028801552) (lf 2617319431) (lf 2617319431)) (node (lf 32439284441139) (lf 9150666030031676768320) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057741) (lf 1098953083654438920) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067577) (lf 7748542345840383574084) (lf 8658067577) (lf 8658067577))) (node (node (lf 10035172900632860393480) (lf 7379562406379015110684) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136352328261814) (lf 9127583752) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852630117) (lf 747678907909849108) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 3959644179) (lf 12885426216) (lf 3959644179) (lf 3959644179)) (node (lf 127008023060679) (lf 860288695843356722) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194319) (lf 1098979471933243428) (lf 16175194319) (lf 16175194319)) (lf 3162451)) (node (node (lf 1843361) (lf 1135019264605519924) (lf 1843361) (lf 1843361)) (node (lf 12322920488879339913230) (lf 666607514057605128) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8658034777) (lf 13153894442) (lf 8658034777) (lf 8658034777)) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 9150404794865009737744) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638464533) (lf 9150548940839411433544) (lf 31339638464533) (lf 31339638464533)) (node (lf 1135030266232520908) (lf 5905874956) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17248952545) (lf 13288439878) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013707411) (lf 7896125283639350624284) (lf 12013707411) (lf 12013707411)) (node (lf 2072769) (lf 1826828) (lf 2072769) (lf 2072769)) (node (lf 16577781959) (lf 107762072190996) (lf 16577781959) (lf 16577781959)) (lf 3309875)) (node (node (lf 51129237020685) (lf 981896874993221672) (lf 51129237020685) (lf 51129237020685)) (node (lf 4899512329) (lf 105015709204536) (lf 4899512329) (lf 4899512329)) (node (lf 7718199347) (lf 14764703780) (lf 7718199347) (lf 7718199347)) (lf 3490139)) (node (node (lf 30239724216359) (lf 109963377180726) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092909203) (lf 891787497707962376) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332411) (lf 9002893911361545863218) (lf 8255332411) (lf 8255332411)) (lf 10940022812)))) (node (node (node (node (lf 1138821) (lf 12886237248) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 131953878499386) (lf 31338833158153) (lf 31338833158153)) (node (lf 66526963769431) (lf 801715506368626696) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245789) (lf 882806689282687032) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 42333143932939) (lf 136349106503696) (lf 42333143932939) (lf 42333143932939)) (node (lf 101717107859607) (lf 131955220676686) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589668572) (lf 1098986069003108364) (lf 140752589668572) (lf 140752589668572)) (lf 3178765)) (node (node (lf 3691175955) (lf 864786790262095912) (lf 3691175955) (lf 3691175955)) (node (lf 581699) (lf 122607492284452) (lf 581699) (lf 581699)) (node (lf 13282196221107966115880) (lf 11140382756) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3473729)) (node (node (lf 188431) (lf 102266258800686) (lf 188431) (lf 188431)) (node (lf 129206375243915) (lf 122609103208522) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104933028083) (lf 101166210285606) (lf 139104933028083) (lf 139104933028083)) (lf 3260777))) (node (node (node (lf 2483134469) (lf 16107044899) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 8855365002464456196160) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675210) (lf 7748524298456525225992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 945857084065988664) (lf 2105535) (lf 2105535))) (node (node (lf 9731956875) (lf 864776894657495068) (lf 9731956875) (lf 9731956875)) (node (lf 35737953542185) (lf 138554572243056) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925351) (lf 81366679322644) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 12416360585) (lf 900819985864507432) (lf 12416360585) (lf 12416360585)) (node (lf 1026932878649893058) (lf 1004410480183771174) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13429788193594314408036) (lf 945853783786012708) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424585)) (node (node (lf 8191210140627507527822) (lf 12482723892) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625468941) (lf 1099000918718709842) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712130743) (lf 11140956198) (lf 16712130743) (lf 16712130743)) (lf 3178869))) (node (node (node (lf 9597689991) (lf 837748699420753936) (lf 9597689991) (lf 9597689991)) (node (lf 133603213631667) (lf 8043699260418551283784) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839492374438441861196) (lf 81366276538380) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658034801) (lf 13154058308) (lf 8658034801) (lf 8658034801))) (node (node (lf 1224996691971784712) (lf 8043645193033766928412) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104751532957909034) (lf 1099000913752653832) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852564517) (lf 882786895388819476) (lf 7852564517) (lf 7852564517)) (lf 3424553)) (node (node (lf 10537361547) (lf 1080969471201902632) (lf 10537361547) (lf 10537361547)) (node (lf 8486430125394151096454) (lf 11946156082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 107758045659172) (lf 16040911055) (lf 16040911055)) (lf 3293523)) (node (node (lf 319523) (lf 15033172020) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 6789068426640514777096) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303956283577) (lf 14764703786) (lf 141303956283577) (lf 141303956283577)) (lf 3359103))) (node (node (node (lf 13490004103) (lf 8043645186436697161744) (lf 13490004103) (lf 13490004103)) (node (lf 11363446580124630417428) (lf 9150593976835685220424) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1135028616763637916) (lf 828753594659684364) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3162371) (lf 13556711498) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 113260167282716) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 134153237331980) (lf 516155) (lf 516155)) (node (lf 8121098343) (lf 108861583835156) (lf 8121098343) (lf 8121098343)) (lf 3359031)) (node (node (lf 10478164980977407000588) (lf 1008919572671741992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490503876) (lf 1004411581708681284) (lf 13490503876) (lf 13490503876)) (node (lf 16443662547) (lf 7248478244) (lf 16443662547) (lf 16443662547)) (lf 3342685)) (node (node (lf 88859811120685952419553314) (lf 113261912113206) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1089988771729391762) (lf 74774038741000) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599019) (lf 111062620389426) (lf 16980599019) (lf 16980599019)) (lf 109962102112296)))) (node (node (node (node (lf 1204359) (lf 918844286085726280) (lf 1204359) (lf 1204359)) (node (lf 10920724715757726105608) (lf 109964048269376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1549304248956297302) (lf 7231952413996934955016) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 17249050869) (lf 8117459206319666413624) (lf 17249050869) (lf 17249050869))) (node (node (lf 9887580933094851559428) (lf 837755296490520604) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 123159664394326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668512) (lf 13556596748) (lf 140752589668512) (lf 140752589668512)) (lf 3375377)) (node (node (lf 1499287) (lf 102258474123304) (lf 1499287) (lf 1499287)) (node (lf 1630403) (lf 122608700391460) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1098969576328445988) (lf 7449976939) (lf 7449976939)) (lf 3178821)) (node (node (lf 1319063) (lf 7527172397661583638574) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 14966997074) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 138555110105330) (lf 828753598149492774) (lf 138555110105330) (lf 138555110105330)) (lf 3195245))) (node (node (node (lf 4630814725) (lf 1008923975214694486) (lf 4630814725) (lf 4630814725)) (node (lf 1581231) (lf 131954281152576) (lf 1581231) (lf 1581231)) (node (lf 9224371956382669815962) (lf 111059801817096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 9003002001051137835064) (lf 2056383) (lf 2056383))) (node (node (lf 13892706443) (lf 963856087936040988) (lf 13892706443) (lf 13892706443)) (node (lf 11511056563710617616424) (lf 9150666044325327929434) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1990851) (lf 9932406804) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 101165808402580) (lf 1135007169977434152) (lf 101165808402580) (lf 101165808402580)) (node (lf 1630279) (lf 1004418176765280294) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314358860) (lf 882806686598234148) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3293515)) (node (node (lf 6509830173) (lf 1080969471201902644) (lf 6509830173) (lf 6509830173)) (node (lf 14765629642) (lf 74769206706184) (lf 14765629642) (lf 14765629642)) (node (lf 16577781943) (lf 1098969576329019430) (lf 16577781943) (lf 16577781943)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 1008885487810969616) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376418857106) (lf 8043708267617806041160) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709890977949) (lf 91262015537164) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 945863681135755332) (lf 8657969217) (lf 8657969217))) (node (node (lf 1204243) (lf 7527172387765978988572) (lf 1204243) (lf 1204243)) (node (lf 16845856947) (lf 12818137100) (lf 16845856947) (lf 16845856947)) (node (lf 1892455) (lf 7231925398996240449556) (lf 1892455) (lf 1892455)) (lf 3326251)) (node (node (lf 12550627467) (lf 927851479636181032) (lf 12550627467) (lf 12550627467)) (node (lf 48933166964805) (lf 122607492759602) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211053) (lf 13288128548) (lf 7584211053) (lf 7584211053)) (lf 3473751)) (node (node (lf 1466531) (lf 1008923970718318644) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 81372987424776) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 7305739413381651562546) (lf 136905708437688) (lf 136905708437688)) (lf 3506559))) (node (node (node (lf 900799099506311300) (lf 9298023783451228373008) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 8265069198701746569292) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 882803388063301644) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 990902975944425546) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 119857237147676) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 1004400583371014164) (lf 1564859) (lf 1564859)) (node (lf 8121016361) (lf 9932832788) (lf 8121016361) (lf 8121016361)) (lf 3522871)) (node (node (lf 14832345243) (lf 15033172008) (lf 14832345243) (lf 14832345243)) (node (lf 13490487432) (lf 14966882372) (lf 13490487432) (lf 13490487432)) (node (lf 16846315731) (lf 801731996492840998) (lf 16846315731) (lf 16846315731)) (lf 3440993)) (node (node (lf 127005875364007) (lf 136351656640566) (lf 127005875364007) (lf 127005875364007)) (node (lf 48934106587207) (lf 91268592222216) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 120958225186866) (lf 16846315707) (lf 16846315707)) (lf 131952334995496))))))
set_option maxRecDepth 524288 in
private def p26359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81e0ee820684070774101420983ba082212cc1df04b109760ef825c87f70c8c1fd43f586460fd2100c1dd04010d6618f83588827121c2094411890e1042207c487081d0a7e180829e85470c04151426183be098212dc1df04b5097e0ef825e86b70c7c1ad4357863e0d5a1a9c31f06a50d5618f8354873b0c841ce439f86420e7a1fcc32307f1102e243840a881b121c206443f890a10fa21dc485087510e62428438887b121421e44998906126224bc483092d1276241849c9f130c7c7c44f8585963e127b2c3231ec93b0e2438ec29de3077c7784ed386023b4a7cfc0451d493e7627982049f3703c40758f4b1e253e6601e832a9e6b3cd41954f9781ca3dd22cec4b90b391b5e3e286d69ee304847b8813c8df71f1437d4eb39d66094a7cac13706fd3e4e2c88f9186561c9c3dd4f8f80be3e1c1024f8d82c214fa7c5c05b00ce0dea11dc64b047606da7c4c06709e60d6a7c3c0c1017a00a2195c31506553e1618085b7023e0a8a248c47b0cc212427c1cf7b0ac90fde19183f69f0304847b94f7f837a052c0b94f7d82c202dc0db449588f6125219dc04306753dee2a6854b09853de6180811f053d1f0e3e287c29eef18c431c86249eeb0c5401e81091e6a0caa1fbc58307ed3dce24385bd069e10427b8c48713d63d9c2de84109edf073c09f43f781f60fda24dc483039e199c24d4f6d833a069c09d46df8e1e1b7a19ec3b906793dae07883f89ed33d8c7b3c05b040d3d96242848707e53d8e27884ed0c95094e0ed82529ec3071c09d4f5f864603c41fb4f5d86460fda7adc4e500a2145c7acc0711eaf1e64349c7790d253d560e581429ea7047c1524f51815e08ca723c4ad03f61a243c74cb38c9e16243094ca59e9e324a651c5590aaa130a64ac3ff0841324e0ec80850451127e337849e991b0dbc1b48e46874b32341d28c93074e32ca1d2cc8d19460e9464a4ca3875632366528ca3076232327a7ceb10d2d3d3631c862f0bc13d2e090840e9ccf0eb41d48e669e9300e47a14f47833a069c09e4f4583b2022c1144f4389a20cb27a0c3b509a2149418a81d9010a00e411486d906591c9e3bc87269e7f06740d381429e7b039401d82751d8a3cee75f81088d5f1de43574f3983be047407982070972097279bc6230b3d3cd639486b18e1e1ac25e5c3b107662f2a799c4b70972181a4f5c4f313d53cc6339849c9e5f151417d80af04613cb632a830a9e5711ec32e84929e53134c29281d9010a07ac1138f279d621b0a792c56d01c6042412986eb0d4d3c8e18f8489090e0d6a78fc6731e3d3c8604582268dd71f243754f1f8906074c24f4f1d83963c6e05d80dc828b051472d84d51d15051626784d11cb905060a0819f02893c6607d83fa851b0be41464f178d1e1c82747c2f51d1d3c5601983289e270c7c03080c506b53c4614889ea9e1f395c1da8ca89e1b0fb45494f0b8e221b863ec86e09e13068c0dac1b501b93c163be8e798fa21ad22fbc121028517d62fb85f5098508160ee820493d707744f54e4d9cf2396c7828e4c9cf339e41d483a7195939e673c83b5193d0096295839d073200942fe84c29e0f30ac62383a7187d3c161d783a7191d3c0e2a281ef04650f6624480c507b13c067808e5b076632b2780c3b1076e323a77fccab1d120ed472c4efd88f6071474784931df71c643c1c7850f053be617c82b11d1d3bde08f81cd058e050a77ac5f302a60b62779c48505fe18143254ef18b0603ec12e4eef8ae6130c2d985a09dbb12b476e853c9ddb13340f44eeb89d2014c1a34ee98d8a1a3e3e5868e8bc7014403845df8bc618c42ef4ee78f421b1a772c21b03cd3b8e30683b70a793b8633c871e9dbf12b476ec79d0f921e220f2c1d503c907ae0ea803703d53b6e29185389db3149429c4ed7838e04fa76ac3290a7a3b3e39187a18f7e1e8236ccecf0db13b4e2e0812b05453b460ea81ea8e731ce4767c7c90e3d3b360b780a49d97007400b807e9d9304cc09681b69d8f1604302825e821703940854ec589ae09d40f54ec38b8204ac2074ec182163afe36486ad8f521ab275ec7390f921a5a29fc5f9087514ee241849e894714fc251853a9d7704d475cc12f036d3ade29183ab0a7903ae07680eb036d3ace37587c90f6d1b3e28b8eb30d9d0f662ad83d886730c7419c4e9383be3a4a36ac48907b11a2634486d48e671de43994eb58f921ce2395c31d067919e633c872a9d671f243c84ea5863a3a92758c7c90db13abe01181129d5314947544007800e000c29282268eab04840db46818d021d523c9c4e5068919f633e87929d5b145c254858a8e5b19f43964eab863a0cea754c79d0a793a9e34286dc8da31f2c3684ea589b60cf2751c031005a31b239fc0ef02251a16342873e8db71b443e586da9d431f243674e9f89ce145a74ec0f102253a6e3c086a18f5e1a82093c125025200a2091c127024600a274cc11d023600a274bc0af01ad27ae0338206861b0bd418645a581de09722cfc5a50966167a49ec9eb05720aac15b893c93d73a5c4f582ad12b13a5e15782bb12693a5644b8893082e2242749c0ef0af20972713c1c7023e050a707ce931c4e0ed47074e93875e0ea470b4c3986c20dbc1b58c3883cf07540f34327862a0c9a748ce911d2600b40188c569d273a445e7803717793a46017803500762efa747c1c50615) (ReplayFast.packedGroup 6 0x1394342838ca0bf053c16c505d8d3a1ca282dc6830db916b608085aca0b319f4390505780820164014505580860ce21a6c34d07ad414e4f5837ca0a3047c09f504f8cce3df2826c4b1097a1682825cbf1041e2ffa233c467093941263b6877ca08f0c340ba86b90e313f363338fcca08b02c406a5043a0120caa235c66708d541060aa8157005140fe2bb8f5e8e8b1db43a2503d8f56158a81dc4db0b4140e629e90378d3a1e9a81ad01b1f4540ce2dc864aa0630e0c817c549079940b62be864aa057152411850298a2e409e33e86c48d7b1c643c184948d0b1a1435e502580720292811c0af01a94086320823ca03f114c80ec6530925406e3c086a10ef61b84057854520331f4410a80d68eab121c3aa50178caa405618686151fdb1ed4389475d82223fb2203c75d080d404e0e28f68a02319f43cf500f87020f327f8c65f1fe140360c98ff4a01707a4804c6cd0e51401e74d8494a00b1b8434f5003835e04ea800c5f3070610b27ffc0b5079d3ff60de84531ed13bfe302843e8b5b05240b94547882a0d042d78119080d0b6e2f5814b05ee114c32981bf08f61dec3be87051cf21ed416d82d902e605d430a86131dfe0214292856d01c6027429c879d1d621bac360822704a616b42a387889ff7047c1514fb78a863eda7fcc0b106d20f3a7fbc0af1feb0c347da80d49fe715147f8cfc30f66158a7f7c15308593fb608780289fd706840d7813c9fd3016c1024fe79f56124a7f2c65506193f8e3378f7c9fc3056421e4fdf89e60d62234c4691fbb072424c4fdb835203727ecc1cf09313f5e0a6844d1fab17a42164fd38436311a7e8c70f0fa53f3e058821b01ad3f3623384969f973b9c29e4fc9871e0f627e3c64108213f160df84929f8706f47e0c65f06193efe058830d1f7b035c7dac6a30e3111ae2358fb49f7719841864f698cc23da27dcc141023e0b3a7dbc0b107993c160ba8f0509251ece38d87b29f6b072424e4fb380b201fa3d8c4930f061ec27d8c54904653ebe34087249f5b06bc0a14fab8c2a3ea63da877c9f373e8c7c7ce9b01ad3df60e7853a9ee3072429d4f69861a3d6e38c878309253d4e39386bc9ea314946498f498dbe1afa7a1c3c3077a0e3c239405980ae01640db4f3d8d061af279cc19b0f153cc626a8f929e5b153c2b24f2586921042790c0b101ad3c5607d858304bd3c0600a801f02253bfe30984cf0c293bf61818f9a84770c0c11d4ed5862a3b52756c4c91d593be60ee8f709ddb0c047a94ee386d23d6a762c1dd1ed13a5e0ed8f249ccf07747c747e1899e3b8a3efc2f51df91f767808efe8fb712147be47d9875e399a3ebc3b51e910cf6190833c8fa30bec7a847cf89063cc23e5c11f1e711f2617a8f2c8f8b075479e47bf862a3d0a3dcc3151e291ebe2938f208f270c5c3c9478580763b123bcc1d51dd91dbe3308ef8804b0c84012423185f608c2112c1d9044908a60ec822884570764115422783b2089a38ec1c11d2d124e23d849286870c5c1a14347862e0d1a147c2f9051d07ee0eb81fa83ef075c0fb41f983ae07e20fac1d703e908ce17d823287170c641c5428b85f20a2a144c2f905110b5e17b82d683d307540f4422383b2088a185c2f506150c2617a8308860f0bd41834329862a0ca2196c31506590f9618d83e4868b0c5c1a243e186360f821f4c31b07d10f8e18d83e2885b11f421643cd89020f32214c47d08511a2e38e868a8e371c7438d470d8e3a1c3237fc71d0dfd1ba638e86e88d4b1c74352419b8f0a066a35cc7850d711d2e3c2874a8e1f1e143b746a38f0a1a8a009c70f00251b3638786cc8d3b1c3c34e46958e1e1a52378c70f0de11a0e3bc86828ecf1de43b3469b8ef21a6a3abc7790ead01563d780548f5b1ebc3d647498f5e1d22372c7af0dc91bd63e286f48ebb1f143ae47378f8a1cda3dac7d10f9d1db63e8876c8e0f1f4438347898fb21e22343c7d90d0d1dae3ec876a8eb71f643ad47438fb21d0a382c7d90e091bde3ec86f68f531ea43dc47758f521dd23b2c7a90ec91c0e3d487028ee71efc3b9473b8f7e1cea34cc7bf0d311d8e3e587628e031f2c38046c18f921b0233bc7c90ced1d3e3e4874e8c5b1f74316478f8fc218b23c6c7db0c591e2e3ef862c8f131f5c31645718f6a15c2256c78b09591b063c484ac8d7f1e3c25646bd8f1a12b20cdc6bf03351aee35e819a8d171b040cd46878d76066a02ac68b00a9004e34380128d071a0c009467f8cfe004a33dc67b002519de33b80128d6b06fc23d84930efa1f4435a814b02e61f3c2f586130ef61f64382826d05b13e9e1e1839e9f4b011439542d585ee0b5216cc2f705b10b6e17b82da885711f4215440788fe101a1e5c48107950f3e24083ce87130c641c4438d86320e321c3c319070d0f9e18d83e6891b11ec246448f88f6123a7c6c4851f1912460e2849086770c7419d453f890a14fa24fc483093d3d9e0ee8f669e97121c7a54f6b86463daa788c4f31e213e8e0e18f2a9d1f19847474f458a4e3d1278cc5831e313e8626981ea9d8f077c7634ef585ee3bd2775c3171dd508f6181823c87bb12241ee4437890a10da19bc31d066d0e8619083a087370c841cd439986420e622d2c1df0b490f5e24483d687ab12241ea43db89120f6a150c30105410a9618082a4854f0c0415343f386460fca171c2ff05c5)) (q (ReplayFast.packedGroup 6 0x344c692882509ce3d12344c2d104fe1b7c3448dad1e760a446a690f51a453cee1688d1d21ea342a75fc3e507fa0d646af4e47895e131463480e5096238a68b28dd38ad603941f283e707fa10941ac839f02121aa43478dd32292358a6e9cdd306d2357a6e9ca530bc60ebc6ae4c6981ca318613a8dd28de315ac072831b0de231846348dd38436439a634c31b0ad631846e98c689bf30a441034c698ad603943ac83e507fa0d6463483691385374e18d856b18c236be07291629b5b139c8454c6184ea09cc12e8c7118ca09fc1488c5f18c2075c2738215009e149472346f18de209b413a8c628de315ac072831b1b5a085410d8c5f18c631c410381db04fe094c63086eb0de214943db86bf09fe16426d6c56b01ca25841b48dad07ca0ff41ac8c9a9b5b1d64366877918d901be0378cae895713941b4851680df3a2c62484b3096213142578d7301ca00ac00c8017002a075410d81e71d7e1b0c3658eb50e9e1a4c79d826900de002402780511b5a0d5c1ac83c507fa0f941f184ab084a0e7c6d7838b875e0e2a6d6ce231bea02546d64daf9c5237e46d7809585220972037c74f1d4219e40158019002e005418d8677010a021c8b4825d04fe01bc1b48dd306b20ff41f283e3095210940fd839f1b5e0a44714406f94a602540375169802e00546fc839f073a10941e283e307fa0d646fa916786d21e4a8b2c75922c71ac408451619e763e828afc121081945761da8328a133170484c515b86a60d6c02e837e964b00dc0188bc495e3136401f81e695cb15dc570c42f1ed52b7e330849295b3136401f8ed084432b945928af115c22b6456f80e304d22cec17f8301060626d44db82211329445e0de90468443088426c803f062a075c0f781f1222d4566074856f07cd455e07181028f8f1c6c3e351558cb60c2a8a8c3b10f7d2bc65788b24a1fb0cb4767853895ef0cac7d783e495e32b948a78ad9167600fc87e81d715e2454c57b827522a21e128a9c2ff060243e28a8c0e51e75453e17f830120f5453618182fd04951f8629287e0a297109c1c64ee79dce14e28a4c3690bc5451e1be8eaaa28b139428a4b3b96764344324863706060bf478485650495450e36e869b21ed45062bb8f5ca27f03940844f458a4e3d247a2513d80660ca4394869500e144ee36c8328963b13342658b1c8a2719f428951398f361b340f2513781d219da4ffc2b113fd44d621783f2a26700e4194905d21ed44c629886c0a25f410c0f45123a246079a896c25b04b212e400f8208a257021405051298cfa1452893d0090651448e0199122a24b00c40f3912386d20144890c6cb223f1a4c038511d806209ac3bc5061a0c2145a88dc5250d81446600c872aa22f19dc36181e8a20313241369100a22b0f94889c6810e61444626690290ef13ba677481e6a21f1cb433d51018ada4402886c6830d952ee6279806704112dbe5b785d10b962ee25b7cb6f0b922dca75fc03b04de3afa86ac32d21aa1ca2885c0870d961a6c052510989ca0d0a883c05d06b1441604585270719440e04380a4a20317242c8459b8aee166a87fc03b021143f617f830101f6160c13045378f4214da87dc42f08ed1aee37286baa1f315e412d50f7810a029287ac525192543ce34c86c6a1c7438c0f450f18b92276a75fc1091d7e1de2877c36909ca43b60288346a1d7136c19d50e98076439e0848ebf03d143962b780e907c9438e2c890e18f521b2286fc0a50c1243760b382f2a1b7094c37790d98d5e042286bc1090d5a1b2476847bd8b221ef486ac6cd1da1434e49482b1137943461808303219f016c10050cd8a8a158a865c2f70bd61e22864c1190b5e093c155828d0f921bdc38850c78cbe3fd60e08ff4a01340240f350c587de104a816c581205918562f58614a18733a471982751a89430604e81bb02e940be05a902ea10b048409e475f8326035a3adc1c30162421424a474981621d7c3ad87490ef60f3c31490a8a17f00c410b84d704e242f60388ee903d13c5e027803300e23c5c19350bb82c6181421d50b9816e02e401450b782ae055485ac07900ea00a2233c66708cd42ce7da830aa163052c3e7c5eb05b1074e0e987cea15f16fc15350ad8ca6111424941d183a214ea855c661215141160e19044a153070c24a50a78b5e046414750a58df61c223c6c7070f19428e2298984a1431364195509f889a2aca84ec5ab051d426e284898ea13304ac2094e7f8b52174a728c3a50fb239441da8e7e81eb03e407a81b6921b113c22884431219425e2278451120d405632a85e90892405284ac159072610f2849c55b018a0f6a838c11920e13eee0e28fba9fdf17cc7f750918af2168281ec1c11e5e197c3708711061540663c4903c8d6f151405786b30d6e1b843509018a03f027480f508f8162407e0dd901f211b3a6c06a508b809e07ea844c1bf203d421e2f486149d8f097c7638583087542161e690838e921e02840c29f0b76097a83fc24f1de941f612782d8a0eb046483a507b81de096283cc12b082141de0908410a0eb11fc17b85af049e0a34839c6ff0f1d3f9e3298fe6a0e316bc146506f84ce3bd2834c39502c210f23a3c38f20d1101e2038746a0db04642d78f38a0d705740db50698c5e18cc833c43d03521b5235ac4530d6941960908f24a0c706a421e50618cfa12b2342c3cf079a) (ReplayFast.packedGroup 6 0x1adc87b86970d3a1a6c75887a70d9643d429e81e705a2182410c8b6b061e0bca35bc2eb16961adc1d186470c6a15945afc525010a00dc2668ba9172a1e743d287a71d621a6c366822722562d7c0f34b958a4a120c242853d172311345b6c453154d2d7e11680c904322dac57ec30f04951ade1d18525010a00dc266844107722dfc57e871f0e521c8c758869d0d9a1e8487a82272256079c29c814b03761adc0b94721865a417405243c9a2de1c82175cb9105d62c245d78b95075e148c043831916be131c7a283c91652079c10c820f17363adc5d98e29026e2db2714c1d50ad638a275bc3af0a46131c27284fb0a721e943938afd084e458c09b8b649c53131c24184851dba18247144b9b962607542638f450906121c242848915a62b5c563856b1f122b340c384e508e6182476e4b99a2c62c825c8c2eb160a2c221e4c483090a1b2c363869b0f42029429e816707912e1e0b3847283f3139c027821503f12d7e01b8b28962713347724b0f899a079a582c187090612142014afd86520dac5d2456789ce13945898f89164112460e2866106163bec24843ada0ba0ca2175cb09075a2ea45ca82eb1e8a18d432184850bb2159c5cf42eb97520eb41758b951e8a120c243848515fa2c145dd4afd8b922bf45da44f98162070c80380d6884f121c24484e709ca2cdc7c48b7685d72ea41d686350c8617641758b79170e2e0c2e484f9084e3d145c044f9890a2aaa175c643075a18d42ec8ba909f20bac2e48ba4961b121c2448b411f122e3a27ccbbb06d600e4265904717361ca434a86430c6a176417585d116ea2c3427c84b9161e2cc409b8ad70436178a587c4870912456c5c84b0d9776120c2438485160b2edc2138aa7082e2a7236fc48709122d0c7c48b9085d70bac5cd8f45090a2edc2b3c427155513e624384851ea10bae01c84cb0906121482387250f5213e45558ab1088a111c2c58ab9120a159c2b6856b05d645ac5ad44f98996121c24283231e3203c41fd85670b1616443068b2f04d62d7a1d6c3ad0dbe2ea45828f3b0c7a0eec27c8b9e960b2e645bc83b3090612141e08a83150a11142238a8b05e223b257ec427090a121c54e8489174a0ffc5c58f8922c62cf4568821512f91b7e1df8f9e875b3cec0d281ad161a2c140c48b0b161e131c29183ad0e823ad436f86cd0f3a3adc3048afd15f643d401b81e705a208648b882f283d713340f55171861e2c028b7c67d0a2145b62bc916b81de097a8b4d0f720ba1efa1a1c6790e9e0f941f184a907060d0a1a2c05309d20d128b3c56f07c9459602e8f22a2c7121c244805d06ea0d528a5c3a9065944c625c825ca1fb120c2428907155a111c55950e785a20bca86dc57904bd10161dc90da8807188c23943c98c1211ca1e3c40508060f241e38f38a1b71214244839b0732005c258872aa117121c2428e46a0b300fc804832ca08f0ecc1964f17841a3c5a815c0b52055403651c9013153d3f7e3b187209e7b03942b58f3c8f1b17cc3c6907e9fb7197c1844f659fda184a039cee900e53d4607883fa9e8b121c2428ebe9e7715dc7b24ebf81e20fd2723c3231e3138a60c3847295d309d40f44add95d23e2456e4dd380ba0d526b1c455013a06ec328900d208d35764838d43888a23fa6a0c4d121f934960338fde9a2b19a42f04d13a0b2145267ec36b099631a62e882130a2d31860ce8fda97d7014c0fc43ad810e0eb48a547078e0e0b625eacbd504d609b45e74bd597aa09d45f54bdd85a243d25ebc6af0209042e021804502162f7a412c6690bb21eee320856489f30f7c22087ba8217010c08584f8904317e421b47bb886e109c1d68a828f2712e410347858b161bc629a85108d1307543c244f98086312219ad02703cd0cce021804509b60cd4199806e87cf021c1d780a081cf0c6c07380830ced025e237847902b210fa037c02b0032005c00a806f012e317468084b1098a12bc65f8d030436079c36387a10d86075418d856b07ce33f429183af0d8214e427c8a5287cf15ac10d81e70d861d3c33c839f073a10941e283e707c2002c1fe835922ce33da297c26b19c50e2e04385230715025e25984b1098a0c6c5f28bcf17ce2ef42b580971f421b0c36586c91d621d3c34d87a90b2618243068be30a5e2f548ac8425073e11dc5ee8167010e0ebc052452f84be0b4487a8bd2812f075425984c504d609c45ea8bd704ba097c14882d117a22f4c2738f5080df00ac00c8017002a01bc04b810b8f8a2fc204bc0e50966131425786f10a5e31842b580e509621314257831b1a6a076c13686890d5e1d5c0858ebf06d2014452980970d051d66272836900a20d12344c7bb0d1215ac18d85930b2244fc353874f1ba613fc28788212262294a344c56b01ca34f41368e29042a3474103827f21b514be26284af18d214bc10e82150d1235346fc8d1c8d1315ac07284b30962131425787590d12097a3acc4b304b91a2610a821d0d120c6c3ac86dd0eae0f941f383fd084a0d641cf88248eb30b4487a8f3b0522348a344c36900a2294c1d78689073e0e7421283c507ce444c3c946899a860a4468a452f895e1314634856b01ca12cc258831b1c8e09cc12e825f0d121cd43ac879b07ca0f9c1fe842506b20e7c41284e506d201441a285151042294c1c186bf0a5e35a2412c2d11a82358c6ae8291075e))) (q (q (ReplayFast.packedGroup 6 0x30e62c48ab6985b30e4616517b987a0d84619517985ba097a2e9c64f0b12174a8bbc24d04f145d66b982671a6945ce1368d0ca2e3434c63647338da61ccc7754297852e081a1e6c3af07991af60e286bca2cf00bc5f64d53a1a61b643eb46bd8cc2029e35e8e8e8147029c00180a298d731ac6a983af18cd31ae1da83a718d545866aa83b518d9452e079825ca28f01741ab4d139a260ca2897c00f014944860aa80fca23b00dc8b050d18a523e9a76ac4d11da912fe2dc84be9d67070475944a9807e12a25a5c4cf1695411e26590469fe7197c7f94ff783823fda762d0d11d893a5e1368e9696e3070c5b84b4389b22d0a88dc03703cd446601c914a961b09b45864cfd89ce33f284fc447213d40c605a9030a003054c80050238382408a7b4c1c31ed13c0e17d8f02a1ab136486a4dad842a36b2592c03f164943162dc90c4a12b118c84a4fe5837a3f92871c1cf0bed1f5e18a87d68f5f07643d750d5807e0ca26d4c4e509ce36a2869c0850a4a089a85ec4d506da0caa845c42f073d12fe26084bf024e00a41a88410a10703ac08950798082136c1ba8eaaa0d7170483c505d8b560a32805c49321060f3a804c15908753e5e2fe8f96a00f01941aa4ff9834e067c0c44f9782b20fac231843a9f2714a41d04f7589d60d5a785c061036d3ace1838f0b0fa130a661483691d6630aa614cf751d6630a27bac36f1c893c8e6048bc7188e3ca45f84ec181c62d02297c52f1beb09a413a8e028a5f14bc6814cfb9bea09ac1348cfa9beb338413a8df49d670d8461a4d5d841e2cea5dad02d04bd2bde24480bb036d1dce20b8af68ea71dcc3a94b97849e09ea5c6c54301621c64351874b1ff2035a2a9c55309851d1e22d838f0e8e12740ce81a1087a18ec36a4b71815e42347d147df8cc21f7a5a2c0b10a860f3a5a1c03f21a92cde319863b0c492cd633185d88fb7072c3ed90b5090a41aa57bc6591cfd2bce259911887f715b4129422b84ea09b458b408b974a3cec5cf83fb0a0208ac1b283ff064a0cfc2438b0914c60df4594808b13a50fee07f8b36845708ac1758af507f608ac5848f4505d62d0c2658501172a2b8c5798adb0ade03a41ff803f15ed29be1ff90e487f7140419f822b16122cf474982911e8a0ddc32186350bc22e545d2848716d6174459a8a6e84572d0c2808b95168a0fec84584cb007a0cac392876501fe2cf4280822b192a2e7a115c1b3034a08aa1fdc50116862e5426583fb1eea2dc41348b5887f7037c1fd8b8c96e314045a28b43172a132c01e832b0e3e1d3c58b80e31e7635725a2cb43099614045ca8b4516ba038c7ba8b4d84d22cb25a2cb3d168a016c5a18501172a132c01e832b0e3e3ac42428489211615e45da8b2d01ca07547ba826f16e20a446fc820104ba12dc116802307422d343d78b968457170c115813e9abb09a459583ff22cd2e3607280e316b52de607182691ee92d96163813e96c725ec20b897e87f7121c242857707f52d1607f856696872d0c79d8b80968714045c183ff172a121c5318501067e0dda5a0c03b1d8207a259ccd5d12012cde1758aee9667402419549b5a1a626d2586c0e30ada3acc880422b852208aa045c6350c8609d4137826901162d0c5ba8b6105221764115c30f059d022e134826f0a0212142448b0d06ca2ccc59b8b6316a6016c1488df9211615e412e825b040212dc5c0802305a208b41d08b4516f2022c293830f04560b3c36e85c30ece3252599c26f16d6136c1348b590af22ccc2d14b3587fe2e7a599cb3d05222c4e174825a961b09a41378b8316e22d045ae85790522096c26d82e90b451e4e00f879295bb1ccc3654ac780622c4a377c291059d159e0d281b3027914065c58489090e3e2459e442789be139c2728501158e459480384e709ca1404563842709be2ce42b3826904de13f43778b348a0301a40d981a5200e13fe07f813c89fb121c2448b32884f13942738427161912a625084a909fa3e4c19584ff201513f625084a909fa140487146dfa1c207a2213c4e509ce109c5b286de8ddf016c6fc442789ca139c2138f3b167d109e21386ef0ace139c2728ac706e2136c25084df0062086c0f486cb0d5e1a4c0388f23001643fc5848045228d1bbe56e84e509ce12a426f916316723d9c02d8df904fe2d542b380e904a61bbc35790ff026e2c22213c42706d62b742508f9716123e544e14add89ca139c5c68adca08f00fc1b5912e96672d547c48b32971b06cc0d280ff027d2cfe2438489167e3e245c6500789ce139456e4f23890e12241a98f2306ba01240384ac7890e12245668f89158d2d962c284e509ce18d432185d921e22c3256ec2eb15b92cd6243848916ca3e2459a4f518436447256ec48709122b7278cc03122413ba677480709dcb3a843464eb7841e086c5634e29807e44ba2b3c4870912159a5d7c4870912374a5cdc04f21792e561b2836117052d7e0ec84c722350bae1758b288a2314b42884b4b8c1a162a34bc2d11e8110160168ee285d72ebc5848b4b05d61a5c20246b78e521a7489544058c8e18d42b286b7076e0ed45d4840516fd1ade2928037099a120c24286b70d961b1c34d87a121ee14f40b3860908ea2d7a35bc037099a1ada34bcb4b006e13341d1869702ce43dc34d86cb0d6f079c589821915a204dc5b5469787462d2c2928037099a) (ReplayFast.packedGroup 6 0x4a261658eec9e4b0d2479281af07b54a1e1f38ebd07154a1685980d6a507197485452818cc61892699cc5704da318a690cd331a4149fe2cb8b34a4fb16d4208527b87e210fa8b4c3b522d149e633584969ca339444b0527789de192a8ced19d130549d67a38188a4e719ac24e41578222043c1818f87036e055c3ae49318a1224c2938c1dd0479408681082a6a4df01841aa526d83820c32935c2ed04952e360e0865f171a0c3292cc549205e49641195269a166035209dc11f0275499e2bb83f2804312ec010526594d629a42858960a4c701fc02b805d07b5498602e807e9ca3260c28489808df3011419c418d831a062c37c428d8e2a1c4437d87051ca20a3292fc63b0c5e15926b4c12b20d63b0c8bf8d68a4bb047c153525ba05640bc92cc74b0dcd04360e781078cd614ea002c10d000a041a73ac3691ce9493618f924ca4af19743298a5093c7278c9208e2ca4ab0dac70851d58cae47527ffc5491ffd42f601990bca4a7134c88d52298cd60742232c5f908c9449e2e09126a2ff13cc8bf50c5824a431284ac60121290f1e24083c6a1b3039486c49f39dda278e91489f3056a0af44f1498993122582928cd49041e366a4f9c9f30562289a927c21904263462926c4eb0985492e6cb820f1a8949267188c85076a384235bc6b70651491e10982191a3549166d0820f1a9d490e6ce820f1a9549065338a6b082e298a91fc36b06ca39127bac05d1ee948f66b6820f1b6548ee1a4906aa47328f44698447147548de2858ab0a46b016c90e5233889611445535231918a07bc459522f9976083c665522d807a00fc65f522b9aaa410e1078da29f23135401e8f910b2927a64f482b1057a280a601cc030436410a7a4c4ed0405149e2938f490f5d1ec632e87b10ac548a64a48967056624da3d9c7b32401489e4a487df12c5487e600820f17e53b561da8ed4980b487c5fb820f1809487e10d921e949b1ecc7e049e9949a0ad44f4522592aa24ec1598990a447143c2868ab48f671ecc8ff4c039806083c5fa4bc1841e2f02910c21518bd410e10a8d1a95b32b6426c803f2085487e10a8d1ca43b13b4102521b89da08dc102521989ce083c8884bfb841e2fea2c9c56b0b254856621821b1ad926264c484190836261a108d217042248545f842118422085c68b52179b2e0854611504ba41a412a90ac20b17fd484e708836f184548466cd82151849483e10a821b1a15483610a821b1a2d464e8c98c08a4173a640a14f31807a3cc28f4c58323d1482601d8bd8a073149404290390141481e2238a82a40b00548ed520381ea0fd2900c65f0615307626c8c1ca3ff197c2b14efb838a198424a8efb1f7547f60cf81af01b918562248614a3f717a40a6844d085547e6259825ea003073c319853a9fa31bd45cb4fa9834e06bc0488e988df31be482e4f0585ee16ac157824f0f1e1bfc3868e53a0ba39460c882d88fb3070c78243a5874a39443ec83b70766394a30ac65520023f4430a4cb39f5232ca782c09d08a23c123e3c7c70ba51c1e02981fa8df31c1c37c51f78a6a18527b9cf73098547d6358879a934f02c405789a69cff162432781c105721f243e38e7ea3e7172471951f19c5a47be2e58e86a3db111446b51eb838a1252307c7b50c1d32f63308cbc81a3034424951e981f60fe28f3c653201547962c48898a3c73a146b68c430062134c6d58ee8a3c3149476a51df86c245128eec25505e5476e275835a9fcf14d47f351d9998609b469e51d78af209728eac6590cb6292a8e9c26b19cd36ae028804f1b55474662183691cd5473e2238a64a39b310c1b78e56a39713ac1a951c991ba111c52451c789a601ca8e2ca391482106450f51bb88aa113454646478c9218ec323863323750e76294839ca38703dc16e8258a383118459b51bf849e41c28dec45112d526264c88415131146ee7b18208a37313041fc51b7849e0b528add15b06ed46d63a58718804300841ab51b3833e103a8d8c70b05b146be86585eb0f9a184a2a9c5570aa546b604e8176a1c741dc8a390e2a3570c941de51a98c66190409085d90aee103a7aac11f05963d5269cc26d1a71054e2f981530855469e2bb85a0a34b0adc3e4519f8ca6467a8d1c1bf10914686230843c997b071465e519f889e12328cec589130940c672b83611cd51d1680087452061101e05a8119080d466e2c48928880f0d042d78406a333386c1b08e1088cb11947f0478d88fa1e328cbc65909294656011801f018d464e1b78dcea32304ac153478d85f21e328c7c52f1ae632fc1368d34a2fb05e48be5073978e0dbc6474f5b85f216bc83990a6880f101c1e74cfb88a61242347c68f0cf510de21e843702ba3d7265ec4511eb63a3a646ccfb197930b66468c2ca31b0dbc1b48d5080e700c4039518b9d62324a8c4c60b0f114436071910ca2f3058c0ad83f8a24f04ac1524cc78a4a001c29e4c1d807e449a29bc5370d8d001e3ce87a71d621b3400381e681a33a6c0684beb89d22faa5f3ccc704d6334a5eac0f722f11db63b6871282f32f545f38269183905de0bb818b02f1461e01d81e6968709d45a146b58ca61ad26b2c063040d34ce1368cb6997b359465e826d1a6535a678a82a698e3356463883a91ad146162308624a30735b46aa836d17e146060b182e2a2ff019c102429780c60a5a8becbd517f1)) (q (ReplayFast.packedGroup 6 0x1d22979d0db1e2a03dc29f505185964142638c5350f6131ae6358c70a5e325844bf841b13054bbe7648188a5db228c35a8942a5d7250c02a8968a5d3110c22888fea5cf13bc2da9106a52f113c4c24f758a9e3dd2308d2970c212cce26c8b32a5cb15dc2d14d079a0e33041358ce4a5c7198c2f052e198d203ec7614f718cd63dc2944c26f1c5104960928f34a3ef15dc1fc51f58c8218cc2f04d59899a132c2638d58a373165c2cc84c2966700fc59951298d8a129c894519b8b9635e237bc66d0ded465e0e38157027d464618180bd011e06da8b4c67d03a5450e0c38112a23b13bc2da835aa1e717246d350a5863e0d3c092840f07de130a689c4cb09ce344a6cec4e71b3941762e48d4ea093216415988549c5313647144ed39e2a3b4a819c54f23b50cce19c8333066d409e0908f358b6a103a756c1bf088e124a4d9c2b5136538160e191969bff0f7c7a54df7823e359269bcf35000931a62e091908c2318446ad4ae1885e47a23c2d14321e9144630182e2898b093c83f90a520e112b62738c6880230ed40088dea80df15ec1fc401180de004467183a30df1004669b806f075e0edc1d1835d1bfe338c6fb8fa51f3e13142598e0315c237ec6fe83ff09ca0c5c2e4856b0f0a004400583470e6219e439687a90f2212b4288858a9a6f0e8c0378d37098e0d746718df11f3e0dd47018c131bfa34d410d85c924a61b2436287a90cfa146c29a8eac9a6f1be467147858ad6139426783ff0b920f943a8874f0cfa1edc3c246f184ea4472037c3a300de006419c835d204e1bc2037c6f1209240cc0374c1189b6168a037c6f100d20e8c07f833725920ce40378e05182234da824d0f320920ebc82e4c1186e23042879c3b71bfd417660a8df6a0931bc41d184b3066e40ce1ae90279a6a30462638035158e086c36580730d5e1a4c04e807100160412378c3a301fe0ebc1db8c1118260d741d1804306ea34d46fe8df11d4a134c272918f1c063e842e486c90d8a1ea433e86f10b29403e2bb8c15885e0fe2608c33720aa0ce42588c191822005c199908b182940162db92889e0b3ed40694e53896212f42d14def8192092a67ac60905e52f5e38c874b0a8602c480783be931f121c81942d582960b520c7c235040903661ba90ea81a7034c0c780d88347068c0d8813c903b02c486348198926412421647f3872610da3f6c65123ed1f0625784b90b451bfe0f780af0a8a1f4437ed00501ad1bde16486f38b6e178236fd19b12651aae3558cae84a703a412946ab9cba0ed474546a98c8248d415240f981f246e48204611a52e37bc1348cf48ba70ed46b84593806e3b44879809e81470eb405145719d0a39dc1d78ca88a932a24543850914a5127e01c9168880f41ac8bf912685af0ae42c4827a8517134c773925283a7139c28a41c98082420c0be8ec88333152420341958a4a14f20c8c8ed1516114c542418da06e43da0a8c1d9010a19da0a7c4d70dbe164a08ac4cd04362b1c81384aa80ab0abc12785ab0bd6193c2c4828d0dee063437987c10f9a1f245cb82790ba6184c308803b03aa131c22081150e1242c416c82d7032606440ca814f02a2149482e8f050dfa1bfc2af84e10332143c10d820f020a1a9c35586a90f421d8c29c844f083a072436086770ae20ffc02a41c983921fcc17688188393074c3f6881d0392127a0ccc03b03ce2f5c36541158b1217ac327824f055e1bdc3e686110c2611042d587c1098e1bcc5cb85d304f200ec07f828d031a1f2413f85c30df60a2c82e820f09ce04540cc81171e0a15042af8e53131e074c1678f6e9ca7114c20d810523ea14524c7c98f12aa19c42b2418d855e093c0c646f78dee1c147294fd19fa21c2296fc3030ab2192a96ecbc3179a09ac5df51b3a59e136c24c8497033a19ac2cd91b2a5b7117c7ee52cf8cce4b3a8d9c43b0c5e125a0b0c16123654b6609092d7838e04f296ac15925a7071c0c44fed8c263fb48aa52d18c623d2a967c45d092d1f563ea871b06194b361bb92bb06f94b2e3ce8ed8a593136c19b52c78aee3d2a792c6330c623c92962c2cd04954b0e1a490650c820f528d9c15d0051418e08385b52365104e1ea83d70c8206bc2094eff87aa0f5c31d906282c7058c77f46018bfa180426152c181760f6a95fc0451d554af63ba8458a577010c39552b980720e2439c8328a56f199c0e852b58cd21592959c669256316d42ec52af80860dd493052ad8b9245ba1c4c48108fa0e221f0c47d08fe15ac1f0475388fa11fc2b592ab0ea60f82955c47d08f64ab23dfc47d08fe15ac95587bea55b183422b52ab9f5e0f82954c47f08f61074953874f0ec10e1e240847d0a460e1a884c48108fe44221c4c08707114a9e23e847f01ca0f8a7b9c31d065e3dca952c66f1e59094e2b78252a54717441b8851a871b148c1c652598d9a2b1a05ac0b524b1149e0ec8526a543165c2cc8552a53f0c042db864aa53b019c94f5297a52e09d41358cdea31b463494e529f89e60d5a94ecbed06c22fba94dc36519194a662de8410a52f32ec1368d30a52b40b412d529394da270c2c48a6a8f7b135c3de457f829a43022bdc57f0af6192a948c5b90c9615fc209528f9516272c2c48a888ae715d42b9864a9f6302d47d8528d8a9207bc3e840a78cbe0714053528b8b6616c426145638a86158a942c1c12509) (ReplayFast.packedGroup 6 0x3ad475447fb804e1fea6c9c76f0279363e0328f0a9b0b19747e247ff8ffe0622699c82d0311346e1c08fee99a73f4483f4ca3818600a263dc14d037e2062638c1c31f352f9e000800b02112e5e0d080570bed0b8617082f28e67194429a90868a37043c7ef4519889e31c2274c73309d1128628d84a10a312cf6017807095ef13ac93b47c785721f1c3e4431d863a465a419c31d237103e618e80f88c030c743004161863a0582416c31d2081205e18e928a82af0c740ab4813863a4a82408c31d2415203e18e8fa88aa70c742a947db863a1f6a406c31d2169202e18e90b690130c7485c475d863a1d72403c31d19451ffe18e90568fdf0c7473347eb863a3dea3c2c31d1ddd17d618e85f482470c74091476f863a3a62093c31d024d00a618e802889870c7426142899e4a3df20e8cd3318e5065e01d90d6804f1ffc981830f03a209fc01382cf032e47fc1748812832f077459e85d70baa0aa40cb91ff05e21fba0cbc2d11676059c17986190c96150440b83a7037a0c1c38a87110df61b8411981970512093c405402783a209fc981830f059e1ffc0138d931015009e3b79303061e0aa43ff8785004e077400d8113100e1fac6688cd3196a316466281bd1f420c1c36186c70e323ac43d086b921ea1f847bf4785804e006c0898be68edf074498187ff05e21e146c9876e8f0b071c18782a916760e9c11684c1004e201c407865506121c5438886fb0dc2429c7d8880d1012048481383f902b220423b7d303061e1ffc0ef81dd17ce061c93c8833102e1dbc68e8d9104d636fa3b7c7ff17ce061c0bd930303a204bc0e382f102ce2cec1d381df03ba1dbc38a87110dea1b847d887851a360c3c1d3822d0c1a20b4408caf719aa092a3c2c1d126060aa43ff81dd1a3e31ec5cb8d851b7a07841db878483a3074498182cb10211ef62b687bc9a37363c1358d1a9b27077c0ee91731a3e09a46c9517383be077413a917297cf077c0ee8be71969074640881d124da4c0a420c269198907460ee81df18d2047c15386312096077403e81d1108248f2421c6650ac91ffe1d3822d0ffe0c3c421920f1fc6092a907c843241e07740ef811f054e495e31881d090871ffc1878817241e1ffc18783a7045a210c92b526d861e0e9c1169257849607740ef811f054e1eee31887ba908b14fc1794843849207740ef920f18d24014421884100fa412a420c8412481210e77d88430a162112420d257083610544205257908a106441f47ff8ffe483e1d381ef10212fee1078cb897d3483c5fd8be8a4a32cec1098b18a49f16d468a4d81841e360263bc20f18ed47ae0d592faa34319549364fbb87524ae27c3c41503313de633091ea9eb717e48d0415d82ba49ea6f7c5b124fd34f6330925699870c7411683a71f0d2f5e23f8f5a800f134c00340bb81761b52314c1c10d3e1a8437087170fa218a41854b8d845a37ba41ec5451499207e01c90f6900b493c92847ff83be07747bc47e5824249f23f1ccc304ca34f21d3c7e5100a0e9c12087e2874f0e9c3f28805047e1fd21d3c83d03861f9440292710ffe404c7dd83a70ff11ffe12187fe874f1c643a586a3088220745c683a717ae3c845a283b700d20cfc1be881e907b1f9441e87fc8fcb201412187e4a60f31e41078c6ca60b083c6db530383ba492e92582130432345a41cc0b125091f96402823f0fc920ae69a8d4504ca32fa3f2c83926061f9440b880524e220ac32f926d0e321a8c0e081dd1e423f3c10a8d16a60709044024d9f9b3e083c6a64d3b8382480241ecf7d100a19ac12188390ff6142c41e4bc19a762f045df530183820e9a938c0c50ab649c2965d2cb21a54886228901299f70ab467d51ff896a13042d150ab8aaa08f27efc31d0396044485c80dc992332448554f83863a19a47c14f8f94f2239c2268a709ecb139c266820f0a2d3a6e32086330bb113d62d984f49cfb29945068a63098a27ba734c1a10352062272fc04300fd393e32a8f650611392633092849c87114c3ef47bd84d61ef2706c2cd05e533ee37d91be99b706fc0de81bb10f133562a792b481a306fc228809d01a132de4bf88a9129e33ec4c24cb189aa0caa650c207209532761b48e0c993319a42ec4c2186c23082380c7010d89324674d871c9917150c8ff4823842636e2347c68f00e10c7618e8822905f32dc66a826b19b520a60e18f8e8c1f183c3be4547856e1f7a1d3c54314990c9e0d3813e8647406c844432188463f7c193431f8caa4a1218ec547244220a418e831f0646322c1d38321075e20bc6484c8b863e0c8c64c8e4f075232c41ff8c9c905f0ffc6454321863a0c7c19083231c850e9e1da83a7105d326618e831f0646397c1ff8e48905f0c7c190832319320ffc65045478a8e20ba727c31f06420c8c73e83ff1cd1390e72783ff1c854bfe04e8b70a5fb17a432a8612a5f706b432552f98502094c37686d109d14b2e75892ca9047208c18e831f20610fa623f847d07d10afe17c82f5057d416626c90589047208c18e831f06ed346610d82151a3144ee89d90d28f73134429c8ecf0f711c1e31c862f0bb913a627487068e8b110c3a252f7815e070c06a508d8386423424952f583861ec2910c31d06420ef26bdc299040d34ee10d92208e9335ec69d82671a950b6e84486b505b5151e18f832322bd0d061a08547082a)))) (q (q (q (ReplayFast.packedGroup 6 0x31e41058c849657114c22288e49653057c0ad80288b6317742d8825c9643023c1cf4b1fa47e40c207cc15901f12c6e789917e8c530ac40f78628962f202406e4b118342400a584c301023e06da582c2cb0b6e4b8a581d2c124c52c06333845d09392bee82a86f902792be60e78af7824204fa57accc304792bbe1338b8e80c7018c02f81b695cf03ec2c1809495c7132474f4add89b22de256dc27515b12b4e2da85e0825717040958d6925c200a4404815f036d079626981e495a324f448e89db05662482017c02f1b1d2b260178af68fff00bc3ff4aa3805e4a524ffc02f2321271e01792ee80df00bc037431d805e0c724e2c02f25bd072601781c892fb00bc901490d805e4a42478c02f1769055e01781568af700bc2bd4573805e15ca3e3c02f1f651cd6017929e8d5b00bc841464b805e3b22321c02f205903d601780f480b300bc02c4635805e3bf211dc02f0475162e0178f628acf00bc7624501805e3aea27fc02f1d7103ae01780ea891300bc32541b7805e06da243c02f1b1e0d5a241c90d11e1022e33592b0805f2e94241850101160dac594808b005e083c714448381160d7c045802f15b22ca2045c6350116190c2ec802f174a43c45d942eb938e105c4e241a5882a2a8a045cb7f1e762e7c5d281a522c62e2c0d2804309b63aac57782eb006a022c1ae802f15fe36bc39a41a5834a2e92213c6c5045719f48a241a595a2069401789db005e120c24381b393ae105c4e941a58b860dc401781b30c6a069432185d9084e022c3e3848909fe08aa244c03122211216018820d17350d9e2b58b5e86ab12e42d041ad841a079a017c1ad175206cc0d286ad027a061c07f897d13fe159c241848508e611c430483a306ce2b6c01780ef0226005456483550912162c115448985d62be21aac48709120d741b683548b17162c2b58ad31e2e2cfa564c2eb15cd162e26b90d50e4a1ea427ec5c90b1500be4be86ad0ace00bc58b8ac916a613f41b68f1695b706b45d4818701fe00bc022811301de0bac5714367835a2ea40d981a50d5a04f40c3897d005e0d9c022811301de2d621b3c567067e0d9c31a8483090e190c2ec837b248125f656d82eb15e91ab635681371612159c4be4adb8ace2eec13a8b2c92fb2ecc13a8b288acf2ca44be81ad17522c142b34ad7876a30724bec08b041e3cec4be8ad715b62b9c5c08b8315f612bc8b28b8516ee494c56e8afe95f725f40178adb16a615e40d68ba90c46168a56dc1ad175225f456b808b041e13342138623160a3cec0178f3709b6458c2e185a30a2e15e43c88b5b16ba2c0c33c8afe95af0d748758b6a92fb0c9456b835d172a0dac4be4ad78116083c5994ac5a4b21e6a518c031009e083403849ff87be3cec7a28a308d5b2b5c5888b75163609d458081ad175200bc5a8818701de2d52348c0ef228508ae1758ada805f2bec13480e301fe09340ed81ad1752120c242822b1e76188c0458b4d165615bc59889ff158a1f1c017804f06e22cf434886ad170e04124ffcb211e762cac18d8427090e12245cc8dd3163e0d7401e84cb06561c7c36089ff165d2cc61b28ad495f72c24594826b035a2ea45828bb295af2cc457d8ad701de06b45d482a9030e2d560d981a5175d2b5e56b8b5516c12cc61548b11836606945c8813e95f72c44598827315f52c46137827116212ede0208112975f044c0208142972306b45828ba8959b3e2c103435586aa2b325c7c28104a52d561388b1695af099c1318b3095ab0ffc57f911321c90d9e1b38ad506c62e0a565c2e305e52b2656b826b15910d9e1b3835f15952c0e581826916a92dae5ca848709122e0c5bb83711ba62b2a58ac44511592c2e01e8d3695ff0ffc7754a31890a121c1158e4715fe2c2a4ffc525162925f65d78b8e8e1308f4125463d857a27fa0d6c63d01162ca410781ad090612143844905920223f420b89048f8f07b475b8b288e1322a44bf844712f918f631a863d088218940d690fd035a120c24287091a862402384c483090a2e4216bc9d713aa111c45e428d88322a7a0d6c4410c6a120c24381a5035a190c242828d154e2a7417382ed05e2062450989d514762ab40e290c913f20b5c55582cb1f0a45b42ee42d7838a105c2d487c6851b110424181a5035a0b5c38482f105ce0bb40c48a1b13ba290c14682b713090a365218487154a277433085f3038a0a3450081b30c863a3c38887051dea09341518bb7054d1c261788ab285af11042418487034a06b42228a9f05ce0bb40c48a1513ae28f407f8a31098a27ec16b8b6b09062edc4eb42d78366120c32182a7049a3bd438486f505ae40145584bb781fe07b4148808b05d62b6c57c826b15c528c624182b712fd0a362d782ab049e0a341854a2d945a111451848f5976e2a12478ca8f11ea11144784bb7951611145414a8f888e114c5474b4d969a2d7257fcbb704ea2caa115c22b16222bec1358afe845708ac5b0826916613dee90388ec9e4b0b2c3794f19889e1f7a6aecd5d24a13c2e8ec827523a53bbe8bf906a9d5342448028e929d333bc40b14e6798ca32241358c7c99bb09d466e47ab8bf246123d2cf19158d1d360578c708d4b070c057865d0a8a1d343a186e90d4a1dec3d58f2f0466035c06a928309264334027802d076e14942638371042a14f488f87a49b7f114497f4dbda20a) (ReplayFast.packedGroup 6 0x142c512509ba1362642799cf3306b1422e5288445148d28a65148a23088a28826c8ca670fbe287a274c3ff09d133461078cd104d2364277ed08b1df947b627381f6a3b336d41078d6ea3a748cc48051cf82c23f7a8dec20f1b7146e66b383af1ae13b267648d34a15712dc7b390aaa33f33341078cbea06740cc2b246078c0e2e5263dc5e918f5465e14982dd036d422e011908b036d3cce7998ac8a32308f48c2c55b23b546061a58391098545e60c2817f036d45ce0b0843e8bb3191431b85d8a13303cc84c51658c8a18dc2f05163926e4bac4b346f38cd61bca690c5b70bb125666908d2c92af25644ab5029899a40a40f3508b854e057c86d4ee58c32168a60ad08b097a30524e4d1d70af203de07b80f31dca096a498c9db1262248c28589c89263143c498449f82de127a1cec39d073d450e6aa85d318d93f1e7e38d6ca23f20cc239452b843230721cec5290a5500961ce8024a22717ec2d1511196aa3e4c39a4f6587723a9219acf65099a0cd205dcdd3220e155c05d50fd938a0a5c11d50f18c32431286bc73519d93f1e60e8e56825704ac0ef8c68921b3f1c48650d5807e43524acc50f12b2293a4abc95912ad405e3159016804b009424445bf8b7e3fa286ac0370076316a487c90f0a1a22ba862c6390c5e1762861c94f0d7a25fa85cc55307b52566286850912b14286544896b1d4f142c54343c989960f223d7c7af1d4e44121e4c3c9065531ee2238c7a8f730ed43dc4157838e055a816c63120592c6e2798b1aa007134c0ca4a8f88a22a3a399c4490e6516062c090028bfb00fc850415d8bfa057285bc42f077212c41cf802309660fe22c5c1ed0b1541b623f906c8f7314943dc45278632149a85ac21d254542960e39274a10f36a428a5057a0ae421c4804f0f9e1e3a12851cccb04d2362231ec63d13ca0ad45204bdb9716430a517cbdb1ad924964928a2f05723f144b94a2f92960aec5174925924a3f144dd45838b0645e478a4fed8c9e3fb21d8ce311c220ec4717509981ee06da84bc41715090a361468ab0997b228c4b18cbd129101564ac89351282256c02a8920a10f115455950839276264c497899100aa251a465c8cb11d1049e093840e9f57113c7d548cb919623ac02a88c29f0f25444a689351f0e245a82bc48b212e0642820c48b2482069620d81a49cfb39f44e14fab8ca63eac8cf460f8ca6183c24945bd8b7a1222818c5511e9140b60ee8639174a159a801c2df04b53f7e047839a9fa3018c1024fc5856e0af44ed4fb39a32487a7d4c65b061104ae180812a901b03d41fc415b82b620327cdcd49043630927c7c5371da13e2e0f682030b172cec2c54f7f86d62dea7bdc8250b323e0a7b1cc6922fe42627a2c5e91c9d3bbe7778c689e770df4032813c973f25a44b1845311450d3e1a78351173d10e60b084389e2f428c4544f09a3fa04f277ec301024600a40db80f7054d2c860b08b2094b3114c471499f98c23c2478d8d42925b2a14493d2e91ef5247e8de88a89227112c2238a588e8b249448f8927125e244c3a2892c83df25740f7899e921b243494c84c29dd736541078d3e9a23084c10c8d1098ef31dc6324ee585fe06da4d9c93d13652cae7c78b2b239e23aa324c6370c921592032c06502420d6a2cec4af0b393b5e047816107413b4e1d1872a83df07bc4f6476f8ede00a4075813e9d9315b46b94ec592923bec4b14ebb92921af44b1492b924625241558936923b24ac48e8913125e3e1c4934eb992e23bec4a54eb7a53a0d4c80390ae9d3f31a494e906a95a308745f949b395a2276c15e89b29cc729648098a1c99c72a143ef8a2a97172e2c5aecb5d04e2340a139c26704e6338a723cba51ff538a60d781a1027d12fe25f90a5218938264a385eb1325180e2b985a08bff0b8c2ff86029b5f05345054d8f9c22172c72e4d7b902e17626b4c45323d9181630291809aa319b45694d43805e0d6a2bdc57b1eb934e67698ec29a6f00bc1ac4d078046031a5b1cb63130533ae0318200975f18e416f82a68c37186c5d74cb980be081a136cd4f1a5e09b465c4b999a9a2e646754c4d989a0dbc7314cf38cc61cd2676c58b040d263e14c84888b7b263c2de84c281a3064c0684ca58c220dac5a6cd07169a34e46bc4bdb86d60d946a84bbb9dca01c2507ca0f13e229e402a8a768c07180c2614bb5839a1ab25d9ccf306de2f925d7c62109112ea65d4836f06c22f6a5d4cbd906d233b25d2c5bf0b76130a5cfc60102c210f25cdc663045a0e9c2ea89c5106514ae2958488973309a46f34b958baa175c24449c7838e271a5c8c5430f192e3e2788d7a97172d7465f4b87838e1d525c2c0ef0c852e0e09c8131036d20b641681b6970303bc0144b7f89b64b925bccca522552dde0d481af01f92dd633185f58bea18925b5c76f1dad21ae4358889056621ca5b0c16108752d7613782731ae52ba626b803b15d1177632286370bb90bae17589da96b7023c046864a96b335b4743826b1bf9277e7438cff1d0232a474289df1ad9190e321825c96ab14ac1d048539256249c48e8923125e0d044294b538c0210f220cc3ff01ca15ac88a8afe85d7106417549df81ca1bc220cc41b0832277a5a8c0db036d2d36683827504d2382259fcb3f04de098c6714b3f99d209a46f04b2f9ade05bc6364b2d99fe35b41348dfc8417)) (q (ReplayFast.packedGroup 6 0x66435e8f868333246c4c3893b033225da512c9571449293e53a9225149d29d6287850b14e92fbe35e909a92cb259429a896882bf35841b8836517dd042e1b28371021630da048c3b90121056e0af815aa4ef047c09e52258a1a29da77ec3011df946262af9188a41f1134229898ca3932484809892e90f321dc43c844510fd35a66b491c8a3df01ec0144bab874611e2516c3491755110e516844f088542ce6368caf04ea3172321d2770c8511d623a82f298a738641358ddc97e72fd4629826b183129266278c1704d62fca4e2c62f022603b417140d181a21f62488c0771b25120e41988171389110e516844314910d361a6848311e62444224890a819f070485980cea273483c10e821917e12b16562847296ef08f45bb8af49cdb133489c85168c8f3c047fd8646951f39b462281151add155e2e891ee869b2a3c2ab40c381860d32569c66b15a52e060ef8b808f4b08543d244bf896612fa836c2f920d927a64f49224976b0bf45da4f179e2e275a8f9c5b91ed52d4e5a984b31ebd3d3e04290f71e9e089a6a1c21b178d068e0d18f4706f642146a140f5a3d20fcc1fc8c69046a03d28f8c12d00ee055e0ab824a949f2b0435e8a4ea37701ec03b8028a34747c42e891f2a133070c8d148699986092a15ac2bd056a21a25e6d09904b12a4637d90708aaf46ec548434b8696155c1ea43d78daa0f5c2ab8358977b2efc5de827517994a8e02d8e5ea54306a459083d6a33b0f648bf919ca53f154c36a5299a53200d401d8c6ca53332fc01b8c5c96a73afc0ac8b529ceb39d462752958b723d2a3fbc0270fed2e965d282cea5230b74179528b860217641674df9812a12e46fc527f830205ec02c527d852a0b7c244527b817e0f6a93bc2ff04b149d60b08ac4a4e317246b942e185e60bfc170526d94d2142c535526384ea2ea292ec361181d0b860db82e109112af6619826b18192a46548844b15793a6674c825aa4a325a49768962a40f36ec6d68c4e91c7294c532844b11c5341e78086ad1a0e044a8e9c66b1af52f3e019803d179d47362e4858ca12f2a2484b8a80a25b0a448964cbd997a25725d2cba520ad46761eb83d5018648725a9cf5f1d7e12e45a9517b930a25fc4a78ffd115145ae0f682011676481c78045bd9e9619142de5123813a22c2870d1cd06d60dc46154bfd841e2ff2603c21b041e301a5e8c20f17a1328e3ef8920817f02fc6515095a1c212924b6c41712d9415e92e82cea083060c09e415d82ba09620c1c18302fa06da80ac315063639527cdc90311a6213498088f68247048c1534f97917a272c22589d49e2f277422289d4925b3c5c4bf4927924e474c4964f59a04e3b0c16745bd8242103c31885bc8323415c0c845bd8c7219042de4d1f8b4a097408d813c834b06949204bf997f2085468f4f05813a034a773c09d1e09349e1b58d54814b43dc05280871a4d3b3e01c8c6c81ef03dc12e428da12627ac2ca41a5834a0a322ddc5a1212216ec1534e4b93d60dda71dc75d1ec12ac65588538979712bc25b84b922d6391a5e2cbcb18620edc5e24e1da2f60dbc1b48e4a958b180421f46dfa33a1b7c4ed48e9809e139c56248c39142027442c42b391860acc4744e13a12a3e5c2614d9b805e06dc24380bf0051350694986aa993b03bc4784c218382405258acb1506de3082617c281190130b64ad86bd132530962928d3e983f0ed4617460f889e183a58acc9d183d2b462928d4095633b3c194496f88a62c52094c37f12de090c8bf8129156230b45688960956304a44b782431b36091c1bf81ed16763cfc0d08ee7156104a64b7824322fe04a46128e3b1c26387401984c71f36448c6a4412992de090c8bf91991b3604a41bf81ed16763cfc0d092411dcf073c5848cea9b3719a48fa8f4d0e6a3e2a600c24322fd24561598914958b3d6428a496fa00e25ba4f9d1b51ffd25be7f1824712de2b141bf87bb239a27ca562c24704860dfc558496f8aba25bc108837f25e125be6008c251c76366c70984e7098e0dbc28a8ac51a9122964b8894b114a25bc22387de9a7f134c7738ed08c7b18f49784d319a62099c6ad4937926e25824dccddd1a7e09ac70c44758c0a11d24b3c9b91292248c15c896695634bc431e84072082471415e8ab0932326444aa82b9125d49367428ca9076e3a0a91fc3b7190948ce2698ed88a6f14dc0f34701875e3892162c2c50e0207a290fc58b1fa10d4e94e8352921b04842de890d0c824b1c926520ba4163782908c0450d59412649c894f055624a2408c0451021401e8fa92b48b37136c2cd4fad824241ac94c8206926f25fc20a897a855f259c49b82af124506860d08fac944f412443049b99f8a289c15d89b8836706cc4ed4353a24e0d4c80384ef054930069088213043a30022cac55b0b293e6e7cd8ad184322b426b0cbf306d235822cac0c504790a865d282a08b1f45fc1be4261a1320982252c595094a163a907cc2304363512905ce3304d63512903c17b00c53596692840b9d8627ac205840d09e23592094c407040245fc10181292531475684c825e9b8b097477881249757154c1ea4959a4020c2c8ea8ac084432dec11083b5175520be417895904d209d46e24e079d4207da682ce071a0a09a46ba46078bae15cc30352038d463c828ffc2f30c0a11ca219c3c3077a10cc5aa4a25944e) (ReplayFast.packedGroup 6 0x134c29b43cd896e12c482685f487931c1c31243bb806e442c88d43ada1ee40dc0ca4391a48e490a1b3c5d120b90bfe18d836685d71ecc38c86a30e960f3406a429f871e0eec833834b065e1802122c7b7220109062928228844300e41d6902483f7425457441ef87023eda0e5c141039e20420dac489052a2a8a0d9c0311dd106c600c801f00fd056e02b80c6825723ac05b88de81f312a41e440dd80c62e3a06dcf07043631aa05cc50d158502de22a844911c9028e0278d168123498c70e407d8b6a2cd2015c4e703f5009e5e180111835008601580270122028c010807d026e2e848b28d5d0b3e11ac97840a3804e0bfc180809120f60bf401081370bba26cc5b78b4f16e6276c1358b188123009c0d881cb027a01f45d0802b02ce032404890eb15d62dec58e803904423dfc0514091804e06c40e5813f05fa4a2a03cc17b09fd01d64ec89dd0a6a272a013c0210056009c0bd80db0c95009e0108075039600ac03c802700fa02dc19d9055096a202c69980db01221dba05bc02101b601d40e5802b004e01f4173824105e202dc2cf87c1040a40145e6813f0242441c58f812a816f009c010807d0396092409f85df0236047c4988259231d009e0108075039600ac03c813100fa036c18781b7101603e425d84b50fee3d6419d9107163d008605b80270056072c0ad8111021e3c6c0108b16816f009c01581cb01ba47f405b80b903662c4471d8111096a3aac61487f6836700ac013815b0222043c28d84b51d5630f20d5c91b17de3aea013c1ab06fa0cfc015815b021e044491481cb1e36037458b81a1074e009c15482cd0ffa1fe43fa89f31d1d06ae0d581cb086506ae015815b025e0444087837d03963c6c06e8b17017207740ef830f1cea0b3a0adc1cb1e1100ae0e5802b0c6e14ec5d0830105fa056c03e81ab22ca18f45b441ab82b601f40158ba1167618fc0d5830106060bf409b81b30bb2454c8758f7f044207bc1e18623159506ce015830105fa0b3a0adc1cb036a00aa095c82b138502ee14f85bf1ff500ae05d802b00fa01e403a81cb0256056c2ef90eb163e036c97386ad25c604fc3e0812106b104ae122802b00fa02ec0ad85df21d6072c03c812b0d5a04fc08f89c91e9a069c17180bb039600ac03c86ad027e046c2ef807d0fee01d43b78121228248a4179862307861f747c6891282b700ac03e8249101904ae06d802a81770f5c015807d017601e419d81cb0482091425784db096a12cc0988137055201d4124812b24520b2c74d86ab0352056c3ed80f71e16463c1ac8b0303662474220850d137d04ae015807d017601e419d81cb048209142578fe909b612d4259813700ea0924167812b072206a40ad91d51d72463c17543d78056072c03e80bb0676091426d84b3026e160c16586ab035203dc8c789c28723121c01540bb848a072c120802b026201f403c807501762c7c06d917f036e0e4416792e707ae1fec0ad82f30cc643c459a881323d50f5e03e8dd3228e008425c8f0a872304ac7288358817700ac154807d00f201d42c192290d5606a43fb815b05e6198c6f78f0b10120f5c05d83c30722188c26e8d7a817706a405d92a1096242e2404c809078611046c8480982c2473c4718c548d5700ac0e5813116a1160e0158241049201f415482cf0d56160c3fb815b12c20bcc95b8cf48d5700ac1678487839637ca015c1cb005610ce8fe81428057072c4cf8245048247f409e802b008a4afc59f8f1d095e12d463084871fa22c5c07780f11eb210cc8e889e105d63d54914904b12390bae82b925705d500ae63081cb21c209044cf802b1eaa33ac219d04b12c100ae124899f00563cdc1e187dd0a9100ae12282cf0396037405b8c611e36267c87087f71ab247f409e82410192137435583a307860ef42198b811eb232f45658291101200ac5bc8960997b4384120899f03964adc310924112c2487c7d94b8195c22e02355d0e1049209144cf82a91dde3d6465e92b725261aac2a44cbda1c2092465e4eef89ba09141678c61133e43843fb8d59039647f409e8241019203c461e802b17020a4478a82e925261aac5bc895c97030b3c7778f5f097212f47e88ba4933f0df4120917f23fa072c06e80b91e360dfc09e8045016e2e0473a8c61048a044c16780f1223a3d644cf91db095e12e47c38b9521e2168a7c3d0c5166a2b2a785c1210fb63cd260bc5df25c6168a0d9d15f182e3ae40d9929b24813ae65a6893095932b241ac4e7598d242bc1ad4cbd997a33d6920891a96f32fa45e08c050a4a2de481c82d119e9160e76185831ddd394625c8bd5215d382e7f48d16936b26d415b82ad13c92fbe4ab891b17dd2036728922324d91f6e0e587db101934267858e0b1afa09a46844b3f89b64afa1aac4af06a92c862fc8436931f08dc4c7492b86d624aa05dd107017612dc25d8b209013077c8ee880890572cfc4154df381b62c226b0c4351fbd30f60e58f95187a0372489ce6311be244c52b496d92e63ae44b6897098ab39347314c3d901243843fb4c379a4a08f42ca91ca8333066475d4a4fa4a2248a422d0bb1089278652789e089fb132427e4c17859a431494082f2981f133426484c71af929d660d8bf704d631524f0ce7502be09ac60b83691be526fe4df87df13c1293e1b2837102be303c1358c3c9237293c35e8a248333))) (q (q (ReplayFast.packedGroup 6 0x71c3fd84af096e12e43ed85bc82fb04843fd81c725ae33d4087811102fa018405f8ce106ae12e47b5440d8242103420885b90fb526560e48919821a4712459cc571015072622f87fb038e04842fb8af9021e04440e48b97017e0d5c7b584b90b72438a432c33f00d20df218fc021063e268408689ab04960bb417782e5116626c44cb8994863f268c4d889a10cd200844328cd50f7615944d285e10a9a02c415482cd059624641018999241a0c7a4d1c9a1074e37bc7bd49a1935a2fbc4d689a11fc626aa4d0cc8d1342268c78c87df1362114417888b2934326b44d08c8d00423a3c38c874b135e196c43287df0d7a110420b89a916222694058883900d20efc1c083cb067e0df2646c9ad17de32344d749ad935a26bc2858918932f1ad44cb49a1934226bc2878918991b0af448c43ed80520fb45b044c5898a272a61cc9d918722ad263bc8a912fe253c72189849723134c7e581e684db09b45c88d0304d2380a5c8c26b19b904568be8115191929764e189ef14d6287c52e8a6514d228342d5865b1721317e62f8c769a6f31e41da8db69a3b086468e4c5f8432317a62bcc570432317c1da8d1d8426347262fc21318bd315e6cf83b518ed2e0e62c820f18ad08a61148b8284c308a413048e38452238a5adc22916b534ce114927e8f6708a43d941b5845206d2564c22915913446114919680f308a403c4d078452484267ac2292081263e114898e979b08a45e64ced845249f20c1c229030533ae1148d06993b08a464e4ce18452366a260c22909813326114921e997b08a4799490d845224322bdc2290af50e76114839c997308a48bc4025845200923b7c2290edd186e114861a996308a469b4c6b845233b25cac229172931861148cea970f08a45c340638452018a017c229005d1ffe11487fe938f08a44e3406f845201ba0e4c229039125f6114897c91e308a44784573845215ca3e3c2290f8d1ab611486ac8eab08a43aa405984520162280c2290a0103ae11480ea891308a424441b7845206da5b6c23724692ce60868472955b2ce484f8b6d1559250e172894298ab098c1378cdf06c23382625c26f19bd30f600b8eae986f010439f40a58d36029260dc2cb0de50bae0e0854301620bac69d4a25a44e25a44ae844f12c5255e5128957129120b611481c7105930565ed90f910552d3e0218b4e97f7460494f4105876605bc0824bef848e2662367c30f19090d9e1b3919b1a91192627386ce8b231b243d48590866b00c41068371066908a632482288f4b013c3d2448589a612125e1c3ff17852c661dc8b1883eb07d48694bcb8a4a180a5e1d11521d92e865fd8cc8970b15e46084b81809e2e142e48b80970b0dc459e4b819eae08545714b7b884a11da5bcc3af1db52dce13f89ea96df1d8c20e4b699cf63a2c1d78cae96a304e429d4b4f80ba0dd403f46bb85f61aec7814b418a8a08ca4f0c04313c12cee7bb8b34963b13941b28516963342dc39580170032305236dc051217d082613f820883eb1b6c0fa4ab18d9600ec13a90d8897f12f425f47b7a29e2e12181c31b0605191626591de81bb191406e418f8c821eda02fc05f031d25660e2802121310c06747895881eb0c0407a460389a22ac2260c4db0c0512fe26084be962f13248e644bb89762f2a214c5e9088a10a2588c7bb20c92c0e41992808c5b064c3ec42f985f2193c2d5862c95d7011474e4ac3a2c6248a207c71f19610d5e207840d09de0d5a551c1c71a6528463349032820b00d419487290d620884007810493e7086c2c149e180b601fa4e0c2631c05057623c847307723bc474c816302b926fe028910f21dd26d673983691895267e642816f19d10a8e0d782a319712476692859524de30da181c1db226d0bf6304900284530c0c17e891a80071e443cc8eb10d2608a400180709237008412544f589ea130a367c2150d9e36b245bc9c105e222da489c2ef13b909462f7825120bd1c8601c8720898b2a0c50889f5098a2a02303c0212589121e1788709038e41443e084871ece0a5c96b44878e120b34010824b229a0bc472987c105ce071c82890f90b2a181c24388e31e7523ae2638ee291c7071c3fd807b00ee04c48bc8d32890f1fec0d78feb018202f424391ee8c0f0b9c0e387fb16fe068c03d8077026234cc8bc8239172a10c430348df8f823d9a384c1c7027e05042ef91f520a21fec03d81af05da1c244078e4b11be3a92384c0210e11237e1dc8ff8910f0ee425448839126404c43a4199926e0662408ce930b61202e6888eea901309347c247fd806e44aa3fcc5251dbe3b623fbc0370feb083c19a47019c621c046424261840e12e4130400980120124113822d04091f6e01083f907e63dac0d890848f6f18c414a86428b2315ac2c847b39e9a47d486b4785963e451c87046ab9112220c20b88868c973f8c0d2463f80162d0231ec023002e2bd231bc4d3086517d6897810483d3135c0188271042e07a22eec6d921a5109e266821b158e0da421345d9899a109c8c345bf899a086c892458380a206ca03fc02100fd144e929828b0d8a129c2894537898e14548088ed88a37146c619836b189d146e1b783711cc913fe78a8c68896b18c43389056824f41342d087850aee049a032c06506f912a61ea86d506ea3faa243c10f224111264da90488867013c10681b287af) (ReplayFast.packedGroup 6 0x187c30c84888693010c7524339822220b211dc23b19910cde0318206865b38fc6a5826b1bc90bae5338a5914d906b660a924b0e8905f601881ac81eb2e1c08880be8037006c1a4801b175a134419b82eb160e2bb401c817d01ea3eec38f8b930e9e0d2c5ab832d06710d2e5d68aed003600e407a871f1d620bac583817d22da0b4487a8b4886930dac5d1433995ca2e7219bcbad00360c941e18ba7066e2bb40be847d08f61f5c392877508ae182454292790b3d0bae576801b007211f423d8bad076a0bac5d3835722a10bae00d8bad09a205f41a58b9d0aee2bb4240847d05d62e245d1836b06722e4c8079135085e3c341a48a6485d72bb400d803906c20baa1a5caed00364a9c34087250fae2eb200dc17d00360d745be90eb17460dc456740c39d7a440a00dc38715da05f45be8b070716006c5d3816f01864b245768ba702de030c0be848108fa0d3c1a591b311f10d2e5768ba702de11fc144834b11dd0d3e0b7847b11e60d2e1db8bac818705f426d848108fa11fc23d80c306620d2c47d87f1121624241c7834f1dfd0d2e240847f11ee0a2447e40c3890211f423d88e111ce1d1c472401b960e00d40be848100360e8c1dc8b93175a0c6404383890e821a7436680c321d62c9c56781d51f42494c8819287020201ac00940c3890211ec1d98a95077205f426d80c306920f5420987fb0aee154a061c3b901860d2c198817d09b611f423f847b157620fc93a85770aa6221a1d9c47d08fe116c1d9828915390ece240847d1525006e0be84db160e3a94964801900362e8c9548b9d0aee2c648fb9141172628b41d992cf16fd0ece240847b14fe0ebc5d6438b97462c1c576817d08fa11ec1c58ba725522e7458c8b7f17262eb4232846d08d60ebc546438b87162b3c23f847b07661d8420e43b382fa19e488480d917110e2e220806921490e1e576817d07c22df47cf907907462b3c5d18387174e2c9c1d98167071649643bb43b388fe11ec1d98b6f0ea10e1e0be8f9f0746011426d833d175a2e4c1c387410d9a2b1c59343e1971205f45be8f9f07464424398872f0d021dd439d838917260ee45d383b302ce0e2a1d9c04508fa2bac39f8b9d22b22d5a1c5c47d08f61162196c56f01d20fa20becaed17622eb40be8ba707de1dd43d187e1169105f65d88bad164e0e2c5be8039099e0ed419687290d9a0ecc5c983e1173a3e84135817c87170f845ce8b1917262c9c240838b0e821b3434e83af07c22e7401b86892206102458343e187f22df42068b9308be2e9c5d183e10ea21d8c1dc847f08f60ccc1ae841c88bf0edc3a9440d89020e2c39e868107c10fe601c83f88813059c57543f9876a1efa1f7c3b725550bae17580f487672bb45be84d506710d5e392816f25790ce61d483890e72446219bcaed174e0ecc5be42eb9dc244220becae116ad055e01c80f589a2457203acd371b4501be12c8af304b501862ca891a80af4b6c030812100ae32e47ec405780de01843fd84b300ae12f42de4057838e06a403081210b72104401782ed00423f8c3fd815700c20fbc17680571fc6008496c807b10d101be03081c700de061c7b592d1093901be02b806105120bb40e3802125b22be403b8f5907f2008c06382ed1ee203d41674061821a0084234846b1fb2015c7f182ed00c2061c037807505ce071c0e482eb0552238c030824b046a165405e817d07362da2175c13f035e047c5e689b304d905f661c817d148228645558ab9153214d430a417d8b1247940be8a4280eb0bb401080571fc6071c03a927905d6043c088833710d201e219bc46900ae3f8c176807524f22494175833705ce389c262433780421fec8f842eb85da1fec0e4807700f62a8a0e4cfb925ad060e00a801d122101d6235818708820b9c176846903063dbc1548075183613120c1c46b088211a4176811f021a26cc03a417d956e0bac54d411d9a7646d45a2410b838249a203ad28f021501be243859e80c326f44e589dd13aa219c03a8c2080af0bb4030805702623f6465c80211d96117c03784691fc6092c062839b1ee239342a4410b95062a2c7a28a2a80af01840e3810b035e015c09f811100fd042e0308fd9023a042c0e3813f039205f46e9811f05da0b9c7f1806f163e3f6422f8f7114b905f60e380611fb20474085813f023e00847f18f1f051a092a08ec7fb002a007408e818316d5042e3fd8111025a20b2037c06108d24152030cfdd08be01bc234810b0df24384030410b80c20d5c0e3845f02fa11a47a390e106720cdc96484af1962042a030ca63081229ac2358a6d08be29942f48061004222040e083050882259c9498fec881301840108881038211ac53682e7183628344f790c913850d5e086835700c211ac0108a6b14da298c4408e7f13850d5e2348357073f1be48704357838e117c0be84691e8e1024870406188be11a40e380611e3e0d5c96c8f4702fa287c1cf8409866e0ccc2578cb113690e7e78f90e1143d0d5e0308f1f08d21be48708f0f1439018678f806082fb3afc7f5897c80df071c0be840c80c3117c0308919024210448af91f325b1018622f846b038e01bc8e2866b05ce32f402e811d00c233d2037c9951eb2117c0be900100420d5c33581b100dd0d5e204845f02fa0d5c8a38469038e26548f480211d961f6c82b84bd22fe0e7c1ec435788be)) (q (ReplayFast.packedGroup 6 0x19a40878055201240fc74d857a80ab18ec95a401d82f60b9c0c3810f002e3b1c02b87fb003a01545b18065017e402431c9057042102fe7ae84bd09662e94108406582221fec69980bf16a610e202ac17b05ce061c08780171d8e23e40e38c690eaa0b3c0d080bf24be3f8200ec17b05ce061c08780171d8e044447c8267038e019400e8c69059e17da00ec111021e23e4133817b05ce061c00b8ec700ca007417880570ff63d7425e84b3174a0a8402a4065826e02ec36f401d830e005c47c925f2011005e0c3801d11f20efc05f82f1002e4ad40324055842226cc84186bd00a902fe0bd810f038e1fec5ad87fe80cb05ec1ae8057038e1fec1be8637005e1d740468079170e08445b1401d8222043c47c82f102f60d740c380570ff6007405f8cd501ea01e44e3821116c618da00ec01d07320e6c2588b5b1f4a0dfa00ec1110ff6203c00b810f11f20bc40c382e700ae071c2b292b50b3e007409b888720f626cc032401d82860dfc25a91f90e55005e088810f11f2099c178818705ce015c3fd854d0a96153c00e880f077e08ec47c863b0c661904088810f05e205ec17381c7002d08ee1df8641026e1aa468a907b1366167c032c70111ea4a3c196844a802f1fec1bf8143002e1cac8fc823a803b1fec1d0801d16b60234032833891f30084125810f0222330c11e859503021564096806491e72d8c71646df936638b231bc59f1f661b7c6bc8c4f1d1a18dc6dd4887a1023bb21d6c02d0759019e6928121021e04443fd8067253a02fc19c45b98fba294a133c55115e9037606e88868017099c00543bb875e0eea25fc5b9097d00d69168034854b00fc15248f189b6469a3fcc1d90ff1191e320864691df0c5c4df463f80d618fa1f4c56107d10c061828300910f43f4664487d833e314a3c2cd1d1b3d0f261ae8784856b198c1e440bb823e02ea03cc13500f10a76321829d056921861c7919c9047208c922483f99d208641098cb4900f340c701826504d9081e0ee84b9040e12f42bc8e468ee3399c0cf877118e51fc662a8a2e8fd7405c52647db85d234e2227c44f1fcd1f560f685948f7f179430947899fc625ac3df87890f7641dc84b8d6d043238b23dfc7890492091c60092af0aba24947168e311b2e308c90b84c709ce0dc402789730a2a468c3cc8f9f0d262cf467447a38b92388a3c4c5df1f3e136c3d1878902811e8e96485de8f1f0b3c0e792768f17467c983816f23b11e265a792cc8eef135c2698e8a8db30ca436c90f48eeb27bc50f82ab1385115e30c861f18d6263c22b477184ce318a241c6630c32166424147639e0203bc61b87cb1bf2050a3a9c0210362010403f8d3302251d460cf920a8e931d2401f8037191d1d267678d548dab15ac1ff83e4806700cc5928bed005a319a047c0bf0052023c36a4747895e12e42d98c168beb008417c92c4806b4354633803519750cb62fa832c811f023c0db4745869e1dea39ec6550faa4bf239dc5eb20f91ce64b2895c8b23052c83e420185220802289c4d30a2509862729028840301dc09c8201046a08a4340826087f71644574400b8dd63a84140821307f6002c015472fa47e38c2374c57901e6168a22fc37108bd1aee1af8a6f1f5e17f2345c11f22951a1e0e684691c522722340c07700f62ca230ec95919b6236230ad2551c5917d6154819f0e91056e3fd880702b5176e33587b2830305ec0c081b68b170e3c9614577807e2f3a29fc03d0076459a225c9bb139e3d144e643879ff23d8215ac48905be23c2158c3870ee104ae94b897e816f02dc095844d0896296a05bca57016e29ca0cfc2711381025e51382b50561009634d86af02de0edc2fa40178cd215942a687bb24be3cb4412837f06fa3a9426d8f9f16fe005400b8f83004a28442bc90631e6a025c0d3819f03122b2a158c86110fa0ac443744d598ba33bc1da8d0089a30ef472688ec831b063476c43bb89a60eea267d1d708d51316374836082fb134c0be44818696167223fc5d50696165c2cc8806806700e4019803f177d11f630b861d091111ee1568bd688db0b346a84327833a0c9a235c20f1b0d11a60e6811f16c911962728bc288bf08545c0441d8bb61c1c2db8f8a88270d2c2cf440d86d60dc45fe43cd86d60dc461843918716324a152c0312411077e0e78b08836b16642cb880719e5056e2a9815a81e710742bc82e904be03cc00f802304b60bbc2098bd50c3e18640da864124360a941bf8021081a08a20dac57905d2097c011825b0c464bcc8b682ef0826187c30c81df0e6a0d2c0da83cd053a3e9c6ac835d07820e94492896b0722317c40581051741104e22f857908260d2c14a82e922da097c01081b10281104e2328021083a15e45ea86230c3e18641fb853f05d215e412f8023003e06c42098ac918520f041d28a5288cb3b0c1748f1488bf0ba487c441d8c4615e40ef84db05d2097c12d92f30032008c2d08ea5083a0efa22cc99f1c5d115e2c58204883b187c30c873510264442209c57903be43447c984db0aa510360da82390496153c06344098ff61faa1fccea50032450217cc22d074e201a11dc23b20ad006e00d82f887df006c35d43e9803646221f0c01b1e710f5600d90188767006c8d7438b8036432a0cdc01b03350e2600d8686870f006c345436180361e3a1abc01b0f150d3e00d87888697) (ReplayFast.packedGroup 6 0x27644c082b7060e1c643c181a7155e05ac1d58aa882d7069c01088950476240c0dd816b147e27644c082b7060e1c643518637155e198406882bd1f921c7418f41a782d6008444a823b120606ec51f89d913020adc18387190d72073c1a88ab707960fac0bbc1bb1dce0c1a0b5c021112a08ec48181bb147e27644c082b7060e1c6435c8177156e05ac0e7835082d705dc55b8981004222540368a690476240c0dd8a3f13b20adc18387190e961c4417a87fb155e0fb4220844708a22aa415e85f90d7a10040b580cb0712069c1e79281152e204c14f41a78476240c0108895155e111c5548451057a27644c08a3f056e11040dd83070e321d2c3c18ab506f2069c55044018042225411d8903037628fc4ec8981056e0c1c38c86a3208a408c54b8fc9063d0fb651f8aaf1302151c4ec4177930228fc4ec82b7079605dc3ef8aae82ef00844c08a3f0796182444a80690476240c0dd89d9056e0c1c38c8177013a0fae15e8f7d1fb219ac22d8c390ca505de35c817701fe18a40a043cb8476240c22084531fb22aba1cac45121190de6557841707d50d4611d89030042225424d8b0108ce1104554857f057908ee010889505da28fc0e082f1156e195402b8aaf0476110424987870e3626048d289d8847708ec1768a3e84770bc402b8aaf002e08ec96a8aa884772adc0108895038642b4222877b0efa1e1c38287b50e360b9c4ec8a170f9241bc97e41a7834e0f0401088950b162a5c058838107960cfc11d807b06f108ee09084110c720e543fd83ed00ee0de20d3cf8102421fec198832f1c261804481906907da114c11d8351156e0e4c0d343eb9ef22aba0d3c46110420fac7ad81a70bf21044318862520760f021e7c663004222540588401079e1504679848913fa16d408c8aa088030cfc20087e51541194e39e8aa88c6f22547908a968c5b005c7b04629839e041c3c746278496487442145f786960bca2dbc2cb051a181a2c7cced0f6d15ee09a8d06897f005c57544bb83aa076c69a445f9ada2fc465f8d7308be345a248c84710be114c431440780ba2b22185c5b520c90af62488a2b057a294c4b58021111a12ec542840704860c2a203c96b057a294c036831f192202bc38e84151c9218a454082a9080e27d225dc2bd14a625ac086850f1511124615e8a5312d6091c185c50d150d0af615e8a2b061612445458247047e0c7c010888d150a070c4b58a8720360bb484488ec89230af41778a2a86170af478f8a2a857b0c2c15e8fe321410af6248830b057a0c146718441032223d425ac01725a912461858a8912d63a9c24889f506162a24010888d03820af48aa87110dc225ac25a8a7d251a090c18f44b58a9e210a248c30b057a25ac25a8a87150a2a24010888d0382455438c874b0f06196c2488a7d2152425c835833f04863ffc18f44918cca2a14544888d0382455438a87c32476425c54084910ee611042c2925f0c4912d62858a8886170c14010896b09760c2c16585b7021a401468a824b085a338c11b8927032217e4679430b92d612ec1828021021a2a1474787150df612d42bd896b097627d4185810d150a3a3c38a86fb096a1c4437087190d46008444681c1060a209c53e84bf251a338c034831f088216e449385f9250211fc108430b92d612ec010888d03822a2c32a830b0e2a1bec25a810d12d612ec182858f00d2338c22081910b73005c852458f804222340e0896b09762a2c32a830b0e321a8c18284bf0af733542ca824a897f22347908a7c896b27d40f684b489770adc4e544b593d6429c3f28a808963005c96c44878fbe22ba22ad1071e7e32c20a1c66d02850d6e1b7925c805f00bc1e9835a889732040088e008873005c5db442d802e1c221f0c19b0e150eae0de844715bd0e6e0a6809d2182445c35986270ed610b215ec96b057a2a221ccc5430cba1d6a19cc01725ad0cb600b8486854302ec8674273829617ac1f0426d895e017a133c5df130508ee19884bf1ee5065e266819683eb03bc00b811283bf2fec85c41afa38614020c1d20b0ea245d20bdc26d04e6201a0a1c8170bc104ae0a182f10286015c0954143828622a422a89848287050c4bf84410935050e1d1891e82533cfc0d081de82233f943b68fd6821f194c316901e81eb005c0e38af6817f31d41078c62817302e453d40798b120652033cbc51792307c628406587560e3200ec7fb0305005e1768065038e044408782e7002e00740338181025a047c8294065838e044408782e7002e007403280678352330c3f784bb18c1019603280170486071c0c0811f22d5019600b801d021e044402b802110d20604096811f1bee04842578747257e43844f1401d826e005c0878111003a01e4661858e803b005c0878111003a3aac25787ef00f100760c383c3002e019c09b8187185216e200bc1110042071c00b817b0f8e412c05f82a9002e007403281af0222043c00e82f102f6005c02b81c70ff6430c97889370fca4acc3e08ce0817f00840888017003a01940e3817b0f8e0682032c021038e04440bd87c700f204a459f85df042201568d18982803b00840e38111002e05ec3e382e7021e015c125822d198608f42ca807916122e1c8e5907b042224dc7168ca91d0a310c6d98dd51bfa36ac14081f4802f23e40c382f1002e007402a90272566493c5bf8f9480ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ca004c009185601666aa8ac700160162004ccef011a355401d800b09a60c3c09c8c8f21ea3ac4361868903ce3e8472e800904d237ac91582df05ba1bbc2eb80dc811b3554677803b0016134c708826f1da201663618eb121ea323a005cc8f05a214946aa8037010a002c72e80591c22086492986c30d961b243638eb10d361c0c3d08227045a02348b68deb04c605fc18280c70b863cdc3ee82fd0b3d05fe8b68085006e05fc86f900282ff0e8c3ee8f37030e188c0868474811b355402c8e110432494c36586af006e0b44677826f011a05fc6f58f15227e39520bfcd5504de455a046c08d001639746aa808500b2384410c92530d961a6c67782090c4605f616890dc818f355410c82c104c209fc1408bb91b4502360058e5d1aaa021402c8e110432494c365869b19de0824311844104de14943618eb1044e00dc2698305048e24cc4c085450ac20ecc2e382c480b3002c16880099cba02146aa8037061e002411690d30dba3ac434d86c3158e2c3c615922b026e2db402d823519de2e3c114820902fe17da004ce5d010a355401b852509a607540be8cef00b244b48bf8deb1c8a09a407183171da21b0c75886770092002422b87c080b30c3c0428d55006e134c6d1922b24a61b2c362869b0cfa08243118e5705e6059c0bf818521ee027c72680c9042e30ac02c822924d602342ae80c703a60f4458f421786e21e92104cd55006e39643ee8ecc82fb355409b8c2b02fa368c87087a482fb35548bf8e45163e27ca005c2d11aaa0f2c677800b1bd6082483d827f0522368c09b8c2b02fa1b0c7508dac8413002c6f583cb19de355401b82d109a638441388ed11e521b24116870301de097c83d84b90afa3bb413f8e111aaa3fa461582171aaa384413885851b1e0b0a005c3cb19de02146aa803705a2149426981d504d615b47688f290d861b1c366822d0dd61e843f08e5905a6384400590151caa1afc1818aef04a6137c02482091b450b4e0c38d5509a63b4436487a9061e0bcc72b8609162d002e6aa826b079633bc01b84d31da21b1c3d087e11cb2061c1c486cb0d360b4c708800b02e606e40dd87fd07463934217847708e2188429d400b806e134c1358ed10d8e1e843f086cb0d361b0c794856d0a4a1acc35c86e10fa60f3c304800b0a720e8c87d8e4c801715143f6912b00161f421e7c4d31da21b243d485cb0b190e266aa803709a63b4436387a10fc23964365869b1e520214292859321ee13441d1842f08ee18241778389053d0f2e6aa83cb05a23c546f580e30de10f2e6aa87c51ca90e262ae8b8c86f3021482d90d284c3391458f826086a31f8c6a642d984de098c67341838bbe468c0c189da856721ac04e82b3119d05960d887c71d96059216ac12b244d0a7e2698f8e849f07040de8850847714fc65d41b5a12237820bac3c30579000e00182f102e9000e08c8a3d1126000c50a8ab323421c4c3da87110e0a1c643518175038205ac4eb81c7002e06d44fd873b20fe051c55381890882118c3f682bc836b3e1408f82cb049a18b43e780690ebd05d60018a15023228f40b589011f861c4438289d702ea08ec559417582d61fec4498119147a000c50a89011f861c5437a86fb0e321a8c388870513ae05d404e82bd049e27ec4048901112605ac08c8003142a05d404e82bd0cc61fec51e8fc30e2a1bd437d87190d461c4438289d7049e27ec049874b029620c441a82d91dea179431585ef0be22a9c39a87ab102606d454a89a71fe2131c342424f82960704155873b049e41fc5598aa70cc611843d583510b0a25fc54a8fcf04f105d64eb8a3d1f861c4438287190d721c5437d814b112607043fd881d02ea2a54220823b15660a7c1a889fa853f3f0c388870513ae1c6435c814b038205c408086a3106220d47c2824d05b20b542f8829e86a3198c1558591237e179454f86250b6a0b6e409834a8477052c858873b049a08ea14fc65f218e3fdc06980ab015a089c751905a84773e144fd400382d60464449823b00060c7c1738901147a07047e087190d460b6c0588a95053e3c1415e8fc9051a0f645538b0507020444559429f8476224c08c816b00060c7c16d80b1152a0c2c54f8a3d0382275c7e087150df61bd414f89fb05561f5485342db947a07040b582e71202275c7e087190e961a8c38a86fb0dea197c2e18ff501ae026414f89fb05560a3454a9301168a131c19f8ee30fca08548538a9e853f01a44eb8f85059609340a0897f01fe0adc10d827680070b9c480835d05a228f444981c10b8615144eb8ff31f821c6438884c70d461b84001871d0c921f42001c4c7015e151432f82ab207a4a147598525042a07cc0f880030a2d08ee533816b0a1a25fa0d3d01b125104660b581190cda0b94177823f05da22a4466831f120e22f42f585450ca211b447e8f25246211ec462411982d6069c17282ef047e286c44c814b063e02bc0dd89850cda11b47928aa5140204641f741a782d60b9411f831f021a069c50a8871128a070c19141a7821a069c4bf86b51251069e11f831f02d604340d380af037617ac0a585450ca219b411d86b508da2a7c792906d13f508ee0dd816b0646275a0d3c8930d6a219a0b5c1a705de05aa0d3c16b0476240c0108895106e20ec55b81a7155e0b6c1728a16834f3c7c0b5c021112a08ec48181bb147e) (ReplayFast.packedGroup 6 0xdf45ff81131e02341c018802301da00bc2e185d5059a409c50890290496137c31a402f8b3e0d542d081270c3e00bc2b940e189b601147548d8b097e0aa42e8826313b63d3408680170ff6044c78080ed01c20cf48b9840281c336d421d82d68197002400580cb01c236cc7168d6d1d0e136c59f84bf1d523a046fe826305024be41298e6b0dda0dd43688dad188503866d98d6d1d0e2cfc1ae81370f4a310a065c0090016032c06e84bb097e16146d98dfd1ada3a047428b590992139c2b6831b01c204dc6218f51090a1b0c1ae86c10666148c1dc8e7681c33a04741860d029e00dc65440dd808a07d2065c009008a07d42c28182816b365c7168e2b1bc22b5470d409f8c5e2b2a029c0171c19002e004800b013e04dc029409f80a6412c187809f016a061416740b580a6412c04f917f00b212fc7b1802105962bf490a837d0c9502860c0857a813f014c8258235002e15ea02cc209052208d40d74053a272492c00b8053046a30dc06e4053a272005c09980eb176d002e005822d074e002404f8b4f00b232fc6af831709ca02840298d29004235b405a816901c235c469a8ec91ae62d7c12240b5816a1a9c7588d29045a45c46b840b58086016c03f835d1ada35142e88b4f1f5a32fc6af84e5016a35ac1fb8d3501c64a6408440b587fe32543b087690cf21ac45f3834680a70024005809f00b2492c68b8d6d00122d3c6af8365197e010c09c8053018e34d2029c009169e357c02981d7062e32fc11680e31ae24a6406540a180b22d3c6af8cbf008608b41d380b52496345c6b683650272031c69a918f166202846b540c7818e35ac07d8f151de2330c68840c788322bfc1ff8d730e62136c84887650b86108205ac22d074e010c02d807f016a2f6c100918e816b008426d80e10dd220aa02cc22d074e031c01080b500b205a4070918e80b3467c13a8269237a040c02c40b5818e02d41169307260a3ca40f540b5845a02d4021822d074e016c5a78021046a08a40b08fad02d2065c06f80e301ca0fd46fd416984024a8a081c4db0dd10386098830f008608b41d38b6d046a016c9518229171e20b434085f6818f492c06384db00b6081c5b680e10b3e492c3d9863109b6305a070c4db00b60d2c30f902d0f664132063cbdb0bbe468c4ed409f8282002c00480c7013d032e694837918d9027e5f88e91045a412c11b809f0195033611683a715ce463c050cb7f08fe23c204fcd2903b235c465f8c6d0142434c04286dd0eae1a6c0668d6b06360394341804900d6014404f8d5f02ce2cbc7888d35231e115c5bd9158819b2b9c8c783f916fe23c42da834a8197412c69481d917e235c465f8e91045a31b486980850dba1abc0658d6b01c203340718ae71a69033634d86af019a1a0a070d04b062e0c646af8d671e222c6469a8b2f22ad0336636806b02060f9c5978b191acd032e357831b01ca2f9c34140a198da434c758879d0dba1a6c04281d9098e2c8c1d18ed9014243dc27d80cd00d6032c0b4816f165e0ee46b383190f5e149c34185ed01c20394158842a818f002c004816d209608dc11680c682db086c5ef40c785823f4c82580c70436312426d8f2304d2304c14890910b022e52063c2751e52350a05accd91a023ca462e401384fe0a4474b8d34801700240098b4f008602d465f8d5f09ca34a40638b6d219e016c005807f0aba09241ae8d6d08d235c431392b52532131c292816d074614e42cf879f255a35ca0b6cd71098e31b4124805b0c4e010c7f1855d1fd212bc6948ed30f120634104816708ea2cba063c0b51a5207645a78d5f09ca0c5c65f8b230086492c68b80531ae24a646368021098e14940428afd0aba05f406383a3075e3a946b38d7316323cf46b540c7810a149429c818d0ff21e740b4816d1d62054412090d301c2094411783e0816b02d498280c703d7083c6c140c7816a492c0108afd1fc61574983919f00760c3c26980c7237a05f43118349170a0e8c8ff8167031905f698391d90f160edc0c640c78a4a02140108afd0aba00ec18782750d120a7c36186cb0c123ac4357824102fa001205ac04316da433c7f4805b001612bc26f807f0aba0d7442192b5253202d4063909123462f6c3bb8ed122de1b1205ad299095e09fc02180dd0b3a1ddc8c78ed113b61b2c363869b0f4203240f580b51bb617246ea41eb9d1634045868e84816b3b4c61240138012412c0098bdf043632fa009ce9103d62fc4694814122fe357c028831703b207b41048d7118da34d404280e30cf6004c33f83790e5a1a643d387410a4a0c5c0ec8759098e13947d880b50d7e1b9c1d79105220615bc38791fb032907ae89c8209046645fc748825f03d609a410d8c1283d70b046a1917f03d61b2c363869b0f420324071821b188e07ac13086c28583086c6044261810a075410d8c35062e13945af86830ade0124620845716fd097e0ea8e911d1631246ed8e71195e380c8c78085062e01448868fa084673a4413a823302821a2436586c70d5e1a6c3d080c901c643fa064ce010896370c64092332256157406442338282082618782910dde06167a492b50c0d03260648afc82ff008457e40dd8542492a063c291219d01661078d8a8017433c0108469049500266e78e5b00b230ac004800b1aaa134c647874921ea3ac436181e7026e0864708408d898a)) (q (ReplayFast.packedGroup 6 0x166010801524f200647c280c7059a00a419285b70016181c2e192a313d63be45478f470b72214c031918f165a033422b884500b22e7c907896f121d00a6014801d01d6010c3fd80151546031c166801924f20c9495d84db218a4a040c881ae805300740758043002a031c5a787e5026200647c2832f077e181c2db89ff005212dc25e8529072642ac02f83f316ed00a601087fb005204c476b83a1045203f41f8815b046a13d2075c01d210a3fac06380191f0a0df44f591910c0d031e06380a10282010c00a85df077e3a92063c1a101420504021801d002a3d3401087fb027e048408d85df22822d84714876f064e10b400c8f8524f20b8c5a791f507b6177c26d80430ff6031c86790ab047e120c17940c7a3ea1fec5bb824b02860e5c0d640a181d6068200cc18d003101be01087c68047135c1fd40198042414400c84db0af201bc8eb89c921f2347c011815b22262e52037c0190af21a2c09f40198bbe414400a82a9059a01bc0d490c52502062416682a9002a49e4192801880df005493c83250ff603dc5e684b909660b9c5ba8019801631da00ac0a1002a03741658ef10042170c0ae81c705ce096412d90f9179a006408d8155097212cc19b929900de0ee4755835d06723a6c1ba84a9232a0c9400589df1b5240a465f80c71abd01be05082cb002a0574173806e818f031c68b415d802a0284165815d1bde2c4a0aec10d01420054165815c802b02843fd801502c617542eb84db08fa15cc72987c10985058e1928001064a110405082a9059a04348c780a58016328c49740159d36029405082cd09b606641dc810d002a3aac19681b716fe11cc0b182f2836f37bc2fa40158332005419880430c4618ec05082cb0c6631ac086832518221f048d48359001624dc8e891e28333029431992c9065a188c7be8478814b1fec31981990c82326431d854b09b624347f180a1059640c42a8854d0a9e157405292cd240a3a92052c0a1066206dc05240bf970609a405f41b78042005c09a8cea814b0c94005833107720e8c3fd883316fe136c1ae85c3253206dc03b837524ea447c0b384a11b5240a43cc80a518d906de3fd8f3b1e8e071c56241998332136c41241998a9e10248d480a1059a0434165855105520c940058198835f002c8c791c881d70c9407540a1834206bc19280a0835f177c26d8f4d064e05040218349067a06bc2308b7f087d06be0d091f50bbe4ad4216810d080506862ef8b3f09b60cec0a041979c360d94716418d864a00020c2c1a51c59060e1b883a30ae22c641998e8082fb31b46b883b71add05b66938d6c82d339bc8bf8db6829f00e435b4125a2fe492a089c1b703024a44153410988f20422053c971014e252a084c1911805040e284850d1305032e29a87ea80b3264c4b48415204e262a000c009001600040508b3f00aa032c59f84bf026e102c02c8d2516b2474449140a180120004075813706fa13cc02f8297014103ae004800b0002032c71680eb06ea35b4735831709ca3a1408184db0dd212fc6fe8e810ade098c0f286c316be3752081c10304cd03ae004800b0002032c07584db0dd237f406584bf1d020df46218e2d1ada00c413187790d861bac5b9825281d7002c02a40cb81d6032c2e18109022640ec25f929482273e040228017022603b48d1805f0a01042602280170e7e032c2e1811301da04247c48125024e468c28083d12339049e2cf861f098104967c480171e0246141e985010c8d042607580cb0b86040c79b8fd916c5040e1be8137234503ae00b80cb008a2cfc8d181351d5609b468340cb808a032c07584bf002e04bc09a81131e02341c4c181031e6a04341be8936820713cc0928f13040903ae06580eb130503ee1c1839a81d701142ef84db167e3e7c25f837d1e9a1ba40ee801703423cfc8138bb51f12077c6f78aca81c318045b040cb80b604dc4c185df0f66005c09984db0dd218c46838747054500060058009019600040708db90b92099c07080011b72172468b8db7097e36c42b5813717fe00c463c92530d921ef43d48d8b169600bc6da40e18002303c27381d7097e03842e480eb1ad635c418d856b01f62b8c83087970a461ea46b38b4b09fa35bc29883b9057903ee075836506e2357c5a78bf081d703842e48335097e00041338137178e3104623803724a615ac3de86c918261ea40178b4b188903860008d7301d6468c07040eb842e04dc62440e1800235cc0708335189103860008d73195e1fdc1b28b4f1ce101562ef8054805f011434840018002345c59f80e106fa136c754800101d600bc69a40e1967e136c75484bf0002038409b8d4481d712fc6b5402f967e075c02284db1d5212fc00080e106ba0c6c2b78d4509ce005c09a8d710ff6044c68384c7004603b401785c320c2149469440e186ba345c69a8d6b0ba20a042748d5f06ea2fc432480b5898e35c2000c4bf167e0d7426d8ea901c202d40759079099a174425687910cf23a84000921904c603ea000c001006e30bc01540fb9bf62bfc6f840eb899a139c2e884331cda098c60940b581c22cfc1ae84db008a005c3fd8113004603b405a8137026a14041be802f0b860cd43fb8bc6816b038459f835d099a02d41ba8433184502d625f8b3f06ba136c75480b481c303846cb84bf167e0d7426d8045004204dc00b81350ff6) (ReplayFast.packedGroup 6 0x38ba064c0050aba494c362867d09a61454253828b0d961a4c05a8001006e03e406491c700e2027431f40f9800a494c362867d09a6004c121855d17be109c0e98cf722fe3332064c27504d202d4005800524a61b1433e84d30012090c2ae80c922fe074c2508db91b16170c071c4db2121032605a800b000a494c362867d09a6157484386c70f421b2c34d8005006e090c10480c8816b001401b80130486157419280b520963f4c8bf83b5163e038a05ac3250026157400280b5076a0a2c56b8525232502d60098243188e0dbc05a917f0f4a36da05ac0b50009038e3018525058102d626c855d22362b5c362822b1cdd02568b48168804b1e8476c8d28802715740028095026e4a640128d710026002c1da815a802702541238025016a35b409b8cbf1ae2025c94c82430492157400280e301f2357c28a87910f321e5433c8ea10e4e1e840ab8009024a345c5b690cf1fd2016c31392b5002616746b941259ae215740028aff068a2fac6b5812523722c640be41259db63b6492d40e3812a009405a81372532090c2ae8b4f22fe00248a18d131a2d02d66b6816d06ca0552012c097012a04dc94c82430aba00946808e85016a2c3c362867d01c60dac1b28009169e39ba071c5d901c502d6005930506d6433c1488add1c01009604a81372532157400280b5004a14941458ad1001502d604b8095026204e409b92990486157400283a3076a00240058b4f161e1b1433e80f9016a145207cc4df1fd236a205ac35d15f5009604a8247026e4a64121855d000a2d1c66c8dd5016a2c3c14585130d961b1c290851f0b9217142e787a1069e128c3e680250c2502d66ea813719b2092400581eb06d62b6c5b68fe900b6189c6ed92b50b39025e26680b4812b025407c8125032e090c04a80f906ba1eec0048d1504924a8c0058fe30f7601a4124824713063bb404b89e90cb2070c20d84950f021a8406b80af122a245a092cb4f001103e604a83250c2a090c04a8325163e049404a836b01f235b20adcad11a5103e604a836b01f20d741928b1f1eea1594338866f0c9a4ad400280390f76090c124855d15e21b24381898322fe171c776893d012e27a47428d3f057e3814290851f0e8903e600283b506d63a1204ac2430aba001404a815b064a132c2e983b52492086457886c50cfa03e20adc095001600241d187bb1a2a260c1a491a282ab2d3c6af4095848615740028095006e00e4694800b02a9025604a800b02aa34a46ec84cd161e44a4145415582aa35c429b84df09ce382a0aac4cd22361b1c36287a10cfa3b6407cd14501c7074c0b4409589960ca439487230d9a1e8404a8ed91ae238c410c8b0e812b34a42958dc8801f2164809885e800b0254657800f18da038c5e3800524be4c1c10c8b6d190a2e54421859e800b31b40028af10d8a19f4007855d09b2191464d80f903a6300463c40f9800a0dac65440e38312038c654409598da02545e380f924b21ca207cc095178e001485e8ca8812b32a42c2800f0aba0014192874918da02546428137216617241b580f8812b32a4636800504e2056a007c155195e02540028c6d064a05745e38163001e07a464d86cb22fe1a4c63c90731461058e04a802102c505760aa8caf18da05740c88271026e32120c8c02102ba01040c8807f00b605546578095000a31b426c83250e92092c1828137190a082c65485cd05890646636800506ba2b620aec155216602546548021049611a48678c6d000a4c1c823415b8432411a0aac155004202540ad824b18da0864367415b98da41640024155800a0c943ee8623000a31b40ae835d02aa321410c8b3282ab05740ad8005064a32a40aa837682bb008404a815d02c72bf4642415d800a0c9463684d90e9208640f386c50cfa057463c8cfd195105760028325195a0e8c04a917f163e1ce204ac005064a1d246368ca902ba326c1af85fd0e521a5404a8bc70312178a04ac00518da058c62e8ca902ba326c1af8add190206442bc85fd0e521b3426c83250e92066464281e706ee4c1c04a81a1804206c20ccc16318ba32a4002815d19360d7c6368219251106460028c6d1952057464d835f02c6317456d8cae82c70664654800502ba326c1af8c6d09b2058c2c18bc682c708b40ae8c9b02c600141928190833308b40ae8c9b02c600141928189178e0646020805b06ee01fa0c4cc6d00d2350a0b1cca918da31e40b1820d041604dc5e34163800a0d7c6368beb0da61c9c2fe415d82ba32146548c6d000a08641b58b3282bb32a40ad8155826e31740028c6d06d62ccc56e81551901056e6548bc718da350c071c00506da2ccc636400f86c61b6a002cca902b632bc2e48cad000231740ad8caf001631b457486cb0d5e42cc65490ff01c632040028167001e1b243d487670d863ad45588ca7191e1294304860d19562c6464f83f723d20ff4212841f071a122c5d5415b98da323c26d800118ba1ba464080e304d2002c26690e882ab4c1c10c8f1119090486192800a8237262476240f7968a02642998ee281d7005c1c340cd8376070446740c79f6a3c82050c00b1305018e1b883651869000e010800280b3006409a80a08053212c439888b0222221200cc18d018e0b3400c80150052181c02c863b1d3615545cd90eb1e8e16e45654059818e181c014802100b208f47f580c11cbd))) (q (q (ReplayFast.packedGroup 6 0xaac7e692a5057a3e5c07d89d085570bc445e8119137a08340b58fc30e321ae415582e9057e26da155c44124f1091e30b8247055649e44eb42bf829643047e682bc8557046412389bd05e222f42fc89d5041a111c7b4424782320bc4155817d048e1c14388870b0f0617e492f816b00063f040d892391f450aae30b9278848f0aac08cc24702310aae2fc85fb0bca0bc415f830505550afe5048a3b057e3bd440489e4860b0c14178861724f205f42fc85fb0bca0aa4165925f02d6000c32e92010e321c443c18705067622f475689d486770c140be865d09260b4e32e82d3057e27e422388c485a723347568a12857f164483f88fe855718e497141c5882a0714330830d0e2a1bec18280f31f0a0aac4f78775237e2832155d013088203cc1fe81c50cc20c3438c874b0e2a1bec1788f8505a6488422382bd057e284c15589f8857f165c15f843685a7233446282ab855646fa15fc3810cc603cc7c28599071e0e4c11982d3057e122418f84eb0a9a40bc1be816b03ca27dc4ba80690dfd0ce62c78c9c80c7070403143378026246a19ac0ef10210cce1b48464854f04dc4714259802e0a9a0e4c0a50552005c19c92d90b72047c23181c905ce39f20e4c5b9002e072405cc01506fd02961ae80131236029c02b82590552071c00b82f101720b2c00c8333066a3be411e8e69088202941b5923c866b0d7448e8b1e84b30d74009805704b20cd4192800b014d0cd61ae82a900120dac0d5425986ba004c0e3801700320964004836b16590cce2ad85590791096617382cb038e005c5e6825903423faa162c017039102e6053801300ae02e42878103158102e6053801305520b1405c89570fbe110422284b502062afa162c50f014f0b141788013038e006402b82a9014e071c00c805700120f0c220922706d6430a053c98105522894004836b014e30b4198c5351d090b1602b801305524bc40d54245802e05020bec24512b205f4162429d846e0a720ffc1ff12350c7641492828633064c8464317a00e10b218ac66d0bc10c0e2ba870685fb15d4772425b85da226a061c2590f26096a032c981061a1c6438b86a30e961eb44ba81d9202604ac2208069208a3edc645802d00ca16e44584065810e11140618064818f26040638209115e229c4508d3d1f7d031e17e895b031225e40638fc285fb0bf4103894d12aa02c42298c7085fb3f0c7fe871912ee480c0cb42e39b02348a152c237123505f60e0817c847715dc152823a85bf2f8c4f98cf885b70bb40e4408d8ff646ea010c021011900a6010802885b31fec16d400f8042003a127c021049d03863fd80e082cb00840b242b380420aca0a1c7fb02850466010811885af008424842d38ff6120a047c7fb011d0b16010861c85871fec34042c18ff620b20efc7fb03bd0afe3fd8b0285731fec59442b18042220a153c7fb15450a8e01086aa82471fec09141cb8ff6072a14fc02110f10a5e3fd8efc851700847cd42818ff62e92136c7fb24f5099e3fd85bc84c31fec8e9425f8042230a129c7fb0bfd092e0108eca84931fec6c942458042336a121c7fb063905863fd816084671fec40b422f80424982115c7fb0aa5083601088668417008442a42098042211a103c02110b1081601088568403008444041eb804221ca0f4c02110b50796010888e83bb008442641d9804221720e9c02110d906de01088968363008443a41af80423a520d6c02111210666010887a832f008442f4191804222220c4c02110c5060e010884882fb00844274169804221ba0b1c02110fd0576010887682b72ea41348096804709d401141558436353a092cb9905b20d42088cb9508fa10c423b40f194f2288c39e8a70819b03c421c40c9862a3d4c0ab40b59c8209ac6f340b3856e0ae44c1409786b637a41b48c0c812b118c25a408d9f520c1c0e0888880c7070c066805714450126659901c806f0e04088402592c625245cf90128027009405a8001004a001405a800b012e446c362867d0012004c04a855d006e2f7c67f8371216a03240924037800a025403183b70746157404b8025016a002c88d86c70f422de4362867d0d863ac40048037002605541eb815b21ea434c17b85eb009230fc6228b1918820c6c072815101660ccc1ae81d30a2a128427084e30c9e0232024c06300920dc41ae8063004a02d400483a30ae2493458c92c913bd012601280b50016012404a415b804a02d40058013012a30246ea8371009105560028095076e009405a800b012e446c362867d0012004c2ae84a70a4a14546048dd706ba060a031c025000a02d4005809722361b1433e86c70f42004c04a855d05163b642538c090a2a0dc46ea404981920122028c06323a10096009802517e20dc46b6402582ba000465f800b001200140098bf1005a090c04b855d004a05f48dc815b16321e446b5831b01ca34a40a88051009e0552012c15d0016090c04a80970aba056c012879482bb004c5f88005012a15741b787b91a51056e8a281d302ab357c8bf8d16812b35c405a800b099a157474280050486004c01b8c4706e22c3c21380950d89049619280f9800233a2024c005005a025c121855d11d203e43cc879b0d261b348a4807100922c3c68b8f9d1abd03e62ae84a10b8603e46a285d11ad903e604b80ff000a06cc039809d0c7e09bc5ed872f1e6e) (ReplayFast.packedGroup 6 0x5f41a785c301ee3ff41038355129a0d6408782bc86b30d3c32883371f920f644a9838118f50d5684487810f5a1a8422986510a8602c4847900b1e42158c04c88ea81ef0c5c086817d0c12170c1a7819712aa09047e180370e320f1440e93010e9603dc06340378c1200dc457892d202500de7fe8977066e3f241ec803713190906086831706aa09044b84355862e04340be80cb869e04ac06540a3a09635640048355183a028c5f843558012412c60e913d17e10d4691b816a80c3069478792151f8d004e009806081d3004c07442a580260a92063c013018d07fe00981fe80cb004c03240598026016200cc0130031093e009824e82d7004c0b540038026000a0bfc01302fd0d3e0098980865b004c19641ab802606aa1a5c01310190c0600983008693004c8454347802615221a2c01312610d0e00992648683004c69e433d802619d219dc01313390cce0098a368333004c0cc43198026236a182c013148d0b660098a0485ab004c40d42d38026294215fc0130c0d030e14880c2856b301c5fc42b3829636ba155c0151e6d0a8616a895c835306a4565425f82560a8412f809d090d0a8610387df032d0a2e05680d684db36341b590a284a313fc76142479d3e3ada120cffd11d908961b88365187507ee63a826918b106d611f82a081f309140be40d9845a08fc873822480770024011cc231c62002c01180011c4a148c6a28b671c5a010c674803b01b22c3c36180f90b8617242e291a303f638ac875835d06ea386c0da85d883f7166c752860907462e420dac74f0076148c07283ff06860f8c0b88b9081f33514674803b161e1b1433e84c71c5a2c745a78e1a81b335141dd80048047131c6a2800b1c5a010c0118e331eca00046748459230e03e4362867d163a036470d40f999d2136c6a285c301f2424441540f98b86136c76081b4804735140058e2d0b92008c717860d000216146a28ce917b607ea011c00b163238ac01180f882c3434c3fe881f015e2d040dd86fc825b0ed4002411d9e4216fc08e404d809a013c84e40ed832605ca02ec0ed00ba0e7a076d04f01da04342cf40ed8df20af47be866b1a81025e4b488a31ac62522047c263012d01760e7804100de3df40768137025a01040e7863302c209b402e808e82c319ac33986670c6201040e780570932001437c8d6108ee058415e805d00b6383c58f8eed056508ce22a84ef0bc105c632785e9089a184c3e6855f069d040608081708457013c01641df845a0cda08bc1170d1d00b62928085005a01c4347868d1d621b04128824083bb114404e83190fb106f608681c505960bc40ee81bd11b2228446081df0a1a236a0efc2f101c2198c796807d11a20d0446a41bd83ba06f451e80e10bf24a0422082f102fa253c03681df091e105403e900c83bf1e043508f0501f506f60ee82f102fa071416582a901c2077c0de89351242254c115807d12a108ae2238415091e1dfc37d82e9237e25020f2c0e1167506f628681bd02d5077e0ee80e112aa143474d8843149507760e280e1104a0bc40be82a9060e1c4438287190f060b2c070866302d6000c3ef84410c4a17942fd85f905a622f41d589d483b7038415a41c581c2177a0dec0e1104903ee07086630f560af2074c1390031038631182470cc606f408c87350892046412381bd0cc60bc42cc84890b6a16cc5ca873501f6165c2c281dd01fe3d7c78080e101d228ec4f28cd305d22822074c599048e06f45ca8663091216cc17885b5021a03cc71681dd0b2e3d7c78080e1046614740e28de51c7a38d426380e90ade076c61383331c3e447479687df0005076e716813300821ab46a581db1c2a4ad402c41db8ade0c6c0ed836b0bfa1aec38f8e1f0d822c6c6ce40e1887603840208f3e838b0bc407d82470cc606f45ca84890b6a0434716822b256a000c17481c483bb0bc407d82470cc606f439a8b95091216d408680f31c5a16cc2cb85990c1205047148ce903ba499c0f282691bca378c493822b07fe377c203837503be456a115ca9f153a111c47e41e5846614742d98d4b1a8e249c1d18141063634bc2b781db024a131c7b38d0f09ce3b720eec2470cc606f45ca84890b6a0c9c2cb8599057e10ec15e83f9076106f60de844124f216642cb822b037a046417c840902d60c7c2a0864101f60bc42c2860902fa000c32e828b03ca0c3441e81dd0e321c4426380af218e1a8c37080d704620edc1d641e59df6111c2288fc31fe61c6438884c70e961b8460b82ab03ca40bc6de902a85570aa47e187110dc21c6435187150dea02bc863871d0fa205bc10b827c8517165c2cc840902d6000c0de844102320be418f822b05e218240d8923914661a947db8b4507020cfc3f28b20837b04642cb859905f210240b5831f0456150417885c30c1206f4086817d0006404c15886a51b7e1d346c287b114663edc5a284c72036148c25590110a7906f608c85970b3210240b5822b05e2077446988f7051607047b4865f061a207448087190e963f347db83af057903ee08c89bd05e222f40de820d048e165c2cc86630c1203ec4eb82ab02d648847b48fc3057a110422387190e2227543a586e1057e122416c854105f22744526831f1f6e131c6de8f2e857f16d43f982328557165c2cc8409108503ee07d89d508ba49e207dc119137a083417888bd084a)) (q (ReplayFast.packedGroup 6 0x279c3d78705236d026e144806b050e0bc40be828b129e02ac0de80e10cc6182405c87ab0bf20af49408441091e1dfc3c086fb0d42035404e809a817306f41828a2125060ba41858b050efe03ec5058a4519f6279a055c28700d60a24178817d0516253c0c980af0156266c582828c815706f407086630c121eac2fc82bd25021104247877f0efa1bec73c90c10137233c45b82e906162c1446488d511820ab48df406b851201ac14580d11ad211cc741406da08a13e45a28385013223ba035c06d02ce034414583410512253c04d816302ba0a7c246877b0ed601ac05583812356002a055c3a30bd20d747ea818b010501ae14583410512034404d829f091a1df43da816302ba01ac39982bc8137290c4a7828700d60a2c282806d06ba059c04d83a3017202ac069c00b0442001205cc31d00d2021a04dc1c3057a146429a862b1f55021e0e4831680d701b41ae816701a20a2c1a0894f03320b4c1828349038617a4043828b0332070c85687810d420b5403580d300d2005c7a380b880d70af44a7828b038642b43c086a100d60d7404d800b215a1dec3b585e907520ed42148fd50c1e039c207406d81a20a2c1a0894f02b2066c15e8443001612343bd87810ed61a84286819905a60c140e1806d043a035c1d481931fa9066e0ac80d10516253c0cd850d0691066e0ac80d1129e066c286830483370a2c1a0848d0ef61dac14381eb031606e40e1801902c6066c7ea41eb874605640b381eb0009087603680d283d70a2c1a0848d0f021a843bf8737129e07ac0cc82d300da17a479080d7066602a40c980af0156206419d83810ab60f7419f83730a0e1c820f5c50d129d0566144816701a20a2c1a0894f03d6018c5368a29144217a40ac80878746020e005800509960884041808710310566514816b057a14d42378e8881a3253c0688159036201b450f41838fb20af20acc0d1050e01a44a7821d1c5a0b2c1be89eb1a3102e614380b9048103460b5828b01a2056419b81830592025415e42c98516056494187810d42034c4a7800b076a3a120c1c34109f20c6446888dd1f920b220acc0d102c6060c0ac82f508c6090217ac19905930cc415e40d183620a2c19b834101a20af427c8fc914650a1e1438a40825b04b4005428b851228f2033c21b00cd0a26143810d14810a1e0b5850b129d0a161348c12844726e443e8d30842b4b9c3f89198841b0f3462640b5833e02d20a1c4af096e13b42788143090102360bd80fa80ff016c020808d00fd069e8eb85b082e31ad407dc0fb02e23c7c4de417181f6088c0b580fb209e05c4285893282e305c40d3820d0a16226a106c20d057a3f9438c870f01f63df47ec863108b627548fd8dff13a508360d38215041a03ec29a8d63050a22fc14488ba850b4c04106417182d616a40d3820d03820bd407d82851a761c4414388bd1ac60af47ec844108b61fac4ea83e902e10a1e07d904f13b90a162e18286842b03ec0868344834f015c07dc20d01f60cdc48980fb063e0bb40d380af02d6151444d850d050a22e437387d11e06142c10a8213116a276c16482e0834f275c0e1816b034e4222142c9d70f06422445e40fb847e26f41b18285088203ec45e82f1051503ee4eb8ffd08a2111c4ee80fb13a90d8e0b589db0a1624a2145c4b51e2d0a1e7e28928850b275c11f8f69137901ae035828a8507073400c8f4284e702741ca419b87020ef20a5c5eb02960bdc1398287050a066c8d842738bd60bdc1b082730e1a0a0c858435780b20dfa170c0cd184509ce0dd8272844704344ed41ef8b2a05fa0bac1f9009e2eea047c08f2319037e2a180b120da16bc0a38357087a1d2c0f740a18012033409b922d06ba0b8415e403d819a2e2c06f80a106ce303c1ae8009197e35c46b68b231ae605ac01e8f911e62157c2b091610c1a182c2b48b0b06421d146c240a181be0d9c2ef83250141037e0668557019a2d742ef89da819b037c1ae8d45019a05866438ce900d200ec2fe87290d9a1c7c7588b330d122b646e587851d160494042806505a20b940ef822280cb03cc87c829b00ca11a417940df81be05aa099c06900760c9492440df80d200ec19292491a8a037c1078069007635141ae85fd0e521a7438f8eb11b92058400240df80d200ec6a2835d1665033606f835d00d200ec0998d4d019a38dc2fe871f0e9e2ccc00b80411c5a30dc3568de714de439471083fd16361e1206fcd4506ba01a401d81330bfa1c943b28017008207d435680df02ea3cdc716835d0b86038408c8423091647fa0bac06900760c941d8817481bf10e406f804103ea03341ae8069007617f438f874f1c5a2b643b88ad706c638e470186bb21ca388c1fe8b1b10450d8e1ae8069007617f438f874f1c5a09ac6f1856b0daa0f946ef83fd163611aa1afc03b09963e64674435b836e081c5204359836e20e454c43559a16084c171432980121f74002803909960ca438f8eb1045a38c48698dc885c3450c3fa80748483005c969422b87b20cda103c1c11f7a0c1a085c237046a3d9c2d982e0809b013414540ad813a3c1408580ab015a3a8c347410f84562d02032c1c7002e04fa01bc1c5062e0434496803712b60434809806481ef08f419b4065838a264a01bc317021a0d3c328860901ee22841208037078a2284457817d00ca031a07bc317021a) (ReplayFast.packedGroup 6 0xec157808512cd0226008806920b200ea03ac17d018d00fe8f68074802302b40d0824b002200fc03f924a807f00440648e2d00d200ec09080af066e00fc1b58328807f110407d8011019233a4134827500d200ec05681a1015e0cdc11680e701120a74310803e811304946e08d5318f900fe00880ad03420324034803b01f633a413a8269015e039c02d8e2d007e0cdc03687cb027e090c0dc809306d61c640b58a6d02c21e0c29a8f2b0111039e62f8785104611ac0a9869721b5032605780e700d902b60578011020601b2008c011015e02b405f82cf052a1bbc03b807b066e04c409c82a900da03241538d11047a0a5c1798093209e2cdc38c816b02fa11043c18f2b06a1032605f80a9055201a40b5850b06b502fe12682a900da01a41658ef11eb2470c11480a902d63f6c103871503a62a440d640ad802202bc041834a8113142c1904083834204dc154806d00d20b2c8eb8ef104ba470c7ac84bd096608a413080a90006277c1038082802303ec0578337026204dc09c82a9024201a40649051011202fc81080a919a201b40558337015a08b41038010811304e409b80c920a203ec04480df80b6115c2cf40ad815a083c4204011a1a61b7434d87270ffa055c0088269245d033e03b8457046a08a415382c305e5022609c813720a202ac0f180af066e08b40908035055201b403486111a120cac417871f0e4a1494758876521a6089c04480cf0a1605aa067cb4d0846198406781b6819303ec06481370a5d0326057812101920286167832d01c2175c19b813102720bcc08582c3002618142888229017a0e8459c85c305520f0405040c9815e0b3c07080fb11be02bc0708585066e08b409b82a900da04840f181d5041e33440fd90a3019209b41b58269199d03260b58a6d02ae13ec296871f01923ac42f390d31c9e041466240af861e02bc0d080fb041e08643a98ce904ea09a404280df099e368206fc085015e06840da91311ecd02be034830f04320b82056c20f1afd02662dd82ce81270c1c7ed824e810b08fc05d407192c629b445181711285013611f831e809308fc00d4039809a0bbc33685df23ea15cc608866d012617842d3835d047e01c40248153010a1e14292831f00d23564459880b007208840a7815717963b540dd80af01ae1c7c2a286510d3e3ac41c84093847e01c40248153010a0c7c188806905de3c7c00c80bb1ab222cc405814d14da05ac110814f0376406c37f908913e101c605d90ce809b19b411f8211083a1bdc0a1820280930c3c62f402d866e006e1768f1f06ba0c7c1a782ef021e0524016820911621fa43f3889d0092260c00d82e5113d006e2d581c30a8a02bc32e82fb0bd60e2c00d83d506c21a7c372850309ee1c3497b80ad01ad012601682ed069e3c7c177810f0412070c18f8545116214644768149113a19740e682fb0cda0b9423682bf00320a0c2f0889f04b63d3445588a70b4e17ac3c68d59009222b422080de805b3c7c1778149021e0c7c08c81bf069e19742a282ed13060404176804d069e15141ae80af005a114c844817125ea2dc43a6877b0a5a026402780710dc21a348c58230805b0d3c05781d7037e19742a2835d100624fc0f981f101261dec3c086e10e0a1a843d6823125ee035c86685030059024e1a7892d1f4501360df834f0a8a0d740a580af0fa21b8c37386fb0f061a8c941908925ee035c2e885c51006200449f809301320a3c026811682970d3c32e85450203062416b820b0b5604043bd838b05ca0812087c31f021e052616380ba821f065c1a782ed115e02bc2a282e501f624ec1a789930ca2065c0dd89471c12420c0a5907508da261a080cf2b069d02b60878f2e809315140578b710e9a479c0248404813b34ec38c86a30cbe02b40a48d3b0e321a8c35c865f013a0404056415385c608641aa414d900a00641b5880a8177047c0e6813f1dee02ec1768c3682070334073c2b701f5035602c814081a33c7c3c740019ada3a1c13a800119fd02e660781e680d701ac05990c2811f023c58a40b1984632247208e191a9e055456b40ab820605aa04dce8b17ca09d45fb40958b2a39d2041c201082a06b2036c94f051601b41a081b1012a05ac04d8a43088a17a405580b903860d7404140ab851606c4143806d012a070c52190ad0ef61dac8fd83df0156409c51c40ab851606c4035806d012a05ac0e18a43215a1dec3b58fd7070247ec3a183ff168a08ac519409582d6026c15e80ab012a28ea055c06d1486026c14581b1129e02ac3c086a10ef61d0c0e1901b016202e62868a1e81630c7c51d82bd03863f245198f2110ca2d12055d08911a5026e0368a43051606c40e185190c56113a036c1b1050e0bc4145806d02d6234c32e809b03ba0af204dc0e10cc61eac51d406d850e0bc4145828901f60ba42129239141205ac7d1877b0e0a2c1483f89e480d706c4144806b05e205f4145809b11a6111c247877d1cf203ec2d682e90f021a843bd876b0e8605340558815141205ac51982f70be63fbc0a9865d168a0f1c03640ab8456346c504409b80d60a1c17880e10cc60a2c04d80ab032602c41998a3511a219743d581828157026c143806b05120bc40be80e10cc60a2c4a780ab0f5617e415e9281002a3c3a055c30511ae28d432e928320360ba4582839904e61dec07d8a0b0566)))) (q (q (q (ReplayFast.packedGroup 6 0x348478085b32126328405e4061861e01b4154800100a230a40b58fdb0e321d2c387817f00060b3c1628061018f0bcc3028a6d02d60ef4849838100523edc4708fd714bd018683580011852413c000806080a30c3c036817f055201440b580c71fb501460008050818f1c6435180c681af01140e789c50a750326001800104362922063c3252126002c05ec16b00da07a44af80630239001e07d822d061e000c000917d181e20bc684821b158e001c0ca8525014e1b0c3048eb101b101e600180011bea45f46078d03105e342408a821b000e01e2058c477209e11c2057c0031c2e098c6f6409b8136000c6258ddc813f371c8698e168137098c1348ce88113000c000815a80ef000c000828517bd01d6827809f092d013e31886330c7a048a00fc003000229d45f983b725b9000e00f800301f60c3c0278bda8007000c00fc579003e00be60880e12075000e03a801f066e000c14a8293052201dc02280ef005e330c57a8b37026a044a03bc07500060a4413f80011d2201dc15a80b90d863a84044920680ef00047488075066e000c148822d055203ec13a802b01720b2c364878f13061ea42c3858909fa01dc0d5400380da0aa400f8ef1059e470c2c08019002a10ec0e381cf25022ab43ef800280ef09d40008e9101721b0c750809b0b9201da04dcbe103f2333a044c0011b72085c624407786ba000474882750fea333203ac0fb003e03745ed402b8002086c5e8401f803e03bc000802b031e0c3c19b80750b4a41ec77891c3059e12e417382e91e961404789823901820ce4335837b18523284012407580560b2c0558049068500ae00f802b009f0b9411f80bb20f500ae00f80fb00da01d474985a520f612e4174802b06ba051400085df159a02cc108804e805703ec00085df005602cc94980b080eb012419b806d0002007c077824d00ea08d414e829b0c9a06043b1812903720c3438a86f5011201da048c2eb1b210226000812900da03ec07f85df038a161413d82b721c2009203bc06d01f602cc19e87db030901d619b859506a6449c000821118524014094811a809f00046118b3308663652024c00106fd00ae07d80010a3609c4909401f80020dfc01f830f005603cc000801f01561bbc3c782db009d007e01f830f066e00ac2bc80f30002175c02491d721f216048a58dc5003e0b9c09e891d18d6073c614804fa0960092024c2cb007d00ae024803f061e00ac07d804f04362cca027c337045a013a024c03f0056012407d404f8002026c5de87d70e3e3ac48698bd304ea302a024c00100ee3c441069073076a0dbc000851b16862f842069058805700fc03a802b06ba03ec024800106f63c443d2804e80eb03ec10d8048805700ac4b0404f9b4e09d4665402b807e03ec000823b028a079c3618ea1009201dc788807504ea325c6d3804f005609fc7788e61063603940a88dd080eb03ec03b8f11000208ec0a281e70d8601245d98d0300ea332a03bc001012101d6750804f09ce00ac13f8ef119e20bfc66b404980022f6413a8c32807f00040a0402391e203845bf400f9efa01d2000c049026e003c03d830f066e008c074800109b6033c07188f1050215545bb4001809204dc07d852f00920c3c01180e90dde0002008c63304aa2bd2000c023181e0124187801101d20b3c13f8983064a0cdc116834f01f60004002911b0b9213dc3618e071b71008e024830f066e003c03b8131007e033c01182cf011202b604a8376811303cc2cf402380920c3c19b8011001e00fc06781ef026e01ec098835d01f6170c16580e1065a175c2ea82f3058608a405e8cc304722e54779858116aa03f40118c1d074604441d24023815e09a4011403f8092004409b8035061e0cdc116800f06ba05140f386c31d4202b403282cf0dde09fc044803f183901961a782a9061e01b47ed87150df60b2c03240ad8092004409b800f06ba02b407d4065849a3bc4813893920e225ea024c00f00d20b8407d801100ca003c0088037809200da057cc7f0fee3622032c02d016608fc036402398b61fdc665400f801e010c19280fb00d2019459f8137004607d40cf4065801e2784008806501d20d3c4c180ab0cae02160f482a900d20c3c009806d1072257a032c00f01f601a4192802321d62d7202dc2ef047e0b9405d80ab1585003e3a9801100d2003c032805b0156021204bc1e907460d3c15480a70542413c04b408583d20aa4187806d014e05dc451405b8022003c16680a700b6175c070808480b7003c07d801100b63294056cb330c2101960078035002201940558d59183a079c3618ea10112008605581e9055201a4187806d00c6008438c86a31e42257c06f8012811300444c1834f01f6184427b830f066e0b3c377822d04fe07dc8798da480cb003c00882cd00ca175c07080a7010b0b3415f82cb002204c409c8069021607bc086807480cb003c07d801100b6329460e861080b73a6c16680a705960684154818f1de2190c59a8f590cd624dc65b400f815a02140568011018e177c0e280fb011209bc057805b0f66176c326800f01f609bc13180111f0a337c4958ce4801f01b4034806505ce05f41868719125a1ae4351800f2026035c07688ae818f177c0e280fb05da0b943438315042a3c7c92840af9c5247d407b40ad81f613541378132810b004403480ab183a) (ReplayFast.packedGroup 6 0x7c006800701f60aa4000806d01261c5437a83370b2a3fac00a823d0ab23a6c0d185850c46073c13c824d23fd007e00080fb0f1e0aa4036817d06021c5437a82cf023e3fac19b80072042093400f8278804f000422f401f8002161422f400d861e000419b806d000e03ec15480930e2a1bd400680ff04fa09dc2c2824d004e04bc00f402783ca3a6c86281a90479007e19b82cf20ae3ddc011400d80020aa403680930e2a1bd419b800701f63fac7a3823d0c8218cc31d8497001a161413c824d20ae0794565400d8c823a6c59b82cf20ae0bcc12b82f909ba0cbc084917a800f001c1659052800f0c3c003813506fe0cdc11a8d06800f0c3c07d82cf05321bbc1528413231d000e0c88a6103823c82000c02b003e001c0008141048a00fc7cf8d5921c200b4001800d047e0b941778f1f0036293a001c0fb003e000c0008c2304c6009a006c06d0256007c0008245069e03ec0ea81b300e600a40068f690382413c0e288af13220272016c0fb003e001c60e895d006e00b4116823f006201b201fc01f00aa00ae00f805080530d3c32f81b300e6012c0e080cb22463fd200fc01f01f5008e1799021175e06a200fc04f003e008c1878337045a01b401482a9000e000c0008017026a04bc87080930e2a1bec01580e10bae1754033805301b618144ff839c80570004870830f066e08b40f081e3059e3cdc01f80490055019e0018f8503c2078c1548007000200ac0f689eb06f61f9452a90a713d9013e01180170052007c03b830f066e001c000804f01b600fc03382350a0210d40584067800230141da8bc0809f001c15e401f804600a40038f9f019212fc07f830f066e01b41548003002e01647ac8093059e1c6435c804f00ce007c2208905235a06ba00fc21b003d013e00b8045209e0bcc30280b1209e0bcc24b8075009e07f415c406780b2425a011c023005201c42c2830f000e000c0008feb1e8e019c0708f8500fa02942dc8057065a1104731812d1fa501f6187833700da0aa4001800105e62b2c30285e50c7608f44f5808906f629b405b8e4e80cf000401480711fd60c3c19b8003059e047c8108049854a0a64209403f8002019a011c029000e01c401184db061e0cdc0f1800300020aac7f58f470b7201d4422803f059e0384179834d04a6300c68284f30436089416f8269183100fe187811f20420a940ff829904a617da014c007007e06340148007007f0c3c00090e106fe00be04b895c805303ec003802900460c3c7ac80011e8e0aa40178019002a49e40e38005108a097c452402f8552000416280d1000a097c4b640298006463a003c029000e00bc0288036805f00a4028802f0052001c1ae83a3183a00b4116823f00da03ec018c0b3015e320c9298f27013d00be014800101aa00a40288007005a08fc03680fb016600bc11b81270006000404684bf002e30f4716840b03962d8a017c02d045a260c197835d005e008c79b904d1fb2099c479402f8002308c01880fb069e000c04680b5005e02e425f817509ee1b0c6d082ff1b3100a60148049000d00ae0008be92086301489d8bc0805300fc014800706ba0e8c19785c301f607840f182a900020c3c0bf806d045a016403880e10bae168c2b982a517d230145e0802b1f664b2c29290d31fb63d3c36e871902de1a6c3b387830ffa3e8c2114079a042030473a403f800e00fc02440778006000410d8abc807f001c197802901f60c3c0bf82cf023e018c01f80718006000410d81788053001c1ae83a3183a00a416680090002021c001801500320cbc0f2819d15960bf48624029800e0d741d18c1d0012001c197802d047e0b3c08f822d130603ec1d18063005200fe00b803e80c70b3c2cf861f05fa263c04c40298006303c6fa8d030b1200a201fc11f0006000409a8d071e0208d404a837c8053000c4178cc71a11001e0038051005100be001819f1b9a09ac6e04029805e00a407d80070746000c0008c1d0446026c00b8f3f007e03847a68acb1e3e01c201fc00701f600a401783a3183a000c1118f37078500be0148007015603ec0018001011e00bc0e6831308da08ca017c00101f6000c04780ab066e247456980f500f20f0a014c00700a200bc014803e80a3000410c821b184500fe01f82e505de08fc05d8ac2807f260c0b5806d066e259c7ed87190d4602f42ca8051167e00fa028c0011846000c04684bf0b7e38b46b287a2805f02ac014c0fb0006000400a801900b2076c075819d062205ec5658303005d001e1d1817f00a224740038077061e01b4154807d02d63f6c38987b50e321c3c001800107860ef4220838109620184536816b0cbe0bcc30280291ed2018c083808b033a16143df8aca80c7239c7eb8a70800f01f40bf8051123a0c3c1d18003059e091c7618c690b8203142ad800700020b1403682a902d63f6c38987b50e321ae407d83c3077a2184220861b070229b401480631ed2031c3c780ff0a024a4c0a392fd02e62392063ca6d14ee1624078407d82fe014448e83a3000202ac03b90e080f302ac030800323fd001e25f800680ef016481380078046001a030c0e100f901460bf830f055200040288c2900c201e4036816b1fb61c643a5870f0d4603ec00183c3212602f40638187043601da03cc06d02d63f6c38c86a301f608b41d1800101c20bc43318079166a)) (q (ReplayFast.packedGroup 5 0x32008c001001e03ec167800702d601b432f82a906121c5436b8a6d066e04dc098813900d2004401a8015001a008c0f6821f00410056000816b00da197c15483090e321a8c38a86f500d20934377827900261624001401185e60cdc02189e100de0b74011400f861e001c00780a5038e005c00a8019014e35640238011038e005c0b382490102034a00ac2c5001f00040078015031a460a00ac00101f6003c78080ff000e0aa400a8059059601b404987150dea09f42c290c5021a0044048866318d6028a00ac007001e03ec07f80151ab200cc00e801100020aa403682cf01261c5437a827d25260ba40d581a50b820944152861b07860d1a00ec001209e0174179859f25260e8c1688d7d1ab634b436c8c72802b001c0078135097e011468392bf03ea12bc02f80151eb2412c08d4015a09e035c179400f8002003c8c18001001e007c01382cb002a057c0f2801d13d6412c49640278002073c00c9182803f02ac007c00701f60aa400f823b0052003c04880e105d200340618026801f0aa407d8007003e08ec03680930e2a1bd401582cf023e0cdc7f5800f01e6187c30c898f2041003e11d80fb001e0032015c0010b3e4a4c8bb800c8053007c003904f021a000417982d10b3e4a4c6be8d5b1a5a3d04639401f800e0aa400f8029002a07940484029859e047c014833709b6018a014c0fb001e463a005c00b005d007e00381cf00320d2a00ec0011aea0dc45fa40118002450a007c0010dde117a003c00f05da003c003813700d20aa403681390262007403d8057058202a412c8441040e0ac2007c30f0002001c09c833700da01a41ae80fb0552024c38a86f5002200a40158585019e09e4009824d003e03842eb800e803f04dc16790571e6e31a4318849d16c6007a015c137006a0aa403680930e321a8c034800d00ca076437781c11e42004c4ba402980020044154800700da024c38a86f50dae03ec09b8139003a04c419b8069043e07b4015858504f20934014402b80020aa403680930e2a1b5c034821f03da004c09b803506ba00340b580bf0cbe142c1ac4029815a0282008c007066e01ec09880fb026e0c945a780e9059e41ac015832f00c604848c7829100222d8c014402b800203a403d8ea50242260c9388d6c8023413c5a8801105e5001e01582ed000d00ae1bf80070b7200541624029801601aa006c00103a21844684882f001a055c304871f05e63ac45ee400d800200340e8401f800235dc6828cc118de355c24f8d2a801b1844684882f076a4782003c30f001a0d5c00680ff066e01b400380fb05520b3c09780010b2a024c38a86f504ee093403c837c801b) (ReplayFast.packedGroup 4 0xb6446381bb1e3e0c8c50140298016001c0269139003500560058029000e00ac01e80cd01f6006c0138687004220fc1328213002900ae005804d000e07347b6813b0036007e00f821080530134005400d849a003200dc22d0035009e11680ba800300040b6402395ea0c7a010c22d219d007e1168c60803b08f418f401580023432009c00118c900460008d4c801f0004691400d800209da005c00501f6000c0368037056e00260008d44800b03ec000800300da02cc6a2400381f6001c0078003000202ac16580e9145e27ac16682bf026e004c48e9147204e018425784b91de2168c652400380160bb40b5806d0cbe0aa41848001000e05ac005800f014e01a415487150dae1414285821f03da1c64351806d02ce004c00180e92286001469491330011002e187800f000e03ec008800b01c20052005c00f059e0aa4036800702d60044827817d24021c64351865f066e01a400586190c3e263c04280130a16000a005c00f00220ba400382a9209e06ac07d82cf066e04dc09c800b006a003437782510349002e0d08325008627840058af523820592008c00f000e03ec00882cb02d601b432f82a906121c4c3da87190f0629b409c81a105e600542c291d70c0a00740be8b2b092603c200ec58524e6110497e8a64802b03a409b80350106))) (q (q (ReplayFast.packedGroup 3 0x2c01d4001800200140018015028100060028003000e3d340048001008201641178b1e801311b40e6866d080e006458f400183be000c7148005000e47d400e89e1000100160048f1f0009002e0098f41001d002600380ab02d6002403480fb0006005c1938e2900160bb4177846905ca016c02681cd0042232c5078c5f100a1d5441f81bf02de40d4151400b92ce077c0054017800e1d4c004c0ab000e000c00b89670011005e0018f3f000e3bdc02d804d039a007a00ac05921c1002e1af8011001e17740094007802a005c005801b000e00e401b401b8052001c00582ef019a03ec026802700360aec1568a0702d2) (ReplayFast.packedGroup 2 0x14001800703420024827866b00ae1bcc78f91f51e9a069c2b381df03520072004c0070002001407d80030012002e17782ed05ca00e4928400983be001c0d0824b00d200140018009008201fc8fa80228013000400280fb0006001c00581c50011002e17381c720a23052004c06d05e60b4401282b70022)) (q (ReplayFast.packedGroup 1 0x2b2a000c0070002001407d800300160024000800501f601b4003816b00063d341228f3f028203e407f8fc10e2a1bd40e2806d004a2b2c15b800c8013) (ReplayFast.packedGroup 0 0x600140048001209e19ac02b86f31e3e3d3479f8141066a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26359 : (runProg 6 (evenMask 217) (s26359,get4 s26359 0) p26359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6321 := (m.poolC false [20, 39] [30] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h52 h76 h82 h84 h86 h88 h90 h94 h104 h106 h108
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4249 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R (R Z5637 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2198,(R Z6774 u108 108),Z2198,Z2198⟩,⟨(R u127 Z3164 127),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z194,(R (R Z4861 u42 42) u106 106),Z194,Z194⟩,⟨Z1343,(R (R Z5796 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z465,(R (R Z5174 u42 42) u106 106),Z465,Z465⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6124,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 Z2657 52),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3582⟩,⟨⟨(R u94 Z709 94),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1871,Z6548,Z1871,Z1871⟩,⟨(R u113 Z2956 113),(R Z7295 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4561 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1037,Z5712,Z1037,Z1037⟩,⟨(R (R Z2266 u12 12) u42 42),Z6820,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u94 Z3219 94),(R Z7658 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z270 u22 22),(R Z5062 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1389,(R (R Z5840 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u49 Z2509 49),(R Z7010 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3395⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5224 u84 84) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6200 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),(R (R Z7189 u82 82) u85 85),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3633⟩,⟨⟨(R u79 Z744 79),(R (R Z5466 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R (R (R Z6634 u40 40) u104 104) u108 108),Z1923,Z1923⟩,⟨(R (R Z3015 u90 90) u106 106),Z7342,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4686,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5736 u42 42) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2348,(R (R Z6863 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z7687 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z343 79),Z5116,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1416,Z5869,Z1416,Z1416⟩,⟨(R u113 Z2538 113),(R (R Z7048 u82 82) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5247 u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1770,(R Z6276 u108 108),Z1770,Z1770⟩,⟨Z2806,(R Z7229 u82 82),Z2806,Z2806⟩,Z3670⟩,⟨⟨(R u15 Z766 15),(R Z5541 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6715 u70 70),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z3063 127),(R Z7411 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4782 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1287,Z5766,Z1287,Z1287⟩,⟨Z2382,(R (R (R Z6902 u70 70) u82 82) u85 85),Z2382,Z2382⟩,⟨(R u63 Z3274 63),Z7758,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z408 1),Z5149,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1483 94),(R Z6050 u70 70),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u52 (R u49 Z2595 49) 52),Z7098,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,Z3536⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5270 u42 42) u84 84) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u52 Z1821 52),Z6448,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2870 52),(R (R Z7260 u82 82) u108 108),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3725⟩,⟨⟨Z878,(R Z5581 u90 90),Z878,Z878⟩,⟨(R Z2104 u42 42),(R Z6743 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7571 u40 40) u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4390 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R (R Z5656 u42 42) u106 106),Z969,Z969⟩,⟨Z2229,(R (R (R Z6786 u40 40) u85 85) u104 104),Z2229,Z2229⟩,⟨Z3177,(R Z7626 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z206 1),Z4866,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1362,(R (R Z5800 u42 42) u106 106),Z1362,Z1362⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6981 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z5179,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6144 u40 40) u104 104),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u52 Z2664 52),(R Z7172 u118 118),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3593⟩,⟨⟨(R Z719 u70 70),(R Z5301 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1893,(R (R Z6575 u40 40) u104 104),Z1893,Z1893⟩,⟨Z2978,Z7322,Z2978,Z2978⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4596 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),Z5716,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2316,Z6839,Z2316,Z2316⟩,⟨(R u63 Z3234 63),Z7666,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z300,(R (R (R Z5066 u42 42) u84 84) u106 106),Z300,Z300⟩,⟨Z1394,(R (R Z5844 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3413⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1735,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1735,Z1735⟩,⟨(R u113 Z2738 113),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3641⟩,⟨⟨(R u79 Z748 79),(R (R Z5488 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1931,(R (R Z6640 u40 40) u104 104),Z1931,Z1931⟩,⟨(R u63 Z3024 63),(R (R Z7363 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3823⟩⟩,⟨⟨⟨Z88,Z4757,Z88,Z88⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5746,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2356,(R (R Z6868 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u127 Z3261 127),(R Z7739 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z353,Z5127,Z353,Z353⟩,⟨Z1427,Z5980,Z1427,Z1427⟩,⟨(R u52 (R u49 Z2543 49) 52),Z7056,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,Z3493⟩,⟨⟨(R u15 Z619 15),(R Z5258 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1796,(R (R (R Z6323 u40 40) u85 85) u104 104),Z1796,Z1796⟩,⟨(R u63 Z2826 63),(R (R Z7233 u82 82) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3684⟩,⟨⟨(R u79 Z788 79),(R Z5548 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1990,(R Z6727 u70 70),Z1990,Z1990⟩,⟨(R u52 Z3085 52),(R (R (R Z7427 u40 40) u85 85) u104 104),(R u52 Z3085 52),(R u52 Z3085 52)⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4827,Z141,Z141⟩,⟨Z1296,(R (R Z5771 u42 42) u106 106),Z1296,Z1296⟩,⟨Z2389,(R (R Z6908 u70 70) u82 82),Z2389,Z2389⟩,⟨(R u127 Z3295 127),(R Z7774 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z426 1),Z5155,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6068 u70 70),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2610 49),(R (R Z7111 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3543⟩,⟨⟨Z676,(R Z5276 u84 84),Z676,Z676⟩,⟨(R u52 Z1828 52),(R (R Z6466 u40 40) u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2914 49),(R (R Z7270 u82 82) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3732⟩,⟨⟨Z888,Z5604,Z888,Z888⟩,⟨Z2109,(R (R Z6749 u82 82) u85 85),Z2109,Z2109⟩,⟨(R u63 Z3127 63),Z7588,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4442 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z978,(R (R Z5673 u42 42) u106 106),Z978,Z978⟩,⟨(R Z2240 u108 108),Z6810,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3199 u30 30),(R (R Z7645 u40 40) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4883 u42 42) u106 106),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1369,Z5813,Z1369,Z1369⟩,⟨Z2477,(R Z6995 u70 70),Z2477,Z2477⟩,Z3355⟩,⟨⟨(R u76 Z496 76),Z5189,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6168,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u52 Z2668 52),(R Z7178 u82 82),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3614⟩,⟨⟨(R u15 Z731 15),(R Z5308 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1900,Z6600,Z1900,Z1900⟩,⟨(R Z2989 u42 42),(R Z7330 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4657 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),Z5724,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2327,(R Z6846 u118 118),Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z5072 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1399,(R (R Z5848 u42 42) u106 106),Z1399,Z1399⟩,⟨(R u113 Z2526 113),(R (R Z7025 u70 70) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3420⟩,⟨⟨(R u76 Z599 76),(R (R Z5232 u84 84) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1751,(R Z6232 u82 82),Z1751,Z1751⟩,⟨Z2761,(R Z7217 u82 82),Z2761,Z2761⟩,Z3647⟩,⟨⟨(R u79 Z752 79),(R (R Z5493 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1941,(R (R Z6651 u40 40) u104 104),Z1941,Z1941⟩,⟨(R u127 Z3045 127),(R (R Z7377 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,Z5751,Z1254,Z1254⟩,⟨Z2363,(R Z6879 u118 118),Z2363,Z2363⟩,⟨(R u63 Z3266 63),Z7744,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z375 u40 40),Z5140,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1447,(R (R Z6004 u40 40) u104 104),Z1447,Z1447⟩,⟨(R u49 Z2547 49),(R Z7066 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3500⟩,⟨⟨(R u15 Z632 15),(R Z5262 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1800,Z6404,Z1800,Z1800⟩,⟨(R u127 Z2841 127),(R Z7248 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3699⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,Z6732,Z2016,Z2016⟩,⟨(R u52 Z3091 52),(R Z7452 u85 85),(R u52 Z3091 52),(R u52 Z3091 52)⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4842 u42 42) u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1303,Z5779,Z1303,Z1303⟩,⟨(R Z2396 u106 106),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3299 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5160,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6078 u70 70),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2635 113),Z7131,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3561⟩,⟨⟨(R Z692 u30 30),(R Z5281 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u52 Z1838 52),(R Z6476 u108 108),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2935,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z2935,Z2935⟩,Z3741⟩,⟨⟨Z934,Z5613,Z934,Z934⟩,⟨Z2128,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2128,Z2128⟩,⟨(R u63 Z3139 63),(R (R Z7598 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4539,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z985 52),(R (R Z5691 u42 42) u106 106),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2250,Z6814,Z2250,Z2250⟩,⟨(R u94 Z3210 94),Z7651,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z258,(R (R Z4888 u42 42) u106 106),Z258,Z258⟩,⟨Z1376,(R (R Z5821 u42 42) u106 106),Z1376,Z1376⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7001 u70 70),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3375⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6186 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 Z2672 52),(R (R Z7183 u82 82) u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3618⟩,⟨⟨(R u15 Z737 15),(R (R Z5457 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1918,Z6616,Z1918,Z1918⟩,⟨Z3002,Z7337,Z3002,Z3002⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4662 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1165 88),(R (R Z5732 u42 42) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2343,(R Z6851 u108 108),Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z7677,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5105 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1407,(R (R Z5852 u42 42) u106 106),Z1407,Z1407⟩,⟨(R u113 Z2531 113),(R Z7041 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R u76 Z608 76),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1760 u106 106),Z6260,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2776 u22 22),(R (R Z7222 u82 82) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3661⟩,⟨⟨Z758,(R Z5532 u90 90),Z758,Z758⟩,⟨Z1955,(R Z6686 u108 108),Z1955,Z1955⟩,⟨(R u127 Z3056 127),(R (R Z7382 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4773 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1282 u90 90),Z5757,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2370 u42 42),(R Z6885 u70 70),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3270 63),(R (R Z7750 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5144,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),(R Z6030 u70 70),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2551 49),(R (R (R Z7075 u40 40) u85 85) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3517⟩,⟨⟨(R u79 Z648 79),(R Z5266 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1815,(R (R Z6424 u40 40) u104 104),Z1815,Z1815⟩,⟨(R u127 Z2850 127),(R (R Z7255 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5569 u42 42) u90 90) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),Z6738,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4855,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1310 u30 30),Z5785,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2400 u106 106),(R (R (R Z6925 u40 40) u70 70) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3318,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z450 65),Z5167,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6100 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 Z2653 52),Z7141,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3574⟩,⟨⟨(R Z697 u30 30),(R Z5291 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6540,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z7286 u82 82) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3756⟩,⟨⟨Z940,(R (R Z5633 u42 42) u106 106),Z940,Z940⟩,⟨(R Z2134 u106 106),(R Z6763 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3153 127),Z7611,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4222 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4251 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z965 u84 84),Z5648,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2203,Z6775,Z2203,Z2203⟩,⟨(R u127 Z3165 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z199 1),Z4862,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1344,(R (R Z5797 u42 42) u106 106),Z1344,Z1344⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6972 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5175 u42 42) u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6136,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 Z2658 52),(R (R Z7157 u40 40) u104 104),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3585⟩,⟨⟨Z710,(R (R (R Z5296 u42 42) u84 84) u106 106),Z710,Z710⟩,⟨Z1873,(R Z6552 u108 108),Z1873,Z1873⟩,⟨(R u113 Z2958 113),(R (R (R Z7300 u40 40) u85 85) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4564 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u22 22),Z5713,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z6822 u40 40) u104 104),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u94 Z3222 94),Z7659,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z271 u22 22),(R Z5063 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1390,(R (R Z5841 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u49 Z2510 49),(R Z7012 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3397⟩,⟨⟨(R u79 Z550 79),(R (R Z5225 u84 84) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z7190 u82 82) u85 85),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3635⟩,⟨⟨(R u79 Z745 79),(R (R Z5474 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1924,(R (R (R Z6635 u40 40) u104 104) u108 108),Z1924,Z1924⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7355 u40 40) u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5737 u42 42) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2350,(R (R (R Z6864 u40 40) u104 104) u108 108),Z2350,Z2350⟩,⟨(R u127 Z3258 127),Z7733,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z344 79),Z5117,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1418 u12 12),Z5872,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2540 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z5248 u84 84),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1786,Z6292,Z1786,Z1786⟩,⟨(R u63 Z2814 63),(R Z7230 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5544 u42 42) u90 90) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6718 u70 70),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z3071,(R (R (R Z7416 u40 40) u85 85) u104 104),Z3071,Z3071⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4783 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1290,(R (R Z5768 u42 42) u106 106),Z1290,Z1290⟩,⟨Z2383,(R (R Z6904 u70 70) u82 82),Z2383,Z2383⟩,⟨(R u127 Z3291 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5150 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1499 u85 85),(R Z6052 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 (R u49 Z2596 49) 52),(R (R Z7100 u40 40) u104 104),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,Z3539⟩,⟨⟨(R u79 Z660 79),(R Z5273 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1822,Z6456,Z1822,Z1822⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7263 u82 82) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3726⟩,⟨⟨Z879,Z5598,Z879,Z879⟩,⟨(R Z2105 u42 42),Z6744,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7572,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4394 u42 42) u90 90) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,Z5658,Z972,Z972⟩,⟨(R Z2236 u108 108),(R Z6792 u85 85),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3182,(R Z7632 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z213 1),Z4867,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1363,(R (R Z5801 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2454,(R Z6992 u70 70),Z2454,Z2454⟩,⟨Z3345,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3345,Z3345⟩⟩,⟨⟨(R Z484 u42 42),Z5183,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1629 u30 30),Z6148,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u52 Z2665 52),(R (R Z7173 u82 82) u85 85),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3595⟩,⟨⟨(R u15 Z726 15),(R Z5302 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,(R (R Z6576 u40 40) u104 104),Z1894,Z1894⟩,⟨(R Z2986 u42 42),(R (R Z7325 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3767⟩⟩,⟨⟨⟨Z35,(R (R Z4622 u42 42) u106 106),Z35,Z35⟩,⟨Z1049,(R (R Z5718 u42 42) u106 106),Z1049,Z1049⟩,⟨Z2318,(R (R Z6841 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u63 Z3238 63),(R (R Z7667 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z5067 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1395,(R (R Z5845 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u49 Z2518 49),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3415⟩,⟨⟨(R u79 Z557 79),(R (R Z5229 u84 84) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u42 42),(R Z6212 u82 82),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),(R (R (R Z7197 u82 82) u85 85) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3642⟩,⟨⟨(R u79 Z749 79),(R (R Z5490 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1932,(R (R (R Z6646 u40 40) u104 104) u118 118),Z1932,Z1932⟩,⟨(R u63 Z3025 63),(R Z7365 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5747,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2357,(R Z6869 u108 108),Z2357,Z2357⟩,⟨(R u127 Z3263 127),Z7740,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z354,Z5128,Z354,Z354⟩,⟨(R u76 Z1430 76),Z5992,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u52 (R u49 Z2544 49) 52),Z7058,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,Z3495⟩,⟨⟨(R u15 Z621 15),(R Z5259 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1797,(R (R (R Z6324 u40 40) u85 85) u104 104),Z1797,Z1797⟩,⟨(R u127 Z2834 127),(R Z7234 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3686⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z5552 u42 42) u90 90) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1999 u40 40),(R (R Z6729 u70 70) u118 118),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u52 Z3086 52),(R (R Z7432 u85 85) u118 118),(R u52 Z3086 52),(R u52 Z3086 52)⟩,Z3868⟩⟩,⟨⟨⟨Z147,Z4828,Z147,Z147⟩,⟨Z1297,(R (R Z5772 u42 42) u106 106),Z1297,Z1297⟩,⟨Z2390,(R (R Z6909 u70 70) u82 82),Z2390,Z2390⟩,⟨(R u127 Z3296 127),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z434 65),Z5156,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1536 94),(R (R (R Z6074 u40 40) u70 70) u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2632 113),(R Z7116 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩,⟨⟨Z680,(R (R (R Z5278 u42 42) u84 84) u106 106),Z680,Z680⟩,⟨(R u52 Z1832 52),(R (R Z6468 u40 40) u104 104),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u49 Z2920 49),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3733⟩,⟨⟨(R Z889 u22 22),Z5606,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2121,(R Z6751 u82 82),Z2121,Z2121⟩,⟨(R u63 Z3128 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4486 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 Z979 52),(R (R Z5688 u42 42) u106 106),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z2241,(R (R Z6811 u40 40) u104 104),Z2241,Z2241⟩,⟨(R Z3200 u30 30),(R Z7647 u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z249,(R (R Z4885 u42 42) u106 106),Z249,Z249⟩,⟨Z1370,(R (R Z5818 u42 42) u106 106),Z1370,Z1370⟩,⟨(R Z2478 u40 40),(R Z6997 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3357⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5208 u84 84) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6172 u82 82),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u52 Z2669 52),(R Z7179 u82 82),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3615⟩,⟨⟨(R u15 Z732 15),(R Z5309 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1905,(R (R Z6603 u40 40) u104 104),Z1905,Z1905⟩,⟨(R Z2990 u42 42),Z7331,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4658 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R (R Z5725 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2329,Z6847,Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R (R Z7672 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z5095 u42 42) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1401,(R (R Z5849 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2527 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3451⟩,⟨⟨(R u76 Z602 76),(R (R Z5234 u84 84) u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1754,Z6244,Z1754,Z1754⟩,⟨Z2764,(R Z7218 u82 82),Z2764,Z2764⟩,Z3649⟩,⟨⟨(R u79 Z753 79),(R Z5510 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1942,(R (R Z6652 u40 40) u104 104),Z1942,Z1942⟩,⟨(R u127 Z3049 127),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4770 u84 84) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1259,(R (R Z5754 u42 42) u106 106),Z1259,Z1259⟩,⟨Z2364,Z6880,Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R Z7746 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5141 u42 42) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1464,Z6008,Z1464,Z1464⟩,⟨(R u49 Z2548 49),Z7067,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3505⟩,⟨⟨(R u15 Z634 15),(R Z5263 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1812,Z6412,Z1812,Z1812⟩,⟨(R u127 Z2846 127),(R Z7249 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3701⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5566 u42 42) u90 90) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2022,(R Z6733 u85 85),Z2022,Z2022⟩,⟨Z3094,(R Z7460 u85 85),Z3094,Z3094⟩,Z3878⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4849,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1304,Z5782,Z1304,Z1304⟩,⟨(R Z2397 u106 106),(R (R Z6916 u70 70) u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3300 127),(R Z7782 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u65 Z446 65),Z5161,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z6080 u70 70),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2636 113),(R Z7135 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3563⟩,⟨⟨(R Z694 u30 30),(R Z5283 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1840 u40 40),Z6490,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2940 113),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3745⟩,⟨⟨Z935,Z5615,Z935,Z935⟩,⟨(R Z2130 u106 106),(R (R Z6759 u82 82) u108 108),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3140 63),(R Z7600 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4541,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z986 52),(R (R Z5692 u42 42) u106 106),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2259,(R Z6816 u118 118),Z2259,Z2259⟩,⟨(R u94 Z3213 94),(R (R Z7653 u40 40) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z260,(R (R Z5059 u84 84) u90 90),Z260,Z260⟩,⟨Z1381,(R (R Z5822 u42 42) u106 106),Z1381,Z1381⟩,⟨(R Z2503 u108 108),(R (R (R Z7002 u40 40) u70 70) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3378⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5218 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6188 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 Z2673 52),(R Z7184 u82 82),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3619⟩,⟨⟨(R u15 Z741 15),Z5459,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1919,Z6628,Z1919,Z1919⟩,⟨(R Z3012 u106 106),(R Z7338 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4663 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1174,(R (R Z5733 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2344,Z6852,Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5107 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1409,Z5853,Z1409,Z1409⟩,⟨(R u113 Z2533 113),(R Z7043 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨(R u76 Z612 76),(R Z5243 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1762 u106 106),(R (R Z6266 u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2777 u22 22),(R Z7223 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3665⟩,⟨⟨(R u15 Z760 15),(R Z5533 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6688 u108 108),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z3057 127),(R Z7391 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4774 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1283 u90 90),Z5760,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2376,(R Z6891 u70 70),Z2376,Z2376⟩,⟨(R u63 Z3271 63),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u88 Z385 88),Z5145,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1471 u30 30),(R (R Z6036 u70 70) u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2575 113),(R Z7081 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3519⟩,⟨⟨(R u79 Z656 79),(R Z5267 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1817,Z6428,Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R Z7256 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5570 u42 42) u90 90) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),Z6739,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3119 u116 116),(R (R (R Z7473 u40 40) u85 85) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4856,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1311 u30 30),Z5788,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6931 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R (R Z7802 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z452 65),Z5168,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 Z2654 52),Z7144,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3575⟩,⟨⟨(R u94 Z703 94),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6542 u40 40) u104 104),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2952 113),(R Z7289 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3758⟩,⟨⟨Z941,(R (R Z5634 u42 42) u106 106),Z941,Z941⟩,⟨Z2135,(R Z6764 u85 85),Z2135,Z2135⟩,⟨(R u127 Z3154 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R (R Z4226 u42 42) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4342 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z5650,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2204,(R Z6777 u118 118),Z2204,Z2204⟩,⟨(R u127 Z3166 127),(R Z7618 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1345,(R (R Z5798 u42 42) u106 106),Z1345,Z1345⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z5176 u42 42) u106 106),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1606,Z6140,Z1606,Z1606⟩,⟨(R u52 Z2660 52),(R Z7163 u108 108),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3589⟩,⟨⟨(R u94 Z713 94),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1886,(R Z6564 u118 118),Z1886,Z1886⟩,⟨Z2965,(R Z7306 u85 85),Z2965,Z2965⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4593 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1045 u22 22),Z5714,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2295,(R Z6824 u108 108),Z2295,Z2295⟩,⟨(R Z3224 u118 118),(R (R Z7660 u40 40) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z272 u22 22),(R Z5064 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1392,(R (R Z5842 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u49 Z2511 49),(R (R Z7014 u70 70) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3399⟩,⟨⟨(R u79 Z551 79),(R (R Z5226 u84 84) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R (R Z7193 u82 82) u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3637⟩,⟨⟨(R u79 Z746 79),(R (R Z5481 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1929,(R (R (R Z6636 u40 40) u104 104) u108 108),Z1929,Z1929⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7357 u108 108),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4714,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5738,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2351,(R (R Z6865 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3259 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5120 u42 42) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1420 u12 12),(R Z5964 u82 82),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2541,(R Z7053 u85 85),Z2541,Z2541⟩,Z3489⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R (R Z5251 u42 42) u84 84) u106 106),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1788,(R Z6312 u85 85),Z1788,Z1788⟩,⟨(R u63 Z2815 63),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3682⟩,⟨⟨(R u15 Z768 15),(R Z5545 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R Z6721 u70 70),Z1977,Z1977⟩,⟨(R u52 Z3079 52),(R Z7422 u85 85),(R u52 Z3079 52),(R u52 Z3079 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4806 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1291,(R (R Z5769 u42 42) u106 106),Z1291,Z1291⟩,⟨Z2384,(R (R Z6905 u70 70) u82 82),Z2384,Z2384⟩,⟨(R u127 Z3292 127),(R Z7762 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5152,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z6062 u70 70),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z7102 u108 108),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3540⟩,⟨⟨Z669,(R Z5274 u84 84),Z669,Z669⟩,⟨(R u52 Z1826 52),Z6460,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z7264 u82 82),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3729⟩,⟨⟨(R Z886 u22 22),(R (R Z5601 u42 42) u106 106),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2107 u42 42),(R Z6746 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3124,Z7574,Z3124,Z3124⟩,(R (R Z4022 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4398 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z973,(R (R Z5665 u42 42) u106 106),Z973,Z973⟩,⟨(R Z2237 u108 108),Z6808,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3194,Z7643,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4869 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1364,Z5807,Z1364,Z1364⟩,⟨(R Z2475 u40 40),(R Z6993 u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3351,(R (R Z7848 u108 108) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z5186,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6156,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u52 Z2666 52),(R Z7175 u82 82),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3596⟩,⟨⟨(R u15 Z727 15),(R Z5303 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1896,Z6580,Z1896,Z1896⟩,⟨Z2987,(R Z7327 u108 108),Z2987,Z2987⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4646,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z5720,Z1129,Z1129⟩,⟨Z2319,(R Z6843 u108 108),Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R (R (R Z7668 u40 40) u104 104) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z5068 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1396,(R (R Z5846 u42 42) u106 106),Z1396,Z1396⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3417⟩,⟨⟨(R u76 Z593 76),(R (R Z5230 u84 84) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1737 u42 42),(R (R Z6216 u82 82) u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2755,(R (R Z7201 u82 82) u85 85),Z2755,Z2755⟩,Z3644⟩,⟨⟨(R u79 Z750 79),(R (R Z5491 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1933,(R (R (R Z6647 u40 40) u104 104) u118 118),Z1933,Z1933⟩,⟨(R u63 Z3036 63),Z7369,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4761 u42 42) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1235,Z5748,Z1235,Z1235⟩,⟨Z2358,(R (R Z6876 u108 108) u118 118),Z2358,Z2358⟩,⟨Z3264,(R (R Z7741 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z364,(R (R Z5131 u42 42) u106 106),Z364,Z364⟩,⟨(R u76 Z1439 76),Z5996,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R (R Z7061 u40 40) u104 104),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,Z3496⟩,⟨⟨(R u15 Z622 15),(R Z5260 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1798,(R (R Z6332 u85 85) u108 108),Z1798,Z1798⟩,⟨(R u127 Z2837 127),(R (R Z7236 u82 82) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3688⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5554 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2001 u40 40),(R Z6730 u70 70),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3087,(R Z7433 u85 85),Z3087,Z3087⟩,Z3873⟩⟩,⟨⟨⟨Z160,(R (R Z4831 u42 42) u106 106),Z160,Z160⟩,⟨Z1298,(R (R Z5773 u42 42) u106 106),Z1298,Z1298⟩,⟨Z2394,(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),Z2394,Z2394⟩,⟨(R u127 Z3297 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5158 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R (R Z6075 u40 40) u70 70) u104 104),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2633 113),Z7128,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3555⟩,⟨⟨Z682,(R Z5279 u84 84),Z682,Z682⟩,⟨Z1833,Z6472,Z1833,Z1833⟩,⟨(R u49 Z2921 49),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3735⟩,⟨⟨Z917,Z5608,Z917,Z917⟩,⟨Z2122,(R Z6754 u82 82),Z2122,Z2122⟩,⟨(R u63 Z3136 63),(R Z7595 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4525 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z980 52),(R (R Z5689 u42 42) u106 106),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2247,Z6812,Z2247,Z2247⟩,⟨(R Z3201 u30 30),Z7648,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z251,(R (R Z4886 u42 42) u106 106),Z251,Z251⟩,⟨Z1371,(R (R Z5819 u42 42) u106 106),Z1371,Z1371⟩,⟨(R Z2479 u40 40),(R (R Z6999 u70 70) u118 118),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3359⟩,⟨⟨Z512,(R Z5209 u84 84),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6176 u82 82) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 Z2670 52),(R Z7180 u82 82),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3616⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5424 u42 42) u90 90) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1906,(R (R Z6604 u40 40) u104 104),Z1906,Z1906⟩,⟨(R Z2991 u42 42),Z7333,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4659 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1161 88),Z5727,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2330,(R (R Z6849 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3251 127),Z7674,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5102 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,(R (R Z5850 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u113 Z2529 113),(R Z7037 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨(R u76 Z603 76),(R Z5236 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1757,Z6248,Z1757,Z1757⟩,⟨Z2767,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2767,Z2767⟩,Z3651⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5514 u42 42) u90 90) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1943,(R Z6656 u108 108),Z1943,Z1943⟩,⟨(R u127 Z3050 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3841⟩⟩,⟨⟨⟨Z113,(R Z4771 u84 84),Z113,Z113⟩,⟨Z1273,Z5755,Z1273,Z1273⟩,⟨Z2368,(R Z6883 u118 118),Z2368,Z2368⟩,⟨(R u63 Z3268 63),(R (R Z7748 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5142,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1468 u30 30),(R Z6012 u108 108),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2549 49),(R Z7069 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3506⟩,⟨⟨(R u79 Z645 79),(R Z5264 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1813,Z6416,Z1813,Z1813⟩,⟨(R u127 Z2847 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),Z6735,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3101,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),Z3101,Z3101⟩,Z3879⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4852 u42 42) u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1308,Z5783,Z1308,Z1308⟩,⟨Z2398,(R Z6919 u70 70),Z2398,Z2398⟩,⟨Z3316,(R Z7790 u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u65 Z447 65),Z5164,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6084 u70 70) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2645 u116 116),Z7136,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3566⟩,⟨⟨(R Z695 u30 30),(R (R (R Z5285 u42 42) u84 84) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1848,Z6492,Z1848,Z1848⟩,⟨(R u113 Z2943 113),(R (R Z7283 u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3746⟩,⟨⟨Z938,(R (R Z5618 u42 42) u106 106),Z938,Z938⟩,⟨(R Z2131 u106 106),(R Z6760 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3151 127),Z7604,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4543,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 Z990 52),Z5708,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6817,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3215,(R Z7655 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z262,(R Z5060 u84 84),Z262,Z262⟩,⟨Z1382,(R (R Z5838 u42 42) u106 106),Z1382,Z1382⟩,⟨(R Z2504 u104 104),(R (R Z7007 u70 70) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3380⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5222 u84 84) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6194 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R (R Z7186 u82 82) u118 118),Z2700,Z2700⟩,Z3620⟩,⟨⟨(R u79 Z742 79),Z5461,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,(R (R Z6631 u40 40) u104 104),Z1920,Z1920⟩,⟨(R Z3013 u90 90),Z7339,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4666 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1181 u85 85),(R (R Z5734 u42 42) u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2345,Z6855,Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z7683 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1412,Z5865,Z1412,Z1412⟩,⟨(R u113 Z2534 113),(R Z7044 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3464⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z5245 u84 84),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1763 u106 106),(R (R Z6268 u40 40) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2778 u22 22),(R (R Z7225 u82 82) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3666⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5535 u42 42) u90 90) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6713 u70 70),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3061 127),Z7394,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1285 u90 90),(R (R Z5761 u42 42) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2377,(R (R (R Z6894 u40 40) u70 70) u104 104),Z2377,Z2377⟩,⟨(R u63 Z3272 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5147,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1479 94),(R Z6040 u70 70),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z7095,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3524⟩,⟨⟨(R u79 Z657 79),(R Z5268 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1818,(R Z6432 u108 108),Z1818,Z1818⟩,⟨Z2859,(R Z7257 u82 82),Z2859,Z2859⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5571 u42 42) u90 90) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z6740,Z2029,Z2029⟩,⟨(R Z3120 u108 108),Z7568,(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z3884⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4857,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1314 u30 30),(R (R Z5789 u42 42) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6959 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z7806 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z455,(R (R Z5172 u42 42) u106 106),Z455,Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6112 u85 85),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 Z2655 52),(R (R Z7145 u40 40) u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3577⟩,⟨⟨Z704,(R (R (R Z5293 u42 42) u84 84) u106 106),Z704,Z704⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z6543 u40 40) u104 104),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2953 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3759⟩,⟨⟨Z960,(R (R Z5635 u42 42) u106 106),Z960,Z960⟩,⟨Z2189,Z6769,Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4238 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4378 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z5652,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2214,Z6778,Z2214,Z2214⟩,⟨Z3175,(R Z7623 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z201 1),Z4864,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1351,(R (R Z5799 u42 42) u106 106),Z1351,Z1351⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6980 u70 70) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z5177 u42 42) u106 106),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6143 u40 40) u104 104),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u52 Z2663 52),(R Z7166 u108 108),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3591⟩,⟨⟨(R u94 Z716 94),(R Z5299 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1892,Z6568,Z1892,Z1892⟩,⟨Z2969,Z7320,Z2969,Z2969⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4594 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),Z5715,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2300,Z6825,Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z7665 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z5065 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1393,(R (R Z5843 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u49 Z2514 49),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3412⟩,⟨⟨(R u79 Z555 79),(R (R Z5227 u84 84) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1734 u42 42),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2719 49),(R (R Z7194 u82 82) u85 85),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3639⟩,⟨⟨(R u79 Z747 79),Z5484,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1930,(R (R Z6639 u40 40) u104 104),Z1930,Z1930⟩,⟨Z3018,Z7361,Z3018,Z3018⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4751 u84 84),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5744,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2352,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2352,Z2352⟩,⟨(R u127 Z3260 127),(R Z7736 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z349,Z5125,Z349,Z349⟩,⟨(R u76 Z1426 76),Z5968,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z7055,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,Z3491⟩,⟨⟨Z618,(R Z5254 u84 84),Z618,Z618⟩,⟨Z1789,(R (R (R Z6321 u40 40) u85 85) u104 104),Z1789,Z1789⟩,⟨(R u63 Z2824 63),(R Z7232 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3683⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5547 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1989,(R (R (R Z6724 u40 40) u70 70) u104 104),Z1989,Z1989⟩,⟨(R u52 Z3080 52),(R Z7424 u85 85),(R u52 Z3080 52),(R u52 Z3080 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4819 u42 42) u90 90) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1292,(R (R Z5770 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2388,(R (R Z6907 u70 70) u82 82),Z2388,Z2388⟩,⟨(R u127 Z3293 127),(R Z7764 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u1 Z424 1),Z5153,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6064 u70 70),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z7105 u118 118),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3542⟩,⟨⟨Z671,(R Z5275 u84 84),Z671,Z671⟩,⟨Z1827,(R (R Z6465 u40 40) u104 104),Z1827,Z1827⟩,⟨Z2912,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2912,Z2912⟩,Z3730⟩,⟨⟨(R Z887 u22 22),Z5603,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2108 u42 42),Z6747,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3125 63),(R Z7576 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4418 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u52 Z974 52),Z5668,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z2238 u108 108),Z6809,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3198,Z7644,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4876 u42 42) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,Z5810,Z1366,Z1366⟩,⟨(R Z2476 u40 40),(R (R (R Z6994 u40 40) u70 70) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3352⟩,⟨⟨(R u76 Z486 76),Z5187,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6164 u118 118),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u52 Z2667 52),(R Z7176 u82 82),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3613⟩,⟨⟨(R u15 Z728 15),(R Z5307 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1899,(R Z6584 u108 108),Z1899,Z1899⟩,⟨(R Z2988 u42 42),Z7328,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4652 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,Z5723,Z1141,Z1141⟩,⟨Z2326,Z6844,Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z5069 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1398,(R (R Z5847 u42 42) u106 106),Z1398,Z1398⟩,⟨(R u113 Z2525 113),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3418⟩,⟨⟨(R u76 Z594 76),(R (R Z5231 u84 84) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1750,(R (R Z6228 u82 82) u118 118),Z1750,Z1750⟩,⟨Z2756,(R Z7215 u82 82),Z2756,Z2756⟩,Z3645⟩,⟨⟨(R u79 Z751 79),(R (R Z5492 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,(R (R (R Z6648 u40 40) u104 104) u118 118),Z1934,Z1934⟩,⟨(R u63 Z3037 63),Z7376,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1236,Z5750,Z1236,Z1236⟩,⟨Z2362,(R Z6877 u108 108),Z2362,Z2362⟩,⟨(R u63 Z3265 63),Z7742,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z374 u24 24),Z5138,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6003 u40 40) u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2546 49),(R Z7063 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1799,Z6402,Z1799,Z1799⟩,⟨(R u127 Z2840 127),(R Z7237 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5558 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2002 u40 40),(R Z6731 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u52 Z3088 52),(R (R (R Z7446 u40 40) u85 85) u104 104),(R u52 Z3088 52),(R u52 Z3088 52)⟩,Z3874⟩⟩,⟨⟨⟨Z164,Z4836,Z164,Z164⟩,⟨Z1302,Z5777,Z1302,Z1302⟩,⟨(R Z2395 u106 106),(R (R (R Z6912 u70 70) u82 82) u108 108),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3298 127),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5159,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2634 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩,⟨⟨Z689,(R Z5280 u84 84),Z689,Z689⟩,⟨(R u52 Z1834 52),(R Z6474 u108 108),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u49 Z2932 49),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3739⟩,⟨⟨Z922,(R (R Z5610 u42 42) u106 106),Z922,Z922⟩,⟨Z2125,(R Z6755 u82 82),Z2125,Z2125⟩,⟨(R u63 Z3137 63),Z7596,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4162 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4526 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,(R (R Z5690 u42 42) u106 106),Z984,Z984⟩,⟨Z2248,(R Z6813 u108 108),Z2248,Z2248⟩,⟨Z3209,(R Z7650 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z256,(R (R Z4887 u42 42) u106 106),Z256,Z256⟩,⟨Z1375,(R (R Z5820 u42 42) u106 106),Z1375,Z1375⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7000 u70 70),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3372⟩,⟨⟨(R u15 Z524 15),(R Z5211 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6184 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u52 Z2671 52),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3617⟩,⟨⟨(R u15 Z735 15),(R (R Z5447 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1907,(R Z6612 u108 108),Z1907,Z1907⟩,⟨Z2992,(R (R Z7336 u40 40) u104 104),Z2992,Z2992⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4661 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1162 88),Z5729,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2342,Z6850,Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R Z7676 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z5104 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1405,(R (R Z5851 u42 42) u106 106),Z1405,Z1405⟩,⟨(R u113 Z2530 113),(R (R Z7038 u82 82) u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3455⟩,⟨⟨(R u76 Z605 76),(R Z5237 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1759 u106 106),Z6256,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2775 u22 22),(R Z7221 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3654⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5525 u42 42) u90 90) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1944,Z6672,Z1944,Z1944⟩,⟨(R u127 Z3051 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4772 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1274,Z5756,Z1274,Z1274⟩,⟨(R Z2369 u42 42),(R (R Z6884 u70 70) u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3269 63),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5143,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1469 u30 30),Z6028,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2550 49),(R Z7072 u85 85),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3510⟩,⟨⟨(R u79 Z646 79),(R Z5265 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1814,(R (R Z6423 u40 40) u104 104),Z1814,Z1814⟩,⟨(R u127 Z2849 127),(R (R Z7252 u82 82) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3704⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),Z6736,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3110,(R (R (R Z7470 u40 40) u85 85) u104 104),Z3110,Z3110⟩,Z3880⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4854,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1309 u30 30),Z5784,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2399 u106 106),(R Z6920 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3317,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5165 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6098 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 Z2652 52),(R (R Z7138 u40 40) u104 104),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3572⟩,⟨⟨(R Z696 u30 30),(R Z5288 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6536,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2946 113),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3749⟩,⟨⟨Z939,(R (R Z5625 u42 42) u106 106),Z939,Z939⟩,⟨(R Z2133 u106 106),(R (R Z6762 u82 82) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4214 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4554,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z991 u24 24),(R (R Z5710 u42 42) u106 106),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R (R Z2265 u12 12) u42 42),Z6819,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u94 Z3216 94),Z7656,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z268 u22 22),(R Z5061 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1388,(R (R Z5839 u42 42) u106 106),Z1388,Z1388⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z7009 u40 40) u70 70) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3392⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5223 u84 84) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6196 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),(R Z7187 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3632⟩,⟨⟨(R u79 Z743 79),Z5464,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,(R (R Z6632 u40 40) u104 104),Z1922,Z1922⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7341 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4678,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5735 u42 42) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2347,(R (R Z6856 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z7684,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5109 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1415 u12 12),Z5866,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u113 Z2537 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5246 u84 84),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,⟨(R Z2779 u22 22),(R Z7228 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3668⟩,⟨⟨(R u15 Z762 15),(R Z5539 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z6714 u70 70) u82 82),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3062 127),(R Z7397 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4780 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1286 u90 90),Z5763,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2378,(R (R Z6901 u70 70) u82 82),Z2378,Z2378⟩,⟨(R u63 Z3273 63),(R Z7757 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z406,Z5148,Z406,Z406⟩,⟨(R u94 Z1480 94),(R (R Z6042 u70 70) u85 85),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2594,Z7097,Z2594,Z2594⟩,Z3525⟩,⟨⟨(R u79 Z658 79),(R Z5269 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1820,(R Z6444 u118 118),Z1820,Z1820⟩,⟨(R u52 Z2860 52),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3721⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5573 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R (R Z6741 u40 40) u104 104),Z2083,Z2083⟩,⟨(R (R Z3121 u108 108) u116 116),Z7569,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,Z3885⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4858,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1341,Z5792,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6961 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z7813 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z459,(R (R Z5173 u42 42) u106 106),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6120,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 Z2656 52),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3579⟩,⟨⟨(R u94 Z707 94),(R (R (R Z5294 u42 42) u84 84) u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z6544 u40 40) u104 104),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2955 113),(R Z7294 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3760⟩,⟨⟨Z961,(R (R Z5636 u42 42) u106 106),Z961,Z961⟩,⟨Z2191,(R (R Z6772 u40 40) u104 104),Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4242 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26359 ok26359)
