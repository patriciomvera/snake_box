import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s35917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293523) (lf 909820588183650346) (lf 57349)) (node (lf 10805813393) (lf 1117009263874179096) (lf 10805813393) (lf 10805813393)) (node (lf 663621) (lf 882782499154460684) (lf 663621) (lf 663621)) (node (lf 16175194343) (lf 1044909887320424456) (lf 16175194343) (lf 16175194343))) (node (node (lf 79791760605869320014209028) (lf 1116999919636250640) (lf 7748515314347014651954) (lf 79791760605869320014209028)) (node (lf 15570641032) (lf 963875884648546344) (lf 15570641032) (lf 15570641032)) (node (lf 102158438020455122562727954) (lf 105014500917286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298276040563618513108) (lf 1044912086343614476) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907429036952849072140) (lf 1008919577168183374) (lf 7748569367438147846212) (lf 82209907429036952849072140)) (node (lf 135801968320663) (lf 1135007169977581622) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407790235) (lf 891817742196850748) (lf 138003407790235) (lf 138003407790235)) (node (lf 974959) (lf 891794094777892884) (lf 974959) (lf 974959))) (node (node (lf 10330320810210796666888) (lf 105562780532752) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1614019) (lf 8855401038958056620110) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 630578717038575624) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 114354578456612) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3162467) (lf 8560199070791429079082) (lf 1204363)) (node (lf 10773348921001831055364) (lf 7822203199355556839452) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967755) (lf 1098955282677751820) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991998988336) (lf 7748524298456525225992) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9597722763) (lf 107212853280796) (lf 936852081955274808) (lf 9597722763)) (node (lf 12617859212) (lf 8265096200508301541416) (lf 12617859212) (lf 12617859212)) (node (lf 1744981) (lf 936853737262678058) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8560172032700990390284) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1135024766928781398) (lf 8560235114981610897478) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 131954281152584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794653) (lf 1044942872669577284) (lf 794653) (lf 794653)) (node (lf 2105473) (lf 7748515297854340235284) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 8855364976076177129488) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768226848834) (lf 9150666047623862812768) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 666607515399782408) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 936857579513495588) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 134148203675696) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 1080949679992668188) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465169) (lf 936853735786283028) (lf 5436465169) (lf 5436465169)) (node (lf 7718199347) (lf 1044909887589253128) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 107214061240366) (lf 945870276460675128) (lf 10537246859)) (node (lf 62125695639569) (lf 105564793798702) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470319253) (lf 127550328922160) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056315) (lf 9002956940865608237068) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 1008885487810838544) (lf 1044949470007853136) (lf 7748434236364146507923)) (node (lf 173731159187514) (lf 1135024766727454806) (lf 173731159187514) (lf 173731159187514)) (node (lf 1843297) (lf 108858899685446) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 8560235087493820203028) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386137229) (lf 981870486713761816) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874311) (lf 765686709819359240) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915945) (lf 936823494652755976) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277117) (lf 1099005860212703268) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 936859778536783920) (lf 11208351879)) (node (lf 31339370061861) (lf 864786797241417768) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192721) (lf 105015977410596) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724918087124272316500) (lf 76969035464716) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706443) (lf 123158188548192) (lf 909830486070214716) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 8855446057362144362542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101255893) (lf 105015306715186) (lf 15101255893) (lf 15101255893)) (node (lf 8389615733) (lf 9002758786880050085908) (lf 8389615733) (lf 8389615733))) (node (node (lf 954848892909928580) (lf 7895963147455695224848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 981901273039798344) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 114356457824336) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 97859890708516) (lf 3440913) (lf 3440913))) (node (node (lf 1564833) (lf 927841584031383576) (lf 1564833) (lf 1564833)) (node (lf 120410416439435) (lf 1044909887320743944) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 74770549178376) (lf 16040943787) (lf 16040943787)) (node (lf 3424585) (lf 8560172046994641551398) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155655) (lf 3473751) (lf 909820588183715882) (lf 155655)) (node (lf 15100813457) (lf 1117015860944044056) (lf 15100813457) (lf 15100813457)) (node (lf 663565) (lf 909832137485139980) (lf 663565) (lf 663565)) (node (lf 16040943791) (lf 7305757404690416893960) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174032212100) (lf 12886237208) (lf 9002902918560800620594) (lf 79174032212100)) (node (lf 12550791339) (lf 1116998271979421736) (lf 12550791339) (lf 12550791339)) (node (lf 118211795902611) (lf 882796792805621798) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 846753699786588172) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697059469) (lf 1117005970372755534) (lf 8560235113882099269700) (lf 114908697059469)) (node (lf 1107989974220062870) (lf 9298167919530025418806) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1126021967331803290) (lf 103361341546556) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105591) (lf 1044916484390191124) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345582600) (lf 981890281547448336) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1613893) (lf 8265105231896812109908) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7231754255613330292744) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 134148203675684) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3178857) (lf 9002947950159027896362) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 864791194482688028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405532717255) (lf 747678908379611156) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 7674755336560062316552) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476787339) (lf 981891931620196380) (lf 936856480001851448) (lf 11476787339)) (node (lf 26941189349415) (lf 9298140890235679752232) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 105015306240048) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 8560181039900245147660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 1135026965952036954) (lf 1098987168515063878) (lf 5570207763)) (node (lf 103916399583387) (lf 981897981350068302) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389304349) (lf 122608700719172) (lf 8389304349) (lf 8389304349)) (node (lf 8658034801) (lf 7674737328758622568468) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378261) (lf 9150539902853831098384) (lf 1946378261) (lf 1946378261)) (node (lf 98531217821735768159698950) (lf 127556167467103) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 7453151213295266594824) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 945866977925742628) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 891820483057057840) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8855364982673246896156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 1044940126843371540) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 6567707499954620760076) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 1135014320159031342) (lf 1044950569250865208) (lf 10537246853)) (node (lf 1369155862660448272) (lf 981890283560714286) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 134704470204565) (lf 134148203995184) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599027) (lf 81367081975828) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182728842672787832836) (lf 864776900026007568) (lf 9003056058540317540434) (lf 10182728842672787832836)) (node (lf 106115557187741) (lf 1117015865776078944) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564843680) (lf 945866985240674378) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3219847) (lf 9003056024455457079316) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228684) (lf 819747494782369816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 44535120437257) (lf 801715506838388744) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803241) (lf 747672308155727880) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178821) (lf 882796790993518630) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 1098989367538040880) (lf 13356032135)) (node (lf 57728185999397) (lf 9150368779262130241576) (lf 57728185999397) (lf 57728185999397)) (node (lf 132505178595473) (lf 108858027065380) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712114419) (lf 909804095509135372) (lf 16712114419) (lf 16712114419))) (node (node (lf 7600842263877932630150) (lf 136352529645688) (lf 9002947960054632546364) (lf 7600842263877932630150)) (node (lf 16443220117) (lf 864793395250806838) (lf 16443220117) (lf 16443220117)) (node (lf 15034138836) (lf 107758515421240) (lf 15034138836) (lf 15034138836)) (node (lf 68727329366077) (lf 765693307761541140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 9297915697060171284496) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 1080981565829988424) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1044950575089516626) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 111055640854564) (lf 3227925) (lf 3227925))) (node (node (lf 1826971) (lf 119859653066776) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 1098983321566609416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1126030764498567338) (lf 936823494652854280) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3244363) (lf 7748542329347709157414) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 7453367404769078444074) (lf 1138821)) (node (lf 319523) (lf 7822176177757792567324) (lf 319523) (lf 319523)) (node (lf 7315431437) (lf 945860934504169484) (lf 7315431437) (lf 7315431437)) (node (lf 8855513644349823500462) (lf 7453367386077380771848) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 92368641532036) (lf 117658683621400) (lf 936846586276347954) (lf 92368641532036)) (node (lf 15772115115) (lf 1008898681950765096) (lf 15772115115) (lf 15772115115)) (node (lf 120410953375891) (lf 1044926379995160614) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 936825693676175372) (lf 16712130775) (lf 16712130775))) (node (node (lf 114909770817677) (lf 1008922877850550356) (lf 9003056050843736145988) (lf 114909770817677)) (node (lf 66524279021593) (lf 1080969476168351802) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510305309) (lf 909834883244310596) (lf 6510305309) (lf 6510305309)) (node (lf 2056439) (lf 7305757411287486660628) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 1135012668878323728) (lf 3959644179) (lf 3959644179)) (node (lf 125358554259650) (lf 8265123247394833252438) (lf 125358554259650) (lf 125358554259650)) (node (lf 134155989721284) (lf 7748263089678137262088) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227941) (lf 103361341259812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 103358120001584) (lf 1409359877)) (node (lf 100617059377319) (lf 981890282352754716) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 105013293023252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663492304) (lf 9002920909869565952008) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13624500363) (lf 1080971123422527516) (lf 1098986069003108408) (lf 13624500363)) (node (lf 855780147877691534) (lf 9150666016837537234984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704818709) (lf 107764957872176) (lf 5704818709) (lf 5704818709)) (node (lf 136905775554793) (lf 909804097791148044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10403094675) (lf 1117024662070427760) (lf 8560235117180634153034) (lf 10403094675)) (node (lf 138001260044443) (lf 1135020368680943694) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 909835982755938374) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 7674755343157132083220) (lf 17249050865) (lf 17249050865))) (node (node (lf 4093878293) (lf 9298140877041540218896) (lf 4093878293) (lf 4093878293)) (node (lf 1035945575865442498) (lf 666607515869544456) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642313) (lf 666607518889443336) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506487) (lf 945870276460675108) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1044942872669356080) (lf 1105927)) (node (lf 22542605918217) (lf 9298113862040845713436) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965257) (lf 1098983322371915796) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 7305577262904345001996) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 981891933365026870) (lf 1099005860212703288) (lf 3154255887)) (node (lf 12550856883) (lf 1135012670891589678) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248573974) (lf 882803389875388466) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 936830091722522644) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046451145187332) (lf 9297861653864642740240) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581245) (lf 1135043458425127032) (lf 1581245) (lf 1581245)) (node (lf 942183) (lf 111057922941002) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 882796790993436708) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 1008898681950502936) (lf 270351) (lf 270351)) (node (lf 12101532530700077023240) (lf 882810539452432392) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1117024664621465768) (lf 7674593206973476683784) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3342661) (lf 9002812839971183280166) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666230281) (lf 107215269789712) (lf 1098992666072973360) (lf 22541666230281)) (node (lf 57727649128457) (lf 8264961092519480180776) (lf 57727649128457) (lf 57727649128457)) (node (lf 131955422773392) (lf 115461539381284) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028069) (lf 76973061996556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361898505) (lf 119859854393416) (lf 7453376426261984362564) (lf 44531361898505)) (node (lf 134153036513428) (lf 963875885588070454) (lf 134153036513428) (lf 134153036513428)) (node (lf 1794139) (lf 114355585286200) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 882786895388868628) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642887) (lf 8264925050528321617936) (lf 14429642887) (lf 14429642887)) (node (lf 106115624304800) (lf 1080987063388209224) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990819) (lf 1098993770618060882) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 7248150564) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627507527822) (lf 138551351017496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315529803) (lf 105012755988492) (lf 7315529803) (lf 7315529803)) (node (lf 13429788193594314408036) (lf 1098953083654111240) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457359) (lf 8560226090190170095654) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 7453376411968333201450) (lf 1138823)) (node (lf 1400995) (lf 9150341751067296202780) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 105012756578316) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695729) (lf 882780301003620360) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885804043) (lf 136352529055768) (lf 9003056040948131495986) (lf 2885804043)) (node (lf 12684976269) (lf 7822347321140702724136) (lf 12684976269) (lf 12684976269)) (node (lf 8043744303020015894674) (lf 860290894329774122) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 1098955282677432332) (lf 16577781975) (lf 16577781975))) (node (node (lf 936828446616682632) (lf 1008923975214694486) (lf 7748569368537659473990) (lf 936828446616682632)) (node (lf 1405189058262794264) (lf 113262583201864) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389353501) (lf 936856481008582724) (lf 8389353501) (lf 8389353501)) (node (lf 2023615) (lf 846758101054357524) (lf 2023615) (lf 2023615))) (node (node (lf 14698127515) (lf 1080943082922901520) (lf 14698127515) (lf 14698127515)) (node (lf 1026937276495052932) (lf 9150593986731289870426) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 666607514057605128) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 945863679390810148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 114354578456624) (lf 2483134469)) (node (lf 127005875314855) (lf 1135012669683630108) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 891817739512496148) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 9002947931467330224136) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946296333) (lf 1008898686447255592) (lf 1098987168514752568) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 7822239238048180518958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416787) (lf 114354578513968) (lf 16443416787) (lf 16443416787)) (node (lf 17249018101) (lf 936825695555420172) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161207443) (lf 702640708586242064) (lf 1098989367538319434) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 1135023667215827028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 945864779774967878) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 7748569341049868779540) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 9298239956233342550032) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486466157489704943750) (lf 74773166325768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807456308923179341512744) (lf 74770549080072) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391803) (lf 1044950569250865188) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 936857579513495600) (lf 9597689991)) (node (lf 57727649128487) (lf 9298140883638609985564) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583965201) (lf 105015306240036) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 8559955859918876213260) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 113262785462350) (lf 7674728343549600366652) (lf 9731956871)) (node (lf 16308986035) (lf 8265069182209072152622) (lf 16308986035) (lf 16308986035)) (node (lf 16577650887) (lf 936846585403932722) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 1098959680723779604) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 864783497095872528) (lf 10537312389) (lf 10537312389)) (node (lf 16980123837) (lf 1008919572671742024) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 945870283775557712) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 91266713174052) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 105564793585688) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7181393995) (lf 936823494652977160) (lf 7181393995) (lf 7181393995)) (node (lf 7315742763) (lf 7305676339897124077576) (lf 7315742763) (lf 7315742763)) (node (lf 3260743) (lf 1044926379994841126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79790579942186610048679940) (lf 981891930814890000) (lf 134148204101680) (lf 79790579942186610048679940)) (node (lf 15570641062) (lf 8043618178033072422952) (lf 15570641062) (lf 15570641062)) (node (lf 1728595) (lf 12818677796) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 76969572433932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26940249612297) (lf 136352529055816) (lf 9002902928456405270596) (lf 26940249612297)) (node (lf 93696104730989123407855638) (lf 1116998272918945846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 12818677816) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754468946108) (lf 1098959680723877908) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 31337759301641) (lf 864791193677381648) (lf 31337759301641) (lf 31337759301641)) (node (lf 565315) (lf 1135043453861691464) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1099005860212703327) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 103358120001572) (lf 3522841) (lf 3522841))) (node (node (lf 6509830173) (lf 136347495497752) (lf 6509830173) (lf 6509830173)) (node (lf 5033730061) (lf 860285394758287372) (lf 5033730061) (lf 5033730061)) (node (lf 7449960527) (lf 846751500763332616) (lf 7449960527) (lf 7449960527)) (node (lf 3162451) (lf 9002956955159259398182) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90117) (lf 3342675) (lf 7453286339975785627690) (lf 90117)) (node (lf 12953329821) (lf 1135023662652096536) (lf 12953329821) (lf 12953329821)) (node (lf 7315529797) (lf 1004410478438940684) (lf 7315529797) (lf 7315529797)) (node (lf 16175194319) (lf 74774038904840) (lf 16175194319) (lf 16175194319))) (node (node (lf 92918464454791) (lf 1135014318145765392) (lf 882803390747803698) (lf 92918464454791)) (node (lf 1400875) (lf 981890283158061096) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 860285396503117862) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 76973062094860) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072136) (lf 1008919579315667022) (lf 8560226106682844512324) (lf 82209907429036952849072136)) (node (lf 855784546461073558) (lf 8265069186607118663734) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1126021967331868874) (lf 945860937725395004) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 974943) (lf 909808493555810324) (lf 974943) (lf 974943))) (node (node (lf 10330428900450345598996) (lf 927847086018904080) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630403) (lf 8265123242996786741326) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 6124949611188743929864) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 115454224302116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3260771) (lf 909820590465564714) (lf 1335435)) (node (lf 10773348921001831055364) (lf 8264925057125391384604) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300559) (lf 105013292859412) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991730552880) (lf 8560181037701221892104) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403029131) (lf 927848736091652124) (lf 1044938474622779448) (lf 10403029131)) (node (lf 12617859212) (lf 9298113868637915480104) (lf 12617859212) (lf 12617859212)) (node (lf 5704933445) (lf 945860936517435434) (lf 5704933445) (lf 5704933445)) (node (lf 66528440393833) (lf 882782500026875916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675923) (lf 1008926176385433690) (lf 945864780647383110) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 136352327729224) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402653) (lf 107759387836479) (lf 8389402653) (lf 8389402653)) (node (lf 8658067577) (lf 8560172037099036901396) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 7896161305839299887120) (lf 14698373275) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 9298240000213807661152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 6936642379230459625480) (lf 16040911047) (lf 16040911047)) (node (lf 3211569) (lf 1044943972181000228) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 936852081955274800) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 1116978477548503068) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750412361) (lf 936830092729516052) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 9003056017858387312648) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 927848737299611694) (lf 1044949469739221048) (lf 86321394720901)) (node (lf 1369121227842846736) (lf 927847088032170030) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16443416773) (lf 12818677808) (lf 16443416773) (lf 16443416773)) (node (lf 8389615707) (lf 1044912086612508684) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 1134986279256260624) (lf 9003056057440805912656) (lf 1220629)) (node (lf 173731159187484) (lf 1008926176184107098) (lf 173731159187484) (lf 173731159187484)) (node (lf 12987084341976450596896) (lf 1098987173548294214) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9482761497348356702400) (lf 945837292856688660) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6936696433977169445004) (lf 1008892084880637976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120453641) (lf 105012487651336) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803301) (lf 1044909887320260616) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326269) (lf 134148204101668) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 945866977925742640) (lf 13355835527)) (node (lf 26940786647049) (lf 7600842277067709333544) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553901350691461298454544) (lf 107764957872164) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13724936101522781798484) (lf 76969572335628) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222791) (lf 123158390112352) (lf 7748569363040101335100) (lf 11745222791)) (node (lf 12685041813) (lf 9298167915131978907694) (lf 12685041813) (lf 12685041813)) (node (lf 16711868629) (lf 1098983324385181746) (lf 16711868629) (lf 16711868629)) (node (lf 8389615677) (lf 765693304271880212) (lf 8389615677) (lf 8389615677))) (node (node (lf 1237015) (lf 8264898028930557345808) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 1008922871206674504) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 122609506025552) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 3758489636) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 105565598990360) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 74774038962184) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 882780298319101960) (lf 16846250187) (lf 16846250187)) (node (lf 3457353) (lf 882796793678037030) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 936842186350592042) (lf 155659)) (node (lf 15101075617) (lf 1135030259721961496) (lf 15101075617) (lf 15101075617)) (node (lf 7315529741) (lf 1004413776973873164) (lf 7315529741) (lf 7315529741)) (node (lf 16040911055) (lf 7674692286165279014920) (lf 16040911055) (lf 16040911055))) (node (node (lf 756683911430455428) (lf 13087801368) (lf 909824988512075826) (lf 756683911430455428)) (node (lf 11745452171) (lf 1135012670488936488) (lf 11745452171) (lf 11745452171)) (node (lf 133605361361107) (lf 891817740720455718) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 882782497342423052) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697059465) (lf 1135020368882270286) (lf 945863681135755332) (lf 114908697059465)) (node (lf 31339772715033) (lf 105565599105082) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 891820491177246788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 81371108671508) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 1008911879311720464) (lf 1269787) (lf 1269787)) (node (lf 5704851525) (lf 8265123246295321624660) (lf 5704851525) (lf 5704851525)) (node (lf 16443580645) (lf 7305541231908302716936) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 882808885621522468) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 1098971775352274986) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 819740898920677404) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 113813078204559) (lf 860280997248581652) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507124957392) (lf 7748542312855034740744) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13624270987) (lf 1008895937198424092) (lf 945863679390810168) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 8855446054063609479208) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 12818251824) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515496) (lf 7674755338759085572108) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570256915) (lf 1080987066810892384) (lf 7748569370736682729546) (lf 5570256915)) (node (lf 138001394393259) (lf 1008919579114340430) (lf 138001394393259) (lf 138001394393259)) (node (lf 1024029) (lf 1098986074036666436) (lf 1024029) (lf 1024029)) (node (lf 8658034785) (lf 8560181044298291658772) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830101) (lf 9298113855443775946768) (lf 2214830101) (lf 2214830101)) (node (lf 127008023109831) (lf 134153237332063) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 7674512142180183867400) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 1044946171204288548) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221601413) (lf 3309941) (lf 909834881834975280) (lf 13221601413)) (node (lf 1384489) (lf 8043735265026314502172) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 1044916484390510612) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 666609714423037964) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 105565331415094) (lf 115455969345592) (lf 702640716170477700)) (node (lf 1466419) (lf 1008911881324986414) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 105015306289202) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599019) (lf 846758097832935444) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046451145187346) (lf 702640711539064848) (lf 1098993765584830546) (lf 10182981046451145187346)) (node (lf 1548475) (lf 1135030264285593696) (lf 1548475) (lf 1548475)) (node (lf 843877) (lf 945866978798223434) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 1098959680724369428) (lf 3260675) (lf 3260675))) (node (node (lf 846763051944411276) (lf 105564390883352) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259970569) (lf 105012487716872) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465828) (lf 747672308692598792) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195205) (lf 936839987327270950) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 945870276460675120) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 864791195287994408) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353681) (lf 111063492804644) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104664576213) (lf 936825693676011532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 138551552901244) (lf 945859283089244220) (lf 1187857)) (node (lf 12617924756) (lf 105565330669622) (lf 12617924756) (lf 12617924756)) (node (lf 16644751572) (lf 108864469516344) (lf 16644751572) (lf 16644751572)) (node (lf 8389566525) (lf 9002776801278559600660) (lf 8389566525) (lf 8389566525))) (node (node (lf 12282159251) (lf 6715398548333900709904) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 1008926169741606984) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1044950569250971730) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 114354578391076) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 123158187999256) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1098953083654496264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 945830694041813000) (lf 7584194667) (lf 7584194667)) (node (lf 3375437) (lf 8560199068592405823526) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 7674728333653995716650) (lf 1204357)) (node (lf 352291) (lf 8043537106642709839900) (lf 352291) (lf 352291)) (node (lf 892941) (lf 945832893937762316) (lf 892941) (lf 892941)) (node (lf 1974385) (lf 7674728314962298044424) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 117660831105048) (lf 9002947954557074407474) (lf 1138699)) (node (lf 15771984011) (lf 1080956277062434856) (lf 15771984011) (lf 15771984011)) (node (lf 133605092909203) (lf 105014501408806) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 945832893065134092) (lf 16712130743) (lf 16712130743))) (node (node (lf 114909770817673) (lf 1117009268907638868) (lf 1098986069003436100) (lf 114909770817673)) (node (lf 1405154423445192728) (lf 1116998273187381306) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 745557) (lf 1004413780731969604) (lf 745557) (lf 745557)) (node (lf 2056431) (lf 7453331363877431509012) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 927820693310603280) (lf 10537361555) (lf 10537361555)) (node (lf 116561454579844) (lf 8855419057754612645974) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 891820483057057828) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 107756703383600) (lf 2483101701)) (node (lf 96218610196615) (lf 1008911880117026844) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 860290892853379092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 7748569334452799012872) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 1116999920441557020) (lf 936857579513495608) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 9298239969427482083368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852433429) (lf 107758515421232) (lf 7852433429) (lf 7852433429)) (node (lf 16712130805) (lf 9002920912068589207564) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013707411) (lf 1135039058432458864) (lf 945866979670638666) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 981901279884951636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 936857586962661446) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 8560199058696801173524) (lf 17249050849) (lf 17249050849))) (node (node (lf 85835946946058649289785356) (lf 8855446040869469945872) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 860268901815189512) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129453998121) (lf 9002677715489687502856) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522871) (lf 1044949469739221028) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 107759387836464) (lf 2617319431)) (node (lf 57727112241189) (lf 8265105201110486532124) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416017) (lf 105014500835364) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 7453151215494289850380) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 981891933633462330) (lf 134148204101688) (lf 5301739535)) (node (lf 12282388627) (lf 927837185985019950) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 891817741525762098) (lf 14430134471) (lf 14430134471)) (node (lf 16846315707) (lf 945837291111481364) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 6420223621556246741008) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 954876376337989704) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 122609103372362) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 909818389160312868) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 1080956277062172696) (lf 778273) (lf 778273)) (node (lf 12101532530700077006856) (lf 882780300131205128) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1117024664621449384) (lf 8560036922513145774088) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162439) (lf 882796790993584166) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852274697) (lf 107212047974416) (lf 115455969345584) (lf 40133852274697)) (node (lf 57728185999369) (lf 8855256902879259574312) (lf 57728185999369) (lf 57728185999369)) (node (lf 1080987069898670224) (lf 115455096930340) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980582645) (lf 1098955282677268492) (lf 16980582645) (lf 16980582645))) (node (node (lf 26939175837705) (lf 123156241842248) (lf 7674737355146901635140) (lf 26939175837705)) (node (lf 16376103060) (lf 981890284097585206) (lf 16376103060) (lf 16376103060)) (node (lf 6107586635) (lf 115461539381304) (lf 6107586635) (lf 6107586635)) (node (lf 140754468946164) (lf 936830091722620948) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429905047) (lf 8855220860888101011472) (lf 14429905047) (lf 14429905047)) (node (lf 140750441922748) (lf 1117015860944044104) (lf 140750441922748) (lf 140750441922748)) (node (lf 8929278100447367282850) (lf 127556167499880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 134148203610148) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 113254932742168) (lf 1318945) (lf 1318945)) (node (lf 5436432397) (lf 76972189581324) (lf 5436432397) (lf 5436432397)) (node (lf 1957999) (lf 7231925392399170682888) (lf 1957999) (lf 1957999)) (node (lf 3490127) (lf 936839989206581286) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 8560181056392919564330) (lf 1204359)) (node (lf 1466531) (lf 9297915703657241051164) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 76973062479884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 9002893888271801679880) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2885902347) (lf 138551552344088) (lf 1098976173398786098) (lf 2885902347)) (node (lf 12617859212) (lf 8265069178910537269288) (lf 12617859212) (lf 12617859212)) (node (lf 8929188018558074372242) (lf 882810541734133802) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155233932) (lf 1008923977362178134) (lf 8560226107782356140102) (lf 936836693155233932)) (node (lf 1531963) (lf 116561118134344) (lf 1531963) (lf 1531963)) (node (lf 794709) (lf 945863686705791044) (lf 794709) (lf 794709)) (node (lf 1958111) (lf 7305793440084505690132) (lf 1958111) (lf 1958111))) (node (node (lf 12550627475) (lf 1134986279256653840) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 9298167939321234718810) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 6272559592575707807752) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 1044942872669356068) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 115454224302128) (lf 4630618117)) (node (lf 100617059360903) (lf 927827290380369948) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465225) (lf 891794096455729172) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 8560235080896750436360) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 878304193596047406) (lf 936859778536783928) (lf 9887580933094851559428)) (node (lf 26941189333009) (lf 8855256906177794457646) (lf 26941189333009) (lf 26941189333009)) (node (lf 14295916693) (lf 114362027737136) (lf 14295916693) (lf 14295916693)) (node (lf 16712114409) (lf 9002947933666353479692) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013756563) (lf 105562780139536) (lf 8560235120479169036368) (lf 12013756563)) (node (lf 1548349) (lf 981902379396579414) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 1044943978019749958) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 8560226080294565445652) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 756690501989793816) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453701) (lf 860278797419986952) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 882780298319003656) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 115455969345572) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 1044943972181000240) (lf 10134560903)) (node (lf 31338833174537) (lf 8855446047466539712540) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192777) (lf 97862910623780) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676557187077582389332) (lf 666609717912698892) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745239183) (lf 116561320345684) (lf 882808888305942588) (lf 11745239183)) (node (lf 16308920467) (lf 8855364992568851546158) (lf 16308920467) (lf 16308920467)) (node (lf 14430036119) (lf 945860937054306354) (lf 14430036119) (lf 14430036119)) (node (lf 9298289549712696230074) (lf 7231871355800711905300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117108525670533) (lf 756683907067609104) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548445) (lf 1080977167783411784) (lf 1548445) (lf 1548445)) (node (lf 1990885) (lf 945870277333106768) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 909820588183601188) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 1080959575597105176) (lf 1319067) (lf 1319067)) (node (lf 6107521035) (lf 945860934235734024) (lf 6107521035) (lf 6107521035)) (node (lf 8255266891) (lf 7453250292487068925960) (lf 8255266891) (lf 8255266891)) (node (lf 3293511) (lf 91266713321510) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605864921497911300) (lf 1008895936393117712) (lf 882803388063350834) (lf 79791760605864921497911300)) (node (lf 127554691580040) (lf 105564391145512) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222141603906) (lf 7248535588) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549861) (lf 882782497342357516) (lf 16980549861) (lf 16980549861))) (node (node (lf 44533509398537) (lf 138551552344136) (lf 7674755369545411149892) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 1135012671428460598) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 7248535608) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105000128700) (lf 7231925398996240449556) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 18143619751945) (lf 7822239221555506102288) (lf 18143619751945) (lf 18143619751945)) (node (lf 581699) (lf 8265096221399022469198) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 134153237332076) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 107756703383588) (lf 3375389) (lf 3375389))) (node (node (lf 2214797329) (lf 138546787188760) (lf 2214797329) (lf 2214797329)) (node (lf 893003) (lf 105012756152332) (lf 893003) (lf 893003)) (node (lf 7449927727) (lf 882780298319167496) (lf 7449927727) (lf 7449927727)) (node (lf 3195219) (lf 1044926380263669798) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 9002812842170206535722) (lf 155653)) (node (lf 15100813469) (lf 1008926169741606936) (lf 15100813469) (lf 15100813469)) (node (lf 5436383245) (lf 891817738975625228) (lf 5436383245) (lf 5436383245)) (node (lf 16175194287) (lf 1098953083654176776) (lf 16175194287) (lf 16175194287))) (node (node (lf 92918464454789) (lf 107212852920344) (lf 9002893911361545863218) (lf 92918464454789)) (node (lf 10994736874783047434250) (lf 1008911880922333224) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953392339) (lf 105014500982822) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147495) (lf 7674647252368028483596) (lf 8121147495) (lf 8121147495))) (node (node (lf 82209907429036952849055752) (lf 1080977171206242382) (lf 936856481880997956) (lf 82209907429036952849055752)) (node (lf 1107989974220161190) (lf 8265123229802647207990) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999919527894007962) (lf 1044940129527726140) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 115457138689183988937637950) (lf 936830091722686484) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428896601853558792) (lf 954868683783176208) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663171) (lf 8855446074954330406990) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 630578717843881992) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 127550328602660) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3309923) (lf 9002920928561263624234) (lf 1597579)) (node (lf 1315106069256880132) (lf 8855220867485170778140) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405666967751) (lf 81370236092436) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192074449) (lf 891787500258377736) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476770955) (lf 954870333855924252) (lf 891820483057057848) (lf 11476770955)) (node (lf 1540236) (lf 8265105207707556298792) (lf 1540236) (lf 1540236)) (node (lf 7852433491) (lf 105014769844266) (lf 7852433491) (lf 7852433491)) (node (lf 66528440393785) (lf 9002893890470824935436) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1812111379) (lf 1080983770423492698) (lf 1044943972449714246) (lf 1812111379)) (node (lf 103916399648939) (lf 138551351017544) (lf 103916399648939) (lf 103916399648939)) (node (lf 1024085) (lf 107764958199876) (lf 1024085) (lf 1024085)) (node (lf 8658067569) (lf 882786898073387028) (lf 8658067569) (lf 8658067569))) (node (node (lf 8043618171440365453450) (lf 8265096187314162008080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 9298276029010826690656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 7231790284410349322248) (lf 16040911015) (lf 16040911015)) (node (lf 3244337) (lf 108858899480612) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3195253) (lf 1044938474622779440) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1134992876326420508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434569) (lf 945860935041040404) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846332147) (lf 1098953083654602760) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940485) (lf 1080971124630487086) (lf 114356457701432) (lf 9731940485)) (node (lf 1369155862660497448) (lf 954868685796442158) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14295802005) (lf 7248535600) (lf 14295802005) (lf 14295802005)) (node (lf 8389615675) (lf 9003056020057410568204) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 6198808649475800924176) (lf 1098992666073202768) (lf 46730922074131)) (node (lf 12953559227) (lf 1135026965750710362) (lf 12953559227) (lf 12953559227)) (node (lf 17248821457) (lf 1098987168514957382) (lf 17248821457) (lf 17248821457)) (node (lf 3162371) (lf 9002956945263654748180) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 1116978477548142616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259986953) (lf 74773166424072) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 74774038741000) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 7453250308979743342630) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 1044946171204288560) (lf 11208417415)) (node (lf 57727649128485) (lf 8264925063722461151272) (lf 57727649128485) (lf 57727649128485)) (node (lf 132506252353743) (lf 107758515421220) (lf 132506252353743) (lf 132506252353743)) (node (lf 13724936103172250566740) (lf 882782497342259212) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892706439) (lf 131954483134576) (lf 8560226102284798001212) (lf 13892706439)) (node (lf 16443220147) (lf 9150666020136072118318) (lf 16443220147) (lf 16443220147)) (node (lf 16711950551) (lf 105015977410616) (lf 16711950551) (lf 16711950551)) (node (lf 8658067517) (lf 7231889370199221420052) (lf 8658067517) (lf 8658067517))) (node (node (lf 3691192343) (lf 8855193839290336739344) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 981902372551442504) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1098992671106433104) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 107756703318052) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 12885491736) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 105012488142856) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 891787497708060680) (lf 16846250155) (lf 16846250155)) (node (lf 3490121) (lf 9002893904764476096550) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 93465736577066) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 864783497901178908) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 892997) (lf 936853735249412108) (lf 892997) (lf 892997)) (node (lf 16040911023) (lf 846751503984590856) (lf 16040911023) (lf 16040911023))) (node (node (lf 92368171745412) (lf 13086818328) (lf 9002920932959310135346) (lf 92368171745412)) (node (lf 15772016811) (lf 927833887450136616) (lf 15772016811) (lf 15772016811)) (node (lf 120410819158163) (lf 945860936248999974) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130803) (lf 891789696731381772) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520417976457) (lf 981901280086278228) (lf 9002956971651933814852) (lf 88520417976457)) (node (lf 66524279136297) (lf 954868686601748538) (lf 66524279136297) (lf 66524279136297)) (node (lf 794715) (lf 891820484734795844) (lf 794715) (lf 794715)) (node (lf 2105567) (lf 1098959680723943444) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 1080969473349779472) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 8855446078252865290324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 7453115184498247565320) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 909830483788398628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3309929) (lf 936846584397054000) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 105563585839132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717199) (lf 105013292957716) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541456) (lf 8560199052099731406856) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11476885643) (lf 1008913529384468508) (lf 1044942872669356088) (lf 11476885643)) (node (lf 96218744414351) (lf 9150593959243499175976) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 105015977410608) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 7748542315054057996300) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570453523) (lf 1135030262339436640) (lf 936859780415881290) (lf 5570453523)) (node (lf 102816351084699) (lf 1080977173152399438) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438240485404) (lf 1098986069003329604) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 8657969249) (lf 891794097328144404) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537050976269) (lf 8265105194513416765456) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 860264503768612872) (lf 118211393151111) (lf 118211393151111)) (node (lf 9076870068535266164902) (lf 7748299118475156291592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 111057922768932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3342709) (lf 936856480001851440) (lf 13221666949)) (node (lf 26940786663461) (lf 8265096193911231774748) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434513) (lf 105013293449236) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 6936642381429482881036) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 107215270101046) (lf 1098993765584617528) (lf 1171471)) (node (lf 63225878437907) (lf 1080969475363045422) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761367) (lf 860290894866645042) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 882786895388770324) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981044251920580612) (lf 7822122127965194256400) (lf 1099005860212736104) (lf 10182981044251920580612)) (node (lf 12685107357) (lf 1117024661869101168) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 1044946171204460618) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 91262686642212) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413179532) (lf 92363808899096) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 57729796874249) (lf 74773166489608) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461608) (lf 7231871349203642138632) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260741) (lf 1044926379994775590) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 878287698908119056) (lf 1044949469739221040) (lf 1122313)) (node (lf 31339370061833) (lf 819747495990444072) (lf 31339370061833) (lf 31339370061833)) (node (lf 131956429430990) (lf 111057050353700) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980549875) (lf 945832893064970252) (lf 16980549875) (lf 16980549875))) (node (node (lf 26939175854093) (lf 116559171977288) (lf 1044938474891575356) (lf 26939175854093)) (node (lf 16376103090) (lf 927847088569040950) (lf 16376103090) (lf 16376103090)) (node (lf 16644833494) (lf 108858027065400) (lf 16644833494) (lf 16644833494)) (node (lf 8389500989) (lf 81367618945044) (lf 8389500989) (lf 8389500989))) (node (node (lf 14429642899) (lf 864786795630805008) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 1117012562409111624) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 115461539594322) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 115454224236580) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 131954281152536) (lf 1564823) (lf 1564823)) (node (lf 5436432453) (lf 860268902083624972) (lf 5436432453) (lf 5436432453)) (node (lf 8389533805) (lf 1044909887320358920) (lf 8389533805) (lf 8389533805)) (node (lf 3359055) (lf 909818391442309158) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8560172049193664806954) (lf 1335429)) (node (lf 417827) (lf 8264898035527627112476) (lf 417827) (lf 417827)) (node (lf 12249124497688330010636) (lf 1044940126306500620) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 62129856946281) (lf 7748515291257270468616) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885787659) (lf 119859854393368) (lf 945853785531105330) (lf 2885787659)) (node (lf 102816082649227) (lf 1116985074618269736) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 91266713640998) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880279) (lf 1044912086343680012) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 1135023667417153620) (lf 7674755370644922777670) (lf 720655664502898824)) (node (lf 1405189058262908968) (lf 1135012671696896058) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1024091) (lf 936856480001851455) (lf 1024091) (lf 1024091)) (node (lf 2056383) (lf 7674692292762348781588) (lf 2056383) (lf 2056383))) (node (node (lf 10537361547) (lf 954842291477479440) (lf 10537361547) (lf 10537361547)) (node (lf 125357547602052) (lf 9298167937122211463254) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274567) (lf 630578721870413832) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 909834881834975268) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 108856349229104) (lf 4630585349)) (node (lf 127005338443943) (lf 1080969474155085852) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 882810540257738772) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986913395) (lf 8560226073697495678984) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 1044943972181000248) (lf 1155085)) (node (lf 1071961176664260750) (lf 9298275998224501112872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 108864469516336) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130793) (lf 7748569336651822268428) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161191059) (lf 1135039060579942512) (lf 1044946171472969802) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1080980471687282772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 936857580520210502) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 909808495837659156) (lf 17249050817) (lf 17249050817))) (node (node (lf 86322065875085) (lf 9298167898639304491024) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 666607518017028104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500509225) (lf 747672307484622856) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277113) (lf 114356457701412) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 1098986069003108400) (lf 4764803079)) (node (lf 31339370061863) (lf 8265123215508996046876) (lf 31339370061863) (lf 31339370061863)) (node (lf 7584096337) (lf 105014769303588) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 7674512144379207122956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 12886237256) (lf 7305793462074738245692) (lf 5301985295)) (node (lf 16308953267) (lf 1008901980485648430) (lf 16308953267) (lf 16308953267)) (node (lf 16577650899) (lf 909832140035276850) (lf 16577650899) (lf 16577650899)) (node (lf 16846250203) (lf 1044916484390027284) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670547) (lf 6715371526736136437776) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980123837) (lf 963883575726948424) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1098989372571549770) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 936839987327189028) (lf 3260681) (lf 3260681))) (node (node (lf 188431) (lf 1134999473395925016) (lf 188431) (lf 188431)) (node (lf 6107553867) (lf 891817738707189768) (lf 6107553867) (lf 6107553867)) (node (lf 1925227) (lf 747672312182259720) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 891803990382542886) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134926016521) (lf 927831143100301328) (lf 1098993765584617520) (lf 40134926016521)) (node (lf 128104447402121) (lf 9150404808059149271080) (lf 128104447402121) (lf 128104447402121)) (node (lf 1080987069898670224) (lf 127556167467044) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712114405) (lf 8560036924712169029644) (lf 16712114405) (lf 16712114405))) (node (node (lf 44531361882121) (lf 131952334995528) (lf 8560181070686570725444) (lf 44531361882121)) (node (lf 1499191) (lf 1008911881861857334) (lf 1499191) (lf 1499191)) (node (lf 8255135819) (lf 127556167467064) (lf 8255135819) (lf 8255135819)) (node (lf 1153060609606975676) (lf 945837291111579668) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 963870385950048390) (lf 9150368766067990708240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231151776) (lf 1135030259721961544) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 127550597431391) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 882803388063301668) (lf 3473689) (lf 3473689))) (node (node (lf 2214830105) (lf 123151745351704) (lf 2214830105) (lf 2214830105)) (node (lf 614469) (lf 860280996711710732) (lf 614469) (lf 614469)) (node (lf 7584211023) (lf 801715507710803976) (lf 7584211023) (lf 7584211023)) (node (lf 3539279) (lf 9002947947960004640806) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 7674755355251759988778) (lf 1335431)) (node (lf 1315073083908046852) (lf 864786796436111388) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100949364644900102929432590) (lf 122604942622732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 7453376393276635529224) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5033385995) (lf 105564056289308) (lf 882808885621522488) (lf 5033385995)) (node (lf 1540266) (lf 8855364989270316662824) (lf 1540266) (lf 1540266)) (node (lf 8929206032956583854226) (lf 882798991828877354) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 7453367388276404027404) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155233928) (lf 1080981571400237142) (lf 936857581392625734) (lf 936836693155233928)) (node (lf 33539064487979) (lf 119859653066824) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510256157) (lf 945863680263340100) (lf 6510256157) (lf 6510256157)) (node (lf 1958079) (lf 7453367392674450538516) (lf 1958079) (lf 1958079))) (node (node (lf 14698111123) (lf 7896134284241535614992) (lf 14698111123) (lf 14698111123)) (node (lf 47834058006599) (lf 9150666044325327929434) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 666607514862911496) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 107759387836452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 127550328602672) (lf 2483200005)) (node (lf 127005875364007) (lf 981870486714122268) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223439) (lf 909832138022010900) (lf 6510223439) (lf 6510223439)) (node (lf 7986896947) (lf 945830695786921992) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321394720907) (lf 105564794544174) (lf 111057922768952) (lf 86321394720907)) (node (lf 62125695688745) (lf 864793394713935918) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470319301) (lf 115461539381296) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249018089) (lf 8560235083095773691916) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161240211) (lf 954842291477086224) (lf 945870278205522000) (lf 14161240211)) (node (lf 68723570860061) (lf 1080981571198910550) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 1044943972181205062) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 936830093601931284) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638229) (lf 105563585478680) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259987013) (lf 747672311309844488) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 891787497707962376) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522875) (lf 1098993765584617508) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 108858899480624) (lf 11208302727)) (node (lf 57728185999399) (lf 9150593952646429409308) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750363153) (lf 12818251812) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936103172250681444) (lf 9002677717688710758412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892722831) (lf 117660831973462) (lf 7674737350748855124028) (lf 13892722831)) (node (lf 133602945163411) (lf 8265096203806836424750) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 1044940128856637490) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 7748380189865518874644) (lf 2072701) (lf 2072701))) (node (node (lf 14295474325) (lf 7600815242275805528080) (lf 14295474325) (lf 14295474325)) (node (lf 2072765) (lf 1135020364117164104) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 1044949475577888848) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 936842186350477348) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 105565330522136) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 945830694914506760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 8560054936911655288840) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 7674728331454972461094) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869319544422404) (lf 1080953530431176720) (lf 936846584397103154) (lf 79791760605869319544422404)) (node (lf 127554691580040) (lf 927847087629516840) (lf 127554691580040) (lf 127554691580040)) (node (lf 102157552558725185994768402) (lf 134153237332004) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549845) (lf 909804095509233676) (lf 16980549845) (lf 16980549845))) (node (node (lf 82209907356971112272592904) (lf 963883583041880142) (lf 8560199085085080240196) (lf 82209907356971112272592904)) (node (lf 100617327796375) (lf 1008906378532159542) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 134153237332024) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468896956) (lf 9002812830075578630164) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 31338296188949) (lf 8855256889685120040976) (lf 31338296188949) (lf 31338296188949)) (node (lf 614467) (lf 8043744299713359953998) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 134148204101727) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 108856349229092) (lf 3391773) (lf 3391773))) (node (node (lf 6509830169) (lf 1008919572671741976) (lf 6509830169) (lf 6509830169)) (node (lf 614413) (lf 860290892316508172) (lf 614413) (lf 614413)) (node (lf 7449731119) (lf 891787497708126216) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 1098969576329019430) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 882798990016839722) (lf 90119)) (node (lf 12953329809) (lf 1135026961187029016) (lf 12953329809) (lf 12953329809)) (node (lf 893009) (lf 891789698409218060) (lf 893009) (lf 893009)) (node (lf 16040943823) (lf 7231970428395444469768) (lf 16040943823) (lf 16040943823))) (node (node (lf 756683911430455428) (lf 107214866432024) (lf 891810590002561074) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 1080969474960392232) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092925651) (lf 882810541465698342) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 9002812825677532119052) (lf 8121147479) (lf 8121147479))) (node (node (lf 79724190736521) (lf 1080977173353726030) (lf 9002947964452679057476) (lf 79724190736521)) (node (lf 1107989974220161174) (lf 9298140897932261146678) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1126021967331868826) (lf 105015977803836) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105595) (lf 945837291111645204) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345598984) (lf 963875883037933584) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1728707) (lf 9150593980134220103758) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 630578718380752904) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 7248216100) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3342691) (lf 936842188229836842) (lf 1335443)) (node (lf 1368103) (lf 9297942725255005323292) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 860278798225293332) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314385) (lf 9002902895471056437256) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13624254603) (lf 963877533110681628) (lf 909834881834975288) (lf 13624254603)) (node (lf 1433647) (lf 8265123222106065813544) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 1098983323848310826) (lf 5704933397) (lf 5704933397)) (node (lf 70926621122665) (lf 7674737324360576057356) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 1117012567442522202) (lf 9003056051943247773766) (lf 3422724115)) (node (lf 103916399648923) (lf 954876383585796174) (lf 103916399648923) (lf 103916399648923)) (node (lf 696349) (lf 107759388057668) (lf 696349) (lf 696349)) (node (lf 8658067553) (lf 9002893894868871446548) (lf 8658067553) (lf 8658067553))) (node (node (lf 1286173) (lf 8855391997673941401616) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 107764958093380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 7305577260705321746440) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 936859778536783908) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221568645) (lf 3228021) (lf 103361341259824) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 8265069172313467502620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523123217) (lf 945837291984273428) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 666609713080860684) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279629) (lf 1116999921649516590) (lf 1098992666072973368) (lf 10537279629)) (node (lf 11216124826914795094032) (lf 963875885051199534) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443416725) (lf 134153237332016) (lf 16443416725) (lf 16443416725)) (node (lf 8255332411) (lf 1098955282677858316) (lf 8255332411) (lf 8255332411))) (node (node (lf 46731190542357) (lf 6420169578360718196752) (lf 1044950569519480914) (lf 46731190542357)) (node (lf 12953559227) (lf 1080987068757049440) (lf 12953559227) (lf 12953559227)) (node (lf 15101206689) (lf 1004417079669555274) (lf 15101206689) (lf 15101206689)) (node (lf 3187075) (lf 1044916484659019796) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228692) (lf 1134992876326060056) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 57729796874309) (lf 860285394489851912) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 1098953083654012936) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 91263223595046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 111057922768944) (lf 13355901063)) (node (lf 31338833158153) (lf 8855220874082240544808) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709085573265) (lf 108864469516324) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104933028083) (lf 891789696731217932) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 136352328081528) (lf 936852083834486844) (lf 13892968591)) (node (lf 16443138197) (lf 9298239972726016966702) (lf 16443138197) (lf 16443138197)) (node (lf 16711950549) (lf 107764957872184) (lf 16711950549) (lf 16711950549)) (node (lf 8389566573) (lf 7453250299084138692628) (lf 8389566573) (lf 8389566573))) (node (node (lf 5838675991) (lf 9150341744470226436112) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 1008923970718318664) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1098992666073096272) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 108856349163556) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 116561118134296) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 74774039224328) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 909801896485978120) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 8560181054193896308774) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 7305793452179133595690) (lf 1106053)) (node (lf 303139) (lf 756690504137375772) (lf 303139) (lf 303139)) (node (lf 565261) (lf 936825694683004940) (lf 565261) (lf 565261)) (node (lf 16040714415) (lf 7305793433487435923464) (lf 16040714415) (lf 16040714415))) (node (node (lf 92368641532038) (lf 113262784528408) (lf 7748569357542543196210) (lf 92368641532038)) (node (lf 12550758539) (lf 963862685005971496) (lf 12550758539) (lf 12550758539)) (node (lf 133604958691475) (lf 1044940128051331110) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130791) (lf 909804095509299212) (lf 16712130791) (lf 16712130791))) (node (node (lf 114908697043081) (lf 1008922875703066708) (lf 1044942872938086468) (lf 114908697043081)) (node (lf 66524279136281) (lf 1008911882130292794) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389402715) (lf 909834889686761540) (lf 8389402715) (lf 8389402715)) (node (lf 2105535) (lf 7231970434992514236436) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 1116998270368808976) (lf 6107144219) (lf 6107144219)) (node (lf 125908377182341) (lf 9298239993616737894484) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 7674476113383164837896) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 936852081955274788) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3342697) (lf 1098976173398310960) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 954868684588482588) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297862) (lf 860285395295158292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731804368) (lf 909801898767892488) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624369291) (lf 1080953531236483100) (lf 107759387836472) (lf 13624369291)) (node (lf 131403384971431) (lf 9298167911833444024360) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433477) (lf 107756703440944) (lf 7852433477) (lf 7852433477)) (node (lf 13872528070710259417144) (lf 8560199054298754662412) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659219) (lf 1135030264486920288) (lf 9002947967751213940810) (lf 10134659219)) (node (lf 138001260109995) (lf 1117005970171428942) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 909835989198389318) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 9002902902068126203924) (lf 17249050873) (lf 17249050873))) (node (node (lf 1946329101) (lf 8265123208911926280208) (lf 1946329101) (lf 1946329101)) (node (lf 127007486173319) (lf 630578720997998600) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908841) (lf 8559955857719852957704) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 1098989367538040868) (lf 3424567) (lf 3424567)))) (node (node (node (lf 882786900221427845) (lf 3252619) (lf 945863679390810160) (lf 882786900221427845)) (node (lf 31338833174565) (lf 8855392004271011168284) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223433) (lf 81371108990996) (lf 6510223433) (lf 6510223433)) (node (lf 16846315731) (lf 7231790286609372577804) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 981884785264377910) (lf 127550597431352) (lf 1140973579)) (node (lf 11289920813158002606098) (lf 1116998272382074926) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248672278) (lf 882810542271004722) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 909808493555646484) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046450943836164) (lf 8264843985735028801552) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091067) (lf 1135039060378615920) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 111063493083210) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 91263223513124) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 954855485616750616) (lf 270359) (lf 270359)) (node (lf 12101424440460528091144) (lf 860290892048072712) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1117020816129425576) (lf 7305658325498614562824) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293509) (lf 91266713255974) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666164743) (lf 105564056190992) (lf 114356457701424) (lf 22541666164743)) (node (lf 57728186064937) (lf 7896026211044618059816) (lf 57728186064937) (lf 57728186064937)) (node (lf 123159329751184) (lf 114355585286180) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443662549) (lf 1044912086343516172) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175854089) (lf 117660831105096) (lf 1098981670956924988) (lf 26939175854089)) (node (lf 16376021140) (lf 954868686333313078) (lf 16376021140) (lf 16376021140)) (node (lf 16644833492) (lf 114362027737144) (lf 16644833492) (lf 16644833492)) (node (lf 139105067245757) (lf 846758097833033748) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 7895990169053459496976) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 1135026961187029064) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 115455969452114) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 127550328537124) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 136352327729176) (lf 1564815) (lf 1564815)) (node (lf 663627) (lf 666609717040283660) (lf 663627) (lf 663627)) (node (lf 8389501029) (lf 74774038839304) (lf 8389501029) (lf 8389501029)) (node (lf 3440975) (lf 9002920926362240368678) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 882798992701292586) (lf 1597573)) (node (lf 1368227) (lf 8855193845887406506012) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1044912086343999500) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 8560172030501967134728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033271307) (lf 131954482479128) (lf 9002956961756329164850) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 1134999473396187176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056162730178) (lf 1098983323579875366) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 76973062160396) (lf 16577880247) (lf 16577880247))) (node (node (lf 7674566190327676371080) (lf 981902379597906006) (lf 8560199086184591867974) (lf 7674566190327676371080)) (node (lf 11511308765289750265880) (lf 1008908577555415098) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 745501) (lf 936856487451033668) (lf 745501) (lf 745501)) (node (lf 2023663) (lf 8560136008302017871892) (lf 2023663) (lf 2023663))) (node (node (lf 12550643867) (lf 1008885487811231760) (lf 12550643867) (lf 12550643867)) (node (lf 1026937276495052932) (lf 8855446081551400173658) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 9002641686692668473352) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 936856480001851428) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 111055640920112) (lf 1409392645)) (node (lf 100616656707719) (lf 1116998271174115356) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 882786897200971796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 936823496532164616) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946263563) (lf 105564391890984) (lf 108858899480632) (lf 1946263563)) (node (lf 1071961176664227982) (lf 864791195690647598) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 111063492804656) (lf 14295916741) (lf 14295916741)) (node (lf 141303956283625) (lf 8560226075896518934540) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013723795) (lf 1135043458626453624) (lf 9003056054142271029322) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 1117009268706312276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 945864786217418822) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 9002920916466635718676) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386186389) (lf 9150666003643397701648) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575395639430) (lf 105012487553032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 74770012209160) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359035) (lf 1098992666072973348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3473785) (lf 909835981346619440) (lf 4765048839)) (node (lf 26940786663433) (lf 8855419025868775440412) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223377) (lf 12818186276) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 7748299120674179547148) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 13087801416) (lf 7453367414664683094076) (lf 9731956875)) (node (lf 12550824083) (lf 1135002771931070510) (lf 12550824083) (lf 12550824083)) (node (lf 14430134423) (lf 936853737799548978) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 81371108507668) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295408787) (lf 6862945479326081286160) (lf 14295408787) (lf 14295408787)) (node (lf 12953559197) (lf 981897974504865864) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 1098989367538212938) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 1044926379994693668) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 819750793317302296) (lf 778263) (lf 778263)) (node (lf 7181295691) (lf 909832137216704520) (lf 7181295691) (lf 7181295691)) (node (lf 7315742795) (lf 7231889363602151653384) (lf 7315742795) (lf 7315742795)) (node (lf 3227975) (lf 936839987327336486) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926082057) (lf 963877532305375248) (lf 127550597431344) (lf 40134926082057)) (node (lf 11342758024) (lf 864793394311282728) (lf 11342758024) (lf 11342758024)) (node (lf 131956429430928) (lf 127550328922148) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712114389) (lf 7453250294686092181516) (lf 16712114389) (lf 16712114389))) (node (node (lf 44533509398541) (lf 131954482479176) (lf 891820485607211076) (lf 44533509398541)) (node (lf 31339772796967) (lf 1080969475899916342) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107521051) (lf 127550328922168) (lf 6107521051) (lf 6107521051)) (node (lf 1153060609606975676) (lf 81371108605972) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13745439023113) (lf 9297942718657935556624) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750441922720) (lf 1135039055815114824) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315726437) (lf 1099005865245966440) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 1098976173398310948) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 131948912115736) (lf 2214830097) (lf 2214830097)) (node (lf 7315480645) (lf 105012756086796) (lf 7315480645) (lf 7315480645)) (node (lf 7584210991) (lf 9002812823478508863496) (lf 7584210991) (lf 7584210991)) (node (lf 3244369) (lf 945847188461338662) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 7748542331546732412970) (lf 1597575)) (node (lf 1315106069458231330) (lf 783712101901647900) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 114912858300615) (lf 1098983321835044876) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991999184976) (lf 7674737322161552801800) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5033517067) (lf 107215269888028) (lf 891816085010481208) (lf 5033517067)) (node (lf 1392780) (lf 8043735271623384268840) (lf 1392780) (lf 1392780)) (node (lf 8929206034056095482002) (lf 909832139498405930) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 7674728317161321299980) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 936836693155217544) (lf 1117010368419266646) (lf 9002947965552190685254) (lf 936836693155217544)) (node (lf 94902964506261946789871642) (lf 123158187999304) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1024097) (lf 1044942878508122180) (lf 1024097) (lf 1024097)) (node (lf 9445859000902036996286) (lf 7674728321559367811092) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627467) (lf 8265069165716397735952) (lf 12550627467) (lf 12550627467)) (node (lf 56630687883271) (lf 9298276025712291807322) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257863) (lf 6567707497755597504520) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 1098986069003108388) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 7248216112) (lf 4630683653)) (node (lf 127005875298439) (lf 1008892084880998428) (lf 127005875298439) (lf 127005875298439)) (node (lf 7583965263) (lf 909808494965243924) (lf 7583965263) (lf 7583965263)) (node (lf 8255332403) (lf 9002956938666584981512) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940491) (lf 107215270035502) (lf 1098989367538040888) (lf 9731940491)) (node (lf 62125695688721) (lf 8855274920576303972398) (lf 62125695688721) (lf 62125695688721)) (node (lf 117112149942421) (lf 127556167467056) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284712) (lf 945832894810177548) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161436819) (lf 981863889643962384) (lf 9002956978249003581520) (lf 14161436819)) (node (lf 173726931304476) (lf 1117010368217940054) (lf 173726931304476) (lf 173726931304476)) (node (lf 1827023) (lf 108864469827654) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 9002947938064399990804) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914654638221) (lf 85766739034136) (lf 103914654638221) (lf 103914654638221)) (node (lf 40136939708425) (lf 860280996443275272) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404841) (lf 909801896485879816) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244349) (lf 127550597431332) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 1098987168514752560) (lf 13355786375)) (node (lf 57727112241161) (lf 9298167905236374257692) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843385361) (lf 6375800868) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936103172250681428) (lf 747674506507878412) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11745222795) (lf 119859855229018) (lf 7674755365147364638780) (lf 11745222795)) (node (lf 133603213598867) (lf 9298113871936450363438) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 1044932977064927282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 747678909252026388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14295408773) (lf 7822176171160722800656) (lf 14295408773) (lf 14295408773)) (node (lf 16980091037) (lf 963886874261880904) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 1044949469739343952) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 93465736462372) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 100060390408216) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 1044940126038065160) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 765686710691774472) (lf 16040943819) (lf 16040943819)) (node (lf 3375433) (lf 7748515307749944885286) (lf 3375433) (lf 3375433)))) (node (node (node (lf 79791760605869320014209030) (lf 1080971122617221136) (lf 7674728338052042227762) (lf 79791760605869320014209030)) (node (lf 127554691580040) (lf 954868685393788968) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438002440724053245970) (lf 134148203995172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547861) (lf 936825693676109836) (lf 16443547861) (lf 16443547861))) (node (node (lf 82209907429028706310520840) (lf 981897981551394894) (lf 909834884116725828) (lf 82209907429028706310520840)) (node (lf 135801968418983) (lf 1116992771199664182) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 882810542942093372) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 882786895388934164) (lf 1056863) (lf 1056863))) (node (node (lf 31337759285257) (lf 864793392700669968) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 8265105228598277226574) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 5460866824533992112136) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 111055640920100) (lf 3440925) (lf 3440925))) (node (node (lf 6509830161) (lf 1008922871206674456) (lf 6509830161) (lf 6509830161)) (node (lf 7315480589) (lf 882810539720867852) (lf 7315480589) (lf 7315480589)) (node (lf 16175194347) (lf 936823494652919816) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 882798990016774186) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p35917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c12043b787060eda26fc53d09bd0c0e1b68302860f0db4183434986d60d22170c21b05c10a5e10c8296876b0e0c1da43b187060ec21d9c38307650f9e1c283e687d30e141f4449d870e12721b9c36906e50dc61b483708a1714ec28545078a76141a282c53b0a09142629d8508a2c70e148b145498a7215221dcc383077148f61c3923ca33f0db48cf5273809645fa8bec04d22f947ee09382cf23f6053a938c11d00c20912937c18324db20643b9c8550ee50ad612082470b4a0ad2935c6e71ee5021e15880e301b6021a3c1c78303b149a601f838ca423053c908838c9017207440547af90aa1eba933c06103e1499630286289fcb19841c687cf10953b7676e8fe4a4c71db4425526180c2496c122525f8b52168435f43b980d216ac1dc525d84361b3c36482e0a4b7038c06f802a871b0de41c652598d9a1bda7efc9e515d60c2c53d449b870e126a76ed2591dba12d47ef5259895a12a476d525786de036c4285109896a12b488452558342494e06b81f0a46b48d47cc84a71d99150e2988542872f011c1cb52518b42173a927c6010bfe15ca926c81910a72154429524ba496272c1878a6aa4970c4418689dca493031c0e552438e121c44379449b8ca6126a4f7d24313dd491e0ca80c103853fe639886f49fcb3b847fc84ab1fc9126e09f849aa48b0e142f38572866b0dac19a524395120c2c57c5241826a127291fc05d048d48f629d853d092d48ee2d485a50e3d0b3e10a82cea4730afc5675237870e04d424d52358962128c7695233870e126a416c82d0eaf20543ab5231808a0232917c30902de0232916c3830b3e0ed2915c2170b42090a19bc36b066d48a610080c702350ade1b782b6a44f0da41018370a44b15ec2dd52238566488630686090ae548761098095050d0dde3a08376a437486c90e83f51d45487e1e5857b071948761fd921b9d62103474e5219a432378407a8e78a43303dc07d8d86a42f084c04f82868f9f20543e75215825200f425691972427464c0a6476d902a1db2908c7d10edf1f143b7520f881a103c6ca520d8ac2158c36d520b8ab2156c36d516b8b5645aa904c7350df1481e3a0820b06e9481606d811aa4071cd41ba5201840e0dd237ec0c701821bf4030802aa3ff15fc01991a2a3fb160c2ec8213012a0894142879f0f1947ee08f8766a3f34794397871ea3ef08248f151f5813e0a123d3c28b051a0fa208fc85d0f4d046608f81df023147ce15e896ca3e347c42c38583222547c67ce857f1f3d47be09f849e85f30d9417c51ed8ea61f2a16ec02b22de0b7418351eb814e0f928f4c199032a0f928f3c53d22e200ac0c981f08f4321943d0477d90c21df28f2c6cb0d9215ca8f1c0db023947867b58fcb04a237a28efc5df0c21091610b8244a3bb029c1f3516b842e45aa8edd06f07ee41828ecc3690e760dda8e8d1d9220a474487d51d9a3b20fe41fb8eb8a3b344b42088eaaa3af178c1f383e300461b442b94e299c2638dc1fb8e28a3ab0da41bb51d38d9a1be28e8c3ff07ee3a7a219c53f01ce10ca8e7c0a707d14736368848b0a0d472e1af86faa3934724882840f1d71472620684131d3d471e103811ca38b0d6437a51c38092461401551c186d61b5c2ff871e872b14ec1b586d90e3d073602683948397072c0ed81cca37f12d4093814e844715f411151bd815a159c2b28561052e066c01551bb84a246e611091b780f646d63c7875390be1d4a8d9c6050c5946c6107878d044546be39886f2a35b1d1c3e451ab84ca08828d4c55d0aae0ed28d3c6e70966198a112c20f007208928d2c1a7029d468e10782249063213c41851a18dd2198a3a6c74d1092198a8cfc69d02e60c1a8cec02500220e528cdc10f011146662568129029d465e2c38224a32b053c8c9c7930ed720d43b546b18d621adc38f519182ce1a1c0c3918f8d5e46363bb881d10b1462e301862ca313077c0ee82b70e2e0c22428c605056d1eb61b281650d120bec35787ad10ca2142048c6cd0a0d023e048800f011d461e35a86bd0e3d18c61c291868c5718ac3858630a30f179c05883e6a30b04c409781f08867183c219518386de0ad28a8c53f0c1e10da37ec1b5037603040f8812f22a11bee37d87070df9454610b80cb005606d40dd91508fcf14fc21947db902a1f6a3e9c85d0fcd1d1e3a387d2a3031f4c42e8828a2fb0e048be479f90ba1e7a3ffc74d0ffd20ae2ca83a48e931d2441547d58e921f523d4c381098a0e4a3cdc79b10be1ea28bec58f22f945fe1c0858d072945f6264839685630dbc158517b898a45e61c08396a2ef39942c68e6e8f3321743cc517587020e528b9c81b0ec720f43b1517182da05c4015516f82de05ac015448d8a76037406c802b091a141c28285e307cd0dd61b48374a2db1b340cc8506a2d701a412343498692080c1ba51698106021401551678c3a186c867516583ba078c0e45163832a06641f451618e1a1c2c1c18385086d457e8af90bd0822429a8afc3ff07f242ba8aec217003e159412450cd895e128c8664221841e0882823c8e510e20afc45f5045a08e186c30b9044a08f411c30e90eca2b745548ab915996e2115c4cc5157889e114c21d899ea2ab114422a843f16b1454e030915180ca07c21ccc04b0731453e8a79151005e00cc7235151a29e366401c8d7ea29f00c401b803d1b01) (ReplayFast.packedGroup 6 0x4d7628f8521138d294628f85210a3629429adc20723a94d660088019011949b63958ba583fa49b252eca5d1749480e1aa9202a6af0dac0cb81f0a6ab1c1c316530580e64c129a9c60f01ce10d2310c43d08ae113c4c945d3904618822e8c5d10aae174a3d3c60f24fe039c15b87a7046608d41db8436a6a3038c11d82b68f0f1e1c0804103a586040a9a7c053045d4ce63079338a69b01cc0c3534b88e215229a4c51f14bb14ac52e53478e221a5c34e92370a0d4d160228088a68705ac18153418fe2206a99fc49f09954cf692d82b6a6770e1c1c28504a673039c15b528ba51606ca967d2cf0fdd4cde0ce81f0a66b1d042a453338e0e1c2c998c509265f07943f3532da3aa4c96384870b26494cae3b98780a3eb014c2cb91f4a6530a2c8c1532783ca1422990c23105660ac438b9320a64b08c4991c2b7264307ac184531f83220c82956c34725594c76144927f81ce49fa98dc06d044e16bc13f53198e2a1be298bc20525ad4c56022921500554c4e0f2811ca623011c1c951dba3b64132987c80710314b86970841aa61b034c08052c5a58a0e32950c73325414c2e39891b2a55b4ab4144837503b6077c96d53098e7e48020cac193032a45a28f3c0c323cd0c8e0c68322a60f064c0ca802a86470cf4191530582ca061a901c20724054c0e3239236a60307c417e82b88f0f1d8c3c34621906e188297fc19302aa071a97ec7090e221be2367c7330d9e1be297dce7b07ea39f297cc3f920a54bde34a871ea5eb0f54979c5fd08351936326871ea5e3080c977c73f06e94bb62dd92eb8e921e3a974c05f01114b9e20783fd20954b962f28296a5c71e348d151d781a217dc8eb52e1a50a040296fc81925bb1f841e852ad85121c1c385833703ca4ab296dd2ad0e260cda96cc18d06471b1419152d78e7a152296ac58f22f14b4e39f862ea5a31f8c40d52cf900e1342966c07302054b2e0ff807324db150c9368186a593012c1c952c784424b163cb87d0a58745cc2a152c1810a031408c52bfa2de0c2295ec0d508394aee36c850aa573031495bc0bf00554ad6345816909a14a562fa9294a567012406552b181b20472957c0db255b0a248c152ab852e0a7a954c0db24514a9e02e8244a54b168412252a382ce061a950c2050a914a7e0cc8508a53b16ac1db411783ca045a94dc1a30db2142294cc0db23054a5e06d9280a52b034c20d52938b16173a948c4031cf54a3e3668508a51b17d41ce841ca5171df43b85289873a0f42943d215011546fe8df8102a50b1fb43af528381b60a24940c605230549fe3079182a4fb13841db527b8b4248fa930c59f0b9d495605a829ea49716341c8522f8ffe1f32911c25f1edd0dde1b48376a43f080c8ea521580b2016c0f851f58e9e1e228f9c1d9104d475e0808621237f1d9442051bb8c0610d27f2c5851fc946ae0698102a34f180c31751979eca16147b951898c0a0aca3dec7bd103d1bf602486fc891b035c24642dd86da0b7215ac217056927be1b6922e90d70dbc9114869806646ea433c21724c121962bf91a690c7161c8d047ad861e1eb2430c53b24a9217e01a921e90bb492c4f74855858247ca427c20f242921262ee91f48f4f0e143d3483d83c24622415c37b1055207601e91968447083c1114815870a475a3f9c03f237d1f1e2be91aa843b083c10e428784260a1a142c21305090f761be83dc87430dec1d043a786f60e9a17dc36505f508be108822e84570844115422d842208b2114c21104510aae1b382aa843f083c10f447f86fe11fa1d1c37b07450e961bd83a487530dec1d4447b86fe11ea241c37f090511f61bf847c883714dc20d47858f8e1e123dec7c70f791ece3e387b28ef31f1c3bc47658f8e1d920ecc81d03b11f9640e87f28f8b20743f24777903a1dda006c7c500191f0e3e287c28f2f1f143cb47598f8a1d623a7c8150e9d1d7640a875c90032054400483b907a20ea3f8c83d0fe11f8e41e87e2900f215440347e190aa1f823dcc8610f71208e43288228ea321943a8480590ca20123f6c8650fd91ede43287b6906b20d442447c1906a1f023dac8350f69204642788108fef213c3fb47e9909e1fa23dfc84f0f7d1e9642787a48f47217c3d1482190ba20823a2c85d0e891fe642e87f88e0b219c382482790d61c12412c8690e09208e43187048aab208c2aa4821904215523c5c8270aa91e26412855483b31e240ec47878f0e07623c2c78b03b11e063c281d88ea31e040ec400d8ea200323a7c74f00191d2e3a5800c8e8b1d14006431f86c60c7a190c36306410c8e1b18322899f14d426744d18a6a134220ec537083912061bf8480872f0e041cb40918a7602421bbc20b06ed48fe10b923e87330e041cc524584324912920c3872481485e2ee9216a4f3081c90251e9870a47a28f5c38523d547be32991eea39f0e148e742258b0608928eec38523b907361c081cca39b14ec8e6485186de214293bc04b22e945ee2c6917a8f5301343d442b386de0aca15cc36f057110de29f8436a4eb0e141cc45038a76140a1c9c38107250e461c0839087d70e141f543e5870a0f921f1c38507c510c629f8430885f14fc21744358a7e10d2182c36d06090c261b68308892f0e1c24b433986d60ce2199c36b0665091e10b82468487085c1214249842e092224fc387093d12661c384988483)) (q (ReplayFast.packedGroup 6 0x32de647836d06de01042068be51af634fc9d8805d077a092c12485570ac6088c3ca878f0f9e1d241c693c909421a8465b86809a5f0dac1b7829706ba02941524cb78e2a1c3c1ae86f897ab01045d58c8f17ae34bc9d883bd049632da5d5cc8f06da0dbc2c98595049201745ea4215842a09ac9814215991e2eac10a8d0b27fb103469f4215842a4c0e63192c7881a31e21b0c561049108562ca83c500aa0dec647871d03de0d8401992c7174e349411182150f1a1e543c78c9b0e8e1d5c3a493eb105601ec2dc843701d6184c22684711a2d4b86019863ea58f00cc1bd92e1258e217a970c03326061856201841107ee088c2ca83c500aa1e343ca878f0e8e1d5c3a4882b00fa01ec2dc81fb01a6186430a92e0a60712842ca83c500aa4ff43a383a7099a12c42518c4d260635b29fec0330f1a088a9f5c36b06de4f4e2f380b1052d32de110878f196e1d249c2c6190b712eae1b5836106de34ac6a18bab18fa35ec1bc804107960854653841107ee307c6aa80a727a518fe3e8863d8f2e088a10ac59500aa08542ec82210f1a1e543c7874710421d5c3a4882b074e190431f863d00fa16e42dd85f527121ca44058826992f00cc111474f9776323c3a785750b1a163c1b7836d0aae090c125824900ba0dac2ac8019052e156c00d82e127fa0144007839327d64e1469f8c9707d20fec69753eb98ea35dc66e84b7098a35a49f58c48a70b0dac1b78297270a31546538ca5098a00cc9ff8c2b04464edc43253858b2a0dec109938518fa31e49ff84c50bb22084a008c22a70b084c1e2859506f600cca018ce31af612dc2ec8d71044219049c25403842616541bd93ff04461e343a38821105617742ec841707ce353aa00c84310c94ffe31d8639096e336a9fecbe917ca2f545ef8bb7177e2f1c2ec837b0b2a083c31d882127f71e3410f53f98bb220829fbc249001e45d29f6c56107cd1d3e5dd83910e9e45d29e7c63908fd1f663ff87d8a5db15f4976822283b314dc06a81d897eb049c9e7474f991e0dac1b6836f001e0044009802d009a011c02582410492092c2b085630b420b843a78bf4a7a308849dec7950eda4f423a7c36b06da0b841b78297192e0fa41fe874ea2af1e343ca87450eda02dc0a74bf586d60dbc14b8c15180a2eb45f88bf5078a01541f38223082e1e343a3882a99ab20043ca474f987a34bc64f8bd718d633541bd8213012a0154093874f27452fd660a8bed180a2fe46048bad17e22fd41bd8215024e015404f82230e9f1d3c3ca46218c42455c5ac8441132d12f638a81e7097a141a64bc71503ce324e25b8506991f0db41b78c878b5601a41244c27807a05fc9e74bbb9926321c5dd87a9184d32360448c8b8032032a642c4d3076d320e33984ee98a7107c31843a18b2a0e825ddcc830942321464b84b5095a321c6468c530f1a1d1c9f68c8f277a156c1c9931100262eec6459232a77b320c64293bd192d4fd626993ef80be0eda642cc83094212c46438c818b1e0e42629cc53007a468c2ba8589190e4ed46404c8398a6083c6428c97103a32146418c96990b4fbc629803d27ea2eec64087950eda05340bf8c8499032eec6298c8127454fd69df8c871927103464953f380be466a9f8c7b10eee060a32ec793106a19729f0c6470d01320e3c98835190621946494c838c764f8464153ef8252049c64693e919054fb625084b52496321a9f5c63b007a468c3c6811f024e0b3c3c98835095a213c33186610e461eb29f4c36b06da4f9e09f865305c14f962c693b4a7c716341cc53e186d60db4319863905c204fc64653dfa7be2bea8bdc04d22f54f7e18789f0a7bb20c42f853db969a4f661878af6a7af11a408e53d5829a498c33053d38bce0a5a9e8c1af029d4f3e0a691930445153e2a785b6991713342698c8b279b0f142ca8055074d4f2e01e814d232608829e4c3bd0b2a48929e3c4d3246d4f1626993c38b3e0eda9e0c641025a11fa9dfc58f09860e5a9dec4a1096a0e4464353bba3464ee633093b7906a1e4a9dac04722e94ece31d86609903098c64053b186da0dbc9d7c05d048146ee23491baa75b0d8c3628822a753158c1da93a8a757086410b82b2a753124c26f53a78e6e1724314464d8ca219329d2c2db0282191c17753298056496c99453a3807a08729d0c58f24ed4e7e39e820908d615229ced183056e0a3411a8572a73717dc22f82bf0c454bce06a92f2a7331c2438b8628a72f00cc1338587272b01f49c9d1b504414e460d186d90a0d4e3e06b80d900554cd60c686c50641082e1059334a71b07fc22e854285f71a2c0b482faa717081c8ec538982ce1a1c26752d9867a4b649b987af0f754e1e2958a14a70b1e5c3c55383a0b60efc82853818596195c178537fa0ee39041318fbea6fb099c7b7537b8b120e329bcd37904de09847df53799ee209a483b5309a6124de47c2826320794de6138826b1ec54c266f08e0104ca36e240fc35126111ece2a193730f66207a9bbd16f00560b4c18353758972137a8e1c0a50432470a9b8c20726e14dbe5d18a0b16124dbc5ba5367861e4d9a9b9c30f02ca1a2417d537186a20dc29b7c5b10f594db62d88ab4938f05cc26f450f8a1e271a9b5c1fd030d4da634386aca6cf0594936536586a20a929b1c13d027207c29b0c48509d9296628f85210a1a29629afc0470119) (q (ReplayFast.packedGroup 6 0x4b1e03d882d0b71350e30e85b89a7f16542dc4d0180ba4d12665c2bf13b132d63239232991f162c5e7c4c322f12f1e31685ca977704a43e1d1990e9f198c28c8480863b33f41738cca842b2eec1b6836f0e9e08549158275280e1f0c5e3831d179e010401a8bb6979f4b1c2c4836d06de1684124801b001e48ac1258275191e08843ca87930f9e1f045e78cb51786331c1df838d09420584174941b19592f3e2c4836d06de48ac12582210f221e943c987c10f2a1f3c3ab836d06de1684124801900a2003c915824b191e350c5e79409281601f40d381c1077e34041a186ed1a7d2f3e3c987c106da0dbc9158275179d2f5e9f58bd707ee2f926a1c36d06de48ac13a8d43179f2fa4174836d06de48ac13a85a10492006c0078bcf098e05840d383430dda2f926a1c36d06de1684124801b00a2003c915824b191e507c6a183bf00f60e3407984a1183e05840e082ed09465042a0fc36d06de1684915824b0b16507c03986bb0b96184c164541f86da0da435d941d95d60c3c591541b834e14941a1433f8d761a0218ecbc70f860db41b785a10492006c00c800f2456092c13a836b18c62f4469580330b160b9c667821d0f261f0426386bb02c2069c1748cff067e0d0c18e86dd19361a04a00c569052d2f1e3e1940706da0dbc2d0824900360064028800f2456092c13a8bc718c62f4465894012833160c69254178d76172aa00cc63186a05fc01982210f2a1db43ab807901d603cc5ff80cb034e0d6c0a482eb27fb04a4a084bc786da0dbc915827503c21684124801b00320144007824b191e079c9fe858900822f1c5d98c39185a0efc11087950eae01ec07580f32802032ca07c35b038d2f1e020858904421e543b687570962503c0a68151024e04a40d3941128162f1aa07c17f281d50461b5836d27d20b843248d70a817502403c80eb01954ff61b6836f245609d41258c8f18ce2edc61183bf006a05fc5fa87550ed63164258814c98b3049c0948c5927d231c23e1d40706da0dbc2d0824900320144007922b049609d464787c327fa1614a058c67176e308c1df803502fe12d45fa91eda3da0e32a05c5850cae010411087950f9e502ca07817f18720efc1c684a928223112a0ac6a10cc150469f482eea817161402082210f2a1d5c3b6940b01d601e45d984b5029a049c0948bc727d22f6aa05c585008208843ca87570eda50445d984b502a2502ca09c1a70195504603e9409077e032c61c81a7096a05429fecc6317a232c461a8587006605fc11087950eda1d5c03c80eb01e62ffc06581a7109e052468d812727d2333a3e1d40706da0dbc2d082492456092c13a87c318c6161c5e8803304421e4c3e088350f2a1d5c00d801900a2003c9fe941300f203ac06581a72821504e2c39413282a50460e0941119fd50560b084a106da0da40b084bb1a3618e4330830f1451504e0d38161094212ec68d86390a56198a9fec58717a200cc1108793106a1e543ae8cb10036003c5ff80f327fa504c05d81a70a56058433184bb0c72346aa09c095012e326c9f58d0ea7fb006c00781e103ce12840b0835b03911f0e1b6836f0b42092400c8051001e48ac1258275191e12bc2c2940f006a4ff41c6940d0fa203ac3cb87c32826088462b80f317e1504e06581a70382088463094118dd60d0a9fec3bf27f9503e2068be4a81b00d41c691ed00f5502e5d6841117c9502603e8079077e32d40798c04a80f339ca02c40d19f1500e25c9232a8032fb46978c04a7ff12bc6bd53c98eae2fd210ac74f042a4f242be857b18c54f2668f858918e908563a782151775466e021919aa7631fc44045369909a1e5c10f52e186d60db46b9c13305c1357608793449a17059c9b48cdda31a060a669c2bf1589305626684ea97eb015403e4bab97d21aa45e5475b807a05fc13393948b6f1d6c05d44c18c8e04d42609232842b08546478bab1a16347c6318d250b2a16dc5e883c504d600cc6ae82208b6f323c68585952762092c6588ce70c321aa410f92eb0b6d2eae10a8c8f27fa2eac2068c7900822fd45f293b1049633e411086a90f1e1d249e44bf580820ef413592e1095e0e325eacbf507cd18569628220842b323c1b5836d06de085460a8bd519a6337400d805d05c2158c32482431a56350c5f48c7d1af6092c01a861499bb334c1b6836f04820924125859319ba318c692821f1abb1e3c3a485b91a7718646584d2f80aa05fc03e4cdd86d60db41b782490ac60b84099824104964fa42068c791ada3134020822309564b12669cc8f06da0dbc6678cd318b233840208cdd0482092c111824b0b2a1e3c3a485b90c3232a266ec04100ba2f1c135861497ab0dac1b6836f17aa34ac667864905c20b94010801b04921584624c29705392f5664783bd0796319c6698d431a7e0fdc1728bd527d60a7260ac36b06da347c69d8c751aee35cc66e804127d2192417082e71ad2004c0908021189233d425591a30f2a1db43e7814f029a0e3420881a702fe0eec60a80cb17be043c6ae4215842a2eac68f4cb7814a0a5a5fac41707492eae2068d72842b0db41b7821526062eac65b8d2b17a234949d8805d049632c467382490c32155c2b08563043e1e343c8878f023e20c43a485b70d4234bc25084b9098e346c61a8641025a00f45fa830f059d34be69286810dba34bc2f885d91935) (ReplayFast.packedGroup 6 0x12ac0948041042a0dac1b68d770c920b8467a80130036093c11087950eda05340bf808917bd1d863b086a117a22ecc9f48ca7178e01041b5836d04421e543b6814d029e069c6228ca305c219245f4817f19f92f4602093e906d60db425a8bd104421e543c9876d106a198431982e1024246946224bd180820854108824d17a2207268bc04117660882653c4ab0d7635c23b0c4b1194e195c3b08ceb86b60bca3b0c215044e0dac1b68760994f2ecc0208215044e0dac1b68bc704421e543b6814f034e1d8662282e10ac6156c3b08ca380863232622c0130042032a5d9cbb3042931063ca876d187b06c40a74bab98622eac179836b06da192417080130042032c5fec1e103ce071a5d5d3e905ca08541278c4500823144254863904421e4c3c888350f4a198c6168215049e085414c8c2b189a0aa42f682c48453001c114474f867e0c74651874f042a093c075804104421e443d28c2d17fa30ac9f58c3d07ee31323a7c2151946093c075833f00820c741ec93e904421e543c987910eda1d5c41a87a517ae1d3c6758bab09562f6c0878cbd1ab231046b64bab842a0104075824f04421e543ab8bd70f221e943e78bab07192f1e09093fc975708541278bab178e03ac10a85690c9230e4a138cc7194e114415482c6978f043c0218215044e0dac1b682e10036023413c8d170d762f1a68bd427080635ea5e3d3e903da1c642c58bc70b3e137c68b4bc78e3a1c3c5e34d178e1e0784682c54909d92eae10a822706da0da45ef8be90d762eaa675d3e9096a34145ed81290c72053467586609a0b12d40878d050c6619843508d169a0b12d41b5836d05c20484682814c9a2f043c02184b527d2086c1b5836d06d221740418d05029a048409482e11ab215bc1f6802b014e3522682c4b527d233ac33086391ab2100c6b64ceb8cae4fa41b68369061e132c577474f842a010412782210f2a1e4c41a876d0f1a1fe49f48c11025212ac0a78ceb183e18e43a74ceb85ca0a92651c33f063a0f646518bfb01d64fa46188d05008208541138cf519e62f2c2558c9900a6503467e83bf0b1633ac35d859f0ec134160878cef080633e264ccc99044133961e4940c994708541268caa97a3326465e433f863a0f6468f8bff186a2f4419f4ca1849a32c264cc639095a04a43e1c78d0f2a1e4c3fc876d106a1f0a5e8c0eb007a0854673824f04421e543c887570f4a2f5c5e8810f1962345c6928c418c360b225ebc05302fe01e219fc03d27d2346c094821506d60db4658824d04421e543c9876d106a1f045eb8c9b0532029461c8cff1a4a15642b482e1002631046958c990dba032c0d3814f09420cfa64cd41306853106256863923412f5e10a8cb1049a00f49f48d1b04421e4c41a87950eda1e343fc812905062f5c25686390f852f5e69582e505390c761ec92e10ad20b8c18e8bd717fd2ff615482c297af30e414e431d842a010418e884d0f2e08845d9c24d049e32aa18ec2e325c218cc17393e9063a304460f8bfd0952218c60c431d85c64b842ad85690c66158c17393e905962ecc5eb86a118720c743318c410dd63262620c6a10082156c2b1821519423414672824f04421e443d285cb0c2631046564ca18c661bac331431d808208546bb831d194e093c11087910f4a172c3098cc718830aa41624c3986d60dbc65b4bd7a7d20b9c5d992e10ad218cc38a81e70cc2141c8e783f51aa92ece25784a31ae12eae13b885c8ec309dc2e745eb895233ca1ecd3e90596085410882530b2e34ec1bc804107b20b9c970863304461e343ca87930f1e1e6441087570f9e20d43a48bd70bd62eac02983cb00f608bc116807d244a16e422c8761057e07ec39491d68bd708542cb8bb3071a16e42f593fe97572f6c5f48bab095219825ebcc11183e2f5c5fd4bb3878e16bc38787190d7e085411382791765303602f8d5c97af12a45dfc6a90cc12ece1b68369011e043c42e8cee87b334ec9f483d9188a2fb4251804106f208541298bbf176618fc42f4bbf8086010410a825304461e543e7838d078e0ef462093f318710f6669d804106f208542cb825327d2088c3c687950eda1f3c5df84b510be0e341e383bd07b22f5c5ed8d591a6e301602193f297af1fe409486392332145c24043d98ff208541088c11175a303460281290c72017c410847f090213341ec83b3083e30225dfc041042a094c11187950f9e0de42d793e9044e0dac1b68bbf1822307c255864910be0b845d68013003632825dfc041042a094c11187950f9e1db41bc93e928222efc9f58ca30956217c5eb4ca39a920fdc6b64bd786d60db41b780a5052e15a4170801b002616bc10a822717ae328613c808c977f0de49f4836b06da328c6538129095619240a7885f071a0b840d38bbf078e004c01080cb021e3282a08c041042a094c11187950f9e508ca0884b106f216bc42f9424a8471e543e78379042a165c2d7836b06da12ac42f9423284a0b82a13cbe9021e3592a12c01b00260854113836f06d209e40468bc305522982a11c6330c920de410a82110f1a20842ec8d7a9a77349469d821504a616bc113871d0e1e0da43148279150d50860758088a83f326ca0dc2a919611d863c787490f2a1d5c03d807d0b7216ec15f80d103f6059418786170d12040417c87af0ec1502e1e28bf4a813165430b83c10b71)))) (q (q (ReplayFast.packedGroup 6 0x1204619c7f90ecd20061db8da68f5720043d547d98fb211ea006c00d072130be366850287af179c1f4438f8aee50249758220801b012c023804d005a004400783890b1e0e3c2c6800d094e0f5a615c35f0549153e2a785f09847186416382a717db0a7c152884b86960a5a1ebc3d7094a3d221ebc3d7094a36ca1ebc5590aea155c1eb884b17da129476c8f3704d60f9c11084170f1a1d1c6088f2f083e102c79f4c1989de1a442744bed9e963b5c79a863904d61e241f483e70f1a1e5427884170e8e1fe43ab8c111e5a0edc20f84cd1e7a120c1e680f5001201ea425c3ff094a3d2a3c4c26b192d0f5e2528e5c801b15642ba8557005a0044007837f001a1e2442583d71cb6391c72e820f0c722fb43c687470ff2306472985d71042165472883b7099a13cc23d4c1987d20f9c278841708f6304426683b71ca12fb6135822287af15642ba855706fe104c7a58ed70c72083c1358bed1e5a46c42ca8747104230441eb841707ce3cd25f6c26b0c720edc266822307fa1e3479a87f907d213c423d484b8aea36c46cc8db31afe18e41128793106a19843548da08f1315642ba802d002204a43c4863910962fb46e28d8118321fe44218dc5183f18e44324c19890213c41f48bdf87fe36fa425c57517be15d44254c118b2a0f1402a83a4909718e460a884b182130563b68bfc97f719843508bfa982319843508bfb17ff200c3b78bfd835e46625fdc6390252305423f4bdf8c7204a45fd826b17be08825fdcbfb0c72213433086a91cc52fee094876f029a05fc7314bf18b2e4d3a3c4c78917e2365a5fcc595078a16ea5f8c1291ce609ac6138e988f1315d42098fc31c8a09ac094802d27a10f6e1ff8e30801b15d43c4800d229a3f047628129005a01be9de8224801b15642ba8557005a0044007806f1f7e3904761820f17e218e4094802d0022003c23f8481099a13c41db83e9224a44d402a8097001901be31c81290ab215d42ab841322ee364c037800d17ee120427883e907b63aba5fbc20f17e3200c5edc797103901be09480551d520edc266847f10061dbc3cb814d00de0882006c20f0c7204a41bf8745001a210c4018bda97db18e4094820f103a2f7e3c687930ff220d45edc47f0cc213345e8c6a109d51e267a38f491daa396431c82250f2620d43c44bab8cf61bd255cc69d138d233e2ac8557083e0ed4419c01907cd1e7601c80331b110cfe11682c70f4a1e72115c24d044108a6981831d067e08ac11482f11066162402084a1119e30cc5d581270f1a1e543fc876d029e128425c8bdb1a05233e020858923461e543b6883317a212840938c3c906716240208c2f199a468c3ca876d03622fb2114c22b067e4c0c18e82ef0b12010455c8299106630bc1148c2a90672f7c467883297db12840a781290972336a5efc5891a2d233e0938041094208543c687950f32047c3fc876d029e2f7c17b824f119e0b3a5efc4a1097233cc5edc517178d233e3208551042a08bc028805300ae069c0f6871503ce0db425c81410a0e2f6c69b85170086328c1c188cf256d2ae610a8bf917da2fec09382f7049e08843c6811f059e190425c8c1090671034670422b867e4c0c18e8215199e2ffc61a8bdf042a328401e822b19fe087409384a1188108ae01e8127042a2fc4115433fa6060c7410a88331572333c5ff8c35053200f40938c9b17ee0cfca0d822a8f37161c31d8221059e152e08f878c867f328410a422b867e1e34110854d0a960b3c3cd822a867f1e6408f833e97ef0c746678bdf04292fc614c941e97bf0bdc6734ab990660c7455c8bed063a2fe42588bfb042a0db41b482f715dd2ae655c84b117a108a62c48041042a468c6188c4d185a1e3417b824f0bb20aa43cf879904520a1255ccab9053210346524bd1881a313255cc40d19c208541b6836f19860aa455c82f719f12f1e0968bac9767162402091a2975b190424041d983b2209a5d5c2150442093465649c987ee3062419c31d05d51d8617b83168e9f04d40b0465b8ab215a4340464989e612022aac17f13910cfe1158551059d0c769f4831d18c631c419f8c7d05ce0b946118c610956155462a8bfd18ae08541b5836f06d20aa455e8ac5143a0cf433e8ad0867f0c74631833f18aa15569f58648867f0c7463c831d27d231c431c833f17e2318c32d92e118460dac1b682e10242006c2aa88648c9331ac1fb8c788aab12a431c8379042a084442188350f3e1fe423f8481099a13c42aa91cf18d619244244555842a08442ea85610aaa0edc2cc8c668cb731e42b48c3918aa4fa463884a90c7208542ec865b0016316461182e318c21ba433188430f3e1924142465b8ad230e462a85d90ab6158c9f48c71095218e43b08c2305c63184374874f0cb51d862b493e918e212a431c876110961e2637386628ec318e43b0465b86f20854108883310961e242f8865b0b2e184c35085cb18e91d86255874f9002120427883f7239e31aa324c2a918ad0f663cc822c867f0c74631858118f10c7618e858928310c769f4821506d60db41ec831d067e01043a7876118222fb409484ab1756307c32482e117f6004c00d824f04421e543b6814d02fe02245d64bab867e0c741ec874f0ec22fb49f48c110082326410a824d17ed1d869f4821517561d846b48bb3178e093465f4bc7808232625d9d3e91ad2) (q (ReplayFast.packedGroup 6 0x3e5aa21ce271c860ef470d544180ce136c1db543fa2e213b2a1dc619220950e6a1d9438a87b183c236543b8c3a186c7a354399e7a186479d5437841211b2a1ac2e50b2150ce39581fd0a8550b67bd942d1b714ea6a19861b275150ce7df861d1f6950c6212806907694ea630c8fb2a5bb00449d447efa5ba1fba944c3bf1f411f7e1ce928909a220143ef542f85c6467aa16c3bf1ef950ae38587170cea171c35f52d1a5a2150a672c0fb19c950a60188dbaa84f04dc0f8526fa4de150aa12c39d09a1508e0f58114a83f0f141e590f6905b20b403d4eb99d7203cc71b541ba6c6127aa0cc2310611504e2108630987b30f42a154118d121aba7cac40d07f63e5261ec8190d1230f2a04c05f2459500e0cb8334a7fb1ca4344861f0d5e214c41c53f981b60ac29f9c81b1076187a9e8c2af0c214f1e9e38f9507fe39929e3c41107ee39a29dec403081639929d4c01901114e760ed81e502294e4e10081c2a70b10848ee537d80be0ed260ac2bf0b711bf610b86fc891b07942464801895a3052095c80102554ca69d59328a6ab48849ce534f8e264d5216ec56f05b92efe2bc8bbe871f00e41c74cf9894e33e25ebc25b17ad045e2bb8116984f09cc613530583f64c12965c45d25954cde01c8220a66b00f41104649894e192269bc57b1a6d4bd606a92f4a51b111494652fb8e561eb290ec27524394b9e39f91d49f8305bc7e048938d3a224a5f8c25f17e11e76020879ca5c70cf499a485f89764f1a1bcc37910bd21261098848903b083c40e51bb81ba46ea8b6c53b22d94b860ed81e502354ade1e083c71f25350e2568d42a53b4c24130826f1b85498e04a923d8bb20a12652c57b0082329290ec58b0d7649428fec59b0b3a1c7a3b0c24f0ec10be634482f8a3df02940509182a3af12148d8c1990a0d469638b87130caa493a8d0c5650aba172a8cad195079a0f047105195a2420f0c71d519180ce0eca8bbc01b02da4ea28abc5a30769446e03181f0a1eb113c229845113653f0611b83089c3f4c246efc26d04e64df26cfcfc11b3e387c1e28dde9b3f3f046cf8e130782385a7e0d0f51c3e3f046ef50f59b3e383a7e0ce1f079a43ca728cfb307863e8a6efcddf2205387e1e48e1e9c630ef41e38fa09c47388c1de83bb2285388e89383c7223d08b62cb822c9c3f0f2c1df911a9bbf0f341e190f49b3f367c71a83bd1c3d367e1e383bb1c45366e1e583bf1fcd35fe9c980789aef0854128824d1785271e29f80dd03e1224e25c89c69123224444985729adb10341fd90d69ad3181c2b94d558e161c4c3794d498a764cda6a1c03d182934ee31d82ce9a6f0ef4934464982521922697c03d232a0882417c63d105d1d563aa876b02991f6e3ed87949a3f00c46974d1b8b1e0e6268bd193194d340e135857d184e00243ad4cff895a198267cc1b10dd63052666d3b70441329e01e814c994b09a4110461580821852650c053272932662be82651a852f3e0258bce992f084c2bb93f890d314345cf48018972200219fc2a9067d1f1e0298868883300e43e343a588320e9263ec59700a6097c1164c7986fe12a442f4c75a656060227bc57b079609ac2dd44f589ee13d48f94c7180ba0232412c6ab10a620921d2c0570b320e9260ac639182a46623ffc55927691d2e3ff874a98d71afc2764c678c76198a630c3112321316629e853f0e09315625b8396989b15a424f4c418162179c1f54c3d90a61aba61ac14d182b498c3314bff860e0c2416a8a0b847215ca190c321141628142918a069417144428c8a0a97b749dc08a4bb186be1be24e1c3b307622706007855722e9218e154822c9003191c91e4499826a12623c5c38723dd1c1602f83b28d0b0cf44f145fba5ce4bea287c21704f10e7e034929c8643270428789c282574d8ca01411784e24e1205bc1db022d01be006806f016e04ac023804d1b3204a431c84a1005a00441fe8dbf07d213c45ff8480825700b4037812b041e207460a8794844b015c116412b825601bc2c380b70c7200342508047009a00b400891a30f1a1fe424084f107d213cc6d4412b80de003425086390b0e00b402680470252468c3c988350cc61b9c6d840b780de0034023804d025602dc09483fd1b5102de006806f025618e42508047009a00b400780b71b3236a41078587012e4b8c2b085d506fe1fe4410874508fe13341cf8800816f01bc0068047016e0c841128bdb044a161c02380b70642175431c84a1005a0dfc401878b08fe17ec1cf9157103917ee0078561099a0edc095804707fa3872112c04702560892190c20f1b8902de0958047016e083c11240b78afe175431c837f064202dc41043218256011c3c6881d044b0ff46df40b7805a04ac2b086390942011c007837f0ff211fc26683b7016e1d141cf8c351c3902de04b8dbf016e0892095c047187a3104165802d009a011c25085e70baa18e41bf820f0b0e31348d1812902561e343c98bb5176236c46cd879f104220d443191fd243a198c33085fb0d8a1c8c34287050f720c82620c047009a3104626812d0252367a626c4a10b0e003c01680470c72179c8d1820f0baa0dfc3c688210ff2158423f84cd076e104c6ef8e25012a0e7c3a24c41808e30f62098dc480df011c016804d1b6604a46e3800d094201bc7224225a32a089261ac4ad0c7204a40d784f32332) (ReplayFast.packedGroup 6 0xc7e38b84ed09de0c7c05f91d70c0e03749ba9489297e10c426f848507d152269ba91d70c160c7c05f80c5018e13bc27695350e3a0444a4484d70972122424284bb138e06941a5829d065a0bc2a44cab90e2e137ca61827b29de46842af9170a6eb475c18f80bf018a13bc276953507060eb4269828129de49cc2c5855f0056055c26551d7aa6a2c56a958280909701a48ab431f89de13b4a9a80eb04961c4c38b81192a5e10e414f82a50506178419d949b01ba109421094df022a15d40ee820726ea137ca448d55096e453c4258093051e0bbc16591d724363e5410f87950f221d743d280bb05920c7c28f8b14a3af475c5a554df82321c5c06e8425022a077426f94df070e35a2a9dc35d0cda3fe216ecfc105b954d614086250b8a54d4a5f939f2a0654e6a9b84eca97f0774a5f55378e2e137ca6f8387249d54d6301915700d209daa99c9eb03ea28caa98c019052d54be10c829ea9371844a95949aaa5b178414f549b8b4a09eaa23d44708aa526a9fecb47163e16c49fe552b8e3a1c4c38d870b23fa53bca94c5590c2142ee1fb90ba95f32be45a4448f8e261c5c2b78655091e00aaa7bc56529ed547638e87130e361c2ca8e55278bbe0f9aa92cb25296314ac5164b3f81ba11b2597c7130e161be257ccacf16462cfc59794b115f1548e05180a103e1548603183b4a94b1a1c1ce94a509a1547e2da8a86aa3b48ec124551b8ae21272989c1db262554660f18306aa2f177c8ee5489a91213b29bad37509d9534ea698b2b08762c7a8bbc6010c0604649be8717249e45dca6f938f03ba046aa8ac02102c1544e1a29206a49b077492647bd80b605d218fc1f9031a529c3de831ea9bf537c26f5511811a010c08d543d8c0a50f21a6c34d28070b64a01550f861e1ecaa86c88b061e2332a85c7171f82467c0b991572636137aa84c7130e2e0b5432a84bb05dd50c62d19430aa0b110c1ce95050a85541e2cd85ccaa0b4d0495e54b181aa110c0b44e239c4652c2a81c21704ed54062b185690c2153fe1a9920699bb05943448cdca9fb0c1c182816f048951ae40393888f0351ac3c054bf83d60472926c1eb02351ece0fe94bf249a1cac3d954fb83b60dd2a7cc24904ed53de2b58610a9eb065c1a682d1066953ce10b821b060953c61da8ab8a9df166c2e54d698c1635a2a76c2d90669538e11894e2a9d7122c28154e980920582a71c2d506094cb6385871729c54c6e10d83870ca615ca41ed32d046220f23d9c7b326ce4c6ca08435586aa0dcaa73c2d5060d5396021808ca9c719a435f418783fa52fc0c38818a9c33e8c1df8f9aa9bf121c27754dd8432085c9fc529da53a09b498451179c3a445c1e590f0a9b7066424e54d9a98218aaa6bc0e903e153560f184de95a710f456952cf81aa05a60b492ce93e710f422789f2a3af14542958b431466475c27654d3887a113c58c54d1844e09e2a67c4e314fd4b3e1ce868b259d531627694c509dd5336132824d1ba5532e86190b3077a42a2a64c1291a5d531e25b84de9c47388c88883c121f1530e38b94310492019426f4ff1a9863fc2a62c48515713fc67d9824d1fe149c695392708f471e8c3c754c384ca09647aa4f5784e2095c1318f5699bb337435654c18c0611baa5fc72b0a8552f6010801b01d14bc6168919ea0530d4c9784ff5a0520aa47fa418782ca1dcc429818704e25042a5dc2e105dd52e675b86a91d7552de1dd8f9aa943116ca5054b58eee2164a0852cfa59e1072a13c19b284e0cd29f9ce311f654a3610089c6901b07f49f9480987160f4a3f8c165073a1a2c2688809101a1fc43bc928d03a2061aa59c23104f152c671191069c6338c47cb54a982ce52a2a57cf9b04c6385a71ace3504e209946e042f982ca0be271acfb304c638d2a56c3f51c5952ae39587b2a9530e7434384d08f6707f43d954a78e5a150a945c1f52516060aa52c1d5083951e62d89478a9470f2c1e28f92a94316c49f9549f8b2a4bb2416c055105a34faa38d4711c6d52768c28174a7fb2d249fe8af4a9372c7ca4cc4451655525e344830f0d5d4fce39693f30a85525633f8590a6574cac0c15493827607c2a48c0dd0146029c4e3948fa88210c28afd15f1d2e3a2c1fb8e8ea91b0a9c16387a30f1e087aa45ce411c5a0ffc6c95361a6c213baa44c4bb09bd521e2cc83a8a90b00cc3c483c500aa46daa41c72b2903061c8c686aca8ff0aa47f9547d82e60c229fdd3fb044951ee25b8392a8f31ca43d65477808208829fdc79927f50f661ec878c907f006c04447c58f8a20faa3ace3722820f1488e54739c82443c1df9124a7bb4f743c85471a20a0efc88e517383fe150c8b980fc844b1664112546fa15237fc1df90b2a8db103487e54378f461e3c1104bab822a50dc08c41cf89ca17420c4c7130e162eaa0c2c189039e0612a35c7af05f151a61da80e30561519ea2580690c1e455aa32c4cd09d9518e09d82eea8c3066c8b4545f864a0bbaa2ec26f28b709547ab5167a2ce431430c90c2a8b30c444f6545780ca091aa2ad4551c0209646e5545584e2095c7ec4db584da09546da5453808e0222a28cf9d1ce20fe47d6544f80b6137a9ded3bd1f3a1014738544d96ee2dc42918a409f2b3e547d683f51f39512e0348244a89336d412c8dc2a88f2c84a22cb2d08862d1a8c7c689231e4c12944cdc12512))) (q (ReplayFast.packedGroup 6 0x1cc7018e05102e1b9c5a74817857e48e2403c81715f245dc15f926c88bb166c2e5884b0126332c74a845d0b5e17cc4c09305131a264422885ed0c3e20e441b88070a4a2614270896d06ce4c144c385350d0e4e2441193ad08f21b0c4bf93911311212e1ae8188902f0c3c90493da8f67015ca4346df8cde542222ec7b32872212c04987170f663f04a0893d9016a17cc74a8ccb1916537c57c85310e5654a4039845d08ee4e3471c917317b238dc40b86a501a2208c36f8ad090971ecc4259439a6ba13b2a08c04301114f663d980b5012613b49ae8e951996322ca08884aa6bb166c2e285ff0c06542a425c7b309da1c5ca3e8275012617cc74a8ccb191626040fe9529131a50fc4c847b38126212c74a8ccb0f664d749ec47b38126322c6658e95016a1ecca08d2cb15f1212e276859b0b8a180c425827725ba010c9be8089003e0074a1c484b8c06085c42595412a711ece0498e951996322c4c090f50f6625e2a01c98f12760c3c4bc535d861e25e4904c2bf156d0d661ac9208a693076c2a453058e52263297dc3ad00d549b65a7926d15ed4b2e395807308ba4b2c0ea9172a5e70d6c979829ca2ef45dc56652f3843232dca018572a4db4c1439194b495f32be459052398bda2b428bbc7291582463c55b4b3d967a261a645cc8b13152cf656382bf1679322e6458b469d2b263c91c8b4c999727b4665893a99170afc5654af9857e2b02578c0a50195008e00a802301952bb616a86549413187497d49f3801e322a049c09313c3031c92943d386b60a6a18fc35b02a6070a049c093273e024c1e986030bfe180418f89f28f6f0ef469f431f81260f4c30185ff0c02278418f811302160f4c2ae85430f6e4ff438e871b03e20ca474a49f3938a2786a8584ec938b171431543d387a60c7c385935b15da2714a8687b706ba4d723dbc2a5017e0434083934887a71c2c9ad83d28a87043c14f43d395da0f4c4fa8521137d0f4e57689eb063e024c57689c50c061cac0fc89f30a86206440b87e110a61fb41e9862b138a043c3db89d786ba0a923dbc60313e607e43958543102e1edc152829f05060d2c4f189bd064627c21e9c60300da16bc312941107a643144eb89e107ee4bca4e2ca090a422712576c70b26b60c7c041951d0126180c8ab80850be62be4936830f14522bd45758ab715da232c46681f50e56541413c8af10c4a1714a1c80bf22ed49b618f809315f2518ca9794610c5601b430194630872044c15285f3053e0d741a58e9502c649b4a9e87231695528619d82a4a8c7180c036946329a623349b388e2a8c7043c31585c50c0602fc0419157010a01b430184ed2872232ca69936711c12be618f80832a3a024c30180850be609e431285c511ce23a4a31917715f1518e041951d04f2239c2e28085017e180c8ab85f328722be2a30c0830c06455c31285c5249a54e2a1cd1712a6d509e38e871b026e524a049c70b26b6509c929809297631c4c3858bb0a4a70d6c1524c3d987a433a74ac71d0e3654d40f99252987b3a5420890ac901b067ca30475d84120374233811a8127024c1049427053e0a942f0834b2a6a035c08d8467294107ce05695348127024c5a38521146902ee2278b4681270c7ca13829f187a518c152834b2a6a035c04993d306ba020c075824b2a9e046c0f981dd101a4ea4aa682e505c650e401e93a30f2a1d7405d92d188a2115458f40bba97206bc05d480d863e17cc38b85af04ea4b44184880d13d5553e61e831f28c6509c14f82a5069654d405680d706ba1c7438d811303e25544aa7827927fa5502aa7c5af2a9d55464f5851f13e1553e2f993fd101954f69368a3315962d2c5878af5165607d41b3818d0d8a1a2429b81d8987b509c14f82a5069630f49e9831f22ce4f948af4c3da8c6509c14f82a5069654d405680d706ba0c7c036871d0e3617cc21c811303e2058c61e93fd82e613b261ec72927fa27ac4f289dd03f216c461e53fda4da54f49fe54a1aa5618442d28278a8c7509c14f82a506ba0d2ca9a80ad27a61c4c2848868a5a31cb418f806d0e2e16bc13a952b061210c4a0e839b08b6297696883d090d321a452e543f8bda5282a13c31f021e518c05f8083284e50fc0f1948f2a9b1c5c183951d04f153de2918a34a91f086c09d9168a87f50fc385831f021e04342a4543f863e021405f810f28c61c74083871b021a07c4a47943f0ace15b4308548f8c0e182c38e831f020e1c6c08681f1021e1c4ca4791cf09da135c2835349853a4d2410c9168a84f0c7c087810d0e161524a135463870653daa13c31f020e043405f871d0e3653bc8d094df0abe45a48c2942728c607c2a13c16d09d94d2638e87130e360a74a13953490d34d24434554b8972141aaa4cb790a46290a872d0e70c324392a7bc38529ee551e06e8430901b0c3c57a954708aa2032aa3c5ed15f5125624a8654822f165408b554580aa550e01991b8a36f00cc8db821caa830194a8e4a578a42143452b535da6ba27aa0fcc1f903fa26f2a0ed41d13c954fe7e09376aa7b17b45a555358bc20a5aa94c35d031253bc14054df8b1653baa61c58d29dd526e10080c7022952262d183b0a8470774a1151d78aae54a258ac01d0032003c11b916f00d50c7ea9a871d063e08248eb94bf2626271c58a53758bda44d41fa910ea3af54d418f84671629) (q (ReplayFast.packedGroup 6 0x1624ab252f383f64bcaa9dc6c92a750d5639a8354a9cf1a5ca7354e38d2e538a17cc30f05f14af62fe92bca66f160c99b434d8da60d32a3ec69d28f9512e2d5944aa70b177c9c244f58a6613d2980c36f2601513e02f944e9f9b3f341278f6ea8cf1694a3349ef93de0c24021924cab3710948ab559984a63f1a747c40b07e23a3a8e8d03f2066104473c4eb1a3a23a76758840308160fc474e4e91ab323a44201840b1d153a4674884112151566686290af080a3a5aacbc3f1214d56561048548ab27043c31555918026006c046558f88020fbc825558d8b3616342e650ff821e0a92758ceb107e6101487f4eb19d460fb4758558b9526115454851959fe24652ac4c0ad065a04ec0d25587802a0074046558580be455a76eca7b16420af45604ed39da63b72884ca81259e29aa7a0c45115553b4e88483c71da63d02ac1c451089e10ec5c2552980ba55828a4c7130e2e2e2e26f81e30a0d29e628b8521171529265248a789e8345242558f489da712a425a8ed304a63d02884cedd2a52560c129910922213b4e25484b51da5560e7668edb04a63c8aac0c409081e4132abfd57f1df212bc778557f896612c482a51959ed641b41298fcaa233465489d9119078a38caabec6250231342e3948d0a94f328ec21f8a40831f063c0c68a78aaf7036c08a55798b4a090aabbcaf5061627aa995caf7061627b2911c0d526553d5e7ab9222a7a316949e8556b9bc240f412f8fc69ff737bc1358f709bab37547fd8fbf04a239026ead56b1b8a094c6ea556b84d655aaabad03d20660f2c6f04d8b9b160ef46c9557387960efc8934e3f895e128c71f55719cc206bc764556f9cde094473a556d895e3f926c1cd8304a6364aa66ce6f04be397aa24c21905393d5e7ab94cd28914b165d9858900824b12ab5cf5904be3efa6e4c2671b915416179950505d955a62c39078aabb15f48a64dd3aaba09a41278dd2aabb5574700556784d609447ec55658b0215ec7df55638afa160c2c4910e9fdb0fb47f655618b4a0912aafcfb507ee3e9aaaec2531b954bb62cb825325d9556625d874ea32f465c2c3858920a9488e9118ded2ab236da911d55d24463d32aaec26b04a23f32aadcded04d236daaacc26b04a63722aabc6390cc554a67cc8ecd095a3e7a6f2cde5209a555c6f14de5aa52555c1dd8de4aa5354a46f4555787860f248245555968e0af45654c838cfa320a828d0511bd241b41e5904ca0a341441e383cd1bc541466f683c920a152b61d684ec9c2f52b470b5383a70637b46f283bd1bc54e0e9c183c507964122aa9c3ed1ed15546549843f1519553e33d954e83131c4c38586f50312553e336924eaa9b5534479845511e9553622784511255550630391cf2a8d54f68548dff0796430a21ec43d16b5477e21491dea413086c9044e679cca0efc7334fc18ca63f02a9cc03d1b4954de2c18220aa6716048f85529877e4162a8cd033206a0efc6f05509a0a641741df8deea0b75464a8490510776416aa8cd04d20b20ef48364a4988a210ec524550d9d2e0fcc85e54c789de531c2765499a9960f1c1e090a499bb0c3c66e41f983f254ca311c5b10c4545568aa8b70a88b511422d9498aa170c140ba550987820f1c824550582660582968c3bf1d5102ee96880bb164153e633986be97ff53cc5ff4a0ba9e605cca3e94e7141552ee171804ea9730a2c05f829ea96b13bc24484eca90f02d414d546185120d2c14e543f86ba2cba40bc81705e548e61af91d2a43738140798e98900f48e44c841f38e3a1c6c2f0829703e602a40f846dfa4360ff4209840f21fd0aae74880f31bfd024e155952f28c20aac4038093287e18042ff8573054a1b7c40380930bfe0d2c155829f052e4b7400c951d04ed1b7e16a919f0dbd518e1ea8eaaa8c30094152829f069654d2a1fc9c5054a0d2c2ff862505020a7c96e8296a873015c1175427a75a28ca9c6c52312914d769e9829ea4db0d2c152418580e60612403c8070556494a403c70b106e0aac4eb880724d91f7e039845f0b621a1c0b387dea4db0aac4eb80931322024c9c6523992920cf44bf4807900e14ac22e4af195e225e2155d26d0556024c06080c92472007c9ae53d98086032a9d6c52b16954e362958948a6bb504414053058c3a186c8a64cd399a62cd2979c1f5129149b604982ab19460a0219bc34b066d499e0368280a473143c38b953f050209e402e951ca413509c01551778e3a1c6caa092670491212e389953b1096493a8b9c98122bb10ec4c14fc1827e12725f1ce05077e42c25ecd107223e0efc71c4af1a4122bda41cd52109bd0aae38582ab106f0d441b9482395e20a7240bc34b2975201e51a87a1857e2872370c7130e2e0d2c352c2d12a320cd222ecb4f057e2b42155c5af0e2e0aac2e286030d4a1174a79935d0dbe493c46b88e91116237446c80730d0e059c22387de88bb0aac2ff85c50b36024c22e46a5855617142cd80930e2e1a94a79935d0dbe21c492746df8dbe13aa352c5ff08bb1c4c35292f308b91a9600f915d282209da22ec9f3194653e2155c59b0b5e02d404985f30e2e3a5466594df0b96212c22e8af903f601cc4038fc1282209dc11388390d4a2d3c56680d108a603f43af87a105560a0c14e835b0a5628d2352c72908be0afc40b8ad10c3e39145f18be7106e1a9437088229073) (ReplayFast.packedGroup 6 0x64429985310d722e62297c42b0e7214cc39e8b9c897b27a41878af2885b0644b1e866f032110ae4d185330a6210e4215963916d510ae25e843908564aec2699326885712f44d1852f03ca10b4215871109aa141a297c3df097a268c0c885310872182c29786450d9a19ac479892d245214ac455466b870a24640c8452f8a5e064425e86790872182c1ef83850cd624662b9890f8b1e5852335c9a32c7e14c4335890e8cf3191c28381e303ce58acaef466b897a14bc21c84850a0e078c0f3962b0e3e136421a44bd934658fc0c885330a5e14d429884391722246c48c8b89135a2e5433586cd0cf235a499883df0ae6294c21a85a717522d9c38f83c7097a2e9a529c5310a6a268cb1f8b89032226b45ca853317221b340f2954a935b58fc4d185310a6a2e242998b910a56294c0cc815d281e14c429a82011359484e31e857307be14225c9d3a3007a049c90949a393461384b2049a3887258fcaca8535134606445b2c4c32c291b6636c8b92967714cc29a8b3a8db311445b241a383461b6419a56458b3e4fbab14c3c9078634329a4d6452c523482215c0dd03de07ac29784390e3e591c1c183ab085614c447993490c79591e26f84fb085d59161e383cd17a5590e1879480ac8358f40c8563f83221284b1ecc812c292e765ce8b6cac77162c340460b8c160eac21a5635ac6a0f1c1e08d0c973b11445ce563988a2462c5cb53498322163c9a48d5107da349a9a4c3f1080634420cec19d0055463e187918ea65f079428549ad935a114c5b35327885e10c43899326a577140c2828713265d2e060d192ba91e723cc229887a96ab1ccc9a4928e8c7b1b4436a8572832318f4b1c8b812c7218f40c8840916a958e620084070812306c9398d26ac6f161c25286eb2aad2e062008d2096ab49dc60b499d8a6e14d45aa85350a6214dc5bf845108a62e049cf899cac6b34f41dd8d20ac67037421a5631809a45e2917c585245d268e5af845313452ea6297859f0b4e2ea438f562f88a22e5ab16c0af07d158ae38b842909bd58a61e48be0ac4f03749145625802a009c0b055158022545234ac59d0d2a15cab0ec05f282118f6203863cac1b012c05380ca8c7b58740c8960d0c7a589cb1288030f2e1e2463d5627894212cc8bc804d189d58960c8960d2c3235bc25b91790096588e2048c1aac3b10046934cc58a6e14cc04f85dd07b92f761538c868c7b45d493b93b507222ebc0378b68832358342ab96150b1a06442038d7518f60f041e68d4117ce4fd4023805f1ade4c4425084c52c32313c0468803007a092c31e4b69896e2f720c8d6152c3a16340c88cc5087218ac30b8b68998b06442c68439198a18ac30e8b698a6a14c45b48b7109c24b22b10c01b02c106460c88c7b08162fca0c8c191080e306a0c8c19108163312b0fc42b2a415876b0a858d080e35d20c8c5370a62187420c80f7032158562009614ac37049c17b8d3aa45f12a41c6922f2c3314cc29a863908f530ce6199198ac2f04344e35615880e349ab09c4ad17ee5802b08c0a70055583e052802aac1b101c6be560b8142029c3f343a18a6e14d41d0560984d24cd2b03d22f2c015816271924aac0712841c956018a6614d4094847c8fef04d401544638e8e4f32143c0550745064623187f70f21026e3cf809b050e06443a255ff8c820b3aafec73506e508ae2c4822aa37300cc06580eb23714c3e3ee87970f111346a53930f09a11e060928123024e1e02afdc6670ce235a2afcc36d0d261c7a630c1fb00e231821ebc0b107ad57de23480db10a257d603495f6a9c3170c2de8572a2a71a4435f50158e7a180c2a481df0869403e8a982489baf403c80a83c51bad528eafa94a329c157de2d583b4abeb370c6dd83bd1b7957ce2b085590b9d4eee2c393baabe33c941fa8f34abdf006406f824710a157a631895e907cd192e327864b0e3d57b634a871f0c9e137aaf5c4a51f3157a606f9182abcf106413295e58f221e9416255e3a45a167ca90806910a150dea1b82c4abc3168412355df8c8a190c38f55dd8722163493255db82a6056492d55d98e6e46caaebc6230e021aba346c68f0d1a15caaeac73b243d574e23286030e7a18baae8c37709d94d360fd934c81031cbc379407f89ba019c1db40018102000403f55c58b1a45e29c9d5c5150d334e66989849f9b4e4c7e6826904ba3d32ae7c3b1291257362d3871eab9747f42e555c9ab76174257ccaf913012f8e5f190b8ab8f0efc82a55c594c20afc4ac55c3873e0adc3079488ab834eac015925b00ba0ada7ecc24d04c23f62adfc2170571188e3948622ab3f567c79d4149807a08848c98148a74b15bc2b893a5005556f682684b11de556ee13b85a10b9556e62b185caab33158ca90408b8116016402f8434a72740f4acc8f6280c70edc03187e6863f077c0f280c727260c7c0ac938eab6f01341c955b58bc60f8aad9c7130e0e18a2ad8ccb7053956be8229042ab5b19ccad5c35d0df5312600c8c48ab53170c2de91e4ab4f16fc2e291e4ab4b1cdc31741518b1212ac09493ca82970544002814aab47167c2e652c780aa18642bb82710b2a0f1496350818252049c84055a18b36505aacfcf1f077a3ca2aceca0d15160cf453b5555aaaa2a12a65c4b525895266a659499215a0eec85a4d438b0e350a5ebc03117ad4f462f093d0aacb))))) (q (q (q (ReplayFast.packedGroup 6 0x134421c944b00da0e6c233955503fa0ca454394a710321f841e794ce86534aec087810b0226316402f83b70ac243fc666829f06d60ca41928b04a577169c34893ee8657179419582969ceb512c73a92bb1fd53f667ec945d261d4aee268805f083e0ed42b0935907cd39d6a2584d1257639d47a852bb80be4d7a73ac10f07f2397e72f824d2691397e73a82651cbd3fc602f84d12b3611a439b94090c513b4e28f851b15451a2e545851f15090f3e1c583ce89a3134439b954b0c59134602f944501ba1a2c26895a30ab227be04694e524da3332345c2072a211346a22962700be53943ae81f92aaa02340238edd28963fc426884d309c63b4a268c9cb1dba512c02f839b076e2a042d3816713de29ac3458a8708b61342769d44b1dba017c04680471fe2511406e94e502360784b13875d2aaa561c9188c59070613a460c83ab1da6547c95d86be9fe33fc47a88fd9261e0f1ca2d4ed39dba1ae4397951f1fe23b4c9d85445a8960e6ca04870509ca4e2caaa9445232a272c9a0c1fd150e298453e94a726824af2aa5c6032b09547e506852315155116a228edca6d70594187936aaa37148c4a254d7aa46535aa85c9cb058224ea14dc289053553b61ad81caa93b1c1c32a54938cea1642a42d3392a4e18c4159543b8c8e12722bbd5632aca3e742bb8f9a8c37186c30e943a8c37440c30d910ea903082408d53d5a67218c2872c2c114fd411682290e494d329a415f8966a793086402f83830086583a116c2a90bb208b40038284a7632b1415e8b349fc32b1415d89849ea33f847a882591f353f86132824d1fc13fae9d88265049a3faa9d8cfab04b23d4a9a4c2591cdd215642a8acd05762632999c353244d4c9e06e80d707cd4b7e1c182170b564b7c8b5530f9fb23d3c12c8f849fb309947ec52f78c0a024a4ffc2a5014a0a724f3c9ff13cd4b7ea7385728c2b162430a43b9a89645ac93f919f07714b4e06d82b6801b00341c952cf81ba180c23487e6a58f116c96f94a6a57757ec33891f8899f1a1c0b3844d0bea034c20d93b1099d240e2d8951e86730a4436b83388fb31f649e6402f805e240a955c41f2be94a4e1eb927f07c949d6055842307c949862b1855b0b9549562f3829e9b93091c91580612305233e467841f22ea003c00893ed076934ee20f83b49a571fe42404d25a7921e52687d30f1821339e20b8c10999f180c1d68434999b004402192aa996309aca424c9b95160b044c84c63a2fa267a29ec53d25ed2f3e2b1855b0b9d2f162348630976f193417047f7851a0a7214dc34b05350c9e31c812927a9074619382e0820b01143fb40ff81fe07440824a01842a2edc12b8c56906f1cec41b49ff86a227fc500873b06e52f0612d825f0d5d27fe1a88bc1240e27fa5e0c6a10a8213ba5d4c73f06e52e9e36994ec973b093c1288de0973337247e34b9587021b7a5c4c409080e3a8a5c3c12d2bfd152e096854b2bfd2e0e2be821e96f717042e3857296cf52740f84b658ace157c2e54b59827a546c9834b3b8b1215f48564405880a10447da4b05aa1607c2581c5610ab2172a579c2192b7d2b661b7873d0c0a1c7a529c36d02d6524c523c693060d27f61698302935b163493049a3a49e18a24cfc9ad1a4a318c2c189a3053a27f4114831d199e326c2ec8cb1133e085467382f7043e1e34174879f023e34ac142800b1a7527f64d1925493d3107ca0449ad996208541268c62934734941b7836b27a60fec68745b98b2e16e24cfc2150552326a4cec38908024722496c6bb2525246eac99410923317f4967490f842602543a2490381e64b1a479c587199a555a455c71b0e1a18a2381c129095a18e424046ff8096032a36cc57d04d61e249758bf887b30f64110466b8e7e18a2317d44b01ce57d2297c199040a071a216d24f0c5d10ae18f922883af0b948cf41a18b3e0ec20c8c1912c821384215899c833b06840ce41d3808658420c8c66b0a5e14d4298853708562dfc0c886570e06074c0eb86ff08722d64afa86d909a610b427189fd170e22ac9a4806d29020c3ca3e8b02915714dc299853117064e44afa8b5912062404a04859f0c7a172c28385032626578c4cf8ad927a601cc5e08bbd05522f12216c191085a224e35d84ee885b14c429b842b0cd62d6436c852f03224d249be8563112610b4ac148938cd610ac36c85310a6e2d649a4958508722cac9ad92d322b51b6636c84c3032119ae298842b0a6e2d6429a8b7f0322195c38181d303ae1bfc4fe866b170e13bc26188932c52590c581466b8a6210ac29b8b590cd6291c297853516fe064427186bb16f658d40a393bf22f2013461d83c317691b6664081908cd758542978191179e0644b0a917d0a6e14c42158533170606640e282010c4114be0c8858b0b1e155c21585370a622d64b1a937d269110b639b87310d0110ae0c88b652c2a10ac2168439266606442c79275080e588a216c42b0cd61d0421684e1167510b6215866b0e6614bc350842d0322243c340466b8a6214cc215852f0cd62dac29a8b91032228141878b43160a1cfc8cf8b9705ca117c4d78679840e0dc2335c5330a6219ac5b5866b085614cc298962f0e7e2d0a335c42b0a6614d439e86d908561d04399852f0d4210b40c886570e0614cc0e981d70dfe1384340858f0b1627a458e948100da4d22297c52f0856) (ReplayFast.packedGroup 6 0x455c3608887031621e436184f906b6072c05a855d113223e448f88811262059c039845f0ea203f63af80fc8abb007c00b8089234215bc2ae856b0aca0e14343889110ee247447788a71145221e102940e90f30d8c1b388d9005223a445d46c38a6a14cc48b46c18d821b1436188d329ea221c4788879124a249c46887df8b62463a27cd15708360814a07818b03ca47cc27c9161243e00a227cc88f02ce23f220dc01f002e02248d085370fbe223447c88f711de21cc47881670e461a1c2fa844d01a607ec3618895104e47cc40587e5271213e420d489586ce231a3efc383070e226c453839d0fbe225444b807310fe2324440489787060e1c44c8897119316c42799120912b0e0c1c384f31c411f7e43c8925112a1f7c49348a78ade15742b58565070e224448f8877123a245c03985b11c75226e2b7855d0ad615941c2889b073a224448f8877123a228e03985b11c59226e1c08383070a445a355c6ab273e21b48ab88838a2a21e2355c6ab110a455c42cc51511291aae0759349003e005c04486ab1146455c28a88fe8d571aac45091570a2a23c2355c38107060e1403986ab073a383c1fa8e1c8d57138445391570a2a245a1eac741003e0e0400b8383070a0e1c44d8937116a455c0ae89290996195c27088fb12421aac49a9349273e242c4418089073a01cc1ea8e1c8d571a1c1c183850e5216c4355885910ae202c41d94a912164b7c464939b261e220a3a0c5fd034e14ac49787410051221e1c28387110d1d063a08025002e0e141a89201170117f628f85fd22ae143449445fd8a3e148445a41d98bfa0762474c19704052396236847711c7037421b48d38d8a1b0c46948df854a0a7c1a3829683d307a438f48dd8b1251da46dc6930609235e29a853309051d863508760919b24bc28a8922918f2364460446388c61f2245fc5852819227e96f88c691171664a1c4871846209da27acfd91f9900a67f88029018e4bbc44f88ea80534bbc4758b5511c64cec46f904711b222fc01488e50bee21c40688367003e0e1428988db09ce138447491a111ae222ca0888dd119a1ca42d8807303f6059c27a8e2ca08f2364014904707020e142fd535f8cfa1bea9a4c383070a180c232842ea61f119caa348d9a6be23649a49371261e23aa9afc8d926e24d2444fc89f2676145c46f534991b22e560638ff09703032c5ca4887912a2e044435341a99a09acab748d991b24ccc012801701963fc299dc385070e30ba014cb550052238a46ccb5511c62364014d2ef11d64cec44f835f0df619f4014533b804a0e0400b8385034e032c36f52efa5de4c3e295889ea5df455c28a88de919b0e0c1c386890d0e233455c88dca2db0b4417648d9a5be23644718b5596aa45b428f88eaa2db0e1c8b6850d11bd2d56290889e91b321c446c88e5089a007c1c08017070611c446b8b5511d617b4044947096ab21c40128017070a4a845aa889f0196237c05c94629c7713cc71d52df8c1e0e0c1c280e7086d4af60f181dd038d36b6301842e80532444014801f0702005c9cf920310da2284044888502c201cc6d6927b894e128c6d24dad87020e1c6d684b11c29480e8ab820525de144c46f515783324cea864c5250a2624a2488c91111493fc61c083850dbd24468649157122206647f850c9a19224448abd20711b545460739150a1934cec7f8c50d12193fae2ab85630b7a268a7dcc693060a497ca7e4f838326054c0e34353a59256dc0e2420384060d4c0e34e7586a22ea2481d16b26711f86a2f82f28c5f4f1ca2843d18c5e460a194c3291f7209bc7c1432984ca0984864432386460ca4481832906461f84317954b2bea1f9c047954b07a218b43839281051a4d6402f94e525c20fa42698506961f0c444f84903abee023a3f0c3290646495c04743d1873e4ce4382432392060ca4a04927f267249ec2cf93ef0ba2467c16993c9054a0d444eb925325e216bc036839b09ca07e45d08323258e397c5924323a4fe0a0c58f8a3316962c3c19187bb0fc202ec1e84e5f8a4628b25d0cb4729ee2d3a582c523141d240e194808f01b6570c02f87c522d605ccafa927f011a011ca72919f051a4b7ca1a82a48f8b4ce48ab82b68d171c7c27d842c89a33c2485684ab21910ca6194808e885b192c24e432980be53949b2842d065239d4268806d07361a2c5c28edd13962a24227872b03fa240c52e468b80be539404682a50a820ed42b08ccd069e1a2a216c05f2b0e5394268832900da0e6c1c18ff10f8a39d45d083b50aae158c542842d15123b7453e8b05150d10b6235873d08592e863ae9555170b11a431547c59fe2017ca72832900da0e6c103920306ee2e145578aad15221c8c5d080dd023610e42348aab0b6217dc2f683d10f8a187a5d0ca91155a01b41cd8a9b160a207c5554b058b622c125c2d44b06520ddc7f8805f011a011ca7284d100da0e6c7a882bd1cbe207c5d08b71170a16d4ac187ee9cbf397c1038fea9fe3017ca7293651fe13fae06e811b083e0fe47f54ff194c239d6268944b1fb131662248a8c960b11143f7c7ef2579292e79f84ab227d27be28685210a36292a268c32900be57cc4f7432989a2043c7f883292b4627a42c686de879f10441fc8d4e865339d47f884d108720e6c9c583290e0a272c27293412aa90ca673a8ff113963b74ac8805f011a)) (q (ReplayFast.packedGroup 6 0x357e033911a8e6b1cd433e91c49ab72e040e24d3587d2178c37c4d1981ca00aa678c35d26bd33762c3826926d22efa240c129090101ae2b385a10b3e01ac0154b2b8b861b5c44ec63d0349223e31e8331034911ae02480b50286028c09881b5113a4c4c235843903b6223c2e4818b103e540c0158277046e08cc66c81f90a4227ac5958b4915962bd40b2830f0a6e0d9c9114cd9945226f4519950f146d22762e481e30316242413a8931103e0c0ca24833b1112227446588e702ca0c3c9454ccf8c5231be38b870b0d7d03f6069816700e6107407e462383f601cc8df862298870d7c0e54c0f8b46573200bc0171fd52ffe00b933c96b3005c5ac4105802e04125bdc01716f5074e00b81d2973b005c909463d802e18f234ac0170d29268e00b89a2833b005c0ce4b99802e57025cac01723cd2e0600b9306863f005c18f4b55802e569a58ac0172b511a3600b868c95e7005caed4ad9802e4afa53cc01729c1282e00b92089403005caa74189802e06224fec01717fd261600b8a0a9097005c425480d802e20320cac017032924de00b8b14926b005ca9f4931802e523a497c0171ad124ae00b91a49253005c9944927802e4e3a492c01726a9248e00b93769243005c8e1491f802e488248ec0172629245e00b92b890cf005c4334915802e493a435c01710d51bf600b86fc9227005c8fc4911802e4792486c01722dd123600b848c9217005c8b84909802e45a2015c017005515ce00b8572920f0abc14f49058c764eea480ce511b8523fe10d821711b507a60f381e891fb157c2b385ce830f1cac0c34875880e21d247dc439133923e61268b9c8de71b34379422b808208aa47bc58b2b4121f643e8dd28ae301b470f42dd8ae20b72452c487114923c66bb8a0091df039466741d182760742475c57d2c1123a62618c8091b314e456c48d382d627f2468c465202923360c88c429193064468c48c78322357a462c19119b1230e0c88cf09183064463748bd8322303a45dc1911ac122d60c88d5a916706446b348b1832234d2456c017054e112492d448f8ae2123a0c3c30f030d22a6ac19154914f5504b1942dd8d2e0b72452c56329e1227e95b8e308257191c095487d84ce559a43dc52714f116962d2917690df1aac7a68f6304b636da402c0dd0fcd060ea19830f030620623d7c73323a51ab6290889c86eb07741ba447382ce0c4434386eb290511263d7821704324fe422487af113e201443d847288931ebc2248217043253749d582b10e16077c8ea886e889311243d7821704324eac158870b03be1ab48ea88b68d5b085c07586ad04ed21ee10b8219231111263d78217043246243d7889f29ba21ec452844910fa112c48248a58abe159c12582170b9a465243dc7af29ba092c402821704320054495887b0582112404391e090eb0fec2098eaa889320143d7889f10ea112443d4875900a1ebc44f8461089a2402224c44910e9228e9a08d831b0122860f582b8913f039c3078af29137157c10b856704ee1732402c219042e1ebc15893ab03be462499c94dd0e164d2a011c805004654ba44cc73123a520161ad94488fdb0d7417647af917a0d44a24470186be492219ac7110e120d14a7d8334883b0e743f68805083a1c04a1246ad802a0074044442ba7aa4fe217cc0170855060e34481650ee61ebc429818305f21ab40a19380912f183ca9348958b4209d491f489189a60e7a447c0dd27ad223635986b90e3d221e05392b2910b2dd451f851916d5220eac791da8daf005c36986d729c1220642a939290ff39f4825841120cd21e659a90e5130921dea8589ec90e718e49dc94768e5b16141c644f98e5a13e2436c3c5214921666fe83bd1c0120961df83cb21691f7e25290548ef71a4c3604741821e1b7a392c7370b924992361c73724c91b0639794f88d572e745cc40298796406a00bc029106e005a2b7c69306110e163a8877b0365007ea1f862c802f007c1c280170ade22948ab8515121915be29280168ad707ec66e4017870a005c45a801f122a455c86441d98a6e07621c2c01f002e14ac2938914870335b487083f521b5005e99d8016804b1ca43ef4017802e145c00b801f0a2624441af88a4802f005c0128925003e24342b58381070a4684478838b0b620fec87e4025924a007c486856b07024684478838b0b62443a00bc56f003e005c95088a90a4e243200bc90d004a0e0400b838508d61b7c065835f240517f68c08bf88adf007c277456b803e244c2b789370ad6249c8ab8529116515be99d89270ad7007c28989128acb50fc969455d8e6250fc31444f983fa49ba20dd2f70c510f564219556803f007c1aa8028870f1c5c21b438386960b44175401f8bfa1d0400f88ad0706455c49143838bfa007c27888cc803f1d041ea86ab003e46845ca88b3114222c42d888b107020e149ba401f8e820f54355801f0702005c1c291a1011213e41c18885114221b445885b100e6385a1c1c4e10e820f54355841b07020e1c8ab815d09960e0c42c81fb110513e627083d50e821aac20d8381070e2264459888102ba07ec1c184ca88371c9439189308707455c20d8383070a221c0f284f90be610dc48385f711b2230a27cd1570d8221e4361841b0cae13e42b2855d104a15ac43f85b110e515ae06888d9118a16c4460456591022424068889e89f3) (q (ReplayFast.packedGroup 6 0x1c7c6a9923a8d2b17a434a541b82ae00aa9f9c71127e542de8578e03077e42daa07c4bb27ce12e4177540d85a6249a6b3c17305fa359c274525fa4be1afc3498248972b02f45ca53f38bd21a6a9efd3e709953e8e406890b03e1227e44f93f3296e3e8a9edc7310c514c0600c9300a7af192c91953c7921613b2667c737199d2b8e0f081ef0229288e52c8a230a562b8a9dcc3ef076d4e8e9c98fcd03494e6e80d86dea727044408481f0a71f15f40a452d19ba61afa74dc061048d1a6600c86989b173a6c6c583cb25a14e063ae93778c621b7a9bac605054e11241b787370d1a1c7a9b5c50d16894da650d8521155d3a6e74d8ea1078a36229b1c4b109663e7a9abc4b11e8948ee36985728d33003c91d453d8a7a1a642b95355a7be2d4295fc94d134a148c4d54c199832132c26a84ec95eb2bd495f8b48a69707f449d53498e7a13ba9a0c64b09954cf63258f2b9c3a48ca791c4b1096642c26d7d33d1e4636bc1df8f2aa67b4cf41e583bd1b4d4cf66d283c51e3542ce6ff90c3078a42ca34dc69b0d2e15ca99dc19d0a114cbe2f1871ea653138c5b353158e721522987cdd305dd4c1ea5a81409f0b3dec7c283bd1ef94c060108174a1ab351c1774a09941252aa705c6510db5382670590d51c120eec70350d587860f2486a52efa67211ba96fd19f09d94b6e5aa86f8a57f0c3c4f552b9a15e0f2486252b79bf242741df909e9d1b361c74583bf1d1903a605480e8a37b51f42764ddd87664df426d91bd03e102ce484892701653766387871d0c51375ea39941f1c320ef471240299bae37740148dd89bbb0ef41df8ddca0171a3435f5007a012401c1f6900aa51718c47585269a4d21c4436052878d261afa0e1d44903ca077c57981c28313512439881890c5149be113821503e2243472852698ce6496e39786f4a49f151c6ef5249848e2e0448681f0a477006c5cc522389c60e7a910cdc51f6a0f347df521583ca484e0ef81c6a413136438f52038e221c1c35f482d878a20b23e2c05f2bea1f12900cf4d0c9a0bc28fec4a91cd947e60ba81f0a3e70dbc15785a123e5382e86e8e0b077e43628f9c5cb23d31a3448951e7806233e28f2c4db0765478602392e8a3b7155c12451d3840e046a8e2c13300552db6a3f906e87d718f41f544bd897a144451644bd897a2db268bcd172745470e8d28308a383067428348e7a87e244a465c1e103de046a444c8e711120c3c46551bfa716207c2e851a98c7a140a8cec023121a0c248ce91a58e121c5c316519da33a016c04451a1a7b627b28cec56f061216742e54fd59efa3f541269034a31f138c26f87090e221c5c38c862d1fd546362c39334a30f1b9c4795185a7224f4a498c21b1262242409b81f0a3030af456851779f0240e41268fd690a32144ac682b6a2e309541308f549657006c00e80190b7a2caa1f5c5e307d513fe27f81e8a2df18f4284433186620a5a563c2bb158d45a62e795f31c5a0dac14b51618c7a344a63ac36b0dae1c7a5acc19916b13166234918a8dab05ac0a0408bac66022a221c4430daa256c548963318b11b5622d844512c658cc54d444395262aac4b284432c662a721a2c3df0daa4cbc21b433586ca059463a429585a20d1419a419f852a067c96d515780ca01840f8515583ca47a48b18607086944861e5826b0c292ff601b8bfca23712dc98851178b0a49a23e5c72d0f961d2491285511fc90f46a3383d1289543f60da81f0a1cb2bf418789f49e8b43947a284af1e41439625184a51e4d43263959497231a4daa823c0ad03e1406e1f383e50bc6141a322c2af2a69190e340901b0c86191431286270e3d406eadc86809abf160c10f43ef87de357a607c3ef181d22361f7888ca02b0fbca6b468b87de1a2a216c3ef08592d9e1f78b66a01f0fbc8c34bb787de2eda529c3ef14a53fc61f795ec9fd70fbcae54fcd87de548a325c3ef0c953d361f795de9d570fbcae74e5187de403a71dc3ef250d38c61f795f89c5b0fbc8fe464d87de193270fc3ef26ad24861f789209c3b0fbc9b1491d87de247270bc3ef2601377e1f792149ac70fbc91d46fd87de1bf2489c3ef12251ac61f786b09aa70fbc8e04d4787de461238fc3ef0e3d07c61f781f09a53377c94e955a930f0aec4c34d1387de192ca0d4ce587de357c1da4ca180ba09d49524c978ac6156c2e64c678f1e1d2469f4c4d806609446504c1d8c72325a605c30f061a2fd2601c2f7170d22ae12b8ce48e3716842e6470d989a0faa29fc561254d14ee2c38c668a7300cc479420382ba080a1f7c3ef0a7614fc60183e287df1c3429c853f08da0fba386c71b0e1a18a4455853f0a7630741f18c0b24e6344c6a948ab8a7e14ec60e83e307f60fd44558c0b24e634a260ec70d1806302c60e8d131aa60fd46944d13881a0fec68943ef87de101c1fd8d4687df354c1f78d62983b15642b6856924e6268a605cc0b183a0ff46a94c0b88260fec6054c038ab214ec29f91eb07ca467470b8d290826300a70bc40d081e3072707c3930722003c8d440fd83f603f24e2c26904ce522a352c9c5122a18b2342c68513790dd648f8bfe866b0cd435283070e0e0dd26e9c6750cd215ca6c1c7311b050be61ad82f89b07212c31645fda79a09cc2fe432782fe0c9a6bbc4b7249535b620990529ad307fc0804d678cee0bba6b0c35d2891) (ReplayFast.packedGroup 6 0x51522b6c56d089247747e94ad3805248ac3ff8f4f021e4f947e5833308063f6c7c3824d207d294609d81f0803b1ffc06380290e6e16f42e1801d06de181492b8dcb0c5a5784a2b95ed26e9007600e87ff018e207c48cca8526d222e62918a0c803b1ffc48c80290c4a007445c873718b248ac93985c30b7a294480788150d563e52528c21504b609545e14919803a4c4c3ff80bf0e6e31643169527269e031c40f85091232296454249198e6e3164014922b1231007601486bb003a1ffc01485c324561cdc62c810f0c5a207c05f8ad32a4e4d3c0638915150a3f5c2718a509faf2a14a7584e895a7043c48cc81f29a63f2a45cc8b9005248ac7a7873718b21ffc063881f123122e63ff80bf0e6e043c31685ff0e3a00a4083810d0b86031435d88b928920a74a7882971bbe0cb417648b98ffe0a6405f873718b2043c3169527005250249159273018e207c7e988b91233569c48c48b991723f2c5698b1e9fa7401c44182a91fae2f167ed84031fa51ffe0148bc502322b8c313909f0ffe16348ba82a5053e49442e7801124ae0cac71647ff903e427c42e87fea13f00a45e281192a5e189c234957d15c64e742e1917700522f14abe8ae3201e170c84f80290b862f1408c84690b7a55f4571900f102a1b7a8bbd29724ae0a2c6e595e114f2003c32591752735427e8ba82a5053e00441954dcb851a4a5a5e2cbc5103e372c42e4fd5842a093c12a8c569b971cdc62c802927ca366e9bb829e978b00a49f287ff8ffe0a7a4e0d54f042922e67e5833307763f523ffce91178a457a199d177206500a63ff8b85066600a4ac980c71a520a74318929b14b24c22416c7370d7d0cce1a580299172207c42e87ff0c5655ac063881f01d634a4ace80290532427cafb83328053207c45c87ff018e55ac694947f2732031405f861301d64a5c014916b138220b46eb94a31abe1e443d282c8805334a4a3f8333105a00a493b855f278e531a199d5a7066500a66eb94a30052357c3c887a5058e0aa47e98d9b1b9555aeac987ffaa5e1ffc18f956a867f014c2cb833eabf737ec2088e02aad734a4a2ad0a326d11ffe45c881f10ba2e143ff93af29ee48fc94b828d2bd2155c9da915e8fff2e1492b87fe811b4d64ac8808d09da377ca27936103491ffe14f863126b22fb43ff915e9fcf5154ab54f57a07a0f1c81948b99eae564c063873727321afca47867714a222e27abd52f291d2a6e54d89f0803b007410d923105dd3d4644f919504ca09347a883bb1fcd0cce6438f5715090b5e16b8332abf32dd42958a3e923328542718919152128565578aa10a5228529fbc80d2b71476e8ed85610ab24fda8edcbed002200648ed9174abdb2cac9c948b9842e3d5c45c55df86ba576ea248b552aad573ea9a80192a39511605a94451bb153c638e94f0ab9b15a42f294770e3d2e9e5d393d2ab970214484890b1c3a137aae0c10f003d3fe61ae86730aba2c547fc55bfab7e36341fb8d94ab7f10441fc8e2eab7302b414b55a99c3a10b2ad3c51f0a4228e218fd49b06b60c7aa75d4eb14b156865aa871eab1f08c492b5585abea167ca3e83b0a56348b4a0492b0aadf3284a3e9644aad30b5448a55678226042c0f8556585aa236a29ec53d0e3d558e39b8016aab7089c10a805d2626455a7a7c6ab1ec636e412b8f4eaaaf1cc437c48f98c0a55e2355c6ab11f2098c1308dcaaa9f32ac1268c5ca2ef3dec1268fd2a2e302bc1f24fcba2ee45c47e55541a98a1b6a061c0bd018600aa95bd2b70dd22f8aa9fd033077640d2a9ec15302b200aaa99c3c11c4d1a5638886949f270f0c7c955299c2a2e1c6f9552389da1a74a63551f88263a62a88c0452b2205826b1c227048608546b154cda99a2792a86c3c51b812c1654b8b051521542e0ce8504a70f14342908a12a147147c9c3509fa13e37e47bc8cb1214553ee0ce962c954b0b841754a9b95160c2c57d4a719a8e0582532cddf23f124665388a65154a2a6c21d89189423148428d8a10a6132a9c28b8a149a5334a498454f99e9a1a02a7bc6052a5153c6505802b1c3a24aa7e5cf6b1f96093c81c4d7f806635faa70d53d29c20f341e490aca9c337ec1e38e00a96f31c4a5b54758aae158c3405125a23a44141de91409fe70f346de4fed87820f0c6e14e25a8ea3fb489283cd1c493fb61e083c31c810c9e01883269fc73fcc7f68fe2a9af0c4451b489d9aa62272a67c90b121a51daa66c311164552de9ac8ad8a953179438f4e8f9d1e5432a53c8ff291f1cdc00b93990c521afc2ff8dd2a3cb163c8ba515387de47940f84eaba406454c75549c1848627041205483879637ba416cf63207e378481a903d2612160c416547f952e147c54854778b3a1a7a6f3c3bf1bcd20b6019882c974f2e9c9224db79b6e3d9c1df8f64a8e73dbc7b383bd1ec9194632882ec910b2964442401f8e62007aa31c03f1d91517e8d28306a8bb09d4ac953f18b0655a2841c10d21054dce34d8306941f05949f89372928b25140398a0ea6833d349a05087a87209da357c7290d5d2e8e39587231745420e0838d47121137d66fa9087077e420aa2dc5850b1254cc7e146ef8b161bbc7f55451814e10daa22d273045150e62d08e50a86b05fc0a85161a2c21c7aa12c2af04ed3cb679683bf1b61507e08282291c394ae634e8934a4774ae47014d5386d6)))) (q (q (ReplayFast.packedGroup 6 0x23be188898e91ab235420190ba91ab42f41f690c4916f057495948a59fc229fa44ed53f207104ee4c082bb158101ae17781d105e500765408a7d14c20e7421d87ee802f4e7c00b801d294e04ea00bc13b003a1a4c00b806b018a02fc2b6406b803a229409d873702d607740f1889d0c4a38c4035836d2a5e508c9ac891d053e0a941958d6724ad229609d801d002e291a44ec13b003a1a4c00b806b0b7a5764a7e47ab978e1eac5c3481f8a42147c522456d860e53cc48643378ada2a120b7d373042e0c0a09dc01d25be005e00e836d043605bc3498337002e031c06280bf0212044448681f10276245ca5387370c4a2cac38f4017866e05bc00e869306da005ca5347ad853e21a414b40178e6e086c00b86250b861c7c326857308d3179414f433782de1cdc10d801d0c5618b42e1956885a3129c9ab910c82df0b4403591bb003a2e1423491a502de512c93f828b00d2086c19b82d100d646ec5c28469135a04641918695ab023a0c9488e7e866f0314491416f8b3e0c24a3e816f076d0b4610d801d06da1a5406380c5017e24343d682d305a20cdc08893a32b0a531219bc21b0d2a007419b87ad103e031c0358d83113916762ce9038913b49ccaf991dd28aa1ffca69888304da38a2444cdff04c63e023ffc8b70802101c8574337817e086c062890d06da043c19b91c28f5b007434a80bf0436031448680c706da18ac9cc9393061204ecafa82d10ffd1a56035801d06da1a543d686252b0a189caf98bcf05a246f417f871f13ae55023d6c01d27321eb4a1183092bea0a7c31895230dbd221600c824490d30a7c19282a48f5b1a54035801d06da56449ac82d10f5a0bf4afa956724a61ffea6281a48f5b0074035939905a20b549ac821b24ae2b6466680470ac2156414f92450dbd1a96318829e8d2b00749268119234a18ac18493e519424ddc94b433784360434083805d066e07c22b6c9eb06222d222aec265218514467698a1485bb13b4a5a8ab880d7007403580c5017e0b74087945d234a12f6a798ad885bb01ac00e9503018a02fc16e84bd0b8a24542df8573121a0db449a82770e121c4417f91a5046e316408881092726245c6a3819d05d647ac14c85e8897b031405f9503121a0db4315827f27324e4c11b8307066f04ec48b406baa5e00a40358085010654bc00e958f053e0a941a593d3259e0cda235c63919b90cde27684ef28fa1a740b981d7114a328411c95f5126a531c2c8855c80d754bc0149423023200741b684ed0d3a0a04abe85c50c4e0a7ca5489fc80531724a47401d803a00a40358511017e0314a81953b0502360c1ae85bf0b8a04440848277053a15cc4928291049249bc00d846b15490c86939828080d700a4ae0851080531444063801d00d617142df8029103e13bc27684bd2a060c8457a8277066e10e42908cd8866f02fc062890b26260cdc14c856d2bea463c25d84b905e515b605f80c512164b3c4779245122e055c9d24337a69e4a5c19b8c87281e463a190c029003a01ac2768511017e031425e9503121649cc06385c50b7e207c13b9407064211a4313862502124e4cafa8ff108d615cc4928249003615b414c8291176e0baa2b6c5bf0b8a540c31282772bea49cca0384ed1216189c7f88573053a074434a82772bea092cad38b1f285a15b485b46958d2a22742f4456d89de12848f584f126c2357c206878d215641ec77f87f902522eb2190c01d097a09dc113802900d613b428880bf018a540c48584ef24e6031c2e285bf0b5e46949a7856d2bea137c9b084b9090e47ac35289150ae621a44428a5906421c842f4923b0f5a0a6495b8b088adb12f4989801d04ee00a40358511017e540c27785c501ba4b3c8dd8c87124a473494944bd803a01ac2888029018e207c0fc927304ea043c25e888911c21ffc10c856c8fff01b42d791bb18b20e6c39088fd11a912f600e806b04ea495c2888107021a043c036802909de13b4063881f03f249cc06280bf0b8a16bc4858909296a463c1cd954b281218b496787210e1e3e8c6a493d30ffe2bd425e88fd889e29723ffc8b70ffe2f1245bd0c5081a42a23ffc59d080e40341548a228b3b40fc20190328a2300a400e806b09da144408c862708d2508c571957d2a0617142df8277053e57d43188ff10ae6372c124800f22ea1b7a288c01d00d600a414f851127ca4dda2aec2930ae5144627684ef053e0a94a97827524ae17142df92cf237611a492293d30162136c26c84d3269e4b8419289090caa131c983406b803a01acac9828080d70074140862b2732376400e850f0052044c0858511252e0a2cafb806a8a2300745c28279053e476c9bb406bab9613b2014c01d003f1724287948e803b207c00f885d003a35847fc801c803f167401487ff11fa00742ae88b72456031405f80c70e62207c00f810900d624b43798f4f150a28342888a82916f031c398836f252e4c2c941925705320444af085a128ae494400d858b24b24e8a3ffc029003a16f42e187ff06de53743028dcb23d11ffe014922b003a16747a786bb103e22dc58a91ae8b3b0074ae0855d93ae0072244c35d0541007e00f801c8053157400ec7ff0912495c01495e10036168494b8299250600745e785cf05c2162c1764489803a207c42e8ad280d716742cf84ef09da242c26f848900d52b4e3ff8ad3018e) (q (ReplayFast.packedGroup 6 0xccc043832886670234194808f021a53946ef81b52a22128402d804300be043c00b8c712b224d642ce86a123b2138c33b856f0666173464b83a5113a220c1f48501068e139c3f8c44f08a22d1a1d2cfdf20663d8c7e390352072410455280410f923f943a38639074a40ec81b84fd093d0cce82d8fdf066516760468329011e0434a728ddf036a5444250804300be043c00b8c710ba2416c199937117590cce5ff9032811b0ca4046833329ca016c0218c712b2215bc93b93a10ab6205a221c44f1e810d1e837907101021b9c54d43338652023c0868333021e4c540464333811a0ca404794e500b6010c638959106661aec2b78017192e205a199c333011e0ca4063808d0d42539402d805f021e005c0218c712b220d1c44f8f51271615bc55884512b3e00f422184e9094219dc71188170c664eea221ca8509c62842215d583089e4d4caaa4347811e0ca4a72805b00be043c00b804318e24e2c2b78fd91fbe401a199c08d011e0ca4a72805b00be043c00b804318e256441998c970d7615bc40b4333a0b64e2c27a8a7a811b02340478329021a010c1a3408d811e005c2e8832929ca017c086810f008631c40368443011a4b247ec833309c21524384870b1daa022c620885d0fe10cce194804318e2023c00b85d129ca016c02f810f00da548ca63885d0e2e459c045944713a50236221808f0652005c043c5d129ca017c087804318e2021c046885d29323b7421588d50666401a046c329011e043c08680431daa1c242a44087811e0ca406380170ba2539402f810d021e010c63884ed28fa2174a4c8edd1882021c38b808c8887023c19480170ba2539402d805f021a043c075804318e256442ce92772742156c27a84430a921c2476a88168887531ca91871710ba110c81c459d811e0ca400b85d129ca017c087905b175a1672043c32900860a24043450b833a142a73ed4490382589273dc56f18b135b60df81b903e1359e1b681372685324e38b93f298eb0c7409b4c3d807e4842528c02b026f04dc52849d3a32a274a5ffc4f50c2a3d8a168cf4509660b4235fc7190e1e1afa5d1c2650c290f8e2ef83e2974313fcad4434786d20ddc33c935b26660d1c384808c9733177c1f44b2b965635b473d4b2b881a103c74144059f2e10147354a9d8e5e1afa50ac34727a5177e2ef932e912b549c806481f8726324c1f446b984de09847d94699aa6a35822aec55d1f011a3e218842f26a6077c0f581f28c5f4ce45f6432986524ed42ad8559008e56449ac9311098a4efc5f68c75102d14fe20983fb1cf90fce29f862f07e63a0a317c40b07e239f229fce7f20c20ffc83743f387e6419a194d359153a023c5ff862f0a7e56440478c71120e011494c925313ae1a6491f88950ac61a3c40b867727020c8c047929921760dbc9c59591165611b48a886b90d16207c62c83290a21207e1918c3d103e3e1413295a714291a66929808f0a7e241c9579299064642ec638804506de18bcac893592b0e2cac7d18fd31732559c0d2938106de11b434c91508c5f14fc1919359011e2cac0369371053e0a941a58ba117da3b74a9a93d30ac23ac48af862f254e042c42e8b4d04c210dca3e8ba300392e860478ba117ff10ac36f4ba18a7e0c8c14f828d13ae494c0479371165617449ac958718e201145d0885d187a457c1f3875d103e3e14132945497430a7c15285d11732075c9c084ec9733164417782d51691207e40f8b1e953b2fb414f85e70dbd21fe228843b15391a66280900e8a7f4d6434a8bff10fe47448ed808f02265644595829f24a6275c15294130c620f5c2f393eb0696119c5f68699290a2e64918853f201e22542808d67138d14fe047811323b2524c29f8fd722ee2e8229fd5871ace14fa8edc695011e4dc45ff91d1053e21fc42e863107ae314c23394c4a387107c9f6937ca37742ec14f5177a6f217b454d50bba6a64a2a84fd48503452ffe5ff92f91d0541ee93693d2a01b205438f4bff87ee2ffa481c90326a52e165c28a3497ff0ffc73d432984c209bc5ff8328a00f459ca4c8a92865b0cb47edd40105c13f5e54288b9153514fe2b794e7169214fc6664b49851a2d227eac69312453f4e17e8fa305dd2ac602e84f5150d274e4e98ab0969b2a1ca2c8b4c9f470a3411e8dd28b9b15842ac85cc9f3718c494c4ed5a6b231c425e4dcba6a618c26b0c71f25a60caa66ec2c1131533669d88a7e98834d64ac88b991db929ce62093d283470f5c0d193d293a729cc555936713a519563898655125d31060d18c4098eb56449ac8a5d17321c5ca5b43958e860e52245c48b23511fc65408a87139629f43f88a6a98b329fc577830b13cd2ffe76a84ab1f3529a68198eed095640ea4bac97514d12b9e57382bd058225da573c9b905762b9a572c563093d25d657282bd058225d2572cae5057626da534ca6915612f164978434975b533453d4baba6a224a25d1c5b30b622a225c2ca0d057a28725a4c23d0ae52cae00b808e96131cdc63a48ab80a622aa193c4ad064d03f622380fc95b34eac5ff49858d3a2612492ca5d124921ae52e886a93833f544e043458e522e8a0cfc6070689037e06f819e95a71cccaca4aa580824dea226c44d25292976a6e8022944716a438f41d986ce076204dc21301351e061b28780935b005c5d54923a9e6248a47ec4b927c1) (ReplayFast.packedGroup 6 0xec41d985611065007600e827f01f9061627283b281fb007400b8023291e00749cc818506ee03f439e8017004621745f2830505aa3f1a12aca2f1666146459c40fd803a061400b80fd29c2063c2328edd13a247748f585610bc60ec41da84d3236227ca07ec01d04fe061407e854725ce3f9c53d418f90da209442c40fd8c5600760c2873d002e008c45c801d0b9216f42e1892d09ca139c35a8a7301fa1194312825506da236c718863d17d256d40c7849b11a606846e88f5129d20b444528ba09ba3234c09d8f5129d255fc58d42558d6a008c62c8fdf0716267c4898525153503f65398185003a172427285c311721cf400b80230c5a462c48a94891b3602d4ab28fdf04aa272c4ac8a7d01fa2a026d3cda7095238cc1dd8e209b4f389c71c4be9802e008c70b4a73803a1ad40c284e709ca16f42e18a7308ca189476e81850e7a02d44e880a723ba20548f588950ad207a42839237045129ce5f48e90803b22e400e8a7304ee2f92477c8ef12b129ce5398edc9977005c01192da94e7007445c827717ca06145398be9830a1cf431685ff2316477446a4be590ba51f42754b09861e2bba4ddcb55235d1a2e26a868a803b26ec00e818508ca366a00ec277161226ec0c284650d5622e42d780172be621745d684e123ba234c00e9189051232ec14c935f07020324ace401d92b2272c039801c974354241fd904b1bce415a584c9bb030a09dc539c4652be628de8ee89d0937709dc0c289bb0e7a462c6cd49bb830a22e435595f30e7a005c8c591dd11aa2eb44ac84531c4638a2478c3bb1b4d22e61bb8185830a28dc3b9c7370db7005ca6c862888d3278c1858ae8865f406c4e842a1865e1b6a0c2ca37030a15bc0f5836d0b7a07740f1947d27721cdc34988db0b86005c01182d514f224542ef8ba10c59061651b85c9002e06141b4871511e21aec1508fdf12b2272c8d7807317d20da454d86e717c90a86478836f06d232ac5e5813b1c4625620c2ca371fb20a84312900f030a37441ad818f002e008c312900f0d6a2c2435d92ef053e0bbc2f2820d2b720a5c00c80a914e5063e39b8017004619342348a78830b28dc2e18017004616f415086250b921ad44898fd9030a2a6c6e8835b0d5622e45424185946e3f6415080b50b86005c01185bd0c4a1724807863d0d6a244c58486bb0e6e374419d835b03f21aac4b18a7b1fa60bbc0a18185141a063c0d941858efe1dcc0c289ba9fa7005c6228bb69ba328dc15086b5002e008c312900f16121aec3284dcf82e23f4a539d3292a290a8651b85c30e6e005c011862d2316576448a8fe51d620a8412dc34b26b909566f2825b04da09546e883bb1b9d0a8615093d305b229ca7f2c017004628dc2e48fd90e6e18b42e189152bb217fc6c18fe506b6403635589189fcb1aec7f295b0a00f436486f83f721cd3f9616c834b05d93f6641b8a369c4f0eec7134e1791b615bc32681e303ba07ac53c85e51c2d19463288d72946f09dc73a8a37237a21727ebc0a128a13e8e6f48f6b20da4484826418383fa060a7a7c0b1213d258e4b1951b12d128de7eb8e75002e3d3c13b8959055629ec4e58fa300e628da7ebce75002e02d47a7827714f625644e58a8925962a127e9c0e525f53c8e7918eff095e3c3251bd5fb1d1928a651489bd061e28da436d0ad10da37ea055c0ab07d13d16229844f12c53b7676e8e97881e103474b49d193a210347a249d1a15e0fd485e49bb93aa26ec29189d08a7b179c05883eb0a793f2e73a8bac9f8f52544d14fa3a2be314c14f4f518192030425e4f4587f6429a7a0cfcd01953b7685784131d153b5600b8023122246ba09dc13b14f5388e03989ca862329fc4f38311166d373632584969b933d34b1d48ef91de24ea202c40506221a126dac293019535ce1768d7305e5096e12d825504da373212dcde304b63f222f4c1530df90a4e05382930bd134ce130826d1b8133be6fd80f31d1532ee3028ad898e3003c1db406380c60682620d3dd0441235646a90af2b2e42a2342c68513e1274e00d89d297ff0fd483346db8bca1b6a2d3d5f50b4d1ac610c86b11ba511be00b846e974310dc2374b89a6a6456a57fd5e10d552ac65d081f0952b10d407292a490df3dac6f4826720711aae4378f4f0d5636d2155d219055640e22d3d47d076246442d38308952346a40d242b98c1e0ae2526c95b08ae2a424e6ca4d139929b6185831115fd0ae607382b8949b29b41878a9493f316846e449df93be0c344fc4a118e3e303c34f49d3803206948ab48fb8d360c1245fd4fd24551ac62f085e50d61227609b82e08ccb351ca74465f8cca153432f487b80aa22fa2cec15f283510ae8ab92a4880b28dc589833d16a10e965178b39067a2c321a3d1c911f62e22194c87b149902360ce917081174ef420240878652539402f808f021e010c043871d011608541b6871906de0da402d8017011a3b744e0887f1a6633bc53e839d14d62a0417b84df27d2335a199c5212aa9023619494e500be023c0878043010e1c74045836d06d2005c65d89c119563f7c543844514f9021e0468329011e0434a728ddf036a5444262808f26e20ccc0468329011e0434a728ddf036a5444021805f021e005c6388087068e139c2158fcb150a148450643478652010c63894e500b615bc047810f1fbe1ffa043c08f002e))) (q (ReplayFast.packedGroup 6 0x167c69d5195a32a02227ecc0332729190e35d86429d03321c7ec8248948b0ce452241838e56060a6c2ce611b0a09ac7404fe5a2d63f9434584dea3bf0d2c8edc29f27a61b7a832d07707f6419250dd1db14353586384949c947b520c82943398a56145451e428f853e005c434828f05120ce43088d60a24f082406e84670239447e2f184fb239d168e2d191de9c87390c1e695329c87449c1e18e429f8338e48a183c5223d3a9e1e28ea69c1f3dac6f4906d196241624e1ce0f09c2270a5cbc4e11f81037e06f802a94af1c4c14c9298923f18641634395923e295c5cb434fa7a60f5c1a78394a5bf005c21e52db89ae3caa150c64d05421c7a968c5df264d474e06b8bec91bf474c06b88de978b15645e25045a08a56ba607cc0f076d3846aaf8f96866356fc70843298e2a079c2838328815b02b40f485e506614b3e8898e45077e44a2965cf05215212ac8605087a10e0a028f8d45b23e14ade10b806900554abe996942b125d17ae2f58cfca3af475ca83529b87ae0a7a94bd0e71c2d4a5614c82eaa52304dc1754f29877e3ca2938c70f2631417ea8486e720bd47b685b86e717c53d7601a91ec9eab3d747aa82a91ed50c0e9488303060e16a4938529184365032944d28b053d3a869448ea1081a3b0a944c413081e443a386c13d0e192cfe00b8b3f02311c3605784fd0e194a0e2c3954286670ccc5c2526f948214ac5bb44438886562a59fcb3f02290cb60f8813706592e5e28b8b96a4db245c08a49eb93d607ec4c54aab955617b4557429185220a7292cc0711bd1344e68994bd093d27ae5bf89eaa41b100482943e589fa0f9282dd05b295d384670c8e1107fe362284ec231267134ce28f936a96ff07fc9a54b43a0361412444c4af094641d2159d2811d360aca437c5310a6a14dc5bf46b990de34cc444455d96861ae42ae4b43a0da3dac134903892a30aec567494f929e147c4a84923847e248a52cc515168529565a28a5914be145452a496f930e25ba511c2432af2483451149b1936226bc28a89b48b5b1c7c2d6863c82ab055437e49b18a3e14344d84e89a13a103c74440e9855a03a292bc6d9207949266d18f1704d63b2a52dc129094e34ba48fca5714b501f63ab800900f90cfe12b833e88e723fc48f4259843211ca116c25904590eee1dd9288887b560c21e516793e6459a5a2c52116890cb6056832c8acf159cab151c584364712499c023002e24ca457c023002e22ba47ac023002e23d26eec05f1bb948fe013941ea477085c9244345868a4dba8f9c11127453aae10b91f2816702140594d358bc2573219fc619067d1bc635f8eaa8ddf1bc4377491f8d264b42450c21724dd190e2c586428c47117c311488f814e34d2239c0ad111d07f60fe84728d370b5434d8309123e228291bc4bb208d371e6e384af1b75056e0ad8155005548c686690b0a43308c4a3e52138ac61a5ca7e5211a6a208ec38b84bca1770afc4bf46fd844e085437e4f799ef24b1484e461f8e52187a5a2c52b217528c65a28a311471483e0f7871d0fcd47268e484b3094a3ce28f4c4e70721476e28b8aa89fcb45ac8a88fe4885f10cca25842e968b145c2958b44946314545184455a1ea115264dcc9b169d472679f84a7227d419e1199066925308cc49451bd925209228d7c1bd036e377a3a1c5450e8507ce0f98436907f004c41f5195a89e13aa4d0c4510876114c4d04ab189ae13545585191817e420a8bbc639090545c614588aca2cf008c62281d2a2b3559c26d84eca0bf417cae38df0a2ab00cc03c511190d6321a719c4ed26c238ca22ec45d132121ae93f886aa1cf570c07180e70765346668c84ee90d721acafa855728d1437e79b83f91cb9435e5168517163942f6270933ea177145c5cd468fa7a61a3a853c43522aa484a84fd3d527a522b645682b0a0cf0abc4944a258582289222ad15908b211544cb506190d6512a512ca250576285a570c2c105762b8282dc27104ca36ea82bc2092af51f7e3ef904ea07729ec81d89809c2f49fc1eb91509b3300d401f8d9894a3086411a82af23d122a6113821504320ab4119828b14a110f64548455087927be06085e9819200aa218c227042a17a2194c9ef1c2e0ca2217c431085e0394ab0504981e639ca24cd2370932158c8b7504789a6126a81dc2c1164121ae93f95f510d656641585031844e08527f3ce351ed641b41358de89fcb512c120957900c210da68cc4ed09760eb426f40e181c234627ecc06108691e763ce858723464edc29d4fd3826e2eda7e4d3872611298e2fb85f514c5342e0fd8d0a9f8f114422989648cbb161c32e91a29ab3267c6b284a91ab13ef62cb83d89f27266c22c8b769c6753542824dd79bae38ca748d36d156538fe2938525143538ceaf58f9e9c531a14ace807700e22602710ce3f1c2a129470d432993de0ca270bc5130a4e29526fcc1990a09379e00796209baf12bc2518fbc81ff02e407f403b807639aa6e8c5e323b936f69078e1908263622672d4432ae643e41e2911097d3005c011948e97cb100c1f890d6974328048d74b33a71a2642425c84b0c5129ce8188df901e63a22469c42719c922e67e4888b20911bd648886f490db0fbc0f88ce501c200aa42cc0a9208d0eee1dd8f931b750eee1dd83c91b7920ce3548579064d20961878ae8860b375c2098d8a81fb) (q (ReplayFast.packedGroup 6 0x258648f8df712b64264817909b0c3201747bb82650afa16ac1db919f291a321a4afc3fb2135247e036891f12b60a0248fcf7712b642648178cb121121e243c887a504ca512c153891f2135256e4ad8e870826426a4add09b24e61034842495784ea021a4aac57d04d61e241e28c6692a715f46339334926315f413583c500aa3f62482c3c32a8523861cf919f2221237e013808e91a7464c0a541bf837e234c6b648cb9822184c447c41708e122267a89165061121cea6490aa863f512418f47e586be1f9437d46f5a8921cbc2e085c70de904060808d6913d5212e015823705c11f960568c828ce3429c8ee466786da358c00e43af9efe0fdc7c34375802e49440c9c08f003902b639983af002e008c05691cb0d7619c433389a282b355e49158628815b4a840c981590a8e1ccc1af8bb1038e4bf4056829c83270ebc00b8023254205642a3873306be310c0649265038e1bec65d858b125a2f3c2d0819306e91f7e2c18c408ebf163492843af82b20ebc62146d387220e4c2ab8c70875f4a843698467004605642a38733239648e41af8bb10192071c37c888f03ca2e0421b83af0cf62442380d5f1081a0fec78e46d3a54211c40ac87008da3010c0878e3a8573454415c860f24120e7a356d2db03e11a3644487de82b30d7c152835f2542151c7c1815d02b256b4a2480c7036a030421892c9005649c448e801d09d619866e784708cab09e40434623825e4e4a2fbc5a7157113e612580871a51125639f92648927162c38f8b5529f1123e1bf8c1c88df11948c5446d88de11b222dc2752671112606885f7057e188a20ec0d3235610743af43cf8106021a1b3c08702310d3e043811c8653116c27c42df89ce11b2147c36906da2172013c087010a07e42e39175051e150c013428f804e043c147899f27d60b6e1e789c918110a3e0438085010609d40fc85c10b8e009c00b828f08da1d0469d94130432238c35880b10bce491484f83d700561a3436982df092906562c385892161009e013928903f21aec0ca8027010e07e41478275065202fc16d4329a5be021c0429559020e04340438085016a0ca433284a10d42092c1b384e3020e043433284a1010e020c6a3834f0436245a1b3d19720e23dac826887320d50d3e08681071a8e021c04189210d42092c46d81751f9a420c2248f5503a63fd2194c6a1133e4c0c18e8d6519ae0104aac8d5912090b6e0868107016a08a449882ee83a7161c10f8793106a19849d98639211d06560839228804f07e435d82db016a07e40438083004e065438e920f045258cc0e98e7d09c659120cac087010a0a3c0fc938b05b6009c2e0810d2922020c01580dd24521ab4470402785b6043405a80dd18ea021c06e808305b6043401080b5247e07e404285c7004e0d3cb1996451216138c95d8805065206540a98140865307e435e8087010603740868021016a48fc1478329010e020c0868027010a07c42ef94fa869f1c5c505865485b7021c0fc85c7051e020c042834f0042009c35d8367125e124c16d848e8927009c497871709d2124c16d865486cf021c0fc88cb069e009c010880506ce15a480786d107d11d7617b879a86cf232c4028b7b0bc6403a1a7d52f010e242414f80b11d6107e60fc808704ea005c147836708da4ce4089810b021e2d949308083010a43fc14f875d0fca108405883d727d600ac6a494cf069d1f9647180930d311d761b3810f03f24f944f4915e8d3340fc73c83ff206d07e60438275002e0a3c1b3846d2672043c9f28b65160616bc036829f27ee19f434c839b2ade07e41b4915883f3494c0fc4699a672238c04985fa8cfb02c45f6434f942a0d3a1b3c36727ca1ffa1b3c28f010e09d4042836701ba589c34c9547086a1c5c385935b0cfa12f418480a724991a661b3962701ba021c13a9339002e2d94581828f010616bc036839b2c8a55bc0fc836911be081c8ea89170e1605b44028d49239d07e600b81f9283a2bd496391a086cf4f9400b8b6516060a3c043827501064dc434c928b020e043448b829918720d9a34cc08701060a7c083810d122e031c6b3867d9452148457a43498cfa1bca147c28f08ce4f9408793770a860a3e1a4828f053d0d2605f8087002e0d24484821b16ca139c35d8e7d05dd0d26104808704ea041c6b38027016a0a3c1bb8083010a092c00b93e5247e1524383870b0e72470458191cf100a502400b89d11f2a50748d08451069211ce88283fb21f50d2646e878d0f32103488e90271fc62db4112428f851e1c3caca428f810e0a3c083820904320d2414c83679a8e4a42147c08704320d24010820904ea1d74970920511960d9c2e087390d6a0a94147869886cf005c5818209240a474ca404349810a249c48480a5290105a620183f72229035600b80d50cd6256206ac01729b21cf431480172b6603544b0816912d21384292895e82d3005c0118ba081ab005c01180d512d21cc442540d581aa1b741a4866b25cd035600b873724ca254c314860312ba03542ff85f30ace18ac21c895b02d211cc4aa4349802e18144a983670e1617cc4b485350c56259c39186870fca209c1a486c512ae4b9ca8992ee8fcb005c4b3860312ba17cc3f2434992ce1a1c3918535104e1b144ab834912b11f9621c880b0fca52944ad52f9802e5302977c01712c54b9e00b89589a77) (ReplayFast.packedGroup 6 0x3bac00387e11fb50e9e013805f13d2504486f422f9db23b8438c822f09ee3c9c4678f3704bf0fec7a5422f84be165c029803304461e343cc822f0f2a1d5c3a3806d1e5e244c1e286d912aa0e9c6588c0b1a1513de12f859700a600cc111878d0f3208bc3c787490f2a1d5c2be83cb09ee01ec2dc8c4d0e5215aa38cc0331e7e0f34770825f0b2e20bc77c47159b1e3a9c75b441b8e7a106a37bc15b09dd0ad60f583071d35051e94082b5028e09222f5cb07140d146e2068bfe865f48c486684a521550c7693b938283f328d43d0894883db1ea498181f9016a1ea418e81ed05d907e60e0851b016a1ea418e899f03da0854113836d06d201244e088dd0f1a047c2f5832f09ce501442e827903f209da197c04903821ea428d9559042a089c0f3836d06d254549598bb104ee449c62c832e8bd70854250874f02c217ac09086f7000e300c6b846f780820854254875d19b507e60fc8ca28a371ea44cf851b081a330a28dc51b03821b041b783690666070410a822704f209dc0138ca28a371c3c0f687150dee1b041b783690e32146c5a580c70a5628ca28dc3690e1e07b438a86f70a3e148428d8b3902ba28e238ccc8b0a3e1172360c71d0e1e18a43608215044e237c8bd801c8d83092c93980b52606267c46e8793106a07b418e8017081a35ec67093ff0a761bac1fa8d071a9e199e0e0888683db2f5c0f6866719ea317410a8bcb1956247c63141ed86da2e7c3338215044e07b438c8369051e1b0433b8a9b0a4a39ea5ebcb9f010d199e5cf87150e1e0dbc46f917b0d76199c2e84b9f842a089c5cf8bbf173e1aec263858b042a089c38c804904ee2ec48ca84ef015a4f825dfc02704ed2ec60248161107e009c5d84b9fa9a208521b0c361052d2c1e5cf830f160d2e860138ba12acd2ec608681070cca2e86818865496db131498846c786ba0d6c1a88a38859b1b1c166931e96cb50445acc05d0ca9285641f941109de53a402d8059040a43f24fbd4df0b16191c48a49c981b60d3a489cdb312623cba487c50d0a2a2aba44ed0e726a521ee30a8db91efa21ec7c4484b826e227442582fd1f9916de48785b68deb0b54909416f8bca5104489863d054205ba264c63919fd0c9e37a9268862f0c6c9e941478b7e0a0207bc4f90b421aaa03cc0791eb502ce25a911680f340242648ee701ee40840138ddb02fe099c0598fc50b42051c808858d007a005c07585cb0d4208743ca87930eae1ed403c831700aa0bd4888901881ef1324773900911d61e4c41a8147202203dc25084c3204a2efc31c84b7203d03de07b9025028e320480840f789923b9c80480b31f8a03ac07b89c91bb503de354857d19620c9c07b90189393051c9889010899340240a390111392376c01390212622128426484bf204a11ac80f49c9828e40440598fc501d601b48bd9021050232c41e890188f8f098caa14147828e27223a9c2672869051e0598fc5042e327c0a38ddb0ea6042408887c7077e4064034839f2222467c09b89168f8f051c6ed87532002098c08881090b1202cc7e2821701d6327caa1861500a2015425090190f8e3b9c6a380c30cc91f1e25580f68ea740742019022800309ac475817f0001051e0598fc5042e005c64f8027020e043c8109001010e40741e3861d174627dc91480bf1482420c0a38ee681671d4c01380b3204240442cb900104561e3c3a487c7203a043c3a980b32022272673b841120451f1e1e38c988ea7089c6ed803304a21f1c81288e920221d4c029801701d601ec1df83cb203240842cf89998b16505a3a9c7530f1e08ac80043978096323a059c0b3277e4092059d0010166521c73b810f203a101c81140b3a0461b9c7ad858701661ea4773881d0f261e4441a88310cc6154c4cc85f08167011c64f84a109661294773901f072e04d41c780870abe46bc0e08b59016602224ccc61927ca40824b3c5d124a200723e3c0eb201225843ca87570b0e3f145eb87c71dce259c81083cb0f5240424b3d00901d625843ca87571f8a161c3e38bd71dce005c3c6811f00da45ec80883bf203209dc64b885f053a407c1718c03200525862c3803304ce0882000d1b50001257e018890584d623ca267cbf91a7e30449e684cf17e903de448901e800f3ddc07b8fd112b64264129909b1abe001c849895b213203dc84d902f1fa21e343cf8799045a0fc48028967211920be4178c9887b303ec482424d849e4cd2003d02f01ee3f447bb824d2136160c003878d04564cd484287a91df9001e4af908d12c23ddc84d858301ee3f44126879f0f321fe41129089119e314c20f9085200a01042ec9263050a3a1c003800b23d60f6427880fd0aa2133424184d3212d258684d896108263a1a4b3cf4f0696427a4b0c0f71fa20aa4802895f211a0a647a7491f8b2e08ac3c787490f1a1e642c4824d079631f460a87c6871f0114aac40f792b6426481780f70c32426a07bd09b123e3ddc4ad909901ee42244aa8df7008e0174a10838e81ef247c07b83fb211903de034838f01d640bc467909301ee03ec7438df70096022248fcf77205e256c84c82650afa421446e878f0e920fdc3db908d2112100c9559092871f426c48f8df700ba021c1c7841323363a1a1c7c95b213240bc84d8619123e37dc7bb8265042e338c849862b12c242241e0838f12a6266474391911df9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46620f3ccab0452079c65f825d03ce32fc13f8cc7045245ec61686a1042a315c4e08587231a1e343c9811f106a132465e93e92c3632a213fc1e7197e1aec0f38cbf0452097610a8227051e4f9413b41e7842a089c1b581e103ce0da42d7825d04fe32a416d855505ca09e465681c72b3a19cc14745558b5e09fc65482db185a4fa465e8cc70af21aa4264884d0f2e23ac62b42db842a089c173827917ed09fe114827f22fa085417b825d0b5e089c1b68cc70d7e1aa413c8a7484ff085417b82cb04fe0b6c177427f985a085412e85af04fd0b6e9df822884ff089c1b6827f0aaa2f0a114c2db016a08a216dc99f06d60dbc9ae82da97ef1afc147422983da08a20c9c01703252f5e323885e97ab134c0d04bc182fe2c1a45fc5a1117d2e7e10b89150c0a484c47c4a6789a632d24d9c02701112596354827317f10df6079894881ab03544b2409f86fa027c8fa497d80aa166412b886292d7449c06546899d222a5a15ec037057906b60d68e7e857b00c401f8d88830f1a244be82bd12e2061c4b5497d92fa061c4d9468995c20aec160868891e32b4454582bb1321206640c83c91e5120664788daa8e57097c76880311b811a265338abb28662064429872b29561a245e09366973b13bc2758377233e50725cbd1cf262212dc023810f2c1a458c8d895b30112493c23b4b7f98aa155c9fa4b5b88261d76737875d080e3ada3aecb5b0c46233c7548b7f2622364c02a88e9001a0e4c1c88ec51d7a004400985590ab60f9c9198417099a2e5c3ae918c972f1e343c98747106a2e561d4855110c92dfe2618ec5103a2dfc25b8ebc96ff1e4c41a8c1e96b71ea472c407d807a46349e5807d0f292d2609894e8967f099c9e54b07a79600246bf462387f6188a576c1270c7630d2311c62308263aba311caed28d904c6098862318892be60ae8ca295db2bb43d48f3295db3eac96493a1226e12dc89886e713d6145c6a149eb97ee1c0a47fc1ed21050c9e3398326883723fc20d47b78af61eda34bc1ef25a1158e34b8aec8917158c245492183da2482379c7330de511be39e846e85af0abcae7419b83360b5a1f2cb7f13d502be05783e481d301840744a51837607b487e4a39804e467234dc21b0d3514f610c853c944b0dbc528468b8d164f5a507c2011729281e0f69444923f092c512448b8ab6122a187c30f141d018e2cf8062923708645a4482f88b211045ad46c18d8220bc01482a5018e435a360c0290d8220bc15280c7145a1ebc489c52b16491b060148913164a1b045168521163d244e0148b1f13c2397a417c35b29620d74592432786ba0c9a360c0c71855106e34989348277148c4a5402995f204ec014882f163e1cf420d86c1164a0d7465d46c1905e2c7c36089018a2a2c72417c5410a4228b43f2882f16491b0636088e786b652c2360caf90276239c152852b145a14bc0ae86c10862285413b48e78b920a045b282a4805304ec57c80230051222e1ae87ae905f147c58f481f8a56287a3f0c04903823d023d0c0170c411d766c98d8504c639ba38ccb970f1507de0fa81f712751b667218fc08b7324042dc8fed1fe516e6a868fa08b2f165c85a83c31c01165e1e083cd1bf915ae013865489ef13648734461ab760a0212fc033007a36aa0ffcb230e562c7a080c1ff25860402128cb1f08c22c82115c22b1f6615ec7cb422b8afa162488140f585de1f849f3402f800e13dc793400784a208ac07a802f000e49cc12f8c511df215ac79f811921e915ae23b846d273a508c9468b3f2672081c13b833284a308ac07a802f0b1a45d400a800f24e60e440038db304be31442d085cb09c61ad49e18f2f07863cfc23b846d273a508c946825111ce2952128d1cd173903d601780071b663b64128858d072245d4007825f01ea0154797859f076e138c2e54251805e001c6d9858d04be092c128871b1dc103d601780071b6649cc72e80f5236e3b6207ac25f01d603d423b8f3e845700bc2c691750022003c76c92731cba0e440038db304be08ac7a5856b04964cdc3c6874709c2139c9e185cb16060ffc79785931e6e01545ea456b805e16341c8825f074f139c2e8422b9e9600bc2c69175001e0e441158f2f0b3e49f2115ced9005e16348ba80130022003c9398e5d0722001c6d9825f18a20f0c79f84e10a8a151c2738feb0ba2172c581824b0b424cdc1ff8ee10f1a3cdc3cc83e90a020f9c445842305ea47e2017c25f18a200bc6d983a71cba3d2c2b5810f24ee11dc2ac85472822328c6ef9163045515ae79f84071e9508be1258086805f3be47a4802f1cba3d2c30c827100da097c2b583c5045e3cba2b5c321152508be7a583cd045e3cfc955822b87f63cda017cf491e9600bc797840b07fe08ac79f425f84be39741d3c4131e95097e76c84f71e4e097c79b9273074e36cc3098f490c5625544678f2e89ef10347a543a789ee0e9c79344f79e9613dc2098e5c89ef4ed42ac8f4b008e001c00b84f7003227cc1fd8f3722c656cc40f44f7800e246a1d3c01707120e9c797805f09ee504472e44f788223d2a1d3ced91e4e001c7a486131df201042be826504464bac3db422b919e3cda003cf4b27ca3c9c00384031e7d001e00393e51e4d001e01388df049609d476c8ef91dc23c34115878d0f3220fc96e83a71e5e015c2cc82251116218c15382f505ee) (ReplayFast.packedGroup 6 0x44620f9d15103e5215e39e86289077336443c82a708891cee45285c919a519b656283550cda1cec90f8adf14420ddc2918adc90674bdc316418986ba576c0c4466f86a20bca336c4ef06ee2b1230fc5af09e917ce01584912381159633d866d12490ac606d92d30cde0ac2222c445166e4e2c4f08a2f2b5a14ac59c4445a6e21a844f38017158a2cd43948b1b0b62338c6738aef292e51e442b822710764ce49698565164e17cc22288330c3d339e06d823129664b4c15880272849338e27789e7163629fc03b80170ba2021c82b8ded2592416c2068e40966f4dc459b4617a06a40fc81c8de1207a3d8c30b8954972f2e5c77a84a5005d33866f0903d078a40d266dc42d09bd335e3c480331a492e5e25384b320e90e160bc817f070907860f08b968263078409847e183c21f820b7c1e102dd331e0f0928c94e30784538414783c2051a425c1e1109528560f08a14998707848d741bf83c206fa42cc1e110b11b460f086d08927078424942b983c20ae2321c1e10c85303e0f08c0e8ccb07843324cbf83c23f9265ec1e125b50a860f082a0997707848434cad83c2344a196c1e1065916b60f085ac944707845114ab183c22ac2655c1e11e8132a60f08fd28d1707843454c9f83c2373264cc1e11b9121b60f0886c8a7b078429e442b83c210aa508c1e1142131f60f093d693a707844e946b183c21ac25ccc1e1173104de0f08136941f07845074c7583c23caa638c1e11ad922560f088948bbf07842ef43e383c20f8a633c1e11a69318e0f095ca98bb0784a7c4a6583c2299262cc1e124011bbe0f086ee98af07848f94c5183c24d02621c1e1287131060f09160987307849c94c3583c2455a618c1e1247530b60f08ddc87df07841f7488d83c22232615c1e1202910b60f0842c96cf07845b34bb783c22eda60fc1e12c2d30760f08ff0982b07847e6464b83c2192a605c1e11e9930260f08e50938f07844e34bff83c235225fdc1e11c5904ae0f0812a8c9b07843264bf783c2387248ec1e1123921860f08860950307846ef471f83c21c7a0f8c1e103e1272e0f0933c8b2f165c85946ad83c21ab24bcc35b0a5d1fbe0f087310d9a38b21cec0170e6e462c1ce917308a6110458c439d8c5617240438979002e008c31585c30e6e18b448a95d90b922fdc1ce8a6100ea27642e48a611bfe0c2c37a8ab6873b2fdc4bc8017004618ac2e187370c5a24542ff918b2bb217242d791a517f629f44e580730fde1aec1cd839d1502138c53f8bff1c2645e49f18c0380222fb25ffc5c90712369c0c98653117d2fde4bc862b2bb217243608bf714f52fee15d80751bd125e600b862b0b92576401185c30e6e18b448a898112b2021c49d80771bfe0c2c37a897897ef49644f24bdb83c206d4a9e81bb07dd248e5e7963a90730784a80864a8f6307ac41c429783c2216414b477783f64b3217dc2fb0f62202c3bb92b5078a4a8a2d4c5a912452f2e8c08a8a9787078480747a18f4210f25a4c8ff010d2c260f08b4895b350449294a959c2e11b2010c011004124a62be8fbc8cdf005c30793d1284a009c13c460d8cda19ec2b9460983c2036c1588233253218243068a5d1ba60a7ca5c80c5122e282c86a45e996ca494a0e5c205248e4bfc2f481ca869b10c49294021804245c2178c92915b10b660b381d885230d2c15289ff052215cc33782d9069a4acc1784a7594ea0d74388955694eb078439895a10c51281e6f189c1881a37ba4afcd9d098237aa0f4c1e1270a107c07e846d1ba2454c26c854503d103f620f80fc83e74f4c0f948cb881a0fd489644038c064d4c54a43ff87fe3c5c4e0899f1e1d0ffe76589c11e1e100c78c85af140e368c9248a751e2a2c24726933707fe1e347898747119e257c4658f10911f223c6084b0994ea3c547658a071b4600cc2d792491e32270478782230f1a1d1c93b855907f63c4c46791dd19ce3c4253ac4071e31257e5038da31d96270478788cf12bd281e15281e11e3227047878a75276a0fec78985590b5e2e5a205c01d1101100e777840b1e1e3c645038da321fe100c78a4a07853a102c7878ecb1e321604075840304c63c545038ae3877e5512503cf1107ee314c789440b88163c5c4cfc58d24ee0a92205cf19140e03ac78c899f1c9a102c78a88cf1e223b2c87f8cb11b45267e0758a75119e043c788899f1b4529d678c84071e29281e1fd8f129383103478c499f99623b2a4afc9551e21018e30180631b5921fe31c84ad17f520ce59c85ed16691c764d585ed134d1c3e0f0804b1e811afe11988ac8bbb27fc9ec82a48aab21fcaa8436fa0da165482c436d9bde41dc83c907310663bda1b5cb371612279a1b4c5830afa41da16dd2f908ed0a3e4758793106a1aa4259827f8dce197a114c6a9005d08563c98835099107beb18855b10bd027e2ee809e83db161c03e41e783ee4bcc4de41e183c20854113827903c20854113827727ca08a20f0c1e103ce0da41b78881140e08a41b5871d0e1e0db4314829f22fe45ec00880131fb609fc11484c305dd0786043836f06d2079c13f84a1045207bc0f0801729362b8c5ed8b8503da49cc2c784b70a425554273828f19e633d462e8bcb186233f4295895e84ff079c114836f06d20b6c13f8881010e4b24571427f84fe08a410a8227262209ea16dcdd904ff492c114425d8a32)) (q (ReplayFast.packedGroup 6 0x58041ea847d08f60014004854d0aa20e341d483bf0fba1e5c3e98bb505ce2f223e9c7d30166021c173824b11ba316a0f0c8030ff61e5c3ea81e10fb331fc3d9824d01661f6440886bb243a009c61484c7142920461268c4b118e32443edc10f1a011f663d983a3177a1f645f083bd07411f66059858b0d7649445f38bb904960104a9b41e18ff61f543d983a310061e5c05981e10fb22f845de858b0d7649445f3824b0b024cd45dc47d983c21fec3ea88030f2e1f6463b80870b12092c99a47d98f66255c2068c948e1b12acb004641877a35d2296c5370a6614d42988b9108ca2df21f7c5df07cd09361f7840f04990fbe05988e907de093225fd245053d07160cc820503890fbe2098d2687430e840828be087ab190409688d6849b02cc60d840d04990a1e47480b2849b23a460041e1877a336469b40b38a6e14cc459870d016607841268bef050e492c9888bf3182e2ebc3c4878d0e8e1fe46088c0707260e440078557076e1c0c2698c12850f1c340f080b319e61c340f0824d17de22cc2998cc483c302cc45e84bf016649cc29a92c9096e078414383d51ad635bc63983fb0f12352c437878c87ab22ccb0c88030f2e0f5463d87891ae90f564598639016612fc29985352c260fec63b8c6d0fb2233c634428783c202cc25f92c9096e093493988b30a6614d46278c4b188e18e41fd87d9187e233c61d41e1816612fc96484b7049a22cc299853103c22ed46278c47021e586437383fb0ffa0f5461f41e1816612fc9648287021e078405992c9096e22cc299853118e631ecb0c86e707f61ff463683d5902258340d3852c83c312fc08780b3259212dc45983d503c235ba1eac03d07de069c65141e1897e02cc96484b724ee156493988b307f6584c0f08d4a850f02cc459853313d62da2126c7a90165041629b8535050d02ce25f870d11660f5408280b3049a300469384b3094a30dc68e8c650fb61e348ff47db8e8e1f6c407c3fb1a211f6e09a888719c61bf468687b31911093605984af116502ce1ea824d1a1602cc67f840d102622cc2998531110e069c0e08d090dd614b46648bb28167093408288b30fa6203c05987f90fb6586425f840d1ade338c409c3f51aa1203e12688b30f1a207467f47db881a35023e9c40d189d09361ea870d116614cc2988c011a4e1b9c1fd8d11049a1e34407852d034e221c6738c36849b1c3460088b31a4e0fec68886e707aa14cc29887d30a5a069c4438c37049a33f442647d39166349c08288130f2e34b2126c8b30ff2586468e8747097e349c1fd8d11020a30dc1268ce31a19093629b853500aa2e52082c3d500461c3445985330a6209346008d2717a61b9c3ed83fb1a22459c0d381050a5a30dc67e8812820b14cc29881a7036a06ec2968a81101e1f4c3fc8c9d2c32041468e47db849a2f4c3868c0107aa22cc25984a5186e1f6c68e424d916612bc12647dba68a0e3c396c05b00b22942126cd0b0fb610345f388b3081a0f543968d7512ae3254021858519f630346a087b30fba1e5c1268c7a981b0f54974472d808622cc01f840d0e5a4ba46a047db9a161f6c6878c0d008233fa689c3b3187d303625f88b3081a1cb46278be7181a3502687c40d1ae91f6e68587db19ff103463d47db897e10346278be71aba255c02f8c951a822ecc3ed87b287ab33fc68984bf0e1a01b46878c011a4e30dc08480491a4a0f5468c8d1c9a5b47fc63243d591661b9c2bf96190ff20f52692cd131a1e12fc3868c01186e0424088806d0942526c3324d0f881a313c25f870d18360124084811100da343c6b78d19a9365562687c8b30e1a306c01a922f077e343a689c4bf116633fc6898cff1a3205fc07588b31a4e15fc2598cb304da2c1c6324d1999fe33a425f88b31a27342c088810901661034687c4bf1a820fd40f48d5081670efc1d191ad016533fe25f8cff1a16043c6834d0b8e1a103460d4d07881a2f9a67fc4bf0e1a30040878bd2993b029c0528c9c99fb1e5c673c81d18c927ae4f58bb8998b27ac5f948bd89424b2225fc8bb097e103446444bf91661c3445e804b097e23341c98533118227ac67344bf898a003425f88b48e1b1c3420988ba897f12fcadb47b38a6e14d43d94c3380460e3c96e8cc3020921be3a388cf279a34e2386c4131166103c693870d09661ea4627470d881e349c3868d41119e0ff46a8470d8e1a35d42078d27116614dc3d48c4f18f600dc0d783ef1ade12dc9888d0f17cd1c362078d2722f6313c01b81af22f6313c4598d771ade0fbe61996188767134c20f83b310de1c342a383ee993b32746628d1099eb34841e28bd299e712dc6094ce7896e22d2671c4d301f91cb61de872d19b346b41d04cc98f2e204a134c269177209cc63b426984d2099c5f04c7f877a0e82610ca8505762b2a459c8b31af90e8e29b853500aa0efc1d14beb84c60882459c8b308263082459c40d1a5a22cc1fd8d56916722cc9398d79119e351463f8cc90c3225545f592770ab207821c3d1510492018403283871a31319e180801c968717945e1431f86b60c7a397c72f24fe0a3499c8eab20152cde00b932a865b019411b832c87b301541ec4adf94a624dc48b4add8c4645024d1c5590ad2319c4d14ac58a0a108c5a14a218e264e1494f48a588464e1427d847118561c7c42b9189046251da43ccd9f001a) (q (ReplayFast.packedGroup 6 0x136407e400583c2000400180b30b16167c35d85cb002e008c126813d0c4e18946058573000a46a431e8d3b2362003c6da40058002000c059858b0b3e1aec2e5892d0c4a189c00b8023049a14cc298852d09b2124c270961d16d628144d780731a0d000e00180011a820934939840d1a190006001824d0166000400293a11a190016001800119da34f409c83cb18d2001461d84b11a05001600180010166002425c8139071222c4036824d0982030c01183f51a62029c00240098006000469e813918d211f469c400184d2231c09c828711920f2c460857d118601b40c88fe7049a02cc00488b517ae0e8c466812102fe00040a480eb07b9002608288cd0012237466a83d484d30e841ac813900da02cc29b83a9076633dc6b582690ea6128c62584c707ea353420f92ab04fa2a621d9c3a907420d6409c806d0a6e0f2c13583f7076611f6251912087ef107c955827d15190ece1fa8d4a87530e841ac8139049a02cc29b85330a6a31dc63983cb020a128c6128049098e2d4c4768b5f16c20eb420f950a87430d6409c806d0a6a0e8463b8c5f09a622441e5827307510e8609c806d0742224443e43a186b204e40368535074233dc269889107960ea613e8a8e874302cc1d083a38972299a1d0c359027204d409f88dd07421e4c1e587b51896337c448813d02fe1d8464843a18c2a12c41fa8d1286b304e403680b30a6a0a1c6908c6519d209ac1ac8d1d0972134c5338891093609f4644934319a20bdc5374359850e348409c8c6504d615f4674817101660a1c61b84c71a4204e463287890f1a1fe41ea847c82e305fc09484a7279504f605986470972134c53383b3092e006c09e928f28ea0eda09cc003049a04e45e688c3180a33b209cc1711a0e0934021835902e2000c05983a11162230402f83a3119a23ac3c687f90e1a22d425c84d314ce1c1409c813d183e02221d1c24d010e02cc26393451cfa2ec405e88fe874309341afc10f16c90d66001824d1a7a231c6028be082e3000c12680b302e24efc4648c051a1905c612680b327422f4a082c4ab2c0e0de2061c13500921d3c73e81b50376030c493817103e1019e00c80232566019c00d8049036a06ec436407b8e5a4d12002c13500920014015801d0cc1001609a86fd2565000e05983a900f6001425c8003020a0efc683824d0166010c08792dd0746032a082c105050e34441fd8d26800701ec001828706b1000e1d4824d00f60e840878105050e0d7c68887d10fba1f5c3cb87e900050f760d38c4486bf01ec08283bd0c450416002807b075204141af83a187420ef41df8be087430a1c67a435f849a02cc25c86bb0c860d7c00b86ef1606320c3d791ce86bf02cc25c86430c8e09349c283a306ba311424e868b0f5e189c23b43598c82349a082c24d0752001405984b9021e459c1d18b6480f701ec002c005050e34742068d6e800714dc29985d707ba000c6328551234501ee143807b1a4e203c126911f016612e41d4828700f60d7c5e981050fae1fa412687471052349c65981171a42190c64e83a1290a0d6436043a181660ea41269385111a0a1c03d835f17a604143a388291a4e045c690858b0742168431385ca874302cc1d4824d270a0a1c03d835f17a604143ee875909721a2c09a8c3719d209b468f435f8752093408792dd008602cc25c864701960d7c2a39411107e536c540435f86be02cc25c853116c614945ba435f849a010c08792dd019614cc298835f015a2dac44c847680f702cc25c83a9049a01ec021810f25ba032c1d083a38fca190a1d0c4fb00f608bc63b88dd0c2a1e343a387b30962204203dc4fb0bfa01ec1d087dd0f2e13f203dc0b3097213ec2bd84ef016612e41fb84fb0af64f842fe83a9050e09342a280ad1a0e00d41d180550fba1d643cb807b11ba03ac0118c4513ee1a2c7ca45fd816612e41fb84fb0af64f841cd85370a6614c412585fd125a17443f78b6b11a22d5a2fec4fb17c231dc1318cc08af702cc35d8cf707422f843ee879709fa09b466044fd91ba31da27dc4fd18fe1d1c414859507ee02cc25c864707520e6c1268043021e08bc01184fa89fb31fc3ee879709fa2ee46528bcc89fb31fc3a387c90fba1e5c1bc878909fa12c461244fd98fe1f743cb87890af602cc25c853505ce317c2fe86a1173913ee3db92250c261a8423b847127c202b44978fd701950fde1fb80b30b16343a1fbcc7f0fba1e5c1fb8bb318f50fde63f87dd0f2e0fdc27d8bb318d913ee05985590972191c1d4824d270a473c8ee84fb09fa108c44686ad0a8e13ba1d4c2871192078620688ba800b0934002804b23ca02ca002c0050166078461b84c7075107860f080051192093429b81292c021fec3ea87b319121f4c3ec8d21021e30445e947d98f6632243e887d3816648745e98d2719d205fc6328583167d1f4612685371a4230445b28bd283c3001425083a9094e07822a8c5831a4d0ea600288c9049a15441ea87fb0ffa1f543f487b3193a32241d487db17a50ea63d98c89042e09344648049016614dc29a8055279a0ea46908593125a162c35d86430b9613bc27595db002e151c48587e08aa302cc1738cd088fb02cc0f082e722fa33420f0c24d0166346c61b400589460012004c0b305ce2312002c0050f921f443a387f90f2e58043ec4005816614dc299853503c2) (ReplayFast.packedGroup 6 0x3cc0d78f710dce15fc40045339eda03cc736453184ba131c079841320e5131e8c68793106a3afc243c6e710ca154c3ef425da31a1e543b6878d0ff223cc12e870288e7519423f43f3a2f649cc6bb88e922fe0044239934f234a005c01189bb0b8a17242df848707061cf4419889507e5121e8bd92731aee23a48bf801108e64d3c8d28017004606e42e284870e7a236431685ff0f5a24aa243c0170c421a941f988751d7111ce9a78017004626ec0dc85c50b9216fc301846f23161cfc1c194ed14aa4cc41ef85732b4e158c57a82aa870726c48d8894f0603148429589b4837306e48d2817d04ea17142e4801725ba20fc180804314720e0c27784ed0ada12ec24388168707005c2e292dd037246942e485bf0e7a11bc41993e511061cf444a43018b9206e400b829f234a17141c184ef09da0c0423984c71d620a7c0be82750b8a16fc9228d6110d2427a263c48507ae1b7a239cc55289e514a180c5c906010e0e2e4873d060320cc9f28694858b137c21387b08527016463841b9802e20fc312862702fa09d42e481b92c3a504402d829328fa307440b8af914290a4e00b941100b6010c27684eb0a8e32ac57c8cea837339d4312862727ca05f413a85c50b9216fc00b829f24a611f40dc853109d906e6152834b24a60a7c41f92dd004651f40d282ef037230cc48e8a9113d2307492241a590d22eda0a3c64d0ae504ae419862d2a2e220a057c5c50b9216fc12580170c2609d40af95f5015e20cc39e84ef09da1884395812b231e17dc1f781e303ba160c60482a7286d04ae9b091eb01d3232c23940af8b924bdc00e95f502be17142df824b002e008c30986270052131c095864b01d202bc2b9412b8c26092c2e485c5003a057c97b86272bea16fc01484c708da151c1bb8017004604ac11882370bee13ac6288573015e46a40d28c450706051c5aa8a30834b08c406480c1034903a6316846d0a8e192c07441a5804608dc4868b811855051e38f829306020694615412b8c26092c2e485c504ea057c97b86272bea0b142df8029098e11b41bb801700460624095864309c200242368377031200a400b8023015e46a44d1829d06b628a428b852b0bd504ae16884cb06d503a62e485c525ee057c074818911fa0bbc09f881681d317142df8017004608c4074871f0c7a1c648cf8cac81d3057c2e280170046324c26a82ff01d204ac17740af8ad211b42a395f50496005c05388150c6222548f5814709aa02bc34f8c3504620c04615414789e2029c00b8507236207944f980cb028e00b417a869d05fe13ac25085331bea1eac88585519c7a0efc891453389e2160c110878d023e1fe420695290a663bec5e38f208a6705fc8408b3e898f42dc4e8840d0b06029c1f38eff0baa00f43ef86dd23da149429588fd10e500a697b801708da0ddc2a38029098e2744118823323de18c444a83e723d6051c2b481e503d62b1426a88a4898f0ddc0148231283912fe29587de858b189c2e492f70b7e005c01186df058a495400442c58dbe189c2e492f702be17142df82ef0c9a12fa0c5cfa51f3a0efc6e2415fa2f617142df815f08de366c0c580c10589062e0248377002e008caac888723520624518415f8b9217142df8017004613bc27684bb098e39d40af804902aa08340c58157065a24ac4f991bc865b055c02482e313fe0a742ce906700c20cb20c5c049046e05cc8cf8c152389057e27784bb09da008c152829f03160834a17815f02ae0d2c833824927a646a44e9453188de4dda1c0d17b1db90b1600b84312565076605389d0831706dc0de818b186a216414593fd0491062e0db81bd186a1bda0bec5330aa22ea429885bf0496131c25c84a1243a4efc00b80230c261aec2c582a5053a27fc9ec81a7242a4af441f9411279215ec313862518b2002414882eb248a179417091a9086e1c7c17a846d0d06151c540818b070227443808f95007a08743c687950f261e443cc876d0f821e940a7814b024605f42e98343058a1b94371851503b22ca22e9c51b117115ee98b918f09d9154600b855125ba0d6c9ec456da89e50422a8c533277e152e35d8537853e16fc2c58b2b068e1b7c97b862718164912299c6bb0b164efc1ba4531a77e1aec2c583750d76224c39e85310a66326229ac54b1abd14ce29a827727ca14ca29ac5c90b16181432d85350a6654740078c8e8a6b261427545338c061aec97b86431106545c34a4531802e008c50087312bb61aec2c5835d18b914b64a88a8889fb381c0d88da489f70bfc13b44ab9e4a104c7274493a4f6385215cc2b908e111f62a3820c87ef0ff4209913287df44f47da90c51e7a44143a98e3687bb03440804385802e008c48a400180020e1219ac00106690f5600085d2876700043c043a980021e1a1d0c0010f050e5e000875086b300043c242b58002209a143c4b11ded09f62588ed684d309a4a318f6484d3010401e8ef0849b0934906906e849b1034203904c83c347142b641bf84f2340414041b980b64d120c8c2ad1861052661a82468237046c06e92de827b109c0f841399a662962082c1990405030e25c8cb481670ad48c188be8013162c6058572800b06e40df40038c4e34ec20f8019034213641f7400181660934000858b0006167c00283970d7623242e580170c4e18946938023181615cc1fd8d110bbe)))) (q (q (ReplayFast.packedGroup 6 0x45147639139083e338c053901b03b60492095c3f508020974095908b212242546718df482571fcc295853a81f317142e485bf01f213bc39e812b002e008c09f931b0bfe051a095c0030496001c25883f5081e172407c84ef08de1cf42758615028606e42e285bf002e008c037812b0c4a151c3268573024a097489980a70a7a406c2ef829d0d3a0742092d2cf227254840f440fb89b2225207cc1430006001c2e285bf0496128426586152636049407c800308020fd407d41258b8a16fc00384cb263617fc329813f0372172400b80230e7a138485e863d0e3e13eca3b40fb802e008c4dd80070372172427693611832134c4d8947100e6189c2ef8e2e81f3000c12584a1000e050c26588dd0f2a1db400b80231376052c07c84e1090a2d1207cc0070286132c0dc85c50b9216fc00b80230f1618f498d85ff09da1cf4148871f09f64f9a001c00701f22cac09280030372001c07c82bd0b8a17242df824b002e008c30992f70dbe0d1c31382cd137647c46de841301f639947529335096614c437387930f3a20d427e42cd800e03e42a5412581f2001c0dc85c50b9216fc00b802320a6386475192f70dbe03cc1a3862701f614dc4dd40fb853e4914325830081f3000c00381b9049602d421684811f3a386469184a723e2444c99a84b30f1a1e543c9879f0eda20d425f93cb160e052c091812501f603e4077852b03620e5c1d0866321b61fac3dc8299082a0b3490b9016897f000c2408007037238640bf90ae894f001c0dc84811c323e742e4842d25ee000c1258017004642bc0bf84a714ea12fa253c4a10972345c094910a890f008c47e84b90fca31140a344818006050c003824b0c2612048f884871ef642c479186e7007a4cd43ef87930aa61d32243c017004612044dd81b9000e000c253848726c636ec7cf86e702fe280a243c4810006050c01e84870a4a001c16885c50b7e092c30987df0baa4c6c17744878006184c12581b9000e12048f893350f2620d4243817f0f2a1db42538017004626ec2e285bf0a1a329c094910d0dce280a243c03d090d129e003848123e206e400e842d0b924bdc00181430b8a16fc12586130942132c253803d266a1e4c41a850d090f121c70d450da66a1e4c41a87950eda00f40bf8b93029614ac27ec7df0aa61754331931b12b5129e0038143099612848f881b90b8a17242df8dbb1f2a3e7c203803102fe1b9c7cb8aed0c4e3dd4628931b0bbe135417f94768903577c21685c925ee000c00381b90b8a16fc00b802311fa12fc25084a70a9a160c2f78dbb1f2a3dec7cc8407006205fc0948f970c4e002460585df029a1d9c3b487f90f7e120423f84f10a2e1434266927523d60d0ca3b846f1f16319c6388a5e894f001c27e84a71ef513f62df85c925ee005c01184fd0c4e00242ea85c511fa000c00381b90c26129c6dd8f99006205fc094814d0ece1da43fc88310be21bb428a8f8b178e0b947ba44fd880e001c2538f96897f17249a48c98894f000c12593350f2a1db401e85c50b9223f497b8007037216fc00b80230c26101c25391011c2a42ac313864302fe0024250814b0baa12fa253c00304964cd43c687f9007a172497b80070b7e005c0118613094e04a427e87ff0c4e00242ea84bf1a5d13f609484a70286001c0dc824b02e234bc27e851705ca2f1c6f9442d8006001c0dc85c50b92092c3098f6520a6378c2c1842d0a6623f48278171206514ce0038003028609a48298f650496184c36e95db0fbe0a642ec8ffe885b3d942c1814304d208843c98835090e4152001c003000e06e42168ecc8007001c0dc842d0005131e09a8146895718c414e4003800e131c237873d037217241258ef11b4a3c9441980330b0612ac3808003044218c478d878d1dca1e644be80af1db5131e00384ff1e4a001c0dc84ff1b4a00cc26387010b924bdc2e285bf0496005c0118613080e3c7c313846d0a6615cc2bdcc5109dd14ce2ea83df0fbe1b743768a5506b63c3a27fc007037210b2263c00703723bc4216c15f00390fde01995388787441c87c83c31c350fce064804e8707008c6c1425d807a09720a3c68b18fa10b48b784d509fd01be7388e5b1d8e453c12e8ebe800f45ec0dc85c50b7e092c00b802322fe49cc9258d7711d2453c25089bb07e601bc2998147053e0c041fb829f0602001c1fe8413012b3eb412e8f34800f0dfc0038129035e104c1fe9139119e44a402a8301205602542db4301802e008c31883d708de18f41c14147849606e48bd917f24e635dc474924b094201bc29983f30c4a189c00b80231376453c2e285bf0c26131c0a3857b1d8d051e0a383011ce1131e72b8e6d098e3b022bdc017004626ec92584a124e617142df824b0602001c2e98e728603005c373857f07f6051c7238e69053e2004318846f0601051e12e814680df453c0378d951b22365c8c38d8080df01bc2098e3c8a670fcc312862724961284939917b0372453c47485c50b7e092c29980070af63b240798e468af7051c07984131ded051e2c382210f2620d400b80230c26396c37387df0a7617540a38e488a6723a492584a124e645ec0dc914f1aee092c30985330ac615ec7638ec10ba7160c0b8951e8af703cc0d793f1299241d22b1d0491ee514ce12585310a6604a431c85631ce21b9c2bf880110ca145c69588428ac7) (q (ReplayFast.packedGroup 6 0x86010948485273c2c2038f0484fb2664001892c847f16bc40441e987860f2471340c986b6494c4ff80c91269040608081910502064400b85e8827320944f141018322005c011948f03d204040c893991ea2494a080d02903d20644ad994f50c5610e400b88ef047e13e453080d10fca0d6c92989ff053a02d4a9a93d30c52215c3908337253e04042968139052108fe0f4823b002e008c1ad829d051654f417582d313de494a0c8c00303220d6c13e823f05e6162c1ba4291961e2a2a0c8c2cd04fa000c043823f003a16843f2829105ae0af411d829305160fcc0c842938e6e38c4149934e857b1a4c00182bd117d0b5e14885c30006021c11f801d002e008c48a82d5173d0b362e18003010e08fc00e801700461f940ee8291148e55a415ec6930b861cdc2d08017004638c431e934f05420a4e00f83d28523170c39b827d0006021c11f801d0b42005c011824311f227e4146835b18b215ca13ec003010e08fc1a6801c847f45ec93994ec83d34ccc42e41b9aaee2a120b3c16703f601cc0dc41d1800618aa0e7cb15178506e6223841c8317414c0b7c3fb209505ae610898a80fb15e4135807c82bf021c6f6414796862dea0a0d0391bd23bcc826875320d504ae0a38111002e009c09e82770ba2476409280c708da183c1998125028e11b421280c70222005c0138141027a09dc2e891d9287e04ac3558b0520be2a2a0a3c13d287e0494013939d2846057c66389c7040e09dc806413d824a50f4095815f08421b7c10b8111027a30e461a8c4302d6245a09ec11102be181c2108147027a0504a188217024a166c38b81e30146031449a8249003605bc6f3832d05da0d2c62b8217070e122c5bd416f8b361c5c10b813d014605040a3815f018a24d4124801b03c6108417982ef00d60d2c329855b2352315a0afc12508d9051e013831e827b009c18f8125287a005c2e88125271650c4a1f812b004e0cccad380172bf254245a585ed168d04c648380928257009c939858d0e2e005cac6942302560a7c2f089fc8257009c00b958d24e6267c1a5827705ae0a7a092c017024a119c2cd8017025657d41d88bbf039d04ae0a0812b018a042406382090e16005c9ad81310ba2325c0a384e709ca20ec5388c7505a104c60a08017004e226c09580bf018a042423380c70412166c13b815f046604f4505813105dd057e09580c5002e119c0638141017e009c13b93d1053a226c08482090b365404a9588a115be139c0e88a7105dd051e09580c50212031c0a08467002e17448eb84e7054e0824538957f088904ae10484670b36009c00b812a8283005c47b413d802e245c095d57b2a5a1842092d4c30b1a47a2057c51f154d007e00f80ae81f327cc02d8292815f005c011948f01f202bc3128fd724e6170c2b38737002e008c5e186b50c7a00a470b843703ca077c368842b003903e600b8023291e189493985c31ff2159c73a80f90e6e11b45e186bb09ca18f40c98c9f024a2c241688254824b0d6c21882f281f302bc33b8be90b7a170c93986251daa03e4273846c81f3064c7eb85c30b7a1cdc00b802317861ad427186d70c7a4a5c51180f9254903ee11d8fd481f3018411f8029086d02be00b807b0f52001c05781bb036a00741cf95f509b604f2057c07b002e001c3d48b0909c60e7c00e407b80f61cdc00b84e709c60b6c1cf8629274e49cc0c9407b802e4b24057801b188a3014acd93a70e6e006c03d871f002e008c0098b810ace1f9431494410b864f1431e801d02820a8483040af815e4b2439b80170046566c03d871f180a03e400185bd0b8648b49e19441003a32fc0b7906081f31cdc057959b0c5102be964805f00d2007203dc7110d22303a033c059086d00a638f863d1731001e03d8ca28007172400380290a6e02bc27f800701f23b5c7c381b91b8a05fc001827d1b32172403392f7003a00a42e285bf0496005c2008f951f6a189c95584871f4a062c7dd8bf502521d52057c003081a172427f806725ee02d401485c50b7e005c05780fb1e8623f4398848681f713fc001824b0946185420080fa815f06e4003801d09fe000c20083f5015e2244afa83ef083e27447178753226502be00183f50802092c25886150b12172403392f70372001c00e80290b8a16fc00b802328e242dc3138009090e15440b881291c5e34bc05785210a56145c23783df19062e6a033c1b9000e0074001814709fe000c00381b904961034126851b050e4aaca848614805300a42e480070006019c0a392f70b8a16fc00b8023081a10047ca812b1f6900a60dc80070006019c0a391f10e7a11bc092839b081a103c7ca8fc31b8a062c7388631095e00d47af838d0f921e644be80291eb1051e2068f70824b001c237873d000617142df840d1f2a3e9409283b0805317244198007037217142df80288257189c27f857b0ae630642ef412589b248b400c889480cf019c07cc40d0005019e07c824b0006019c257840f0c2a100427f80fb8006001c0dc85c50b7e396c3808f2d1e7a029c07e841f0c4e03ea033c0f9000e47c400181b90b8a17242df824b002e008c83c802f25ee057c7fe80670942128c277914b0e7a131a033ce450c2a103c45592cf07ea3b1c8a280671a7644e207cc24b000623743c988350f2a1db400381b90b7e12c430a80f90802103c1fa812b259e) (ReplayFast.packedGroup 6 0x375471e8051003246343c6879917e201ec89e83cd0eb607b4aa192ed237205ec07881a7076634ba03dc00d045a01e4964805309c20e7c7fb806f228e107471e8fbb11d2452c3d48f431baa46343c6879917e20bd44e192770aae0edc07284e72882156c46784250a8a119c2a38a1113e6001437d8df91c3e482a029c22d11d201e4006914b1f7601bc8a392c9094201ec0298095119e301471e82810f1209ac3c980c7106a428c7e4865f185e1a84344409580f208b4006807b00a603ac3d48f431f7601bc8a392770aea4b2425084111c7a09ac583817f219501ee1168079001a1ea47a18fbb00de451c93b855f0aea4b24250804b002e478471e826b051e180c03d960b234e1cdc04a407b801a01e41168fbb00de451c964801723c238f4135828f0c0623a43d48f4324ee157c2ba85570942012c467842700f6025400c80a32a16121437d80c114a9025606581a71a5e0484a56802a80a7115423b913c806f014c1548928801b08b403c800d006d01be1f9924a806f3afc204913d119e0ff4899400d845a01e4474800d094213141f98037073e10746ea914f00de025476b8dc51f863d6431c821100a60cfc7d688cf08123ed219fc12906fe025c3a58648812b003426284a100f223a401b841d045a0fcc1cf8dd500de453c04a83c2851f01e44e184810f420fba04ac00d07e61314250807911d210241fe83ef119e025201bc00d07e61314250822d00f223a42668037067e0a3c7618d9504d601ba147c8e900f2003425084c507e6133401b833f229e0a3c1ca83fd012b44d489c826b01290e564748079001a128426284cd006e0fcc19f828f119e10248a0826b07dd0a3e6d8828f1c890cfe7388ed71f860a3e094863908fe200c3b78bfc806f003426683f3098a128403c88e9276a011c02f80870abe092c19f828f1ce23b5c01b840907fa3ed44678094867f3b1c20483fd228a233c89c428f8496097431c8f471cb600e4147878d0ff211fc23d812109e600ac04a80b1053d0a3e20c8ef6845b134c25b86d280f323a403c93b526222db4023805f27ca2dfc20e91e10aae15642af83b509b6138400b825f085608b4467950b051e2d6c30c8394851f01e498891e1045a233c474841d276a15642af855700be0ed426d84e104be14fa116c07916da4c448f0805f276a157c4748407083a15642ab83b509b6138412f822d010e092c25084131cd63aec12e8e5484bf037402f8047180a0fd2116c07926222dfc2038445180a104203cc40700f24b2400683910aae0e4c00783b709a6111203cc40711d208b403c8fb7119e0fec7d74079896e10b4116825f24ee155ca2085590aea0fcc26284070dce01e4467961f239e47741478c712c1a3dac98991270502471c71a80912b4e2aba03cc22d080e01e41fd8fa680f310b493b85572882121c11683f3090200142138425090a0fec0ed8dbf1f563da4387829901d60a0403c83d1067e3d4a243c4b7085a08b412f92770aea13141fd8dbf1d9e479c7c6428f8e563b4467c8f8e84bf101c7d888cf07f63ea2116c42d24ee155ca2083f3098a12dc250840711d2097c4678481084e10941478005090a076c387829901d60a041e8822d07f6188c715901f20c60cfc7f4422d851e10b41f9927711d2101c25084b7098a097c14c828107a213d44678575090e00bc99a878d0f3e1e641fd913720d240941168fee890f0a3c21683f324ee155c4748407094212dc262944104be12042138425090a0a64002828107a213d446786e708e60fec29c8da8890b51040028c3903e2151c23b866b041911ce01e81290c72076c3878467103a4eec3c686a10ff211ca147c8e9098a0bca12fc25f1e7244fc89d828f2181097e12f802f228638e40948c27218d097e12f86e7090a36ac4828f3a890b3f9c12e42b590160ad2240c9c308d910b625b8407085a11161fd84131d5a233c75a442d91d20fcc26284a1080e2d6c1fd8413088a12042168e69119e39aa216c42d04b9120675d88cf1d65111672a88cf1ca510b6451826b2bea363c20f8d8c885708046ad441da76a155c9f744179e8a293220ac70b0fcd104693b85572882157c2ac804b11d2017c9f7937d09c2478408383f5983e283c0ce94fb100a355452a43f38b1a167c8bf83a1001e138c9e143cd894212dc26283c3079a451c8a6825d1e8d0fbe474914507de128425b84c5227a097479e43ef87220e4c0068557001e321489e43c39c7a36c412e8e448743173c00185ca827304e4589439b8096208a1cbd3530d1d0e1e7c8825d21d50dd637583fe86cb0e7c13b43638b4e24da1afc04305490cce14c94ba86030d941b18ae885b7274c12342d79caa3c7c2088f3c857b0b5c9df82bc85af195c16b9311096e0b6c25093e5057a0a4c27c8301065b09747c3430189f209742098e6285b73a4c20990ca85af043c9398b64857b0af470290d327ca0d7ca8f42bd9f120af486892731d32104c86942bd852609ac15e90b9078a1e244a98cb10f1a184c0758747111d0af646790bf07f6434a149c2931c96104c785429385263bfc2068f0a85270a4c78292731e124b249d0802f096e0af2149c43905250b362cf827c857b195c2d78f0b057a0d7c6d042bd9e0e00bc15e8f01119e0b3215ec3c50b2a015415e8747091e20ac77184170c620b361fd8f02857b0f1441481171dd9))) (q (ReplayFast.packedGroup 6 0x7ac0ee9261197a0cba0b1c2750b4251048bd819f1d1a05ec125821703ba07ac032812f000609f40d8814302c6089c0db893d134e0ca44d2837719a608c40ba897b09ca51e44d441b7a2f609f425d840f215647b447940c1842e07740f58065025e092c13a817b0b4209f4a20917b036203cc0608e8d033f085c0978065009200ac053917b13a10306079803302763a2c024819f0056128425d80c1014e42aca85833911e506c67c48e0521622f8c85c81950c2a2b8c250921b033f1994060953c82f709d412585a11ec609f4a20917b208240cca8c813b895e1852095cf63206629a430a4111836e06f40f840b78082366201fc03f007a50a2055c5610ab20e82051c1e917b101be939858d039a45d41c880110026005405188e900de189431380b700060a9414f80ab0222159c273863d1529044605b871124a20adc0f58309034a0bba05bcbc317f60e82055c32b178645a2051c58d0722028c273858d24e611dc23680dd0156173438d8851180645d2055c0a30b8211dc095846d0b1a45d400a8011001e02ac1db88e300531af435a802881575814051c58d276a5722048c0372622492c00288e9072621e41c886d90026156c7129233093a18ac87a84e50de6012c048865908a611444db409188a61c72025c45308a226e201bc037002e012c3d0820b0122005c04acb1908822602048c45322b9012e01b84b7000a180c468843503ca012c0cf91cd0c560794283871103d6005c011800514f2531a029c99b0276265a025c005006e180c21a8dad015615842ac85e300962f0c1d0404b8c5600de025803708a9012e01b87a1000a58cc38b800d0096003425b8005006e1e84aa396330e2e1c2c3898053098631ba029d3e522fe02dc00885071731012e92694c6806f0014105803700965654569870b2c66292405e926f087e14ac5ae404b8416012c4c084591641012e2298451131900de26294ed001b001402591e5006e2db49889277096e15642af805301220254043810f2a8e020c125950b01461e84569800d006e02540879311000a012c25b92770ab2157c02980912a8e47945b680870496028c3d0820b01e3005c05ec45108762cb2051c4a101463e9c1fd8fb48147028c1fd912b1e62097489740a39e7a451412e913c813f41ac8388f6b04ba3bca04ac053006e012c6464091a2ce473c043810f01ca020c0ce408188622bcc15b4037806e014e02591e50f5233aa01bd273010234a4140803700964794b0680cb0146014c42b95b31aaa142404f8a1a80a702049649277006e583402580cb014612dc28284c5094202941cd92731a520a041bb80af23ca0014ad5834b00a6482c048854505722204670836d03622d32048ce25223216e436c859708d6188a040c0370096479493980050f524b2493b84b70ab2020404887110e2656cc90184771c6658341ad86708123140c8d8960c810349cc02591e5064234a404a4037a4e603c41908d29018e3f24002927301e20c846948081009647943d492c9094212dc01b80bf018e005c93b855f091a024455595a72716471c2369391009613b4a62890b2292531cb198709022232a41774091a486024454e81e3298d0206078832124e64b2425b87a90096479400280c702f6042423680bd26e234a4108920301022462108d4c510b902f693b855f0ab2473c70b88e30e163554637935b017a0bca0bdcd29262603947e440f1a4e6012c1408377041202bc002817b01e252fc1a7821106062172108c3770b2e1b0430b40f182f603c49398d29009647941408377015e449c00b87a924ee4b2408485590abe128425b82f323ba02f401b80c70362285c2958ab2817b34a41408017009621745a680bd03620db45e5852b170906c62f686890c4505ee02591e50412449c3d492772592156425b91dd02f6140c17980db0096031c05f829925324fe4a3082ef13a6282a01bc037219505ee52b82f281e3012c8f295aa81cb141c2828713014e58cc80d40bd817a243463840af89ce4b2204fc52b0a2a284a04ad5ab00f7243c0578aa880f33b4c55785251541014e282800c806f3c2c19690d2801b003428b8a44801b0ce45b7400580f6003493b85572882157c2ac88e9000a10748f0825f26f90016002806f00f200dc029937f04ca3fea029c07900de01ec00280370c560fbc1408442806f18ac7df8dc524423dc49d4827105022a4a002c053001a49dc2ba92c9094201bc3d4822d00f223a44678c05012a0a6414083d101ca18e40028fbf1dae37147d68f5f1eb204a40188213013d0016474807900de00343d4822d180a49dc2ab9441259212842ba8053000a02542408427084a121414c828107a203946ea83c308e600cc7a38ef71dd200dc76f40e59baa39147e1914d20f240ac7fe8033006d025604a802f21de06c40724005834e0014072809581e23e448768e0d04d60252078c0f11e8e3b5c6d8837500662412078c0f123ce3712078c03d19f103967228fc3229a00bc13594c880f7003493b85572882156496484e113860edc072807b08ce151c4f98e1f000a0a748738cb6812b0e1c1ff407b9386003493b8557259213841db80e500321074a20855900961ea44b58c71040a14bc2a491cf0829014e00692770aea155c96484a1009601bc3d4822d00f223a48a58fbb1e86451c01e805309c20e7c20e83b71fee) (q (ReplayFast.packedGroup 6 0x1240668b35164227b451a8af700e606341858335150e03b414085c705523622066c00f008a09ac41b86a1002200542ce804d005a0b040668a6b13ba0c545778aeb0502170403982b6819b0b040a18045001e0054008859d2a7a08b4135883703de08fc0f3804d009200b40dc828f0b8e0ad44f38b1b145e01cc0b2818d03020cd43b880cd01a603b43be8925164e06cc334872f07490ad641b81ef047e06e4160828f0602171c41b81e7056a2794516818d29420ae4154833501da362215cc0ef01e6000215ac5c105821a8415a807301e60c643da8793043a399c732827d278a47f42b142b58b8216bc16086a1056a0c6415bc7b50f26087413e8dc6856b117c0b281810eea1f8c40442a9831a0cd406680ed124a19a42578d96851f079caf0903b10ee283499c8073031a29f4069833483730b040f38281207621dc41d8a0d00e6063428e8335037203b427290e71b1508fe41b81e7051e2c2c586897f15d22c444f1816500e606043ba87e305022c2c4f1807308be08fa147c46914ed09ae0078015002254f42ce804926ca275c1358a2906d614a49aa426b8092013476e425f868e34ec36f422d801e0054008859d008a01340248e75003a0854152829f06960b8c174864504be082caf0916b291e08b212fd19f09d6333c2b384e90b862f0c23783eb0dbd08b642e818f14f5085600182808427140436f42118bce3ac2107cb7713360afc56b420b95fe4a720f7c881050209dc2d0824883d30a8414f41d98006023a01dc00311bd00e601d804100723a7a01dc03b1f2d051e5f6829f0ad2181c0a341bf837e021a0e6c10b022615ac09b958917420bf453241bd8c0a180430188852a4d06de701840d1bf506c600b8a8714c629f421c885d1fbe11b4272910914c106b634984bc834310e422a8dad0c4105de21c8017069e03742aa414593f6148c4df4141a89655e421a4129928601dc4cd409f887200da04ec08f28a6017413c4097842a4632033c58b0741018e02f80668063018c04f803120e201f614080030d76162cae44031849a018c12581bd1de63dac8c6878f0e921e343a385870966027c6f48031025211e465c809720b20274836814100fa0f14a4f93cd182234fc31b86350d4e4e242fa82b4813b35dc0944097800a0932031c129012e35dc031904d0252128404b809d028a12bc83841458d7609f4491943b0fde174204ec12900c6128404b8013026a5714ade409780c606847798097013a41c425a80052099027609483a30026479412640978342018c779906d1ed615f4107809f1fce37a482c83c500aa0dec018812908f232e43c48e0f19ae1e343ca878f03f605140bb87470eae1d243a284cf019e027404b83a8834341b403184a10252027c6f48f6b1fce00cc81c81b7209a01340f79059078a06c4354949e8283027c6f4906d1ed61e243c787490f2a1d5c3c687470afa00cc1078fe7025211e465c905906de383c1bd83c517f2304469f8821099e1a8c35385f90bae176c1ea406380c63bcc0a081a1009a41b47b59039035a06c68f29070835b15f4094809f1bd2258435487930f1e20d43a493b312ca40b491b90588343027c7d1414180c607947794063813e37a4031817f2071018e04f8de9006204a40a0876b1ed606b4838814d024e40b4031906d1f4601f425b904720b1018e0d88129013e37a401881410ed60534093902d0ca6086c090806303421ae44e741a19ed604a404f84b7209a379435c861480c7167c26995a30ae6127c0d083df00c506c604f8de9006205043b581ad029a049c816907102520734269849b096e06c20e6cf6b013e37a482c807d20da16348268de5299501f61e2807c835b3dac0a0876b013e37a4018814d0296049c81686b903b20b948269043274206b20a0c7cd0f2604a404f8de91ed6050483884b90c8e07342c7878920da1aec64785d10d02004c13e87ef2875073604f8de9209a0de455281cd20d905067b58793013e1ae48c641298252050483884c30499050604f8de90282082c7b541419ed609342c3809f1bd200cc3c988350f2a1db43c687f920d618e409484a1098a2eec7794129a0d6027c6f4814120e218e47b580330b0e07a47798129095a1f0c7b5814120e2027c6f4820b92c240e20f4c09f1bd23dac0f2906d0f120794836814120e241ac04f8de90f2a1f3c3d48c79209907968bd824c8283050477981b722fa41320a0c09f1bd23dac01986b92072050c0bf8141249641b447587950eae502c002905883b30e2404f86151f4607361668de4813f09340239603008e51ec11781bd277e027a0dec1bd098a09320dec1b72b6e41320dbc389049906c6826840d20dd067e35487ca82f71284abf92410d19058e4848107026d04be2d083a080cb0194024838080cb019409780c122f64a9410b802b0516076414f40c184ea45ec0608dfb033e103c6c340c1842e07740f58065025e09d40bd824b0b4209f4a20917b036203047bd8163009200ac05383ae82c73deca168e6301e612bc43d40c1842e07740f58065025e09d40bd926d0496168413e944122f606c406081632506015409d90a482c703040bd81dd00ca04bc00182750b4209f4a20917b0066067c7468163036e47640de817505fa08c4176835d06b61174294837c837b07740f1817309ca32ec23b8b8928dd06de250827d0006) (ReplayFast.packedGroup 6 0x7d4129800d06023b1c129808704961ea40179311035e0c2a129c2531d8e103c8894253a226093c043824b04a650448cd80eb228a41e498282c90f462372129c24f004e5042127c05100be01748948ffd0b320c0c017830704a6434c12793e523e24cd43c6879920f2218c815831585320bca129c307060600bc02e8ffd00be44a48a6830104a64cd43ca87cf001a444c2588d36860f08bc7638303005e0c1c88981af060600bc007917f26220c04185c4a1096e53248a54307881e3b1a181c08701060c0c5b691128607103c0038ec68603160caae42fb85f6492c16e42fb802e139c174c5d105bb13e403c4203a07e1034819412b8eba3b0a082d515002a106a03dd00717ca43841f690da80f304ac3f2812b05d201ec03c8205020a066416e82fb0a4a25a44ea82031936021c0808353152e0e2c0398dfa840727544b48199040a0d4c54b808f0716080a17dc2dd00f629fa16ec12b00f653fc03c420380e6378a082c07b020a2a8c2898aa8820b149428a8a9e80f704ac10194ff0256080c082807a8407080c28f8a85040614540958a8302ba25e2101c2dd025601ec0cc820315150ba64f0812a85bb0ddc545412b8256515416e837714190b76095945506ee04ac15cc52b151504ae16e82e9150a0b7415c82e91f92149c0958aa085d30ae428b888b06ee2a0a16ec52105730d5450642b785ca4f7a15acffb04e209946e242b3a30a0f5a155c42708e10aa614e81c1053d0a3e6618de684d71aa47db40918872024212ec4a504b9097e013847684b3003c9084117878a045a08dc439023508fe0018402845b003c35f421d88a620ba0a8c151010d03e61e780f8843700cc5f5404180820fda105c207139107d602389b282cb07ac0b241ef8436212a0dcc6050565068e563896e832b2ac44e5404b80963e4a0c0c26307b105960ee8cbc829f1014ace413d89721a2a069c0d3155a0ddc54440d381a6148450c412b8d9a1cd2069c7e50a3e2ad205ec6690cea2492032c2f3005a541201bd24b006e00c2026c087004e143c032804d017e23fa032c0270a1e04340418107026e245a026c0bf252a021c013850f0086020c015827911c2013448683070e1204340838a53021e152416e404d821e021c026808d004e09e447095470256010c041801701d6092c12485570b2645d42bb9371043e1e443c787a50e92053c05e86a100ca16ec09e406580ca034a05ec0bd2839053e125803115ba1b048928619059104ae04380270a1e09e4086810f020e023421995f5252a460c38b870b18c61824682408d8086029c8b38027020e020c087810d02a2143c13c802b11fe02341eb8631029e2ffc0b6889c811b238404688972305023609585610ad222845e2808c825700ac1f394fb2c661b542d2404d810e0134095916682a3043410d8162829f0a640d1412b821a043c0418107004e03ac053824b0086143c13c802b02c623fc113812117ee04ac0068165218642a496590c120fa0a4c59d93350f1a1fe49e08ba30f2a1db408f803d02a2053c5c381f505f505961498b3b266a1e443d28165293211441cf85ab2bea10a4163919f054e3a020b2c29316764cd43c887a50592187485684d10c2904ae1258031001a3d5c095413d95ba034e311913507da443a032c3c7078243c41f890f6809b328c087800d11a9011623b8030805b012400a804d165500560078015002254f42ce8045009a01240168017054a508c171806504964a740c08a470ba10196152835d28464dc400b806501a603b671f883a81a709dc14085a10492291c066c0ab17d90196152835d0232508c82b851104ee0a0409e9299051a097c14084ef16f613a435e8c1c805b01140268049019a034c0248045001e004400a859d045a033403282f52a7a01340168013054a0b8c174835106ba467c076824b04ee0a0411c88710d82334c27484eb0e721a843498a470b8e078c0ee81eb062a1ed43c9821d0776375c65e8c410932108441c40eda33e20ec64d80ed192e48cc0b2826d1c4105962948a0c81db13a427580c18e724a1a032c049054a03b4066822d008a01341718351018240ec0c785d1148e019446d40c185c6467c0078011002a167402282770502030452384ea81db0334022804d0092034e06990e710d6467c19982a481a70334116804500920a941718351233e0d9444040cd845a003c00a80112a7a0114024801304d620dc0f7829b019a06e406982ab01da439cacd84e5041a11d40739339075645ac14085c7018207c412c8bc281db01240268045001e08b4135883703de0a6c06680d319de060400a80112a7a167407684af243619cc17486bb14e60a04ace40ed9636103c74640d3801e0114116826b106e07bc0dc828d0302012414d80cd002a0044a9e859d009a00b4105823f01a60d74328925a81a7059441b80ed1ef637ec852819500aa32c4aa190ad23da034a11fc837001e0054008953d009a012433982e9100e3a22105d0e709ca082c33986bb0502258a105c28d106e134c197883b257e09dc14085c7144906e6024829e8303092c1054165a1623e2470290b9032a098c57140ed895e253429589aa81a71a8464d8b7b0c661974a16956d1ef503360078015002254f41358837009203344a4852b13ae2642066c143008a003c00a80110b3a54f4116826b106e07bc11f81e7009a))))) (q (q (q (ReplayFast.packedGroup 6 0x92c8828f971c26026486c829d13fe160c01982210f261f04000817d220e1ba41a0831b25ca54d465b8bc30155026601891031c2643cc30d89551f2d002e153828b014e002a000c099049646ec7cb9353054e43cc01c800116ca05b413a93fb1fb900061bd8e1300aa0004882400ba026212487d4001a1523e5c140817d220e00c4709819d0f221e943c987c1106a1e343cf8277046605b410a824b054e00e401180012b56002c86c829d13fe1ba414482c3068601cc0d386850cde1674032400b8532404c2ec8849050a43ec005809b1e3e0cfc25993ca813700e433340018f3e3e5c7098033016a00c468a8fd90f8e1d6c19f81fb02f203bc016811706760a640e090130bb2026c424800106b228ec52087f50899045e78f8f9721b210c4aac9637220102667cb80871c2600cc01890a904c246ec15390f3220a160c10d878d0f1e1e643a48225022e3f74881817d28c2026414c82af05da0bcc0e68133005a325c5d582e0813300e40438e1321523e5c8dd803104c24414879858304361e3c3a48117220600cc0be9107054e1e343cf8055016a0dec68a829d20260cec1ae835106b6176404d81e7050a02640f186e713a9078e000894483b725647118a7a839b00c413082a70c2650da072c78f0e92186c69f403983c60394086803900623e5c0e6824b004e440c11187910f4a03ac14f91051d6208440588c2281cb046405f81cd1c264b047cb8031050209dc0ce878d0ff2039401092b702fa04842668069220e4f148808639094a11fa072c1f31f2e073408c80311c2642a40ce87950eae078c10081db2582092c07590f3114e01548aa833f2ab203920f9cf97039a04640188e13215206743ca875704ee02fc0f1820103b64b0412580eb2bea43cc02a9155067e556480d80e883c7073496081f3023252fc989811d23c602fc4e390a919760a04a8181e283e707347cb8083004e4dc401892e1249a48144e386c105f257d432a41e3924e0bd40908031039a384c7cb819d0f2a1d5c08e80d900664b0412580eb256243cc02a817d22aa441c19f879b238a41fa041c0c7004e020c287804c839b00c47cb808704a6384a0cec21b02db160c8824113846648b2087c4412619042e302885680ff150c03f810b021e1ea423386310e81042e089810b010e021403f8467070a18c42a28219033a020c013801717ee242442c84d70f7a05b424f94e3107105b610c933b0e221c4c2f2864f032a12dc2c88573047216b2087c07f021e08640438083010a10ac23386312a16078c27081cd02d9078e1c986de82db0674177407f8432021c041808500fe02c41eb85e729f6042c10c8087010a020c015811317fe05b45fb85070e0e0e0203fc46d0432021c087810b022601fc0f1880d03e6001436f407f802e0e44472846d0432021c01392af010e020c00b839111ca0864042807f0e26142c1c384ef14aa08640438083010a043c089815d1ab50e465d08027288216ac32a407f843206740438083010a042c0898027002e2fdc484885909ae13b4637920311ca4cec03f4387821e275a03fc07f09ba2b921c2c7c518590e060ce80270e2231aa0cec385033a4efc087838109dd0e169df8087021e042c05e8383a3be0a920ced3bf021e06741c0c4671b35067601380870a1e19dc9df810f0dbe11b40438083010a0e041f0819d278e2e821c0c10f25350dfe55e90bb16210df61948f3a86f3130424d82ec86eb225c2d1436f9b960aca01fc03f1d990db650682bb129102ce8d280b286cb001c13b427d88ba14ac0fc417d84fa1aec2d0817d000e09dc2e8417d84fa16840be434f881a38da19fce1302fe3c7a19ac33500de06da19cc40d1c050cd66ff84071c050846108829e8327005c0c9838282fb05f4474801c83270cd4037800303250cd64eb85a104fa000c3f28625002e27cc95291ef25660d7417943338c4a005c01181ce865b12d440c432b966a0cac1aa8b8e86572cd41958a4f06ee148c5c6432b966a0caca7f8b8c86571504aea84ee86533ecc8a1825d22750c66b0e8280861708d499c425f99ca12cc6d7424184ba3ad20cbc417002e110a0a3c6cb0d922dec901414183164774595400980121adc03340e1a4a248ac39b86f5070a38c2054c0a9016210da066c2f90d81016e1208061028101660018006804359141b2400791be01649f28027004209d499c805b000e009c96e805909ca033202dc2752672009c96e800700b2016c27380cc80b713ac13a9339004e4b7402c8023028d016600393e5004e010c4ab92dd01960814a7f94111502016c02f805901f2065c14e909f03e611c42a480e90e121ce410e84bd28062352031c043004620fca088ca301c2016c031820522c607c2010c29f08e24a2a003c3190086009c010858b04be001c18a402192ae008418c8043004e097e14e835b1919008618c825f0616009c9f280a505324f6401080ab000e0e84a77859f0ce203a2010c087004e0c6405293d904be0c2c14c93e50b8203a401085e722c62e9a18cc25f27ca237c13a8eb1053e4a2c05885e70c5d0c2e01384548317146c0c5430783aa2e9217cc2f91b3e0c1ca088b591b3d0c1e14f82a506960e5c94542f99b3e021c287808305f2227c1a3804d820e043448b8bf700990c0e9a980932c650c0627788910995094e1318078849f3f0c0fac24f04a6) (ReplayFast.packedGroup 6 0x13342f383e906ea048400484f1092243a48bb90e280ff4114164404d80f2031c062804d00fe05f4a82407fa4ce00aa026c065005601b403c83210002128430a83cb009a10348a0404d805601fc03c806d06420a740328001094218541df88dd0f1a1fe405f80c502fa2efc026911d228a008444892b7099a44f409093ce809b01940748065000223743c887a50f261f040758116805701940158001009a03d498884b700ca00049da858f006602640028113022a07d479e825d22790456032887506de0a7a089ce6b08263ed207ac0f5009b0194089802b871204540968043021a021c08383cf018e02fc026856b042e00ac099cbf701190136043802704f2031c1e78065042e0134708412f96920baa096c0651339049695c839e823f12d40cf411785920b0c2f682a7062e0d0208ac065069d044e00680008213019475840f580ca046203fc065006100d601a838c80cb01fc07a8065190503d603f835d0df601fe03f93712b4e4dc403f8065284d03be95c84ec80ff01fc18f40d985020b7206bc2b526fd02be140807880cb0194233807f015e26b4a8180d701de049406c85c70b8201bc01486de81b301fc03280ef08ce26b4055932701b103be03f8281015f01941048467002e02bc2e8806f0e7203d435a84e501de1b7a07ac017015e174403f820900ca1ce434980f50d2e045207ac0af00ca036603786de815f0bec06c80af00ca0ddc233807f01ea21742d3830481fb16c42d980d281eb02bc032807f060a139403280fd0dbd036603282fb1db902be06c810900fe119c0328377015e1b0407a80ab135a4c9c2fd410981ea0364032837700fe0a045d68edc81eb0bec03f806f050103663508377015e1b04032846700fe26b406c818501ea47447b18de1206a01bc92b40f580ca119c03f89ad01b2508c39c8377015e1b0435285fb00de23a492f82810ade3f7a077c3e30bbe0f9c9808860815f0194104807f2af501960328109022602bc1378078815f045c089837701ea04242d780af00fe063c36080ef13a1045e03281090b5e119cafa800e822703d4057807f08ce0ddc03280f5021216bc10187390226045c7ef8693001a05042ef818a822f00349c1411389ca1ce437883b1274215840a0410981ea044c0849065021203d4089806f0315042607a811300ca01fc08b806f13a201bc00b8065192e031405f80c706ee03d4084820909ca047c0d6871b0cea139c63a883b16120b4208fc06501ea0ddc03f811f00f22cdc13682610bda371208fd5ad1535045e3118e41219e09b403c41138e7201941bb846700fe005c9c280a71ba20f9c07785df1c6215642e684e70d22358c1cc80fd09ea044c36081b1031d044e18e8fdf207903d600b806505d103be23393851f350336179829d0d62019a032c07f0642540c06280bf018e0424104837708ce005c2a2828104ee04940be95ab00ca139c93080ab23ba03342ce836313a20396514852b26a9033617982ef069607ba032cb0900ca0bbc1a5864d03dd032e01886190a9d02663d4800080af1634097403984c600c2019c22f0d71006e972871e801704841d1400180ae0004435828b21ce00e400582cd09a6440400d8903075a0bd47cb91070062000401c83231c2600cc131858704421e3408f80992152026c78f833f109d026e01691c48133441c31c907f025a0b3a00dc00100ae439c269910110d60a24145803100720c8c709800b0b3e57d4af183b51fba325c00d825904ae441417090a91f2e41fc17b8534807342a4000800b0042015c065927f05160a34219860f0002002c04c8e130062026c7cb816d04361e343fc859f0072008c2668009220e039495b8121019a04cc09a907f220218ec24184f12525033604d8057019649fc000800b1f2e167c01c80230c1e0a34004910701320332072c0010016167c01c802300ae032c307927f051a0024883809b1f2e02640188015019b3c7c19f884f11224402065c0010016015c089809b8002002c02b82770133116ca0440578002002c01c803100ae0264001800700ae00c401c800b000202640018ccb000242a4018803900ae026413b8c870016008c19f802d0042467c95c82e313fd0266191944b0815015e1bb800b000200e473a8351106e015c2e8926105e60bb4276885f09b24d944ff802d026615b495b827680af05f4005c0310c36015c881800b1d3e0a9c01895e71f2d002e0189103215209bc02b861b054e3e5c0058f1f2bca23aa005cf970062440c854826f1706015c3c6879f001600b4000803900462f6c065405781320a9402b800100720c6204cc09904b63ac204cc05700720a041ad916701d1015e000944b001f13d403c40018062015c000910300f209947cb4001806200e40008057001e220441b85d0801f015c043801d00ae00049528019001e469445f90a90072026c2ac80990f59026e00e805700024a9400c800f234a22fc91585a1215200e401182d50ae6084404cc1010195015e0e880010062015c06680070131015e04c824b000243cc0189333106e0d441b98f9706e21c240ee809b194205b47ee8309043e166402b878d0f32218c80995d109be0e3c0be80f481373e5c879803122060be411580e5170502660008099016a3ac414f82110cf90266882809900023a7c04d817d220e1b9c0188003007256ac1a8845c8137)) (q (ReplayFast.packedGroup 6 0xec07841098f4211b407540f18ee6038e0718017011e000c96e80f108ca1cf43148b652a4e1b7a078c01700de0272077ca4b095212d479c40eb83a200cc03c40e3802e076431540dd800600744b3922b0e6e3ee206dc9bd29ae283204cc4b50b0a0efc7ae8d1e80b3016446f4097933a036c7358ebb00663a7c2c380971d6a02648bd8e55231a03743c687930ff220d443f40979d76038c04b40999d76025e75b8099012d038e6bb8e9e813300cc04c8e55231a1e343fc80dd0b0e1e4c41a887f1d6a03ac07784d301c503be8c68793106a161c24d8e8517a24eca071c5af0132395474f80dd01c503ae04c84b31ca9038e988871481bb00cc74f84b70481036e4748e9e819b000c93240b9975a000c00b941d019a02e413c8857046e0a042ff86e1199a022205cc017130250745d680cd1582014c0ff8b1f08ae0f7405a80b924a628b2066c0032965031658c8053012a4bd4942810e817706bc25988d32319025e0298030810b049c8fd854d187901a62c3809680c7018c004806500d2036ca409279002e1fc4029406980c600240328a5d002e02fc0628085267249fc2199353113a01a41468299121653ec33c8c1f01750216031800901b6019402987a123ee009c3e2800d05f1018e032806306ce002408c8085053e41ec084809f072501fe00a81e080c7033403f80630cf101fe00b800901c60374893954d00a6113c0638a3300ca033403c80c5017e01fc0758c8706060c9c9d640eb883603ba06ec00900a6114407180c701d622bc06e40eb81c60024029845101d60d7406e852b12650376066807901d60a6408680bf02a2009c06e80c700ca24245fb8279011a2384aa340eb817e0544a24812e81c7014c0788008819b005c029824b010e0024227843b08a20334aaa91271659033612580ea80a7014c066824b01c61b04075d1bf09f1038e0298065019a092c0438009002e082c05dd1f70175033606682a500a6033433c86c10012005c071933905621552071c053019a19e400480170176038c02980cd0cf21b04145944901b6019410491f71392556c490816305d5038e02980cd289219e436080db00ca4a649fc927f01c608248fb94811392556c04280bf141604ba066c053019a1b0403292a906ba042c0758a2c8217014c06686c100ca4a6493f870b2b2a038a075c0530d82036c032829929022c942918b1e81c71e8400440cd80a6018e9ad870b06ee081c0328017001205dc1ab811b017e1e84aa6880501ba0474099890880a7018c73a806301d6014c04386ab14f5014e03186c100a60334592405381c6018c075810b175a023c08b875f02fa13bc250805314f627940388db9258a37ea029c6dd00a6057467541178dba018c07580e3011e34a4a3f410b80c61b0439b92650d82018c07186050046073c592810b0202397c58f410b80c61b043028bc30046170c2de863d01c6042c271929708da4d3a085c7372bba3b7400f91b281c7018c07586c10c0a008c39e80e309ca139c58d95dd021616f42e1817d17861ad431e8c9f065e18140808fdf26a20b44016951503c1038e360806301d62eb4302810b01561d7c23795e913a1033630293db00f705f4ad5406380f6045c57581211646260481d89e500c62c7c128950e80c701ec81d86c100c61f9407189d680c701ec59288e700f62c9481d86c11302045c090941d022a52c43fb82a508b217b486284712672183c185806308620334140412180f60484ad68b24824301ec0928a2d0a52148c0908b1a824b01ec81d86c1024a08cc11a802306b604b421882f30fee374a096c35b03860f4c05e828b2a7a33aa092c07b207609e403d8365207504862738b1e822f01ec360903b04620d94a59407b80f6045c1bb835506a2489c5824117822a0b041bb83552666014a08acb2106ee0d54999944c81c704542b2867b0ce6038ca088460822b0d7417980151045037e144834b033608b406f4113a6220a0207acb1f15d62c8c0c189e481d7000c03d86c10c0a4f6c03d86c10c0a000c42b80eb00f61b0400181d108da4ce41198ad9050103ae0e8800301d601ec36094b3087201ec58f80f5164903ae03d87250d8101ee73a811300f60ddc8ad407b81d601ec08b8837022903ae03d883d06ee03aa08bd513255a03aa08ac07b02260ddc23a8b1716e64ccc1aa835121ca28fc5ba833d214101ee41b8113022a4ccc1aa807b0a46083a08ac11526660d540a241158a82456c08a933306aa543caa44115907a4ccc1aa8a2b0a462c02089d33306aa0ddc41b8113041e01ec29180ea82274ce484e931d044e044c4fd8b7716f20d145048b00822749fc1419339044e42740898b73162e28fc4fa92d915f9044e84e845501eb148c5218a2b2a1e26fa075cb71132e0afc56a407b9296290415f8a1e809b10c40a9906707a500e638484d518f900ae19680a280130194015806d02320194015806d00123f9c0574009801201947da9273081a0002004c02b00ca00e405f80c5005601b403280eb00120a6403c832100021624571804d00f601fc10b8125190d01fe5df827a80f700ac036806500f20c8400080eb0b122b8c206911c809b0194435929924fe4474a8b8168801301e40269449017e0314015806d00ca005c0758321006200042c488dd15c61e343c890dd0ff21e9403f8bbf0b3e008414e807b256e) (q (ReplayFast.packedGroup 6 0x14a05bc35d06960d6c01d82bb042e096c0a080ff0e461b140c680b703861a1c06e81e102d5037615d81b108de04940fb82d9019502de1ad825b05760d7410b8529035a02dc1ae835b03c102de270816a807700ec05b8837033902de05b82dc81370bb404d82f2816f02dc06e82e3053a02dc06e82e305ce00ec14582890136096464b8d7281f70a640be82f281db126c16840dd807620dc0be82f306ba0844675807901ba28d441b85290656139c291817881bb00ec16081130a4605e42738529107502de05b817d05dd02de0be80dd016e0bb414c835b010e49cc0b4927f002a00ec35088ad02c20ee425084e72ab20b7c21e80530d72028c0e983ba81bb19cc3f640b7a2f600ec0039253106e00ec05b93390d5603b416f8346816f0a7c14592530536005441b80fb2bc2241c01d8de7016e0e9c0a840b7abc216840a489d304262f0a01dc7370ace02dc00f8be90b860ccc312803b01ba1ad40378bc3039200740cf829f05160a341508e7524a6086400a80fb046a0b6a06ec0b7003e2fa4312817d00760ccc2e185670e6e1ad40378bc301ba067c0f440cb82060aec4ec40b7906e0e72059d151021101260758006805f00bc1be8049022202ca017c02f016e3edc7d88fb30af2132442288470e9220c47da86e7045e032a05bc02f016e157419440b7845e15f401791c9016e00f41118793106a01a413f913c805f4724149802f1e763ce42358ed0809301247d9411186fa15f405b86a904ba430205bd13f14b606bc0448096816708a4149404984d63e02001d17b0092170c35e800311be007431687130c0a0382024d17b068e000c46f917b003a02dc0aa85a11cea01242768151045a006460a8173048d012600188df22f600742d08049016e055c4338e7502aa031c250817d0e7a138496b91b3073e077412180b322da04440f9814f036d04467048bad1ef102de00188df22f600740be84eb09de02dc0888049262e5412088c73d0b4202ac00180b723660a8c121824525e254c205bc5a105c6467caf094571d3604446f340b38b42000c171829928be4a04abc80b280830ab4492403f816e010401f411b843a10fc08d411d8656114422c811c82f307445a340f981f205e2093d57f0c29037e07a8251000101160cb81ff0876114c2378126804f009c022409d804e0272011c02301bd076e01381da84cb009c411425b804e0db212bc02706fd094e01386fe84a3009c4d041478046051a120c027055508e6011860c8343009c0d04129804e04a2014c0230051024601380908103008c0404235804e11f2116c027116d05ae013816a8457009c39d4225804617ca10fc0270bb9072e01181ca8433008c98741e7804e079a10bc02711e1035601380d483ef009c0fb4187804e061a0fcc02703f108460138c9a841f009c4c0415b8046056a106c0232571082e01188fa8347009c0d14209804e20fa103c02708b9080601384548097009c02541ff804e3f1a0fac0230b3907ce0138e2883df009c4b141e3804e221a0f0c0271665076601388ee83a3009c66e41cf804e2b9a0e6c02712e907260118d528387009c4c341bf804e4aca0d8c02710a906b60138fe0833f008c31e419d804e22020cdc02715e106460138cd2831f009c4f94189804e2cf20c2c0271995060e0138c8a82f3009ca084177804e3a520b6c02725b905a60138c4482c7009c9a24153804624420a8c02704190516013893c8283009c4bf4135804e251a099c02712ed04be013896c825b009c4b84127804e2572092c027130504860138942823b009c4ca411b804e264a08cc0271319045e01389408227009c4a4410f804e24e2086c027136d041e01389728207009c49d40ff804e263a07ac02708e1033601389908187009c49f4065804e2622031c02704f9008e0118027804e019408c800d00c6019412640bda0663d941338de2811f009c0df4089804e2d92021c027011e0334272883f01861acc044804700861ce496e86df0bbe2e649c88043053e333415680bc8113009c047808900ba03360be827881930a940648e0c802f005c08a40c9881a003470340c786ba031637d8b2f02fa4f6a04ac6231c8100260048377001202540568b25120202fe1ad8205033202fc0e3815d268d02fe1ad81c9038e3e0c37e8888812b28b44898a2d0e7a149c58d834921ad002673a80bf002e3f2c029800914f6260458f809513ca0f940c887e500e21b0c5928ac10e4e034408140bf817e40a44f280bf205200244c080c7163e005c53d805300e21f945928727020600244c0801714f601c418340bf9cea02560048a2d1302005c53d805313ca01c407f89e5145a2c7c07587631036148ca198b2516460ccc3bd4017831239d4a9280171cea02fc001861311ea07441ad93990872032407a40178006574c00b8e75012a03ac39e80cd15822604063885724a6288405a80c51639031e0fd89e4817f000c30988f5291d011622a8044811b019423b4083975a03047ef40278106021c0048027013e044a041c063021e021c05f81510106009c2878b4905dd020e08b808727420f3c083810d018e002403180270106143c7b2891717ee0234aa94117a77e018c087c0650d29042e04f931081e3273453689de81c7005c047801700062d9414f809d01c604249cc95b303a203c436f84ed083e0f5c9b08b8a81e3) (ReplayFast.packedGroup 6 0x2ec0d7907320f2002c9c7401f8006001c6f7903f1ee2099c00e8ef702fa163483c95c90d4201a46bb9072803b000c00e903f000e37bc77b90532a1228f41e4907700623dc43a9907311222f542698027048209dc2128547074e15144e5401d9dee001c6f7903f02fe3dc4133801d003e41dc14088eb12621e4c82e87b522d60bd4189401f800e37bc1338ef702fe05f483c939703da12b4028805520e64f1482e401d9ee237bc7e78c4d06d205f49f840078006001c043824b1dee41dc7b8803d0c7e05b483b8ef7003a02748298287031634dc8e1905c803b00c4085824c8033001c83b400983c60aa4629824c8007000c00e80190012457c0378135273256cc34c805b11b2000c00280b2803b000c00486df003201bc0018009024a007409a827300f1007600c80030012038c198806f2732002400180e300320cc4037801d138a00240a08dc4803b000c00480e3066204d400c806f291623a441680d30d52365c1ed80fe803303ac0018009026a0064217810906ee3a7474788e90122027c9258082803303ac004800301c63a3c00e88e9000a024404f81a124960ddc05c8c6f2b49000e071801f00fe020400c841f026a512c00f8003000a05f423795d900cd006600f8081047e01bc2d080e30c06002409a8019245657bc04d85c31dba4d9409a885c803304d4040801f047e01bc21184650b42038c30180192502385c058809b0b86531200cc01f010208fc03785a101c6180c0048135254a006404d855917d9026e0148966803f038c694801e81030024352407f803a01bc075809f2495019e1809352801304d40438008803f04d403c40098012007c39b862d0012019c2e181350e26181407092730039019e5f48008806b10c40f1400980fe04d47e58035001204d4006801d0b42019c03f80c7010202f482a905301a639d43738290810300d403f89c1026a39d40ec807503b501fe01a800d040500d6006801d0012168409a805b02fa00d40dc829905122f3c6b94035826a016c30291ef001205f4006801d006a040403f82ff037e0bba03fc009006a0034055817d026a016c30291ef003a08ec03f831524fe47747ca826100f100d6095800d003a04d402d823b0c0a47bc004817d054e031c309925100a615d401a942d17c642dc131821b0f221e9416380730dce02da01ac05b10d613dc14c807f05e5002609a86130012016c24a805309f2035401a8e23025500d609a800900b64e64ad988d9092a031c04d40098c5610e4006801d026a00d423788572bea23e49c18008806b13b43158439001a007404084a1018e04d4266803528ce45ac33580092aea026e08095a7066d00d63158439026a4e0c00480f1025640cc81f903d206a160423180348103003406d8081026a080c73a809a81b702040808202810304d402d8081018e51d4277860500ce215a040c081020213bc09a808106ee026e188852701b50206040812b1cea05249f1809b08de02ac51b409b826a016c040860523de063c084809b053249fa0a4c13500b618148f7857114fe06fc1298f22810304d402d8605010233aa0a0cbdf1b0104d60718214825b021c095402f82560164017812b01123b72017c12b025a446c0174033a7ca0272017cb6d277e4f94988809f006600ba096c12b0f520af2095ce030256104c6c3412b867200346fd41258c4604ac1fe9134823716c4394811b1082216caeb411b8eca1de43bb81d5269904460489050820705ec8bd8b9680731c5c01c40ff849e3912049c09300b5037619d8d7281971a6c10540c983d60b12062c26702e102de090807513a9008e0168022812b094408d811480bf017c0b14071851e058a015c02b0001018601d85d080b7016c03082bb00f1018605b807100c2481cafe933303dd018601d8061016e06740be88df133e02ac00e922b254a45b4624407180c202540d8807103260332038c0950362018405b807101c60404081817d00a601dc7028e030dd20322038c0610076021c03880570d5501c604a81b100c202dc00e80712549025603080b700762ea42e8406180f213d405b89ff253a0d7c95385a9275d016e03080b700b62ea40974061810e01e4355807900c201d4029406180b6025473a8ca100c22874080833480c302dc04a8ca1019201e401d805b245639d406382170a5a018419e8abd25e2068c0fe89d8812b016c05b8ba900c2016c2a086db0e62147c10b406180b601e405b803b01fe481c29680c500c2215ca7b8053037a01d42da809480c302dc07f920700c22762038c18f0549018606292a500c216bca25807100f202dc07f920700b611bc561803b0a5a1cf406382170e4631840d180dd157203ac27085470c4a0652062c0b701fe481c02d80cb018a2b42065c0b701fe481c03c80cb0c3e01c401d852d0e463184a3e81a280e302dc07f920700b61cf40ac89d900f213d401d852d156e0c340388087066903fe02d80b7175205aa02dc079016e0674903805b15c204b202dc0b7033a481c01d81cd00f203fc16089db00e204440c38abb0872112c8648adb00b6187a088c079033a044405b808701fe01e416089db00e203240ce829526662afc19e891e81ff06749998079033a03fc088c355039d03fe2918134816f02dc07f835106ba0ae207fc0b706a20d6c50640b786a20d6c1ae80b7143a14ac10b40dd888e)))) (q (q (ReplayFast.packedGroup 6 0x7401e8078809b0d7428e935f0cd900f69b2835113fe06fc10f807d0cdd0076125801c80470054179401d810e01e4011801d00ea016c01ac07f140d007600e8005006a207c56b403581ea007402d80df00e1008e02d808d004e001406f8132803b016c0134019854e4f4a008d3e50b1a038c0088277007601fa008c58d0032015c9119179002245ec0be82ef001a033c2d0801d10d2030c3228bc2803301bc2c68057019e45ec0be82ef05e6006400ec00d053d00660be85a1064a0e5c06180c51785005600c8015003a4d941a8933304c9007600e806904ee006400a803d009a00f4034801d050200d413b8019002a08d4011802908da023c0738a70804701a400e8281006a08d400c80152ab200f4438802304ee08cc02985a102fa45ec2d7814301ae56ac06e808f2a2a29c427582ad01920a7c3418711016a0894049807300ca28a4197825480e704e41978b0c80cb079c438818d03661dfc429806501022d449aa86ae80cb01940394093825638841b540738a52279a032c07300c9023e00c801502ae419c084403d80d20074140803504ee168400c803d04920d3406d807703ea023c04980b113fe029c05282e30142020c4708436811f56b427380d50a4602ca03bc0152a2a041410684ea807b00740348277007a0d346f3403d803a01a413b8237050200d41138019028605740f3803d09ce019a034c059011d007616e805100330064034801c80ab17b407d401980b245ec00c404b80ea01dc056402981061394873927f0616183c8a880a90502171c014401786ee012c21c8101002e1164107404b80a610e4002804b01d62274270852500a9017e14c82cb05c6003405b809f24fe05a41a5805f26420adc170836b0ad228da02fc00500be14ac06c409f8696027a05bc16905320034171800509420b44abf86532466134c07c805304be026c40b932100c5027e00280f10176036c05b809f01aa138426592e3017211e4a3587ba80cb033403285190225030e0a385e5033e382a035c06b181102b60618121015a043c0028521022d030e056852b021d02b605687e5024102b6056835b0a4a05140ae852f0a2a030a056c51f022d0016399835d0d9e1be43d786fb000a33c4056848907ae4b9400892d50dbd02b6399835d0df21b2c36795b1000b0d7467880050e6602b437d86f90d9619ec11c80e9020605a458482eb24ba08f40654103891203a61ae86fb0cf61ccc37c92fd165e02b4152828b0d9205a40df82eb24ba246c991401f8b6a01e2009c6df0216107c1828052800b222c399854903ba077c1ae95ad2b564d7c33d86f902a64bf427580050c160f8c00f80e8800b32041c98005248635540098cda816308c402b80ab053e2fb405886de81f72c9407d837716e903ee2a08053004d031e01380718fca53fc0388b51018e53fc08387e5010203345928449004a117c5688afb02360a4490c909d1662059c5a040c78fca53fc4f8407180e201b4063835b04ee494c140829d069a03ea038c10700e2044427281031bc6043425884a312bd044627394ff0fca2ce2086cdf1095e378a081c10700fd01c627394ff020e1f940198b3900861394273957f00e20de434640c78fca53fc043811100f204340958a9b020e139c0408b390b6602fc0af80c702fa139424b8102822353fc3f28b24821b01d4094410b80fe2caa083d4ff020d042693f8082820f1f9406689f10102035406c8107213a49fc99c810d15f60a2c1198b390216056c0e582990389041e3f280d501b2041c084932515f504363f289f1019a07ec04080d501b208140d3909d01ce4ce43078afb044e08cc0858199021a2d4418781430d8e071a086c20503e2128439c819509ca014c1a98b6702ea0e2c03982090925042e06a80d900a61e9c01284e516a104263f2808113e20334083873916a200940294107840a020c2a441018062044401bc037049903fe270802101fd037e2f680068007000c06f40ff80060e9a07ac003022903c6001825680c7000c03140eb80060942071c0032b910386001811881b7000c0fc40d98006084206bc00324c10356001820681a7000c3a140d180060802067c0030e35012e001804a818f000c64b40c580064f4205dc003032102e60018188816f000c0c240b38006060a04fc00302ed026e00185d0812b000c566409180060432046c003020d020e00180f48103000c5a7407f800e01a40378407006101a604e80d880cf000c046406181a2033c91e40278006009a02fc079000628d4160811280ab000c08e403d800606140bb830f033500d60f2917b068e0144029917b02fa00f414c803504ee0b8c4704035a3e20eec02a8401080e00d202ac001081a51c201ec03d00a3000c030403d84ee00542188264806b38640c090f6803f000c04a401d965609340c580a703c600d4a4281c1037606d415484ab1e9e0acc21184bb0ca61ab200cc007001205bc0048b2b017a00d4005c27700f100262068007801641e40048def000e05f4047400b800600246f780191ee200246f7800700be4174043824b16da414c1de813a8013002403680d7015d00260048f710016414c0be9079207e099c09d400ba2f6001a004c00920a61ea4003400980da0e24a848b2b000e0e24004818a800f007477b80071bde40fc0bf8f7104ce007c83b8369126241740068e83018a) (q (ReplayFast.packedGroup 5 0xa9c012401d80520072000c00124d501ae153806a8083010400e409590e20072049c00128e5018e1538062811f0004ab8408d800236da045c2a70455020e153829681030a9c1b0407f90d6007203ec8a9003901ce0008f8480e352cc00e406fa6720072036c2a7017501a600083ba80cb49fc00e4061800248d202dc0011edd015e119801c80ab0ab400e4051851a0072025c28b003901160008f64807f0004764403980023d82019c0011ec500be0008f72805700046e1402380023982009c0011ecd002e0008f68800b0004033808a8003002c00280010025005e025807880270054177400b802a0034000807d05dd0006005800100220b72005c00100220034140400982fa008a000c0150012000400282f280130034140817d0046000600a8000800b003403c8d2901ee24b2000c2e50002000e02980f5004e001c002805480030034000824b1a52004c02880088003005c000800900a20d44000800b0012000c1c5829900ad002e0058003002e56ac14c800123e200341ad802f006603bc448802a80670034080803f04421e4c41a816900c60034118886b102e028c319941501ad000603c835d06a20d6c1a58001094255fc168813f0ca6059401c93e7283200ca000c003000210e418a91f1016a011402bc10906ba0d441ad80d501b602ec29180b309ce017a022c00d007e08843ca876d0f1a1e7c0038ef11ffe40cc6f18caf02fe05340a58b07035606a409180610751000601780008067035429480da805f0d44228845301c1005e00680ae801700340054013801a02f413182610255000e0068003049634a40288b2a8007000c0098053024d004e0068dbd1d2e47c4027838b02160f2c1e4801300ce020c2a386df1d42108c2108051026e0bc41c14013812e0b5c0798bc08007000c029810a8007003402780030216005c00080670a8e1b7c009842300a204dc13b829f20ce0e0a00bc00d01a2011400b886923b5003600a803300b20224152835b001a001402c805706ee01b402d80e5005d016e117807900b252cc044838280af082402182f3069600f2023c0ed05dd00f61778c6f0e7203045db400d80ae00341178057008e4794179835100b2009c14f8079007a09e4104906680af0164033804d81120d1a012c0250165006e14f86450b220bbc0d2864d12360bfc00d403d85e602cc675835d004b036c29180d4803b00741bb80250cda0074002852515a1009601e8acf025e276404a8ac1004a2adc00e800515a214ac50e80bf0a2a2b2201ec4e7003b015c0268057003a00f45684057803a2b2a026c6dd003a147c06a8521018e289a01ec7e506aa013450e401da666) (ReplayFast.packedGroup 4 0x26401a400b85de000400280ab01ae01f403582fd0105002602c8005850200249df804d01124d9413c8009277e00140298001054a275c14f81310696034c60586df255600640398071008219fc1b58061041204f2004c09d01120bcc1ae827900ba19bc000816d0012034c1a34009853e09e4002800102621644179834b05de006c3268028800b0a04019805b007e092c000809d011201141349365000a507417a82a5023e00bc0eb82e5007200fc00084eb0942023c042400585020224011809d008a09e402d8093078e57d4018841f07f2002a000c00102fa001416e4001ab5a001401d8009000203ea004c0050076005c003c0870069001600480532b5a03ec002817d000300040034009906e003c0048004801f00140088027005a003c010801d00d100862728020805b0d6c0088151007a09dc04a802d222201942368068805b09dc02b835b053201540258043005a07d4538404380a209dc2e08011009e01f410c403d84ea01bc23687a10091009e0028011004e016413b803d17ba023400a84e709ca05f4023808a807b01641ad801109ce1394010808d011601dc0be8046804f0d6cad68063004d003e02c8005800a0a0404482a4800b0d2c140809d01120014140800f00ba058c1048043007900a602082d30101003e13c800e804b))) (q (ReplayFast.packedGroup 2 0x14c02c827700d2224403f82d1004a03fc036400b801200140088346801300140be800b05e60a64002800904ee000403d82ef0022092c337835b001e017c236802500c9003e022800f2556146a005c00502fa00040028009054a0d2c14f8011009e038c13b85570016151c033400f807e0114019802f0026) (q (ReplayFast.packedGroup 1 0x4b2001c0030002001404d805b0002001403c801f01fa024403a80068013005c0154005802a00140be800b0cde0024002801105e60c54675835d006e) (ReplayFast.packedGroup 0 0x7000a000c0298001013600340044007800a000c03c827104de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35917 : (runProg 6 (evenMask 217) (s35917,get4 s35917 0) p35917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3704,(R Z7403 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z5040 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u46 (R u38 Z1935 38) 46),Z6063,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨(R u127 Z2837 127),(R Z6826 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z167,Z4044,Z7591,Z167⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z5262 u32 32),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2108,(R Z6238 u88 88),Z2108,Z2108⟩,⟨Z3012,(R Z6956 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z377,Z4634,Z7748,Z377⟩,⟨Z1387,(R Z5616 u100 100),Z1387,Z1387⟩,⟨Z2341,Z6498,Z2341,Z2341⟩,⟨(R u63 Z3241 63),(R Z7109 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4849 u32 32) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5825,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6714 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R (R Z7231 u82 82) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,Z7465,(R u65 Z28 65)⟩,⟨(R Z887 u22 22),Z5095,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2006,Z6099,Z2006,Z2006⟩,⟨Z2883,Z6850,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z221 65),(R Z4152 u100 100),(R Z7636 u92 92),(R u65 Z221 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5294,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2136,Z6322,Z2136,Z2136⟩,⟨Z3071,Z6998,Z3071,Z3071⟩⟩,⟨⟨Z406,Z4692,Z7784,Z406⟩,⟨Z1470,(R (R Z5714 u32 32) u100 100),Z1470,Z1470⟩,⟨(R u46 (R u38 Z2363 38) 46),Z6559,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨Z3264,Z7131,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),Z4880,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1786,Z5869,Z1786,Z1786⟩,⟨(R u113 Z2624 113),(R Z6736 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,(R Z7258 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R (R Z7511 u88 88) u92 92),(R u1 Z45 1)⟩,⟨Z964,(R Z5154 u100 100),Z964,Z964⟩,⟨(R u38 Z2034 38),Z6142,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2932 49),(R Z6881 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4332 u100 100),(R Z7667 u92 92),(R u86 Z281 86)⟩,⟨Z1201,(R (R Z5454 u32 32) u100 100),Z1201,Z1201⟩,⟨Z2172,(R Z6391 u88 88),Z2172,Z2172⟩,⟨Z3124,Z7026,Z3124,Z3124⟩⟩,⟨⟨Z455,(R Z4747 u76 76),(R Z7830 u118 118),Z455⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R Z5742 u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨Z2454,(R Z6595 u118 118),Z2454,Z2454⟩,⟨(R u127 Z3300 127),Z7160,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z714,(R Z4916 u76 76),Z714,Z714⟩,⟨Z1824,Z5971,Z1824,Z1824⟩,⟨Z2682,(R Z6757 u82 82),Z2682,Z2682⟩,⟨Z3602,(R Z7291 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R Z7539 u88 88),(R u65 Z126 65)⟩,⟨Z981,(R Z5211 u32 32),Z981,Z981⟩,⟨Z2050,(R Z6190 u82 82),Z2050,Z2050⟩,⟨(R Z2989 u26 26),(R (R Z6903 u82 82) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4538 u32 32),(R Z7710 u118 118),(R u79 Z341 79)⟩,⟨Z1287,Z5503,Z1287,Z1287⟩,⟨(R u108 Z2269 108),(R Z6442 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u46 Z3183 46),Z7067,(R u46 Z3183 46),(R u46 Z3183 46)⟩⟩,⟨⟨(R Z507 u76 76),Z4778,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1553,(R Z5769 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2530 113),(R Z6647 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R (R Z7202 u82 82) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z745 79),(R Z4983 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1912,Z6019,Z1912,Z1912⟩,⟨(R u113 Z2739 113),(R (R Z6794 u88 88) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3654,Z7359,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R Z7426 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R Z5052 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u46 (R u38 Z1939 38) 46),Z6070,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨(R u127 Z2847 127),Z6830,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4078 u32 32) u76 76),Z7604,(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1051 86),(R Z5266 u32 32),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2113,Z6255,Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R Z6971 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z383,Z4644,Z7756,Z383⟩,⟨(R Z1392 u92 92),Z5649,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2345 u110 110),(R Z6527 u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3249 127),(R Z7115 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4854 u32 32),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1712,Z5839,Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z6721,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,(R (R Z7237 u82 82) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7473,(R u65 Z32 65)⟩,⟨Z938,(R Z5116 u32 32),Z938,Z938⟩,⟨Z2015,Z6107,Z2015,Z2015⟩,⟨(R (R Z2907 u88 88) u118 118),Z6856,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4172,(R Z7645 u92 92),(R u65 Z232 65)⟩,⟨Z1130,Z5306,Z1130,Z1130⟩,⟨Z2144,(R Z6350 u88 88),Z2144,Z2144⟩,⟨Z3086,Z7006,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4708,(R Z7796 u118 118),(R u1 Z415 1)⟩,⟨Z1481,(R Z5727 u32 32),Z1481,Z1481⟩,⟨(R u46 Z2367 46),(R Z6564 u118 118),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u63 Z3269 63),Z7138,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u46 Z678 46),Z4887,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1791,Z5943,Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6740,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,(R Z7266 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R Z7522 u88 88),(R u65 Z66 65)⟩,⟨Z969,Z5169,Z969,Z969⟩,⟨Z2038,Z6158,Z2038,Z2038⟩,⟨(R u113 Z2947 113),Z6888,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4368,(R Z7675 u92 92),(R u86 Z290 86)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5459 u32 32),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2182,(R Z6399 u88 88),Z2182,Z2182⟩,⟨(R u127 Z3151 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4757 u32 32),Z7841,(R Z480 u26 26)⟩,⟨Z1529,(R Z5748 u32 32),Z1529,Z1529⟩,⟨(R Z2504 u110 110),Z6606,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3320,Z7171,Z3320,Z3320⟩⟩,⟨⟨(R Z721 u110 110),(R Z4924 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1831,Z5979,Z1831,Z1831⟩,⟨Z2691,(R Z6765 u88 88),Z2691,Z2691⟩,⟨Z3632,(R Z7310 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R Z7545 u88 88),(R u65 Z130 65)⟩,⟨Z985,Z5220,Z985,Z985⟩,⟨Z2066,(R Z6199 u82 82),Z2066,Z2066⟩,⟨(R u90 Z2995 90),(R Z6909 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z349,(R Z4548 u32 32),Z7717,Z349⟩,⟨(R u90 Z1333 90),(R Z5587 u32 32),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6455 u92 92),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3195,(R Z7080 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),Z4783,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5776 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6662,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,(R (R Z7207 u82 82) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5007 u32 32) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),Z6026,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2750 u118 118),(R Z6799 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3665,Z7371,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,Z7445,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5066,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1943 38),Z6078,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2855,Z6840,Z2855,Z2855⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4098 u76 76),(R Z7616 u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R Z5273 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2122,Z6283,Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R Z6975 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z394,Z4660,Z7767,Z394⟩,⟨Z1414,(R Z5660 u32 32),Z1414,Z1414⟩,⟨(R u46 Z2352 46),Z6539,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3253 127),Z7119,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4858 u32 32),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5853,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6725,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3491,(R (R Z7246 u82 82) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R (R Z7501 u88 88) u92 92),(R u1 Z37 1)⟩,⟨Z948,(R Z5143 u32 32),Z948,Z948⟩,⟨Z2025,(R Z6122 u92 92),Z2025,Z2025⟩,⟨(R (R Z2911 u88 88) u118 118),Z6862,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4180,(R Z7651 u92 92),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z5310,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u46 Z2154 46),(R Z6362 u88 88),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3099,(R Z7014 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z437 65),Z4724,Z7805,(R u65 Z437 65)⟩,⟨Z1493,(R Z5731 u32 32),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6571,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z7145,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u46 Z690 46),Z4897,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R Z1812 u100 100),Z5957,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2664,(R Z6746 u118 118),Z2664,Z2664⟩,⟨Z3578,(R Z7272 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R Z7528 u88 88),Z88⟩,⟨Z973,Z5177,Z973,Z973⟩,⟨(R u38 Z2042 38),Z6166,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2956 113),Z6892,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4452,(R Z7686 u92 92),(R u15 Z308 15)⟩,⟨(R u90 Z1262 90),(R Z5463 u32 32),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2214 u44 44),Z6411,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),(R Z7046 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4767,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5752 u32 32),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2515 49),(R Z6623 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z7178 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),(R Z4933 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1843 u44 44),Z5990,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2698 u100 100),Z6772,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3641,Z7331,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z158,(R Z4008 u32 32),(R Z7551 u88 88),Z158⟩,⟨Z989,Z5243,Z989,Z989⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6210 u82 82),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3002,(R (R Z6915 u82 82) u118 118),Z3002,Z3002⟩⟩,⟨⟨Z360,(R Z4572 u100 100),Z7733,Z360⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5602 u32 32),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2295,(R Z6467 u92 92),Z2295,Z2295⟩,⟨Z3216,(R Z7085 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z556 79),Z4809,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5783 u100 100),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2538 113),Z6670,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3433,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5011 u32 32) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1927 38),(R Z6034 u82 82),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2775 u22 22),(R Z6805 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3684,Z7380,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,Z7453,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5071,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1978,(R Z6094 u118 118),Z1978,Z1978⟩,⟨Z2872,(R Z6846 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z206 1),(R Z4116 u76 76),Z7631,(R u1 Z206 1)⟩,⟨(R u86 Z1110 86),Z5285,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2131,Z6306,Z2131,Z2131⟩,⟨(R u127 Z3061 127),(R Z6981 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4678,Z7776,(R Z402 u88 88)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5709 u32 32) u100 100),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u46 Z2358 46),Z6543,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3259 127),(R Z7126 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4865 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1763 u102 102),Z5864,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2610 49),(R Z6731 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7251 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R (R Z7505 u88 88) u92 92),(R u1 Z41 1)⟩,⟨Z952,(R Z5147 u32 32),Z952,Z952⟩,⟨Z2030,Z6134,Z2030,Z2030⟩,⟨(R u49 Z2920 49),Z6868,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4238,(R Z7659 u92 92),(R u38 Z262 38)⟩,⟨Z1181,Z5436,Z1181,Z1181⟩,⟨(R u108 Z2165 108),(R Z6373 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3109 108),(R Z7020 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4733 u76 76),(R Z7817 u118 118),(R u65 Z447 65)⟩,⟨Z1499,(R Z5737 u32 32),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6579,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z7152,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z705,Z4902,Z705,Z705⟩,⟨Z1817,(R Z5963 u82 82),Z1817,Z1817⟩,⟨Z2670,(R (R Z6752 u82 82) u92 92),Z2670,Z2670⟩,⟨Z3591,(R Z7280 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R Z7532 u88 88),(R u65 Z115 65)⟩,⟨Z977,Z5186,Z977,Z977⟩,⟨(R u38 Z2046 38),(R Z6182 u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2977,Z6898,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z331 79),(R Z4524 u32 32),Z7690,(R u79 Z331 79)⟩,⟨(R u90 Z1268 90),Z5484,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2223 108),Z6423,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),(R Z7052 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4773 u32 32),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u86 Z1541 86),(R Z5764 u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2526 113),Z6630,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R (R Z7186 u82 82) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4955 u32 32) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1879 38),Z6001,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2707 49),Z6784,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3647,(R Z7340 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z162,Z4032,(R (R Z7566 u88 88) u118 118),Z162⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5253,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2083,(R (R Z6226 u82 82) u118 118),Z2083,Z2083⟩,⟨Z3008,(R (R Z6947 u88 88) u92 92),Z3008,Z3008⟩⟩,⟨⟨Z370,(R Z4584 u100 100),Z7740,Z370⟩,⟨Z1364,(R Z5606 u32 32),Z1364,Z1364⟩,⟨Z2313,(R (R Z6486 u92 92) u118 118),Z2313,Z2313⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7094 u88 88),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z573,(R Z4827 u32 32),Z573,Z573⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5788 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z6707,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R (R Z7227 u82 82) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5019 u76 76) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1931 38),Z6050,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2820 63),(R Z6818 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3697,Z7387,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,Z7415,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R Z5041 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1936 38),Z6064,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2840 127),(R (R Z6827 u92 92) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z173,Z4048,(R Z7595 u118 118),Z173⟩,⟨Z1023,(R Z5263 u32 32),Z1023,Z1023⟩,⟨Z2109,Z6242,Z2109,Z2109⟩,⟨Z3018,(R (R Z6957 u88 88) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z378,Z4636,Z7751,Z378⟩,⟨(R Z1388 u92 92),Z5628,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2342 u110 110),Z6510,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3242 63),(R Z7110 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4851 u32 32),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5828,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),Z6715,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R (R Z7232 u82 82) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3771,(R Z7466 u118 118),(R u65 Z29 65)⟩,⟨(R Z888 u26 26),Z5098,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2007,(R Z6102 u82 82),Z2007,Z2007⟩,⟨Z2884,Z6853,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z225 65),Z4160,(R Z7640 u92 92),(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5297,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u46 Z2141 46),Z6326,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3073,(R Z6999 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z408 1),Z4696,(R Z7785 u118 118),(R u1 Z408 1)⟩,⟨Z1471,(R (R Z5715 u32 32) u100 100),Z1471,Z1471⟩,⟨(R u46 Z2364 46),(R Z6561 u118 118),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3265 63),Z7134,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4883,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1787,Z5870,Z1787,Z1787⟩,⟨(R u113 Z2632 113),Z6737,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3546,(R Z7262 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R Z7515 u88 88),(R u65 Z62 65)⟩,⟨Z965,(R Z5155 u100 100),Z965,Z965⟩,⟨Z2035,Z6143,Z2035,Z2035⟩,⟨(R u113 Z2940 113),Z6882,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,Z4340,(R Z7670 u92 92),Z284⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5456 u32 32),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u108 Z2176 108),(R (R Z6394 u88 88) u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3127 63),(R Z7034 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,(R Z4750 u76 76),Z7831,Z459⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z5743 u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R Z2479 u44 44),Z6598,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3316,(R Z7161 u118 118),Z3316,Z3316⟩⟩,⟨⟨Z718,(R Z4917 u76 76),Z718,Z718⟩,⟨Z1825,(R Z5974 u88 88),Z1825,Z1825⟩,⟨Z2684,(R Z6761 u82 82),Z2684,Z2684⟩,⟨Z3604,(R (R Z7292 u82 82) u118 118),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R Z7540 u88 88),(R u65 Z127 65)⟩,⟨Z982,Z5214,Z982,Z982⟩,⟨Z2055,(R Z6194 u82 82),Z2055,Z2055⟩,⟨(R Z2990 u26 26),(R (R Z6905 u82 82) u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4540 u32 32),Z7712,(R u79 Z343 79)⟩,⟨(R u90 Z1320 90),Z5505,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2271 108),Z6446,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u46 Z3187 46),(R Z7070 u92 92),(R u46 Z3187 46),(R u46 Z3187 46)⟩⟩,⟨⟨Z512,Z4780,Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5770 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6648 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R (R (R Z7203 u82 82) u88 88) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4991 u32 32) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R Z6021 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6796 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3656,(R Z7360 u118 118),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R Z7427 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z794 79),(R Z5053 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1940 38),Z6072,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2849 127),Z6832,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4080 u32 32) u76 76),(R Z7610 u118 118),(R Z190 u100 100)⟩,⟨(R u86 Z1052 86),(R Z5267 u32 32),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2115,Z6258,Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R Z6972 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z386,Z4648,(R Z7757 u118 118),Z386⟩,⟨Z1402,(R (R Z5653 u32 32) u100 100),Z1402,Z1402⟩,⟨Z2347,Z6534,Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R (R Z7116 u92 92) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,(R Z4855 u32 32),Z618,Z618⟩,⟨(R u38 Z1723 38),Z5843,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2569 113),Z6722,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,(R Z7238 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R Z7488 u118 118),(R u65 Z34 65)⟩,⟨Z939,(R Z5117 u100 100),Z939,Z939⟩,⟨Z2016,Z6110,Z2016,Z2016⟩,⟨(R (R Z2908 u88 88) u118 118),Z6857,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4174,(R Z7646 u92 92),(R u65 Z233 65)⟩,⟨Z1155,Z5307,Z1155,Z1155⟩,⟨Z2145,(R (R Z6354 u88 88) u92 92),Z2145,Z2145⟩,⟨(R Z3092 u44 44),Z7009,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4710,Z7797,(R u1 Z424 1)⟩,⟨Z1482,(R Z5728 u32 32),Z1482,Z1482⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6566,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u63 Z3270 63),Z7142,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u46 Z684 46),Z4888,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1808,Z5951,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6741,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,(R Z7269 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R Z7523 u88 88),(R u65 Z68 65)⟩,⟨Z970,Z5173,Z970,Z970⟩,⟨Z2039,Z6159,Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R Z6889 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4426 u32 32),(R (R Z7676 u92 92) u118 118),(R Z295 u102 102)⟩,⟨Z1235,(R Z5460 u32 32),Z1235,Z1235⟩,⟨(R Z2187 u110 110),(R Z6402 u92 92),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3152 127),(R Z7042 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4758 u100 100),(R Z7842 u118 118),(R Z482 u26 26)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5749 u32 32),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2509 49),Z6607,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R Z7172 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4926 u32 32) u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1834,(R Z5982 u92 92),Z1834,Z1834⟩,⟨(R Z2694 u100 100),(R Z6767 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3633,(R Z7313 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z3885,(R Z7546 u88 88),Z139⟩,⟨Z986,(R Z5236 u32 32),Z986,Z986⟩,⟨Z2076,(R Z6202 u82 82),Z2076,Z2076⟩,⟨Z2997,(R Z6910 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z353,(R Z4552 u32 32),(R Z7721 u118 118),Z353⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z5598 u32 32) u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6458 u92 92),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u46 Z3196 46),Z7081,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u79 Z550 79),Z4800,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5779 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6663,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R (R Z7208 u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5008 u32 32) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z6027,Z1923,Z1923⟩,⟨(R u38 Z2756 38),(R Z6800 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3671,Z7374,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,Z7446,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5068,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u46 (R u38 Z1944 38) 46),Z6079,(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨Z2859,Z6841,Z2859,Z2859⟩⟩,⟨⟨Z194,(R Z4100 u76 76),Z7617,Z194⟩,⟨(R u86 Z1059 86),(R Z5274 u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2125,(R Z6286 u118 118),Z2125,Z2125⟩,⟨(R u127 Z3051 127),(R Z6976 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z397,Z4668,(R Z7768 u118 118),Z397⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5661 u32 32),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u46 (R u38 Z2353 38) 46),Z6540,(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u127 Z3254 127),Z7120,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4860 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5854,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2594,Z6728,Z2594,Z2594⟩,⟨Z3493,(R Z7248 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R (R Z7502 u88 88) u92 92),(R u1 Z38 1)⟩,⟨Z949,(R Z5144 u32 32),Z949,Z949⟩,⟨Z2027,Z6126,Z2027,Z2027⟩,⟨Z2912,Z6863,Z2912,Z2912⟩⟩,⟨⟨Z244,Z4184,(R Z7653 u92 92),Z244⟩,⟨(R Z1177 u88 88),Z5311,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u46 Z2155 46),(R Z6363 u88 88),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u108 Z3100 108),Z7015,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4726,(R Z7806 u118 118),(R u65 Z440 65)⟩,⟨Z1494,(R Z5733 u32 32),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6574,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7149,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z692,Z4898,Z692,Z692⟩,⟨(R Z1813 u100 100),Z5958,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2666,Z6747,Z2666,Z2666⟩,⟨Z3579,(R Z7275 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R (R Z7529 u88 88) u118 118),(R u1 Z91 1)⟩,⟨Z974,Z5179,Z974,Z974⟩,⟨(R u38 Z2043 38),(R Z6170 u82 82),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2958 113),Z6893,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4496,(R (R Z7687 u92 92) u118 118),(R u15 Z309 15)⟩,⟨(R u90 Z1264 90),(R Z5465 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2217 108),Z6414,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3163 127),(R Z7047 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4769,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1538 90),(R Z5761 u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2518 49),(R Z6624 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,(R Z7180 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R Z4934 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1844 u44 44),Z5991,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2699 u100 100),Z6776,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3642,(R Z7333 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z159,(R Z4012 u100 100),(R (R Z7555 u88 88) u118 118),Z159⟩,⟨Z990,Z5244,Z990,Z990⟩,⟨(R Z2080 u102 102),(R Z6211 u82 82),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u90 Z3004 90),(R Z6916 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z365,(R Z4574 u100 100),Z7734,Z365⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5603 u32 32),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u46 Z2300 46),(R Z6470 u92 92),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7088 u88 88),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4810,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5784 u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2540 113),(R Z6702 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R (R Z7214 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z758,(R (R Z5013 u76 76) u100 100),Z758,Z758⟩,⟨(R u38 Z1928 38),(R Z6035 u82 82),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2806,Z6808,Z2806,Z2806⟩,⟨Z3686,(R Z7381 u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,Z7458,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5072,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,(R Z6095 u118 118),Z2001,Z2001⟩,⟨Z2875,Z6847,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z211 1),(R Z4120 u76 76),(R Z7632 u118 118),(R u1 Z211 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5288,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2133,Z6310,Z2133,Z2133⟩,⟨(R u127 Z3062 127),Z6992,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4680,Z7779,(R Z403 u88 88)⟩,⟨Z1447,(R (R Z5710 u32 32) u100 100),Z1447,Z1447⟩,⟨(R u46 (R u38 Z2359 38) 46),Z6546,(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u127 Z3260 127),Z7128,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4867 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,Z5865,Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6733,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,(R Z7254 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R (R Z7506 u88 88) u92 92),(R u1 Z42 1)⟩,⟨Z960,(R Z5149 u100 100),Z960,Z960⟩,⟨(R u38 Z2031 38),Z6135,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2921 49),Z6871,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4324,(R Z7660 u92 92),(R Z268 u22 22)⟩,⟨Z1188,Z5440,Z1188,Z1188⟩,⟨(R u108 Z2166 108),(R Z6374 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3111 108),Z7021,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4740 u32 32) u76 76),Z7820,(R u65 Z449 65)⟩,⟨Z1500,(R Z5738 u32 32),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6590,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z7155,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,(R Z4904 u76 76),Z708,Z708⟩,⟨Z1819,Z5966,Z1819,Z1819⟩,⟨Z2671,(R Z6754 u82 82),Z2671,Z2671⟩,⟨Z3593,(R (R Z7281 u82 82) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R Z7536 u88 88),(R u65 Z116 65)⟩,⟨Z978,Z5187,Z978,Z978⟩,⟨Z2047,(R Z6183 u82 82),Z2047,Z2047⟩,⟨Z2986,(R Z6899 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z334 79),(R Z4528 u32 32),(R Z7695 u118 118),(R u79 Z334 79)⟩,⟨(R u90 Z1271 90),Z5485,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2224 108),Z6426,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3175,Z7058,Z3175,Z3175⟩⟩,⟨⟨Z503,(R Z4774 u100 100),Z503,Z503⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5765 u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2527 113),Z6631,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R Z7194 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),(R Z4963 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1880 38),Z6006,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2717 49),Z6785,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3649,(R (R Z7341 u92 92) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z164,Z4034,(R Z7568 u92 92),Z164⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5258 u32 32) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2104,(R (R Z6227 u82 82) u118 118),Z2104,Z2104⟩,⟨(R u90 Z3009 90),(R Z6949 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z372,(R Z4588 u100 100),Z7741,Z372⟩,⟨Z1366,(R Z5607 u32 32),Z1366,Z1366⟩,⟨Z2338,(R (R Z6487 u92 92) u118 118),Z2338,Z2338⟩,⟨(R (R Z3228 u110 110) u118 118),Z7097,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z576,Z4831,Z576,Z576⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5819,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6710 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R (R Z7228 u82 82) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5020 u76 76) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z6054 u92 92),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u63 Z2824 63),(R Z6819 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3699,(R Z7395 u118 118),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7422,(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z5047 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1937 38),Z6066,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2841 127),(R Z6828 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z179,(R Z4052 u76 76),Z7596,Z179⟩,⟨(R Z1046 u22 22),(R Z5264 u32 32),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2110,(R Z6246 u92 92),Z2110,Z2110⟩,⟨(R u63 Z3023 63),Z6964,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z379,Z4638,(R Z7752 u118 118),Z379⟩,⟨(R Z1389 u92 92),Z5643,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2343 u110 110),Z6522,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3247 63),(R Z7111 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4852 u32 32),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5832,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6717 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R (R Z7235 u82 82) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,Z7467,(R u65 Z30 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z5099,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2009,(R Z6103 u82 82),Z2009,Z2009⟩,⟨Z2891,(R Z6854 u118 118),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z226 65),Z4164,(R Z7643 u92 92),(R u65 Z226 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5299,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u46 Z2142 46),(R Z6342 u118 118),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z3075,Z7000,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z411 1),Z4700,(R Z7794 u118 118),(R u1 Z411 1)⟩,⟨Z1478,(R (R Z5716 u32 32) u100 100),Z1478,Z1478⟩,⟨(R u46 (R u38 Z2365 38) 46),(R Z6562 u118 118),(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨(R u63 Z3266 63),(R Z7135 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z669,Z4885,Z669,Z669⟩,⟨Z1788,Z5871,Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z6738,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3547,(R (R Z7263 u82 82) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R Z7519 u88 88),(R u65 Z63 65)⟩,⟨Z966,(R Z5156 u100 100),Z966,Z966⟩,⟨Z2036,Z6146,Z2036,Z2036⟩,⟨(R u113 Z2943 113),(R Z6883 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4360,(R (R Z7671 u92 92) u118 118),(R u86 Z285 86)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5457 u32 32),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u108 Z2177 108),(R (R Z6395 u88 88) u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3128 63),Z7035,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z463,Z4751,(R Z7832 u118 118),Z463⟩,⟨(R u90 Z1527 90),(R Z5746 u32 32),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u108 Z2497 108),Z6599,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3317,Z7162,Z3317,Z3317⟩⟩,⟨⟨(R Z719 u110 110),(R Z4919 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1828,(R Z5975 u88 88),Z1828,Z1828⟩,⟨Z2686,(R (R Z6762 u82 82) u118 118),Z2686,Z2686⟩,⟨Z3613,Z7299,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R Z7543 u88 88),(R u65 Z128 65)⟩,⟨Z983,Z5218,Z983,Z983⟩,⟨Z2064,(R Z6195 u82 82),Z2064,Z2064⟩,⟨(R Z2991 u26 26),(R Z6907 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4544 u32 32),Z7715,(R u79 Z344 79)⟩,⟨(R u90 Z1321 90),Z5506,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2274 108),(R Z6450 u92 92),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u46 Z3193 46),Z7072,(R u46 Z3193 46),(R u46 Z3193 46)⟩⟩,⟨⟨(R u15 Z518 15),Z4781,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5774 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6650,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R (R Z7205 u82 82) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5002 u32 32) u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R Z6022 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),(R Z6797 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3658,Z7361,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R (R Z7432 u92 92) u118 118),(R u1 Z18 1)⟩,⟨(R Z810 u76 76),(R Z5062 u32 32),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u46 (R u38 Z1941 38) 46),Z6074,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u127 Z2850 127),(R Z6837 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4084 u76 76) u100 100),Z7611,(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),(R Z5269 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2116,Z6270,Z2116,Z2116⟩,⟨(R u127 Z3045 127),(R Z6973 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z390,Z4656,Z7758,Z390⟩,⟨Z1403,(R Z5656 u32 32),Z1403,Z1403⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6535,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u127 Z3251 127),(R Z7117 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4856 u32 32),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1736,Z5847,Z1736,Z1736⟩,⟨(R u113 Z2570 113),Z6723,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R Z7240 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R Z7494 u88 88),Z35⟩,⟨Z940,(R (R Z5138 u32 32) u100 100),Z940,Z940⟩,⟨Z2019,(R Z6114 u88 88),Z2019,Z2019⟩,⟨(R (R Z2909 u88 88) u118 118),Z6860,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z4176,(R Z7649 u92 92),(R u65 Z237 65)⟩,⟨Z1167,Z5308,Z1167,Z1167⟩,⟨Z2146,(R Z6358 u88 88),Z2146,Z2146⟩,⟨(R Z3094 u44 44),Z7010,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4718,(R Z7801 u118 118),(R u1 Z426 1)⟩,⟨Z1490,(R Z5729 u32 32),Z1490,Z1490⟩,⟨(R u46 Z2371 46),Z6567,(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨(R u63 Z3272 63),(R Z7143 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z688,Z4890,Z688,Z688⟩,⟨Z1809,Z5954,Z1809,Z1809⟩,⟨Z2645,Z6742,Z2645,Z2645⟩,⟨Z3572,(R (R Z7270 u82 82) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R Z7524 u88 88),(R u65 Z70 65)⟩,⟨Z971,Z5174,Z971,Z971⟩,⟨Z2040,(R Z6162 u118 118),Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z6890,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R Z4428 u32 32),(R Z7677 u92 92),Z300⟩,⟨Z1254,(R Z5461 u32 32),Z1254,Z1254⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z7043 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4761,(R Z7852 u118 118),(R Z483 u26 26)⟩,⟨(R u90 Z1532 90),(R Z5750 u32 32),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2511 49),Z6619,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R (R Z7174 u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4927 u76 76) u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1837,(R Z5983 u92 92),Z1837,Z1837⟩,⟨(R Z2696 u100 100),Z6769,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3637,(R Z7317 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z3980,(R Z7549 u88 88),Z141⟩,⟨Z987,(R Z5237 u100 100),Z987,Z987⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6203 u82 82),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u90 Z2998 90),(R Z6911 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z356,(R Z4562 u100 100),(R Z7730 u118 118),Z356⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5600 u32 32),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6459 u92 92),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u46 Z3197 46),(R (R Z7083 u88 88) u92 92),(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4802 u32 32),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5781 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6666 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R (R Z7209 u82 82) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5009 u32 32) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1925 38),Z6030,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2767 38),(R Z6803 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3680,(R Z7375 u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7450,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5069,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1947 38),Z6090,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2860,Z6842,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z200 1),(R Z4104 u76 76),(R Z7621 u118 118),(R u1 Z200 1)⟩,⟨Z1063,(R Z5275 u100 100),Z1063,Z1063⟩,⟨Z2128,(R Z6287 u118 118),Z2128,Z2128⟩,⟨(R u127 Z3056 127),(R Z6979 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4672,Z7769,(R Z400 u88 88)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z5662 u32 32),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u46 (R u38 Z2356 38) 46),Z6541,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u127 Z3256 127),Z7121,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4861 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5859,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2597 49),(R Z6729 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z7249 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z7503 u88 88) u92 92),(R u1 Z39 1)⟩,⟨Z950,(R Z5145 u32 32),Z950,Z950⟩,⟨Z2028,Z6130,Z2028,Z2028⟩,⟨(R u49 Z2914 49),Z6866,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z247,Z4188,(R Z7657 u92 92),Z247⟩,⟨(R Z1179 u88 88),Z5312,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,(R Z6366 u88 88),Z2156,Z2156⟩,⟨(R u108 Z3105 108),Z7016,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4728,(R Z7815 u118 118),(R u65 Z441 65)⟩,⟨Z1496,(R Z5735 u32 32),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6575,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7150 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z702,Z4900,Z702,Z702⟩,⟨(R Z1814 u100 100),Z5959,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2667,(R Z6748 u82 82),Z2667,Z2667⟩,⟨Z3585,(R (R Z7276 u82 82) u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R Z7530 u88 88),(R u1 Z92 1)⟩,⟨Z975,Z5183,Z975,Z975⟩,⟨(R u38 Z2044 38),(R Z6174 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2961,Z6894,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4514 u32 32) u100 100),Z7688,(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),(R Z5469 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2218 108),Z6418,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3164 127),(R Z7050 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z492,Z4771,Z492,Z492⟩,⟨(R u90 Z1539 90),(R Z5762 u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2524 49),Z6626,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,(R Z7181 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z735 15),(R Z4936 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1873 38),Z5994,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2700,(R Z6777 u118 118),Z2700,Z2700⟩,⟨Z3644,(R Z7334 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z160,Z4018,(R Z7556 u88 88),Z160⟩,⟨Z1006,Z5245,Z1006,Z1006⟩,⟨(R Z2081 u100 100),(R Z6222 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u90 Z3006 90),Z6929,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z366,(R Z4578 u100 100),Z7738,Z366⟩,⟨Z1341,(R Z5604 u32 32),Z1341,Z1341⟩,⟨(R u46 Z2303 46),(R Z6482 u92 92),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R Z3225 u118 118),(R Z7089 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z562 u76 76),Z4811,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1656 u88 88),(R Z5785 u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2541,(R Z6703 u118 118),Z2541,Z2541⟩,⟨Z3436,(R Z7217 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5017 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6042,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u63 Z2814 63),(R Z6816 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3688,Z7382,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,Z7461,(R u65 Z26 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5091 u32 32),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2002,(R Z6096 u118 118),Z2002,Z2002⟩,⟨Z2878,Z6848,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z212 1),(R Z4146 u32 32),(R Z7633 u92 92),(R u1 Z212 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5289,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2134,Z6311,Z2134,Z2134⟩,⟨(R u127 Z3063 127),Z6993,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4684,(R Z7780 u118 118),(R Z404 u88 88)⟩,⟨Z1452,(R (R Z5712 u32 32) u100 100),Z1452,Z1452⟩,⟨(R u46 Z2361 46),Z6547,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3261 127),Z7129,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4877,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1770,Z5866,Z1770,Z1770⟩,⟨(R u113 Z2622 113),(R Z6734 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,(R (R Z7255 u82 82) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R (R Z7509 u88 88) u92 92),(R u1 Z43 1)⟩,⟨Z961,(R Z5152 u100 100),Z961,Z961⟩,⟨(R u38 Z2032 38),Z6138,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2927 49),(R Z6872 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z275,(R Z4326 u32 32),(R (R Z7665 u92 92) u118 118),Z275⟩,⟨Z1189,(R Z5443 u32 32),Z1189,Z1189⟩,⟨Z2170,(R Z6378 u88 88),Z2170,Z2170⟩,⟨(R u108 Z3114 108),Z7024,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4744 u76 76),(R Z7821 u118 118),(R u65 Z450 65)⟩,⟨Z1510,(R Z5740 u32 32),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6591,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7156 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z709,(R (R Z4910 u32 32) u76 76),Z709,Z709⟩,⟨Z1821,Z5967,Z1821,Z1821⟩,⟨Z2678,(R Z6755 u82 82),Z2678,Z2678⟩,⟨Z3596,(R Z7282 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R (R Z7537 u88 88) u118 118),(R u65 Z117 65)⟩,⟨Z979,Z5188,Z979,Z979⟩,⟨Z2048,(R (R Z6186 u82 82) u92 92),Z2048,Z2048⟩,⟨(R Z2987 u26 26),Z6900,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4532 u32 32),Z7698,(R u79 Z335 79)⟩,⟨Z1277,Z5490,Z1277,Z1277⟩,⟨Z2230,Z6438,Z2230,Z2230⟩,⟨Z3177,Z7062,Z3177,Z3177⟩⟩,⟨⟨(R u90 Z504 90),Z4776,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5767 u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2528 113),Z6642,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R Z7195 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4980 u32 32) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,Z6007,Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z6790,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,Z7355,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z165,Z4038,(R Z7571 u92 92),Z165⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z5260 u32 32),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2105,(R Z6230 u82 82),Z2105,Z2105⟩,⟨(R u90 Z3010 90),(R Z6951 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z375,Z4628,Z7745,Z375⟩,⟨Z1381,(R Z5613 u100 100),Z1381,Z1381⟩,⟨Z2339,(R Z6490 u92 92),Z2339,Z2339⟩,⟨(R (R Z3229 u110 110) u118 118),Z7106,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z577,Z4835,Z577,Z577⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5823,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6711 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R (R Z7229 u82 82) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z765 15),(R Z5032 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u46 (R u38 Z1933 38) 46),Z6058,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u63 Z2826 63),(R Z6820 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,(R Z7397 u118 118),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R Z7424 u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),(R Z5050 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u46 (R u38 Z1938 38) 46),Z6067,(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨(R u127 Z2846 127),Z6829,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4076 u76 76),(R Z7603 u118 118),(R Z188 u76 76)⟩,⟨(R Z1048 u22 22),(R Z5265 u32 32),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2112,Z6254,Z2112,Z2112⟩,⟨(R u63 Z3024 63),Z6970,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z380,Z4640,Z7753,Z380⟩,⟨(R Z1390 u92 92),Z5646,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2344 u110 110),(R Z6526 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3248 127),(R Z7112 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4853 u32 32),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5833,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6719 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,(R (R (R Z7236 u82 82) u92 92) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R Z7472 u118 118),(R u65 Z31 65)⟩,⟨Z917,Z5101,Z917,Z917⟩,⟨Z2010,Z6106,Z2010,Z2010⟩,⟨Z2902,Z6855,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z227 65),Z4168,(R Z7644 u92 92),(R u65 Z227 65)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨(R u46 Z2143 46),Z6346,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3082,Z7002,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z414 1),Z4704,Z7795,(R u1 Z414 1)⟩,⟨Z1479,(R Z5725 u32 32),Z1479,Z1479⟩,⟨(R u46 (R u38 Z2366 38) 46),(R Z6563 u118 118),(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨(R u63 Z3267 63),Z7136,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z671,Z4886,Z671,Z671⟩,⟨Z1789,Z5915,Z1789,Z1789⟩,⟨(R u113 Z2634 113),Z6739,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R Z7265 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3845,(R (R Z7520 u88 88) u118 118),(R u65 Z65 65)⟩,⟨Z967,Z5168,Z967,Z967⟩,⟨Z2037,Z6147,Z2037,Z2037⟩,⟨(R u113 Z2946 113),(R Z6884 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4364,(R Z7672 u92 92),(R u86 Z287 86)⟩,⟨(R Z1205 u22 22),(R Z5458 u32 32),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2178 108),(R Z6398 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3137 63),(R Z7036 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z472,Z4753,(R Z7840 u118 118),Z472⟩,⟨(R u86 Z1528 86),(R Z5747 u32 32),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u108 Z2498 108),Z6604,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3318,(R Z7170 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z720 u110 110),(R Z4920 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1830,Z5978,Z1830,Z1830⟩,⟨Z2688,(R Z6763 u82 82),Z2688,Z2688⟩,⟨Z3620,(R (R Z7308 u88 88) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R (R Z7544 u88 88) u118 118),(R u65 Z129 65)⟩,⟨Z984,Z5219,Z984,Z984⟩,⟨Z2065,(R Z6198 u82 82),Z2065,Z2065⟩,⟨Z2992,(R Z6908 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),(R Z4546 u32 32),(R Z7716 u118 118),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),Z5507,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2280 108),(R Z6454 u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u46 Z3194 46),Z7074,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u15 Z519 15),Z4782,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5775 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6651,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,(R (R Z7206 u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5005 u32 32) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),(R Z6023 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),(R Z6798 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z7367,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,Z7444,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5063 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6075,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u127 Z2852 127),Z6839,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4092 u76 76),Z7612,(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R Z5271 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2119,Z6282,Z2119,Z2119⟩,⟨(R u127 Z3049 127),(R Z6974 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z392,Z4658,(R Z7766 u118 118),Z392⟩,⟨Z1404,(R Z5659 u32 32),Z1404,Z1404⟩,⟨(R u46 Z2351 46),Z6538,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3252 127),Z7118,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4857 u32 32),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1758,Z5851,Z1758,Z1758⟩,⟨(R u113 Z2575 113),Z6724,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R Z7241 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R Z7500 u88 88),(R u1 Z36 1)⟩,⟨Z941,(R Z5141 u32 32),Z941,Z941⟩,⟨Z2024,Z6118,Z2024,Z2024⟩,⟨(R Z2910 u88 88),(R Z6861 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4178,(R (R Z7650 u92 92) u118 118),(R u65 Z238 65)⟩,⟨Z1168,Z5309,Z1168,Z1168⟩,⟨(R u46 Z2153 46),(R Z6361 u88 88),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R Z3096 u44 44),Z7013,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4720,Z7802,(R u65 Z434 65)⟩,⟨Z1491,(R Z5730 u32 32),Z1491,Z1491⟩,⟨Z2401,Z6570,Z2401,Z2401⟩,⟨(R u127 Z3291 127),Z7144,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u46 Z689 46),Z4894,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1810,Z5955,Z1810,Z1810⟩,⟨Z2647,Z6745,Z2647,Z2647⟩,⟨Z3575,(R Z7271 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3854,(R Z7525 u88 88),(R Z87 u82 82)⟩,⟨Z972,Z5175,Z972,Z972⟩,⟨(R u38 Z2041 38),(R Z6163 u118 118),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2955 113),Z6891,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4450,(R (R Z7685 u92 92) u118 118),(R u15 Z302 15)⟩,⟨(R Z1259 u26 26),(R Z5462 u32 32),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2212 u44 44),Z6410,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),(R Z7045 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4764,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u86 Z1535 86),(R Z5751 u32 32),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2514 49),(R Z6622 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R (R Z7176 u82 82) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),(R Z4930 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1840 u44 44),Z5986,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2697 u100 100),Z6770,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3639,(R (R Z7318 u88 88) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z149,(R Z4006 u32 32),(R (R Z7550 u88 88) u118 118),Z149⟩,⟨Z988,Z5241,Z988,Z988⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6207 u82 82),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u90 Z3001 90),(R Z6914 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z359,(R Z4568 u100 100),(R Z7732 u118 118),Z359⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5601 u32 32),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6466 u92 92),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3210,(R Z7084 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),Z4807,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5782 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6667 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R (R Z7212 u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5010 u32 32) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u46 (R u38 Z1926 38) 46),Z6031,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u38 Z2770 38),(R (R Z6804 u88 88) u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3683,Z7376,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7451 u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5070,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,Z6091,Z1977,Z1977⟩,⟨Z2871,Z6845,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z201 1),(R Z4112 u76 76),Z7622,(R u1 Z201 1)⟩,⟨Z1075,(R Z5276 u100 100),Z1075,Z1075⟩,⟨Z2130,Z6290,Z2130,Z2130⟩,⟨(R u127 Z3057 127),(R (R Z6980 u92 92) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z401,Z4676,Z7773,Z401⟩,⟨(R Z1418 u26 26),(R Z5668 u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6542,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u127 Z3257 127),Z7125,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4864 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1762 u100 100),Z5863,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2598 49),Z6730,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z7250 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R (R Z7504 u88 88) u92 92),(R u1 Z40 1)⟩,⟨Z951,(R Z5146 u32 32),Z951,Z951⟩,⟨Z2029,Z6131,Z2029,Z2029⟩,⟨(R u49 Z2917 49),(R Z6867 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4210 u32 32),(R (R Z7658 u92 92) u118 118),(R u38 Z256 38)⟩,⟨(R Z1180 u88 88),(R Z5432 u32 32),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2164 108),(R Z6370 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3108,Z7019,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z446 65),Z4732,Z7816,(R u65 Z446 65)⟩,⟨Z1497,(R Z5736 u32 32),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6578,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z7151,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z703,Z4901,Z703,Z703⟩,⟨(R Z1815 u100 100),(R Z5962 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,(R (R Z6750 u82 82) u88 88),Z2669,Z2669⟩,⟨Z3589,(R Z7277 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R Z7531 u88 88),(R u1 Z104 1)⟩,⟨Z976,Z5184,Z976,Z976⟩,⟨(R u38 Z2045 38),(R (R Z6178 u82 82) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2965,Z6895,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4516 u32 32) u100 100),Z7689,(R u79 Z328 79)⟩,⟨(R u90 Z1267 90),(R Z5472 u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2219 108),Z6422,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4772,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u86 Z1540 86),(R Z5763 u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2525 113),Z6627,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z7185 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z737 15),(R Z4953 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1874 38),Z5998,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2706 49),Z6783,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3645,(R Z7336 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z161,Z4028,(R (R Z7564 u88 88) u118 118),Z161⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z5247 u32 32),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6223 u82 82),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u90 Z3007 90),Z6938,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z369,(R Z4580 u100 100),(R Z7739 u118 118),Z369⟩,⟨Z1343,(R Z5605 u32 32),Z1343,Z1343⟩,⟨(R u46 Z2304 46),(R Z6483 u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3226 u110 110),(R (R Z7093 u88 88) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z567,Z4812,Z567,Z567⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5787 u100 100),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2542 49),Z6706,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z7226 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5018 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1930 38),(R Z6046 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2815 63),Z6817,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3691,(R Z7386 u118 118),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,Z7462,(R u65 Z27 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5092 u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2004,Z6098,Z2004,Z2004⟩,⟨Z2880,Z6849,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z213 1),(R Z4148 u32 32),(R Z7634 u92 92),(R u1 Z213 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5293,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2135,Z6318,Z2135,Z2135⟩,⟨Z3068,Z6994,Z3068,Z3068⟩⟩,⟨⟨(R Z405 u88 88),Z4688,Z7781,(R Z405 u88 88)⟩,⟨Z1468,(R (R Z5713 u32 32) u100 100),Z1468,Z1468⟩,⟨(R u46 (R u38 Z2362 38) 46),Z6558,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u127 Z3263 127),Z7130,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4879,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1785,Z5868,Z1785,Z1785⟩,⟨(R u113 Z2623 113),Z6735,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R Z7256 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R (R (R Z7510 u88 88) u92 92) u118 118),(R u1 Z44 1)⟩,⟨Z963,(R Z5153 u100 100),Z963,Z963⟩,⟨(R u38 Z2033 38),Z6139,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2930 49),Z6873,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4328 u32 32),(R Z7666 u92 92),(R u86 Z276 86)⟩,⟨Z1192,Z5451,Z1192,Z1192⟩,⟨Z2171,(R Z6390 u88 88),Z2171,Z2171⟩,⟨(R Z3119 u92 92),(R Z7025 u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4746 u76 76),Z7822,(R u65 Z452 65)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z5741 u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6594 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),Z7157,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z711,(R (R Z4911 u76 76) u100 100),Z711,Z711⟩,⟨Z1822,Z5970,Z1822,Z1822⟩,⟨Z2680,(R Z6756 u82 82),Z2680,Z2680⟩,⟨Z3601,(R (R Z7290 u82 82) u118 118),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R Z7538 u88 88),(R u65 Z118 65)⟩,⟨Z980,Z5189,Z980,Z980⟩,⟨Z2049,(R (R Z6187 u82 82) u92 92),Z2049,Z2049⟩,⟨(R Z2988 u26 26),(R Z6901 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4536 u32 32),Z7705,(R u79 Z340 79)⟩,⟨Z1280,Z5493,Z1280,Z1280⟩,⟨Z2241,Z6439,Z2241,Z2241⟩,⟨Z3182,(R Z7066 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z505 90),Z4777,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u86 Z1546 86),(R Z5768 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2529 113),Z6643,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R (R Z7200 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4981 u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,Z6018,Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R Z6791 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3652,Z7356,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z166,Z4040,Z7590,Z166⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5261 u32 32),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2107,(R Z6231 u82 82),Z2107,Z2107⟩,⟨(R u90 Z3011 90),(R Z6952 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z376,Z4632,(R Z7746 u118 118),Z376⟩,⟨Z1382,(R Z5615 u100 100),Z1382,Z1382⟩,⟨Z2340,Z6494,Z2340,Z2340⟩,⟨(R u63 Z3235 63),(R Z7108 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z579,(R Z4838 u32 32),Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5824,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6713,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,(R (R Z7230 u82 82) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z767 15),(R Z5038 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1934 38),Z6062,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2834 127),(R Z6822 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R Z7401 u88 88),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35917 ok35917)
