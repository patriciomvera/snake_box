import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s28591 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375485) (lf 120952453464100) (lf 155653)) (node (lf 417827) (lf 756683907470262288) (lf 417827) (lf 417827)) (node (lf 100948774286038799349235726) (lf 1116988373153349678) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255348851) (lf 107758515421234) (lf 8255348851) (lf 8255348851))) (node (node (lf 684626317392527492) (lf 981891931351760920) (lf 8707800044979138199594) (lf 684626317392527492)) (node (lf 61026049777679) (lf 7084333434206809341976) (lf 61026049777679) (lf 61026049777679)) (node (lf 12617996332616565440534) (lf 981901273039798348) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980484317) (lf 7231754255613330292744) (lf 16980484317) (lf 16980484317))) (node (node (lf 936836693155233928) (lf 963877534318641198) (lf 1062957271447568452) (lf 936836693155233928)) (node (lf 1531963) (lf 8043645193033766928412) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 945860934235734024) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375385) (lf 8707854069482969071624) (lf 3375385) (lf 3375385))) (node (node (lf 14698373275) (lf 119859854393420) (lf 14698373275) (lf 14698373275)) (node (lf 5839052807) (lf 1080956277062467624) (lf 5839052807) (lf 5839052807)) (node (lf 8121032805) (lf 105014500835364) (lf 8121032805) (lf 8121032805)) (node (lf 3457357) (lf 909804097522712588) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 102265520676922) (lf 108859436351524) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 819734302119346192) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436448785) (lf 1080963973643878454) (lf 5436448785) (lf 5436448785)) (node (lf 8121147495) (lf 990899682979577924) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624500363) (lf 89620667269148) (lf 107759924707376) (lf 13624500363)) (node (lf 35737416622121) (lf 864774696573861912) (lf 35737416622121) (lf 35737416622121)) (node (lf 14363033752) (lf 963886874261880910) (lf 14363033752) (lf 14363033752)) (node (lf 2105535) (lf 747672307484622856) (lf 2105535) (lf 2105535))) (node (node (lf 10182981046451145187332) (lf 963877534855512118) (lf 8707854105766852788298) (lf 10182981046451145187332)) (node (lf 2072769) (lf 8043744272225569259548) (lf 2072769) (lf 2072769)) (node (lf 12987084341976450596896) (lf 860280996711710732) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195173) (lf 882782497342259212) (lf 3195173) (lf 3195173))) (node (node (lf 14832345229) (lf 138551552344142) (lf 14832345229) (lf 14832345229)) (node (lf 1477237857751449668) (lf 1134999473396383784) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16846250155) (lf 12818645028) (lf 16846250155) (lf 16846250155)) (node (lf 3473751) (lf 108856349065236) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 765703199339659302) (lf 1105927)) (node (lf 57727112224777) (lf 963849490866470928) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222141603906) (lf 1116998268757835840) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122665) (lf 1062958370959122502) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85771571798148) (lf 837761900606865448) (lf 1062964968028782640) (lf 85771571798148)) (node (lf 63225878470707) (lf 1134990677303214104) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191345281055680184474) (lf 9298140914424935563348) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 7231889363602151653384) (lf 8658034785) (lf 8658034785))) (node (node (lf 7896026202252887867526) (lf 981891933633462330) (lf 1062964968565866578) (lf 7896026202252887867526)) (node (lf 1441222253865320480) (lf 8855220874082240544808) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925283) (lf 76972794044428) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 7305676342096147333132) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 131952334995552) (lf 1564833) (lf 1564833)) (node (lf 119860392116362) (lf 9150422825756193669166) (lf 119860392116362) (lf 119860392116362)) (node (lf 138554371817700) (lf 1062954526560845862) (lf 138554371817700) (lf 138554371817700)) (node (lf 3539297) (lf 945864778902454292) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13745036271623) (lf 1135014318145765392) (lf 93461844197418) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 6420169582758764707864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 981890278326222912) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 120953259155548) (lf 16846315739) (lf 16846315739))) (node (node (lf 26939175837705) (lf 1080956277062393896) (lf 7674737355146901635140) (lf 26939175837705)) (node (lf 12953510041) (lf 9297915703657241051164) (lf 12953510041) (lf 12953510041)) (node (lf 68725987057749) (lf 105012487421960) (lf 68725987057749) (lf 68725987057749)) (node (lf 3285391) (lf 7674728314962298044424) (lf 3285391) (lf 3285391))) (node (node (lf 1946378251) (lf 105564055797824) (lf 1946378251) (lf 1946378251)) (node (lf 6778626117) (lf 8855274917277769089064) (lf 6778626117) (lf 6778626117)) (node (lf 15839568068) (lf 122608700391444) (lf 15839568068) (lf 15839568068)) (node (lf 3473729) (lf 945832893065084940) (lf 3473729) (lf 3473729))) (node (node (lf 2214797329) (lf 684626314640162832) (lf 2214797329) (lf 2214797329)) (node (lf 59929625501773) (lf 1135002771931103278) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722695729) (lf 108864469516336) (lf 62129722695729) (lf 62129722695729)) (node (lf 3482023) (lf 91266444738596) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 108856349179940) (lf 1138821)) (node (lf 6778331173) (lf 9297915697060171284496) (lf 6778331173) (lf 6778331173)) (node (lf 5436465229) (lf 9298276001523035996206) (lf 5436465229) (lf 5436465229)) (node (lf 8255332403) (lf 114362027737138) (lf 8255332403) (lf 8255332403))) (node (node (lf 756688309946753156) (lf 1134996726496591896) (lf 1062942977796407338) (lf 756688309946753156)) (node (lf 131403384971431) (lf 7895990173451506008088) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134471) (lf 981902372551442508) (lf 14430134471) (lf 14430134471)) (node (lf 1056879) (lf 7748263089678137262088) (lf 1056879) (lf 1056879))) (node (node (lf 5570207763) (lf 95663954616366) (lf 909835984165224518) (lf 5570207763)) (node (lf 11585104751532957843482) (lf 9298023790048298139676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 105012488110088) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 76968230027276) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069845) (lf 136352529055820) (lf 51129237069845) (lf 51129237069845)) (node (lf 126457193447558) (lf 1080956277062484008) (lf 126457193447558) (lf 126457193447558)) (node (lf 108807751488355205487820840) (lf 12818202660) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440975) (lf 8707800028486463782924) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483101701) (lf 138549404860483) (lf 990906273405468708) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 7084387473004291375120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510223377) (lf 8043645209526441345082) (lf 6510223377) (lf 6510223377)) (node (lf 16712130803) (lf 1062972120760156228) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946296333) (lf 963877533110681628) (lf 108858631045168) (lf 1946296333)) (node (lf 62126769446959) (lf 8855301930079440338968) (lf 62126769446959) (lf 62126769446959)) (node (lf 16644735128) (lf 981902372551442510) (lf 16644735128) (lf 16644735128)) (node (lf 2056383) (lf 891787497707962376) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 107214598307894) (lf 8117513262709334491216) (lf 3691192343)) (node (lf 1564735) (lf 9298140883638609985564) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 105012756103180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 945832893064970252) (lf 3162407) (lf 3162407))) (node (node (lf 270351) (lf 1135023667417153620) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 7084369475098456277038) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501035) (lf 129755190755364) (lf 8389501035) (lf 8389501035)) (node (lf 3473755) (lf 93461709930516) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617368583) (lf 89619861979152) (lf 91266444820518) (lf 2617368583)) (node (lf 1400875) (lf 963849490866487312) (lf 1400875) (lf 1400875)) (node (lf 133605092925651) (lf 1080969471202017344) (lf 133605092925651) (lf 133605092925651)) (node (lf 2040055) (lf 111057654505546) (lf 2040055) (lf 2040055))) (node (node (lf 3154239499) (lf 864783491928686632) (lf 120954064437296) (lf 3154239499)) (node (lf 30239992635415) (lf 1134990677303361560) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 9298276025712291807322) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 765686710423339016) (lf 8657838145) (lf 8657838145))) (node (node (lf 1261025489527685140) (lf 1116999922454822970) (lf 129750157590632) (lf 1261025489527685140)) (node (lf 2105537) (lf 819747496258879528) (lf 2105537) (lf 2105537)) (node (lf 1876069) (lf 1062972117002059788) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8707628891700623392780) (lf 3408183) (lf 3408183))) (node (node (lf 1564827) (lf 138551552344160) (lf 1564827) (lf 1564827)) (node (lf 51132727140427) (lf 8043645202929371578414) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584210991) (lf 882810541734133802) (lf 7584210991) (lf 7584210991)) (node (lf 3260771) (lf 111058459639828) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1677860873) (lf 783715955561054232) (lf 93465468076074) (lf 1677860873)) (node (lf 2885984269) (lf 702645111196188696) (lf 2885984269) (lf 2885984269)) (node (lf 46734814781461) (lf 1080969471202164800) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 122610311397468) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072140) (lf 1135014319756378152) (lf 891820486144081988) (lf 82209907429036952849072140)) (node (lf 16711606425) (lf 783712102170083356) (lf 16711606425) (lf 16711606425)) (node (lf 68725987057693) (lf 122604673597448) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178765) (lf 7674737322161552801800) (lf 3178765) (lf 3178765))) (node (node (lf 6107127827) (lf 1080969471201927232) (lf 6107127827) (lf 6107127827)) (node (lf 97926681115943859833552900) (lf 864783492666884136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 122609103093780) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 7453367388276404027404) (lf 3178821) (lf 3178821))) (node (node (lf 6509830161) (lf 6198808649475800924176) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 1080959575597367342) (lf 51132458639373) (lf 51132458639373)) (node (lf 111225898279995991999184944) (lf 114362027737136) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3277173) (lf 891806189405683748) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 909834881834975268) (lf 1138823)) (node (lf 56628003282983) (lf 783705505234534416) (lf 56628003282983) (lf 56628003282983)) (node (lf 6510223439) (lf 7896071254737473241142) (lf 6510223439) (lf 6510223439)) (node (lf 137455464243410) (lf 12818743346) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 2885804043) (lf 783715955829489692) (lf 6979731504) (lf 2885804043)) (node (lf 1071961176664260774) (lf 9150368770466037219352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430036119) (lf 1080983764853276748) (lf 14430036119) (lf 14430036119)) (node (lf 974959) (lf 630578722407284744) (lf 974959) (lf 974959))) (node (node (lf 115459056910483) (lf 1116999921649516590) (lf 1062958370959196230) (lf 115459056910483)) (node (lf 1126004372998013082) (lf 981870486714155036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778319) (lf 1062924286098661384) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 936825693675880460) (lf 3473693) (lf 3473693))) (node (node (lf 10477894764999764770828) (lf 117653516173347) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4765294601) (lf 9298113868637915480104) (lf 4765294601) (lf 4765294601)) (node (lf 7181262891) (lf 108864469516324) (lf 7181262891) (lf 7181262891)) (node (lf 3227987) (lf 8707809035685718540300) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630618117) (lf 878287698908119056) (lf 990907372917112868) (lf 4630618117)) (node (lf 26940786663461) (lf 864770298527350800) (lf 26940786663461) (lf 26940786663461)) (node (lf 16107839632) (lf 102261024456762) (lf 16107839632) (lf 16107839632)) (node (lf 16577880279) (lf 1004413780866187334) (lf 16577880279) (lf 16577880279))) (node (node (lf 81000833945388945089052676) (lf 107212853477404) (lf 111057654333488) (lf 81000833945388945089052676)) (node (lf 7583703081) (lf 954846689524023320) (lf 7583703081) (lf 7583703081)) (node (lf 67626072694859) (lf 131948912312398) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958079) (lf 74773770305544) (lf 1958079) (lf 1958079))) (node (node (lf 10268893319) (lf 1135014320695902262) (lf 990906274210873424) (lf 10268893319)) (node (lf 516143) (lf 6715398561528040243240) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1004411577950584844) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 76973598867468) (lf 3375405) (lf 3375405))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 50032947060747) (lf 8855256906177794457646) (lf 50032947060747) (lf 50032947060747)) (node (lf 8389501005) (lf 860280998456541222) (lf 8389501005) (lf 8389501005)) (node (lf 3277149) (lf 115454224236564) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11208302727) (lf 981874338628845584) (lf 882796793409601574) (lf 11208302727)) (node (lf 7181131819) (lf 963849491537641488) (lf 7181131819) (lf 7181131819)) (node (lf 133605361377491) (lf 8855392024062220468288) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615723) (lf 1062972121565462608) (lf 8389615723) (lf 8389615723))) (node (node (lf 5301985295) (lf 107213658636328) (lf 936856480001851442) (lf 5301985295)) (node (lf 12282290327) (lf 6862945485923151052828) (lf 12282290327) (lf 12282290327)) (node (lf 53332555816989) (lf 12818571300) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018097) (lf 891787497708060680) (lf 17249018097) (lf 17249018097))) (node (node (lf 10268893321) (lf 107215269232704) (lf 10268893321) (lf 10268893321)) (node (lf 614467) (lf 9150404808059149271080) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 122606686879764) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 909804095509233676) (lf 3359035) (lf 3359035))) (node (node (lf 1564815) (lf 5756068777307456864272) (lf 1564815) (lf 1564815)) (node (lf 59928551710789) (lf 9298023799943902789678) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 1004413778987139114) (lf 16175194343) (lf 16175194343)) (node (lf 3260777) (lf 1062964968028782612) (lf 3260777) (lf 3260777)))) (node (node (node (lf 84122371432583) (lf 864780748853870616) (lf 7674728333653995716650) (lf 84122371432583)) (node (lf 7315267621) (lf 7084306412609045069848) (lf 7315267621) (lf 7315267621)) (node (lf 64327672045589) (lf 9298239982621621616704) (lf 64327672045589) (lf 64327672045589)) (node (lf 14020102025499227619420) (lf 12818743400) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 114908697059465) (lf 878304193596047406) (lf 8707773037675025088580) (lf 114908697059465)) (node (lf 1384601) (lf 9150368772665060474908) (lf 1384601) (lf 1384601)) (node (lf 68725718491165) (lf 105012487667720) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375377) (lf 909801899304763400) (lf 3375377) (lf 3375377))) (node (node (lf 10537361555) (lf 1116999922857476160) (lf 10537361555) (lf 10537361555)) (node (lf 125357547602052) (lf 864783493874843688) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 120952655151124) (lf 16040911015) (lf 16040911015)) (node (lf 3375433) (lf 8707745985290935238668) (lf 3375433) (lf 3375433))) (node (node (lf 10805780625) (lf 702640711807500304) (lf 10805780625) (lf 10805780625)) (node (lf 100344237589254090412032012) (lf 9150539919346505515054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419347153) (lf 122610311200816) (lf 141303419347153) (lf 141303419347153)) (node (lf 3375481) (lf 93465468026916) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204363) (lf 89619861889040) (lf 936857579513495588) (lf 1204363)) (node (lf 56628540203047) (lf 8855220860888101011472) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 9298023804341949300790) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 1004413780731969604) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11476770955) (lf 837759151358033948) (lf 945863679390810160) (lf 11476770955)) (node (lf 3288719401) (lf 8855256894083166552088) (lf 3288719401) (lf 3288719401)) (node (lf 14430150809) (lf 138546787385420) (lf 14430150809) (lf 14430150809)) (node (lf 2105595) (lf 74770146295816) (lf 2105595) (lf 2105595))) (node (node (lf 10182728842672787832836) (lf 864791194952532022) (lf 8707800062571324244042) (lf 10182728842672787832836)) (node (lf 1532061) (lf 1134992876326453276) (lf 1532061) (lf 1532061)) (node (lf 12987084341976450695248) (lf 105012755857420) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3440927) (lf 76973598736396) (lf 3440927) (lf 3440927))) (node (node (lf 10478164982626875768844) (lf 13087014990) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7047094341) (lf 981877084186689576) (lf 7047094341) (lf 7047094341)) (node (lf 15906726059) (lf 115455096930340) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 1062926485121990668) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 878297594512916496) (lf 1062970465587003428) (lf 9463472261)) (node (lf 57727649128487) (lf 8855301925681393827856) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 963875879145537600) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 990900782491205702) (lf 16577650871) (lf 16577650871))) (node (node (lf 702640716170477700) (lf 783718705078321192) (lf 114356189265968) (lf 702640716170477700)) (node (lf 62126769446953) (lf 1080947480969445400) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510733439179) (lf 1135039055815114830) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 8117315064743311228936) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 107214866579514) (lf 1062963869054238800) (lf 14429642899)) (node (lf 1564847) (lf 783718699374067752) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 945832893937762316) (lf 1892547) (lf 1892547)) (node (lf 3408175) (lf 8707610877302113878028) (lf 3408175) (lf 3408175))) (node (node (lf 86441664369572614215221262) (lf 1080983770423492698) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385855918146) (lf 837765193437495342) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063399416036) (lf 1004410480183771174) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440993) (lf 7785021460) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208417415) (lf 1080953530431176720) (lf 990883184466690086) (lf 11208417415)) (node (lf 837765199679471754) (lf 9150666003643397701648) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929188018558074372242) (lf 963875879816708160) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599027) (lf 115455701016658) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222795) (lf 981877088682983464) (lf 1062964968028782642) (lf 11745222795)) (node (lf 1499305) (lf 7895963154052764991516) (lf 1499305) (lf 1499305)) (node (lf 68725718605901) (lf 14966128703) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 1062924286098276360) (lf 3162371) (lf 3162371))) (node (node (lf 1319065) (lf 954870336271843392) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 837761894902612008) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 12818202644) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 76972793659404) (lf 3350935) (lf 3350935))) (node (node (lf 2214830105) (lf 6862873421732043227152) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710733) (lf 981880382318805038) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080995317913796782) (lf 105014769909802) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3375473) (lf 91262686642212) (lf 3375473) (lf 3375473)))) (node (node (node (lf 92918464454789) (lf 107212584878104) (lf 891806191687614506) (lf 92918464454789)) (node (lf 1351139265060618252) (lf 9150341748868272947224) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 14295916741) (lf 119852807864396) (lf 14295916741) (lf 14295916741)) (node (lf 139105067180253) (lf 129750157590623) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 114909770817673) (lf 107214061273134) (lf 936856482417868868) (lf 114909770817673)) (node (lf 16711688361) (lf 837755297698627612) (lf 16711688361) (lf 16711688361)) (node (lf 139103053766813) (lf 891787499385962504) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178773) (lf 8707800026287440527368) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 13086867532) (lf 12550627475) (lf 12550627475)) (node (lf 5839118407) (lf 92364211847208) (lf 5839118407) (lf 5839118407)) (node (lf 1108016365720617126) (lf 129749620613140) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162443) (lf 8707754992490189996044) (lf 3162443) (lf 3162443))) (node (node (lf 1335331) (lf 6715371526736136437776) (lf 1335331) (lf 1335331)) (node (lf 61028331806795) (lf 981880382721572910) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153054011731837136) (lf 129757338239024) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3506553) (lf 108856349163556) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 6979715108) (lf 155659)) (node (lf 1368227) (lf 756683908678221840) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 1135002771931267118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 122608700391474) (lf 7852679251) (lf 7852679251))) (node (node (lf 756683911430455428) (lf 107212585041944) (lf 936842188766707754) (lf 756683911430455428)) (node (lf 91276186993368266130636814) (lf 783709903146827800) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12618104422856248672278) (lf 116554675683404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606910172) (lf 7305541231908302716936) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 936836693155217544) (lf 981880387217866798) (lf 107759925002308) (lf 936836693155217544)) (node (lf 32439015923739) (lf 864776896805077020) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944732) (lf 945830694914506760) (lf 138553297944732) (lf 138553297944732)) (node (lf 3408153) (lf 990866692597579784) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 10939531340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023044231) (lf 1116985074618302504) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121098345) (lf 122606686879780) (lf 8121098345) (lf 8121098345)) (node (lf 3490125) (lf 8707773006888699510796) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 105564055560256) (lf 111057654333476) (lf 1089541)) (node (lf 100617059360903) (lf 8043600150440423374864) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192781) (lf 1080963973644025910) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 107759119622212) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 107212853313564) (lf 909835981346619440) (lf 7453250302387237781643)) (node (lf 26941189333009) (lf 7896071238244798824472) (lf 26941189333009) (lf 26941189333009)) (node (lf 136353804877976) (lf 981901273039798350) (lf 136353804877976) (lf 136353804877976)) (node (lf 2056439) (lf 765686706262540296) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 981884785264377910) (lf 990902976481296458) (lf 1237015)) (node (lf 16980123805) (lf 963856088607408156) (lf 16980123805) (lf 16980123805)) (node (lf 843877) (lf 765688908842614796) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 891789696731217932) (lf 3260709) (lf 3260709))) (node (node (lf 990879889489084556) (lf 981901280086278228) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1477224662940811272) (lf 9150666016837537234984) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 15772246187) (lf 6980100132) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 6979616788) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 878307490117713936) (lf 91262820941862) (lf 1006706695)) (node (lf 57727649128457) (lf 79171280273424) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438002440724053245970) (lf 1135012667535753280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515496) (lf 122608835002438) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1171471) (lf 878304193193394216) (lf 115456506216496) (lf 1171471)) (node (lf 11289920813158002606098) (lf 981868288093667352) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675162) (lf 1080980466318442580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 7305676339897124077576) (lf 8658034753) (lf 8658034753))) (node (node (lf 1253401) (lf 102265520914490) (lf 1062970465587101788) (lf 1253401)) (node (lf 11806492703664705503264) (lf 9150368779262130241576) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1990851) (lf 122604942589964) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 7674611223571009454092) (lf 3309875) (lf 3309875))) (node (node (lf 1826977) (lf 131954482479200) (lf 1826977) (lf 1826977)) (node (lf 128656485138570) (lf 864786791067549742) (lf 128656485138570) (lf 128656485138570)) (node (lf 138554573168868) (lf 122606687518758) (lf 138554573168868) (lf 138554573168868)) (node (lf 3162467) (lf 1062958370958917652) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1677795335) (lf 878287699444989976) (lf 882798990016774186) (lf 1677795335)) (node (lf 3288686629) (lf 7084252369413516525592) (lf 3288686629) (lf 3288686629)) (node (lf 64327672045651) (lf 8855419045659984740416) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250203) (lf 122610311299164) (lf 16846250203) (lf 16846250203))) (node (node (lf 26940249612297) (lf 1080971124227833896) (lf 7748524331441874059332) (lf 26940249612297)) (node (lf 16711688375) (lf 6715398554930970476572) (lf 16711688375) (lf 16711688375)) (node (lf 53332555767837) (lf 122604673466376) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293443) (lf 882780300735184904) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 105559559266368) (lf 3959660571) (lf 3959660571)) (node (lf 5167947781) (lf 9150422822457658785832) (lf 5167947781) (lf 5167947781)) (node (lf 1892455) (lf 108864469516308) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 1062926485121548300) (lf 3506497) (lf 3506497))) (node (node (lf 4362346521) (lf 8855121781696298680336) (lf 4362346521) (lf 4362346521)) (node (lf 51132727140365) (lf 954858784151945262) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722499121) (lf 122608834625584) (lf 62129722499121) (lf 62129722499121)) (node (lf 3506545) (lf 1062940778772611108) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 120952453480484) (lf 1204357)) (node (lf 10773348921001831055364) (lf 6862972500923845558288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750412365) (lf 7822257256844736544822) (lf 53331750412365) (lf 53331750412365)) (node (lf 7718199347) (lf 122610311200818) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 1135014318682636312) (lf 114354578407472) (lf 1138699)) (node (lf 131403384971407) (lf 8043564126041450856472) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577650899) (lf 117654187327564) (lf 16577650899) (lf 16577650899)) (node (lf 1056863) (lf 8117197971152999383048) (lf 1056863) (lf 1056863))) (node (node (lf 5570453523) (lf 107214061436974) (lf 936857581124190278) (lf 5570453523)) (node (lf 12550758555) (lf 85767142080540) (lf 12550758555) (lf 12550758555)) (node (lf 794719) (lf 74773770788872) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 76969035333644) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 138549404860492) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575395639430) (lf 1116985074618318888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 107764957872164) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 936825696092291084) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630585349) (lf 734170311808974864) (lf 114356189265956) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 8855274904083629555728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192721) (lf 864793389479493690) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 107764958265412) (lf 16712130791) (lf 16712130791))) (node (node (lf 42333143965709) (lf 981870486713819164) (lf 1062958370958917680) (lf 42333143965709)) (node (lf 62125695688721) (lf 9150449835259330035736) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 117654187327566) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 909801896485879816) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 1080971125167358006) (lf 945870277937086544) (lf 5838675991)) (node (lf 532543) (lf 1080949679992864796) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 882810539720867852) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 990868890009763852) (lf 3211559) (lf 3211559))) (node (node (lf 778273) (lf 981902372551442467) (lf 778273) (lf 778273)) (node (lf 58829174317131) (lf 819750794793762862) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930637) (lf 129749620613156) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490139) (lf 3355836436) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4765048839) (lf 107212048023568) (lf 91267250126886) (lf 4765048839)) (node (lf 3959808043) (lf 79171280289808) (lf 3959808043) (lf 3959808043)) (node (lf 118211795902611) (lf 1116998268757852224) (lf 118211795902611) (lf 118211795902611)) (node (lf 2105593) (lf 122609103339594) (lf 2105593) (lf 2105593))) (node (node (lf 5301723147) (lf 878307491728326696) (lf 129749620686896) (lf 5301723147)) (node (lf 65424633258023) (lf 9150666008041444212760) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 1117024657037197408) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050873) (lf 8707628889501600137224) (lf 17249050873) (lf 17249050873))) (node (node (lf 1261025489527685128) (lf 1135009371618508858) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1597507) (lf 7896026211044618059816) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 105012756643852) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 765688910251900940) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 1117024662070427760) (lf 1826971) (lf 1826971)) (node (lf 59928820162635) (lf 864786792409727022) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960495) (lf 1004410480452206634) (lf 7449960495) (lf 7449960495)) (node (lf 3309923) (lf 990906273405468692) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2751602697) (lf 878297595049787416) (lf 1062942977795948586) (lf 2751602697)) (node (lf 7315218469) (lf 9297861658262689251352) (lf 7315218469) (lf 7315218469)) (node (lf 64327135158293) (lf 1116998268757999680) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732084845) (lf 129755190755432) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 82209907429036952849072136) (lf 819750800632234030) (lf 7674755369545411149892) (lf 82209907429036952849072136)) (node (lf 1581225) (lf 783712102304301084) (lf 1581225) (lf 1581225)) (node (lf 68725718556749) (lf 1004393985495842824) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260685) (lf 891787499989942280) (lf 3260685) (lf 3260685))) (node (node (lf 3959644171) (lf 1080971125838446656) (lf 3959644171) (lf 3959644171)) (node (lf 125908377182341) (lf 7822284270745919422504) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 122609505796116) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 7674728317161321299980) (lf 3260741) (lf 3260741))) (node (node (lf 6510092321) (lf 6420169578360718196752) (lf 6510092321) (lf 6510092321)) (node (lf 59928551661581) (lf 1116988373153202222) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991998988336) (lf 114355585286192) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3309941) (lf 936842186350477348) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 936856480001851428) (lf 1204359)) (node (lf 30239321546759) (lf 7822203192758487072784) (lf 30239321546759) (lf 30239321546759)) (node (lf 7583965263) (lf 864791190456238134) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867123) (lf 891820491177246788) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033517067) (lf 878297595318222876) (lf 891820483057057840) (lf 5033517067)) (node (lf 1071961176664260750) (lf 9297942723055982067736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650839) (lf 1135026961187029068) (lf 16577650839) (lf 16577650839)) (node (lf 974943) (lf 74769206771720) (lf 974943) (lf 974943))) (node (node (lf 15944596496403) (lf 1135002774548742190) (lf 108859436630086) (lf 15944596496403)) (node (lf 1581243) (lf 85768350040092) (lf 1581243) (lf 1581243)) (node (lf 1827035) (lf 105012488208392) (lf 1827035) (lf 1827035)) (node (lf 3490077) (lf 990868890009632780) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875818004) (lf 117660831105102) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7047094343) (lf 963862685677174824) (lf 7047094343) (lf 7047094343)) (node (lf 16040960235) (lf 108858027065380) (lf 16040960235) (lf 16040960235)) (node (lf 3277139) (lf 945832895347048460) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483200005) (lf 756694357259911184) (lf 115455700910116) (lf 2483200005)) (node (lf 22542605918217) (lf 7822284257551779889168) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107839632) (lf 1080966172667281466) (lf 16107839632) (lf 16107839632)) (node (lf 16577880247) (lf 1004417079401119814) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321394720907) (lf 1116999920441557020) (lf 1062960569982206000) (lf 86321394720907)) (node (lf 4362477585) (lf 963853888912982040) (lf 4362477585) (lf 4362477585)) (node (lf 104576584825608357357961242) (lf 136347495694414) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 1062924286098178056) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282175639) (lf 864793393975787578) (lf 8707854109065387671632) (lf 12282175639)) (node (lf 1581247) (lf 6862972514117985091624) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 909832137485139980) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 6272640659568023879692) (lf 3391789) (lf 3391789))) (node (node (lf 516119) (lf 1117010368419266646) (lf 516119) (lf 516119)) (node (lf 58829979639883) (lf 9297978763947629002798) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 105014500917286) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3318163) (lf 120952453464084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 981891930814890000) (lf 891803992664358950) (lf 13355786375)) (node (lf 58827831894059) (lf 9150566924451595370512) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 9150539929242110165056) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 114362028032080) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 954870334661230632) (lf 1062958370958917682) (lf 9731956875)) (node (lf 16577388711) (lf 7084306414808068325404) (lf 16577388711) (lf 16577388711)) (node (lf 51133398294605) (lf 122606687084582) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249018049) (lf 936823494652854280) (lf 17249018049) (lf 17249018049))) (node (node (lf 1253527) (lf 105564055650368) (lf 1253527) (lf 1253527)) (node (lf 680003) (lf 9297978760649094119464) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 105014769303572) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 936825693676109836) (lf 3391803) (lf 3391803))) (node (node (lf 1826959) (lf 6198790635077291409424) (lf 1826959) (lf 1826959)) (node (lf 42336231399437) (lf 95662746730542) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194287) (lf 1004423674591936554) (lf 16175194287) (lf 16175194287)) (node (lf 3342697) (lf 1062970465587003412) (lf 3342697) (lf 3342697)))) (node (node (node (lf 92918464454791) (lf 864774695835664408) (lf 882798992432857130) (lf 92918464454791)) (node (lf 7315267597) (lf 756688305382555672) (lf 7315267597) (lf 7315267597)) (node (lf 64327135043605) (lf 9298276011418640646208) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025499227553884) (lf 7785480287) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 88520417976457) (lf 864786796906020910) (lf 909834884653596740) (lf 88520417976457)) (node (lf 2039977) (lf 9297942725255005323292) (lf 2039977) (lf 2039977)) (node (lf 105181121531399715726983244) (lf 882780300131205128) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3457297) (lf 7748569334452799012872) (lf 3457297) (lf 3457297))) (node (node (lf 10537361547) (lf 1135012670153392192) (lf 10537361547) (lf 10537361547)) (node (lf 1026937276495052932) (lf 8855301938875533361192) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 122610311200788) (lf 16577781959) (lf 16577781959)) (node (lf 3424585) (lf 7674737324360576057356) (lf 3424585) (lf 3424585))) (node (node (lf 12953329817) (lf 8855139796094808195088) (lf 12953329817) (lf 12953329817)) (node (lf 100344827939109294114947084) (lf 9298113871936450363438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011731837136) (lf 12818645040) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3424633) (lf 1062942977795899428) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335435) (lf 107212852977692) (lf 990900775847247908) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 9150368766067990708240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 963870381587398710) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 1004417079266902084) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624254603) (lf 878304192388087836) (lf 990899676335603760) (lf 13624254603)) (node (lf 4362477615) (lf 7084387477402337886232) (lf 4362477615) (lf 4362477615)) (node (lf 16711868569) (lf 1117024657037197388) (lf 16711868569) (lf 16711868569)) (node (lf 2105591) (lf 936823494652624904) (lf 2105591) (lf 2105591))) (node (node (lf 10182981046451145187346) (lf 878307492667850806) (lf 936859780952752202) (lf 10182981046451145187346)) (node (lf 2072763) (lf 981870486714171420) (lf 2072763) (lf 2072763)) (node (lf 12986944728738600452128) (lf 122604941901836) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490079) (lf 747674506507878412) (lf 3490079) (lf 3490079))) (node (node (lf 10537361549) (lf 131952334995534) (lf 10537361549) (lf 10537361549)) (node (lf 5436383241) (lf 9298140890235679752232) (lf 5436383241) (lf 5436383241)) (node (lf 16040943819) (lf 120959097602084) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 76973599424524) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 819744752043212816) (lf 129749620686884) (lf 13221568645)) (node (lf 57727112241161) (lf 9150449830861283524624) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 981890277923455040) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 108858631249990) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 79174300680324) (lf 878297596123529256) (lf 1062963868517138480) (lf 79174300680324)) (node (lf 62126769446929) (lf 1134990677303197720) (lf 62126769446929) (lf 62126769446929)) (node (lf 138003542139091) (lf 8043744303011894837332) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067553) (lf 747672311913824264) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 107214866595898) (lf 8707854110164899299410) (lf 12282159239)) (node (lf 1581121) (lf 7822203205952626606120) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1004418175020449804) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 765688905688498188) (lf 3506479) (lf 3506479))) (node (node (lf 1319067) (lf 1117012567442522202) (lf 1319067) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 7822257252446690033710) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399416036) (lf 1004411579695415334) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473761) (lf 909834881834975252) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355901063) (lf 1080971122617221136) (lf 8707854085975643488294) (lf 13355901063)) (node (lf 1053944579064422562) (lf 9298239956233342550032) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206032956583854226) (lf 8855401031261475225664) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599019) (lf 122609640210514) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 981891932425502760) (lf 120954064437298) (lf 11745222791)) (node (lf 1499289) (lf 756690505747988508) (lf 1499289) (lf 1499289)) (node (lf 51133398229021) (lf 860264503768612872) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195139) (lf 990866690986622984) (lf 3195139) (lf 3195139))) (node (node (lf 1253513) (lf 963877535526600768) (lf 1253513) (lf 1253513)) (node (lf 1728707) (lf 7822257249148155150376) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 14965686292) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 1062926485121531916) (lf 3375425) (lf 3375425))) (node (node (lf 2214830097) (lf 7084234350616960499728) (lf 2214830097) (lf 2214830097)) (node (lf 51132727140421) (lf 95663954690094) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974385) (lf 12818202672) (lf 1974385) (lf 1974385)) (node (lf 3408241) (lf 882796790993436708) (lf 3408241) (lf 3408241)))) (node (node (node (lf 92919001325701) (lf 107212584894488) (lf 8707755008982864412714) (lf 92919001325701)) (node (lf 1351139264657915916) (lf 9297915701458217795608) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 14832804037) (lf 6443089996) (lf 14832804037) (lf 14832804037)) (node (lf 16980599021) (lf 630578715964833800) (lf 16980599021) (lf 16980599021))) (node (node (lf 720655664502898824) (lf 95668451000366) (lf 945863680867319876) (lf 720655664502898824)) (node (lf 16711688345) (lf 864776895462899740) (lf 16711688345) (lf 16711688345)) (node (lf 139103053717661) (lf 1004411577682149384) (lf 139103053717661) (lf 139103053717661)) (node (lf 3277077) (lf 936823497069035528) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 116553870311459) (lf 14698111123) (lf 14698111123)) (node (lf 6912860231) (lf 963862685006004264) (lf 6912860231) (lf 6912860231)) (node (lf 8121032807) (lf 129757338238996) (lf 8121032807) (lf 8121032807)) (node (lf 3260747) (lf 891789699818504204) (lf 3260747) (lf 3260747))) (node (node (lf 303139) (lf 6862945479326081286160) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 9150566940944269787182) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541456) (lf 12818743344) (lf 140753663541456) (lf 140753663541456)) (node (lf 3539321) (lf 111055640854564) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 129749620228132) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 8855193839290336739344) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 9150666020136072118318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 108864469516338) (lf 7852679219) (lf 7852679219))) (node (node (lf 756688309476966532) (lf 1080971123154092056) (lf 8707854088174666743850) (lf 756688309476966532)) (node (lf 91277957943850287122169870) (lf 783709903281045528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248573974) (lf 1080980466318344268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056891) (lf 7453115184498247565320) (lf 1056891) (lf 1056891))) (node (node (lf 1812111379) (lf 981891932828155950) (lf 7748542346939895201862) (lf 1812111379)) (node (lf 67623924949035) (lf 8855301932278463594524) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135028616763703452) (lf 1004418174752014344) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3424537) (lf 1062924286098735112) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 13087014988) (lf 1286173) (lf 1286173)) (node (lf 126458200121538) (lf 1134999473396219944) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584161833) (lf 105014769303588) (lf 7584161833) (lf 7584161833)) (node (lf 3359055) (lf 8117504218126684389388) (lf 3359055) (lf 3359055)))) (node (node (node (lf 872488965) (lf 119857706909763) (lf 1062960569982205988) (lf 872488965)) (node (lf 6715398561535624495238) (lf 819734303461523472) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 53331750395921) (lf 9150666024534118629430) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147447) (lf 122608700686404) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 107212853329948) (lf 936857579513495600) (lf 1155085)) (node (lf 62125695688745) (lf 8043645190834743672856) (lf 62125695688745) (lf 62125695688745)) (node (lf 136353804877976) (lf 116554675683406) (lf 136353804877976) (lf 136353804877976)) (node (lf 2056431) (lf 74770012209160) (lf 2056431) (lf 2056431))) (node (node (lf 1677910035) (lf 981891933365026870) (lf 1062960569982451786) (lf 1677910035)) (node (lf 2072733) (lf 981870487116922908) (lf 2072733) (lf 2072733)) (node (lf 942183) (lf 105012756086796) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 909804095509135372) (lf 3309861) (lf 3309861))) (node (node (lf 270363) (lf 116561319559252) (lf 270363) (lf 270363)) (node (lf 1477237857751449608) (lf 9298239969427482083368) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1941613) (lf 14966128676) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 129749620129812) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 89619861962768) (lf 891803990382477350) (lf 2617319431)) (node (lf 11342766217) (lf 1080943082922934288) (lf 11342766217) (lf 11342766217)) (node (lf 102158438020455122562727954) (lf 981890277923471424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1693423836756623476) (lf 1004417079669555274) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 3154255887) (lf 864783491727163427) (lf 120953259130928) (lf 3154255887)) (node (lf 11289920815357025861650) (lf 9298140881439586730008) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029609626) (lf 981902372954128470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 7674611221371986198536) (lf 8657969249) (lf 8657969249))) (node (node (lf 13745439023113) (lf 107214866743354) (lf 120954064535644) (lf 13745439023113)) (node (lf 11806492703664705503264) (lf 9297942731852075089960) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1597603) (lf 1062926485121654796) (lf 1597603) (lf 1597603)) (node (lf 3326259) (lf 8117333081340843999244) (lf 3326259) (lf 3326259))) (node (node (lf 1269911) (lf 136352529055840) (lf 1269911) (lf 1269911)) (node (lf 1053962173196812426) (lf 864786791201767470) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 105014769352746) (lf 1957999) (lf 1957999)) (node (lf 3195235) (lf 945866977925742612) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1677795333) (lf 756694357796782104) (lf 891806189405732906) (lf 1677795333)) (node (lf 3288686605) (lf 702645109854011416) (lf 3288686605) (lf 3288686605)) (node (lf 51132995624981) (lf 9150566950839874437184) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846119099) (lf 1062972122370768988) (lf 16846119099) (lf 16846119099))) (node (node (lf 82208726765350394861289480) (lf 1116999921246863400) (lf 891820485338775620) (lf 82208726765350394861289480)) (node (lf 12282306713) (lf 6862972507520915324956) (lf 12282306713) (lf 12282306713)) (node (lf 68725987057741) (lf 105012487553032) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326211) (lf 8707745983091911983112) (lf 3326211) (lf 3326211))) (node (node (lf 6107144219) (lf 107215269396544) (lf 6107144219) (lf 6107144219)) (node (lf 55531042086981) (lf 9297996775047603634216) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 122608834625556) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 76973598982156) (lf 3522881) (lf 3522881))) (node (node (lf 6509830169) (lf 9150269686876188377104) (lf 6509830169) (lf 6509830169)) (node (lf 59928820162573) (lf 981880382318821422) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454063665) (lf 122609103093808) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539313) (lf 93461709930532) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 129749620244516) (lf 1335429)) (node (lf 1368103) (lf 7084333429808762830864) (lf 1368103) (lf 1368103)) (node (lf 62127843434573) (lf 864791189114060854) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880275) (lf 12818645042) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 756694358065217564) (lf 115454224252976) (lf 2885787659)) (node (lf 131403384938639) (lf 783709904489005080) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134423) (lf 1080981565829988428) (lf 14430134423) (lf 14430134423)) (node (lf 1007735) (lf 630578721601978376) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 1080971124630487086) (lf 936857581929496646) (lf 14161207443)) (node (lf 16845856939) (lf 954848888547278876) (lf 16845856939) (lf 16845856939)) (node (lf 778331) (lf 122604674154504) (lf 778331) (lf 778331)) (node (lf 3391773) (lf 891789696731086860) (lf 3391773) (lf 3391773))) (node (node (lf 51129505521685) (lf 138551552344140) (lf 51129505521685) (lf 51129505521685)) (node (lf 5436399685) (lf 1134999473396236328) (lf 5436399685) (lf 5436399685)) (node (lf 7315742795) (lf 107758515421220) (lf 7315742795) (lf 7315742795)) (node (lf 3490127) (lf 8117513225325939146764) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409392645) (lf 878285499884830736) (lf 1062963868517138468) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 9150422809263519252496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1966289) (lf 8855301948771138011194) (lf 1966289) (lf 1966289)) (node (lf 16712130775) (lf 107759924928580) (lf 16712130775) (lf 16712130775))) (node (node (lf 5167521805) (lf 981891931620196380) (lf 936859778536783920) (lf 5167521805)) (node (lf 4362477609) (lf 9298023787849274884120) (lf 4362477609) (lf 4362477609)) (node (lf 51133398278219) (lf 1080981565829988430) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 936823494652755976) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 1116999922186387510) (lf 8707809073069113884752) (lf 5838921751)) (node (lf 516155) (lf 1116978477548699676) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1004410478438940684) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 76972793561100) (lf 3227943) (lf 3227943))) (node (node (lf 221207) (lf 981902379597906006) (lf 221207) (lf 221207)) (node (lf 43435877294091) (lf 7822239238048180518958) (lf 43435877294091) (lf 43435877294091)) (node (lf 8389533805) (lf 12818743332) (lf 8389533805) (lf 8389533805)) (node (lf 3539291) (lf 107756703318036) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597689991) (lf 954870333050617872) (lf 7305793449980110340134) (lf 9597689991)) (node (lf 7181033515) (lf 1080943082922950672) (lf 7181033515) (lf 7181033515)) (node (lf 133605361361107) (lf 1135012667535769664) (lf 133605361361107) (lf 133605361361107)) (node (lf 2056315) (lf 1062972121162809418) (lf 2056315) (lf 2056315))) (node (node (lf 3154239495) (lf 107213658619944) (lf 7785480240) (lf 3154239495)) (node (lf 11437512784544503578646) (lf 6420223628153316507676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555817037) (lf 1135039055815114848) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249050865) (lf 74770146525192) (lf 17249050865) (lf 17249050865))) (node (node (lf 1261025489527668744) (lf 1135014320964337722) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 565315) (lf 819747497601056808) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 12818087956) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 882782497342357516) (lf 3506487) (lf 3506487))) (node (node (lf 1237135) (lf 1135039060579942512) (lf 1237135) (lf 1237135)) (node (lf 44535388921869) (lf 8855301942174068244526) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 891817740988891178) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 114356189265940) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2751668233) (lf 878301993096364056) (lf 93466273382442) (lf 2751668233)) (node (lf 7315218445) (lf 6420223625954293252120) (lf 7315218445) (lf 7315218445)) (node (lf 64327672045637) (lf 1135012667535917120) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366109) (lf 129749620686943) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 79724190736521) (lf 878301994572759086) (lf 7748542345840383574084) (lf 79724190736521)) (node (lf 1581209) (lf 783712103512260636) (lf 1581209) (lf 1581209)) (node (lf 51132995575837) (lf 860280996443275272) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293453) (lf 8707754990291166740488) (lf 3293453) (lf 3293453))) (node (node (lf 6107127819) (lf 1116998271643877440) (lf 6107127819) (lf 6107127819)) (node (lf 125358554259650) (lf 7896071247040891846696) (lf 125358554259650) (lf 125358554259650)) (node (lf 6912794663) (lf 115461539381268) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 8117450174931155845132) (lf 3293509) (lf 3293509))) (node (node (lf 10805813401) (lf 6715317483540607893520) (lf 10805813401) (lf 10805813401)) (node (lf 59929625468941) (lf 1135002771931119662) (lf 59929625468941) (lf 59929625468941)) (node (lf 111225898279995991730552880) (lf 115461539381296) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342709) (lf 945849385739436068) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 107759119400996) (lf 1335431)) (node (lf 56628540153895) (lf 8043564121643404345360) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465169) (lf 8855301946572114755638) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867109) (lf 891820484734795844) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9597722763) (lf 819744752848519196) (lf 909834881834975280) (lf 9597722763)) (node (lf 1071961176664227982) (lf 7084369463003828371480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 131948912312396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909407) (lf 765686706262409224) (lf 909407) (lf 909407))) (node (node (lf 15944596496389) (lf 1135014320159031342) (lf 8117504252211544850506) (lf 15944596496389)) (node (lf 12953542813) (lf 1080949679992700956) (lf 12953542813) (lf 12953542813)) (node (lf 1827031) (lf 74774576095240) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 76972793430028) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875817996) (lf 119859854393422) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5436399625) (lf 8855401018067335692328) (lf 5436399625) (lf 5436399625)) (node (lf 16846266603) (lf 122608834625572) (lf 16846266603) (lf 16846266603)) (node (lf 3293523) (lf 990868890815528972) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630683653) (lf 878294295977984016) (lf 1062964968028782628) (lf 4630683653)) (node (lf 57727112241189) (lf 8043645186436697161744) (lf 57727112241189) (lf 57727112241189)) (node (lf 16107839632) (lf 105558351380544) (lf 16107839632) (lf 16107839632)) (node (lf 16577781975) (lf 945864786217418822) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720901) (lf 1134996726765027356) (lf 945870276460675120) (lf 86321394720901)) (node (lf 7583834161) (lf 981868287690899480) (lf 7583834161) (lf 7583834161)) (node (lf 104576584825608357357895706) (lf 138546787385422) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 74774575611912) (lf 2105473) (lf 2105473))) (node (node (lf 14429659287) (lf 878307492936286266) (lf 990906275016179792) (lf 14429659287)) (node (lf 1564859) (lf 7084333443002902364200) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1004413776973873164) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 747674507178983436) (lf 3457325) (lf 3457325))) (node (node (lf 778263) (lf 1135024766928781398) (lf 778263) (lf 778263)) (node (lf 50033081278475) (lf 7084387489496965791790) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091627) (lf 122606686978086) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375457) (lf 6979715092) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208351879) (lf 89619862126608) (lf 936839988938145830) (lf 11208351879)) (node (lf 102816082649227) (lf 1080943082923098128) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 9298113881832055013440) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615675) (lf 990907373118521426) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 963862690173468712) (lf 945870276460675122) (lf 9731956871)) (node (lf 1107989974220062870) (lf 756690504405811228) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605909) (lf 107764958093380) (lf 68725718605909) (lf 68725718605909)) (node (lf 17248952513) (lf 990866690986606600) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805780617) (lf 107215269249088) (lf 10805780617) (lf 10805780617)) (node (lf 1614019) (lf 7084387486198430908456) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 122606955347988) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 945832893065068556) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140627507527822) (lf 6420151563962208682000) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625469003) (lf 954858784151928878) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 105014769811498) (lf 16040943791) (lf 16040943791)) (node (lf 3244397) (lf 129749620686868) (lf 3244397) (lf 3244397)))) (node (node (node (lf 92919001325703) (lf 878307490654584856) (lf 8707746001783609655338) (lf 92919001325703)) (node (lf 7315169293) (lf 756688306724732952) (lf 7315169293) (lf 7315169293)) (node (lf 12544308438262509879364) (lf 116553870327884) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14020088513050675347548) (lf 14966227048) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 114908697043081) (lf 878307492130979886) (lf 936856481612562500) (lf 114908697043081)) (node (lf 2039961) (lf 819740899189112860) (lf 2039961) (lf 2039961)) (node (lf 139103053766869) (lf 1004410478170505224) (lf 139103053766869) (lf 139103053766869)) (node (lf 3490065) (lf 8117504215927661133832) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 1135014321366990912) (lf 12550643867) (lf 12550643867)) (node (lf 1026937276495052932) (lf 9150449844055423057960) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 12818645012) (lf 16577781927) (lf 16577781927)) (node (lf 3457353) (lf 8117459182130410602508) (lf 3457353) (lf 3457353))) (node (node (lf 12953329809) (lf 9150287701274697891856) (lf 12953329809) (lf 12953329809)) (node (lf 100344827939109294114897932) (lf 8043744282121173909550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753663541484) (lf 14966128688) (lf 140753663541484) (lf 140753663541484)) (node (lf 3449251) (lf 3355836452) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597579) (lf 89620667195420) (lf 108858631045156) (lf 1597579)) (node (lf 100617059377319) (lf 9297942718657935556624) (lf 100617059377319) (lf 100617059377319)) (node (lf 6510223437) (lf 100062001201206) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 945863680263340100) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 864780749122306076) (lf 107759119401008) (lf 11476787339)) (node (lf 3288719377) (lf 837753100017549336) (lf 3288719377) (lf 3288719377)) (node (lf 16711852185) (lf 1135039055815114828) (lf 16711852185) (lf 16711852185)) (node (lf 2105583) (lf 1062924286098046984) (lf 2105583) (lf 2105583))) (node (node (lf 10182981044251920580612) (lf 107214598144054) (lf 8707809069770579001418) (lf 10182981044251920580612)) (node (lf 16980074653) (lf 1080949679992717340) (lf 16980074653) (lf 16980074653)) (node (lf 12987084341976450695200) (lf 105012755988492) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522847) (lf 765688905285795852) (lf 3522847) (lf 3522847))) (node (node (lf 14832345243) (lf 131954482479182) (lf 14832345243) (lf 14832345243)) (node (lf 7046995977) (lf 1080956277062631464) (lf 7046995977) (lf 7046995977)) (node (lf 16040943787) (lf 120952655151140) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 1062926485658894348) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221601413) (lf 837759150552727568) (lf 7785480228) (lf 13221601413)) (node (lf 26940786647049) (lf 9298023783451228373008) (lf 26940786647049) (lf 26940786647049)) (node (lf 63228026216531) (lf 105559559340096) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 122608834904134) (lf 2039929) (lf 2039929))) (node (node (lf 85771571798154) (lf 819747502097350696) (lf 114356994572336) (lf 85771571798154)) (node (lf 91882494649641645491159056) (lf 83569326800920) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 138003542139035) (lf 981901273442500692) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067521) (lf 8707610875103090622472) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 954870335869190202) (lf 990907374527807570) (lf 14429642887)) (node (lf 1441187619047604256) (lf 8043564134837543878696) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1990891) (lf 1004423672578670604) (lf 1990891) (lf 1990891)) (node (lf 3211569) (lf 765688905822715916) (lf 3211569) (lf 3211569))) (node (node (lf 1319063) (lf 1135026963804553306) (lf 1319063) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 837765194645454894) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957302051044) (lf 1004418176765280294) (lf 131957302051044) (lf 131957302051044)) (node (lf 3490145) (lf 945863679390810132) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13356032135) (lf 1116999919636250640) (lf 990883185271996454) (lf 13356032135)) (node (lf 1053937981793255562) (lf 9298275985030361579536) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 9150548936441364922432) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 1062964968028889170) (lf 16980599003) (lf 16980599003))) (node (node (lf 783705509597364358) (lf 92369916264488) (lf 129750157590578) (lf 783705509597364358)) (node (lf 2039991) (lf 8855193845887406506012) (lf 2039991) (lf 2039991)) (node (lf 68725718605853) (lf 630578720997998600) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 74774575726600) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 981890282822516800) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8043618178033072422952) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 107764957872148) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 76973598965772) (lf 3408193) (lf 3408193))) (node (node (lf 4362346525) (lf 684626313297985552) (lf 4362346525) (lf 4362346525)) (node (lf 59928820162629) (lf 1080959575597350958) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913457) (lf 107764957872176) (lf 62129856913457) (lf 62129856913457)) (node (lf 3441009) (lf 936839987327189028) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92919001391241) (lf 963859940656201752) (lf 8117477213021594533930) (lf 92919001391241)) (node (lf 1433647) (lf 6715398552731947221016) (lf 1433647) (lf 1433647)) (node (lf 120960574963908) (lf 131948912164940) (lf 120960574963908) (lf 120960574963908)) (node (lf 17249050861) (lf 630578717038575624) (lf 17249050861) (lf 17249050861))) (node (node (lf 936828446616682632) (lf 107214061289518) (lf 8707854102468317904964) (lf 936828446616682632)) (node (lf 16711491737) (lf 864776895597117468) (lf 16711491737) (lf 16711491737)) (node (lf 138553297944788) (lf 1004413776705437704) (lf 138553297944788) (lf 138553297944788)) (node (lf 3293461) (lf 8707809033486695284744) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 116561319460940) (lf 12550627467) (lf 12550627467)) (node (lf 5302181895) (lf 981877083783921704) (lf 5302181895) (lf 5302181895)) (node (lf 66527500754985) (lf 12818743316) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375437) (lf 7674755338759085572108) (lf 3375437) (lf 3375437))) (node (node (lf 319523) (lf 7084306408210998558736) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 9298140893534214635566) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663525072) (lf 7785406512) (lf 140753663525072) (lf 140753663525072)) (node (lf 3187075) (lf 114354578391076) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 7785021476) (lf 1106053)) (node (lf 2751766533) (lf 9150341744470226436112) (lf 2751766533) (lf 2751766533)) (node (lf 1712209) (lf 9298239972726016966702) (lf 1712209) (lf 1712209)) (node (lf 7986896979) (lf 122608834625586) (lf 7986896979) (lf 7986896979))) (node (node (lf 756688309946753158) (lf 1116999920173121560) (lf 990885384295252010) (lf 756688309946753158)) (node (lf 96218744414351) (lf 7822203197156533583896) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038389123694614) (lf 1135023662652096588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056887) (lf 7674476113383164837896) (lf 1056887) (lf 1056887))) (node (node (lf 3422724115) (lf 95668451147822) (lf 909835983359918150) (lf 3422724115)) (node (lf 11585104751532957909018) (lf 9150449837458353291292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553297895580) (lf 990896930509520904) (lf 138553297895580) (lf 138553297895580)) (node (lf 3473689) (lf 1062924286635638792) (lf 3473689) (lf 3473689))) (node (node (lf 15944730714125) (lf 131954482479180) (lf 15944730714125) (lf 15944730714125)) (node (lf 117661100425350) (lf 92365419823144) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121032745) (lf 12818186276) (lf 8121032745) (lf 8121032745)) (node (lf 3408207) (lf 936825695286984716) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409359877) (lf 136352529055779) (lf 945870276460675108) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 8855256889685120040976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7584096337) (lf 864793388137316410) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 1062957277017636932) (lf 7986667575) (lf 7986667575))) (node (node (lf 42333143932939) (lf 954870333855924252) (lf 990900775847247920) (lf 42333143932939)) (node (lf 35737416622097) (lf 864774697781821464) (lf 35737416622097) (lf 35737416622097)) (node (lf 16644751512) (lf 1080980466318344270) (lf 16644751512) (lf 16644751512)) (node (lf 2056415) (lf 882780298319003656) (lf 2056415) (lf 2056415))) (node (node (lf 1677910023) (lf 100066497658934) (lf 1062960570519355466) (lf 1677910023)) (node (lf 138551351525532) (lf 8855419025868775440412) (lf 138551351525532) (lf 138551351525532)) (node (lf 942187) (lf 122604942131212) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 936825693676011532) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 1117009268907638868) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 9298275998224501112872) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 129749620351012) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440987) (lf 91262686642196) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764803079) (lf 107212048007184) (lf 936839987327270950) (lf 4764803079)) (node (lf 11342758024) (lf 1116971880478769168) (lf 11342758024) (lf 11342758024)) (node (lf 120410953392339) (lf 105559559356480) (lf 120410953392339) (lf 120410953392339)) (node (lf 1693423836756623464) (lf 945866978798223434) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5301739535) (lf 864783498371137576) (lf 1062970465587003440) (lf 5301739535)) (node (lf 1499191) (lf 1080947480969609240) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1080981565830070358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 8117333079141820743688) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330320810210796666888) (lf 1080971125435793466) (lf 1062970466124005468) (lf 10330320810210796666888)) (node (lf 1581217) (lf 7084369471799921393704) (lf 1581217) (lf 1581217)) (node (lf 8929278100447367282850) (lf 1062926485121916940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 765688909446594572) (lf 3359031) (lf 3359031))) (node (node (lf 1269903) (lf 138549404860512) (lf 1269903) (lf 1269903)) (node (lf 44535388921925) (lf 7822284274044454305838) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 105014769369130) (lf 7584211023) (lf 7584211023)) (node (lf 3228003) (lf 1062960569982205972) (lf 3228003) (lf 3228003)))) (node (node (node (lf 22541666230281) (lf 878294296514854936) (lf 936842186350526506) (lf 22541666230281)) (node (lf 7315267627) (lf 8043483061248158040088) (lf 7315267627) (lf 7315267627)) (node (lf 64327135158341) (lf 9298140903429819285568) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298289549712696230074) (lf 120959097798748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907356971112272592904) (lf 1134999476013858856) (lf 8707755023276515573828) (lf 82209907356971112272592904)) (node (lf 16711606441) (lf 7084333436405832597532) (lf 16711606441) (lf 16711606441)) (node (lf 53332555702301) (lf 74773166325768) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293449) (lf 7453376393276635529224) (lf 3293449) (lf 3293449))) (node (node (lf 3959644179) (lf 1080969471201902627) (lf 3959644179) (lf 3959644179)) (node (lf 46734412128261) (lf 864783492532666408) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 111063492804628) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 7305793435686459179020) (lf 3547567) (lf 3547567))) (node (node (lf 4362346513) (lf 9297843639466133225488) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468997) (lf 95663954706478) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279995991999184976) (lf 114354578513968) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3178869) (lf 882798990016725028) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 891820483057057828) (lf 1597573)) (node (lf 30239724216359) (lf 783705505100316688) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523155985) (lf 864791189248278582) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315731) (lf 14966128690) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 878294296783290396) (lf 120952453480496) (lf 5033271307)) (node (lf 855780147877691534) (lf 8855220865286147522584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650887) (lf 119853210615884) (lf 16577650887) (lf 16577650887)) (node (lf 1007727) (lf 8707493781512778776584) (lf 1007727) (lf 1007727))) (node (node (lf 14161240211) (lf 1116988376039227438) (lf 990900777458040902) (lf 14161240211)) (node (lf 16845856923) (lf 963856087936237596) (lf 16845856923) (lf 16845856923)) (node (lf 778327) (lf 1062954524547579912) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 909804095509004300) (lf 3440925) (lf 3440925))) (node (node (lf 51129237020685) (lf 116561319460942) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047012421) (lf 954855486422417448) (lf 7047012421) (lf 7047012421)) (node (lf 7315742763) (lf 122608700391460) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 945832894541742092) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483134469) (lf 734172510832263184) (lf 114356994572324) (lf 2483134469)) (node (lf 1384489) (lf 864770298393133072) (lf 1384489) (lf 1384489)) (node (lf 1712272) (lf 9150449853951027707962) (lf 1712272) (lf 1712272)) (node (lf 16712130743) (lf 122608700784708) (lf 16712130743) (lf 16712130743))) (node (node (lf 5167620109) (lf 89620667432988) (lf 990902974870536240) (lf 5167620109)) (node (lf 3288670225) (lf 83568118824984) (lf 3288670225) (lf 3288670225)) (node (lf 67626206978123) (lf 119853210615886) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958111) (lf 990866690986508296) (lf 1958111) (lf 1958111))) (node (node (lf 10268893331) (lf 1135007172595253302) (lf 945870278742392912) (lf 10268893331)) (node (lf 516151) (lf 9150666010240467468316) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 891817738975625228) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 1062926485121433612) (lf 3309863) (lf 3309863))) (node (node (lf 221199) (lf 117660831187030) (lf 221199) (lf 221199)) (node (lf 58829979623499) (lf 819750796135940142) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194637) (lf 7785406500) (lf 7584194637) (lf 7584194637)) (node (lf 3244381) (lf 114354578391060) (lf 3244381) (lf 3244381)))) (node (node (node (lf 10134560903) (lf 963877532305375248) (lf 7674728331454972461094) (lf 10134560903)) (node (lf 3959775243) (lf 1116971880478785552) (lf 3959775243) (lf 3959775243)) (node (lf 133604958691475) (lf 954868680561950784) (lf 133604958691475) (lf 133604958691475)) (node (lf 8389615731) (lf 122609505992784) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301723143) (lf 92369916117032) (lf 129750157590576) (lf 5301723143)) (node (lf 11437512784544503480342) (lf 6715371533333206204444) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725987057755) (lf 1135043453861691488) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050817) (lf 882780298319101960) (lf 17249050817) (lf 17249050817))) (node (node (lf 10268893321) (lf 105564055633984) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 8855256902879259574312) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 14965571604) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 891789696731316236) (lf 3522871) (lf 3522871))) (node (node (lf 1564823) (lf 1135043458626453624) (lf 1564823) (lf 1564823)) (node (lf 51132458688581) (lf 9150449847353957941294) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194347) (lf 909832139498405930) (lf 16175194347) (lf 16175194347)) (node (lf 3211625) (lf 1062963868517138452) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79790579942186610048679940) (lf 837759151089598488) (lf 7305793452179133595690) (lf 79790579942186610048679940)) (node (lf 3288637453) (lf 6862945483724127797272) (lf 3288637453) (lf 3288637453)) (node (lf 51132995510293) (lf 9150666030031676768320) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658419804) (lf 129757338239080) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 114908697059469) (lf 837765199141748782) (lf 8117477227315245695044) (lf 114908697059469)) (node (lf 2040001) (lf 8855220867485170778140) (lf 2040001) (lf 2040001)) (node (lf 68725718556701) (lf 122604673695752) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326221) (lf 8707773004689676255240) (lf 3326221) (lf 3326221))) (node (node (lf 6107389979) (lf 1116998268757762112) (lf 6107389979) (lf 6107389979)) (node (lf 116561454579844) (lf 8043645199630836695080) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911047) (lf 120959097602068) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 882782499758440460) (lf 3342661) (lf 3342661))) (node (node (lf 10805813393) (lf 7084252365015470014480) (lf 10805813393) (lf 10805813393)) (node (lf 100344827939109294114947140) (lf 954858784957300782) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192107217) (lf 120959097602096) (lf 132507192107217) (lf 132507192107217)) (node (lf 3252619) (lf 990885382684229668) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1062957271447273508) (lf 1597575)) (node (lf 30239724199943) (lf 783705506442493968) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192783) (lf 9150449851752004452406) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867093) (lf 1004411581708681284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403029131) (lf 878301993364799516) (lf 936856480001851440) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 819738700165857304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711868629) (lf 136347495694412) (lf 16711868629) (lf 16711868629)) (node (lf 115457138689183988937637950) (lf 74770012078088) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46731190542357) (lf 837769597188259894) (lf 936859780147445834) (lf 46731190542357)) (node (lf 16980123835) (lf 1116978477548535836) (lf 16980123835) (lf 16980123835)) (node (lf 70925010313297) (lf 122604674252808) (lf 70925010313297) (lf 70925010313297)) (node (lf 3359007) (lf 1062926485121302540) (lf 3359007) (lf 3359007))) (node (node (lf 10478164980977407000588) (lf 10939531342) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7047012361) (lf 9298122875837170237480) (lf 7047012361) (lf 7047012361)) (node (lf 15906726091) (lf 111063492804644) (lf 15906726091) (lf 15906726091)) (node (lf 3342675) (lf 8707854071681992327180) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630814725) (lf 783715955024183312) (lf 120953259130916) (lf 4630814725)) (node (lf 26940786663433) (lf 864770299735310352) (lf 26940786663433) (lf 26940786663433)) (node (lf 16107839632) (lf 954868679756578880) (lf 16107839632) (lf 16107839632)) (node (lf 16577781943) (lf 1004418178912763974) (lf 16577781943) (lf 16577781943))) (node (node (lf 702640716170477700) (lf 1135014318951071772) (lf 990906273405468720) (lf 702640716170477700)) (node (lf 7583703057) (lf 83569326784536) (lf 7583703057) (lf 7583703057)) (node (lf 104576584825607806998102042) (lf 1117024657037197390) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658067577) (lf 747672308155727880) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 102265520750650) (lf 114356994768976) (lf 12282159251)) (node (lf 1564855) (lf 783718699239850024) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1004417075508805644) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 747674510937079820) (lf 3359023) (lf 3359023))) (node (node (lf 516111) (lf 119859854442586) (lf 516111) (lf 516111)) (node (lf 58829979607051) (lf 837765193303277614) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104396091621) (lf 882796792805621798) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408225) (lf 129749620228116) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 107212048171024) (lf 936839989743452198) (lf 13355835527)) (node (lf 129205167055019) (lf 1116971880478933008) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 8043744292016778559552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255135803) (lf 115461539561554) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 963877533915988008) (lf 114356994572338) (lf 11745239183)) (node (lf 1581239) (lf 7822176177757792567324) (lf 1581239) (lf 1581239)) (node (lf 51133398294557) (lf 122608834625599) (lf 51133398294557) (lf 51133398294557)) (node (lf 1157563659344281792) (lf 74773770403848) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10805780617) (lf 954868679756505152) (lf 10805780617) (lf 10805780617)) (node (lf 1630403) (lf 837761894768394280) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 12818186260) (lf 7315693605) (lf 7315693605)) (node (lf 3522875) (lf 990868890009862156) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 6715299469142098378768) (lf 1318945) (lf 1318945)) (node (lf 51132458688525) (lf 963865983540887598) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 122606955855914) (lf 16040911023) (lf 16040911023)) (node (lf 3285391) (lf 765703198936973348) (lf 3285391) (lf 3285391)))) (node (node (node (lf 84122371432581) (lf 89620398833688) (lf 7674737340853250474026) (lf 84122371432581)) (node (lf 1351106279309082636) (lf 8855193843688383250456) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 14832804051) (lf 117653516173388) (lf 14832804051) (lf 14832804051)) (node (lf 14020102025498824900700) (lf 129755190820972) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 114909770817677) (lf 95668450983982) (lf 8707800059272789360708) (lf 114909770817677)) (node (lf 12953395353) (lf 819740900531290140) (lf 12953395353) (lf 12953395353)) (node (lf 121510733455517) (lf 891817738707189768) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522833) (lf 936823496263729160) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 10939383884) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 9298023796645367906344) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 14966128660) (lf 15503777959) (lf 15503777959)) (node (lf 3490121) (lf 891789699013197836) (lf 3490121) (lf 3490121))) (node (node (lf 864779649611399312) (lf 6420223621556246741008) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 44535523139655) (lf 963865984212058158) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124990160) (lf 129755190755376) (lf 132507124990160) (lf 132507124990160)) (node (lf 3473785) (lf 107756703318052) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597587) (lf 107214597963811) (lf 1062958370958917668) (lf 1597587)) (node (lf 96218610196615) (lf 7084369458605781860368) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965261) (lf 1080963973643862070) (lf 7583965261) (lf 7583965261)) (node (lf 8121147507) (lf 1004418178778546244) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476885643) (lf 878307490923020316) (lf 1062957271447273520) (lf 11476885643)) (node (lf 7583703087) (lf 864774696439644184) (lf 7583703087) (lf 7583703087)) (node (lf 16644751572) (lf 1135043453861691468) (lf 16644751572) (lf 16644751572)) (node (lf 2105567) (lf 74774575480840) (lf 2105567) (lf 2105567))) (node (node (lf 10182981046450943836164) (lf 107214598160438) (lf 945866980207509578) (lf 10182981046450943836164)) (node (lf 1581213) (lf 954848889352650780) (lf 1581213) (lf 1581213)) (node (lf 106390194929471084095471648) (lf 860278797688422412) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178789) (lf 76969035464716) (lf 3178789) (lf 3178789))) (node (node (lf 10805813389) (lf 136352529055822) (lf 10805813389) (lf 10805813389)) (node (lf 7047094281) (lf 1116985074618466344) (lf 7047094281) (lf 7047094281)) (node (lf 16846250187) (lf 122610311200804) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 3221520404) (lf 3424599) (lf 3424599)))) (node (node (node (lf 107761535877253) (lf 878304191582781456) (lf 129750157590564) (lf 107761535877253)) (node (lf 57727649128485) (lf 79170072313872) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033618214931) (lf 1080969471202000960) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393833) (lf 1062958376529264710) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85771370446980) (lf 878301994170105896) (lf 990907372917112880) (lf 85771370446980)) (node (lf 32439284424723) (lf 1080947480969461784) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675210) (lf 8855419056655101018196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 765686706665242632) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 963877535123947578) (lf 1062964968028962898) (lf 14429905047)) (node (lf 1441222253865320496) (lf 783718700582027304) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 1925315) (lf 105012756545548) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 7231889365801174908940) (lf 3244337) (lf 3244337))) (node (node (lf 1319055) (lf 1135026965952036954) (lf 1319055) (lf 1319055)) (node (lf 128657491845314) (lf 8855274920576303972398) (lf 128657491845314) (lf 128657491845314)) (node (lf 138554573168874) (lf 122606687420454) (lf 138554573168874) (lf 138554573168874)) (node (lf 3514795) (lf 909835981346619412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 1134996725959720976) (lf 1062940778773151782) (lf 1122313)) (node (lf 1053944578863022218) (lf 6198808653873847435288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1744981) (lf 9298122889031309770816) (lf 1744981) (lf 1744981)) (node (lf 16980598971) (lf 120959097700444) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187857) (lf 107213658783784) (lf 7453376426261984362564) (lf 1187857)) (node (lf 12953510057) (lf 9150341751067296202780) (lf 12953510057) (lf 12953510057)) (node (lf 53332555767885) (lf 1004379691844468744) (lf 53332555767885) (lf 53332555767885)) (node (lf 3260675) (lf 7305793433487435923464) (lf 3260675) (lf 3260675))) (node (node (lf 1946378259) (lf 981891934036115520) (lf 1946378259) (lf 1946378259)) (node (lf 5704884293) (lf 837761896110571560) (lf 5704884293) (lf 5704884293)) (node (lf 15906676933) (lf 107758515421204) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 882782497342373900) (lf 3440961) (lf 3440961))) (node (node (lf 6509830173) (lf 8043465042451602014224) (lf 6509830173) (lf 6509830173)) (node (lf 44535388872717) (lf 1116988373153185838) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695761) (lf 122608700391472) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457393) (lf 990883183660941348) (lf 3457393) (lf 3457393)))) (node (node (node (lf 6198790635083801870468) (lf 963877532842246168) (lf 936842187961401386) (lf 6198790635083801870468)) (node (lf 26941189349415) (lf 6862972505321892069400) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 138546787237964) (lf 1761367) (lf 1761367)) (node (lf 17249050845) (lf 6272523563778688778248) (lf 17249050845) (lf 17249050845))) (node (node (lf 936836693155233932) (lf 954858784151855150) (lf 990899677946413124) (lf 936836693155233932)) (node (lf 1116998272919339160) (lf 7896071240443822080028) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 121510666338460) (lf 1004417075240370184) (lf 121510666338460) (lf 121510666338460)) (node (lf 3326229) (lf 990866691792273416) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 117660831105100) (lf 14698111115) (lf 14698111115)) (node (lf 6912925767) (lf 92365419806760) (lf 6912925767) (lf 6912925767)) (node (lf 7047274537) (lf 14966226964) (lf 7047274537) (lf 7047274537)) (node (lf 3391821) (lf 8117477196528920117260) (lf 3391821) (lf 3391821))) (node (node (lf 352291) (lf 756683907336044560) (lf 352291) (lf 352291)) (node (lf 61028197556239) (lf 1080959575597514798) (lf 61028197556239) (lf 61028197556239)) (node (lf 1990771) (lf 107764957872178) (lf 1990771) (lf 1990771)) (node (lf 3219847) (lf 115454224236580) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p28591 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e2e3f0878a8eeb1f843ba47358fc21cd23ccc7f50f311e7e3fa879e8ee71fd43b947e9900a200a3d2c8050f491dfe402877e8ea720143a94733900a1cca3e4c80f0f911b9640786e48f47203c3d1479b901e1e6a3c2c80f0f091d4640787508e8f203c3a347d78fae1fa23d8c7d70f611ebe3f787ae8e7f1fbc39f473d8ffe1cf23e1c7fd0f851b663fe86d88f1f1ff43c74697902e1a5a406c8110d2d1f3640a86968f97204c34b47c9901a1a5a294c7c90a511f1e3e385288f8b1f1429447c38f8614a238ec7cd0a511c6e3e5852883731c6c0dc47198e3a06e238bc71903711b9638b81b8800b1b9400246e38dc6001236fc6df00091b6e36d80048db31b640024307865a0c1a184c32d061112de28684b68967143425944838a1e120a243c50f090d12062878480890b143c24244018a221002202c51108090ef61a883bc87730d441dc444586a61112903c50b0a39146628585188a37142c28d437586aa0dd28b7c51322dd47ae0f591ea86e70d541b951c9840647228dbc1e9236d0d163648344a37707d48dd51b186b246c28d1c359234546061a69180a40b014c8c451a786b2469a8d0c513234145ce19c9172a3df00f42e1516989f245a2148c33905210a5e19c829684b3081412c425d840a097212dc20504b512fe28984be86df0d541b7436d86aa0db21e0c35907810efe1ac83be85ab0cdc16a4311866a0c42115c2030455089e1018226845b080c116425f840a097a8adc09d22b511761ad845c88af0d6c22b42258406089224ac51509290986102826087170d5c1c5438986ae0e221c2c35707090e1e1ab838687870d641e143c586b20f1222dc35b08b5131e28984c68987144c26144c18a261302262c513098947361ab91ee88ab0d6c22a51c5840a47122a2c5452399480e2e985faa403040402a82288e1b142c28e87b7100a1c34196816322fa065406180a501f547fe0a491fd8f721c163fa8704a3f7092c7f24293844a08ac2b882928e971fd43a551f980aa07528fbc5d30be947d60f88100a3e71bf43f543758abe0dd28f8c5b50b6e151a8b7c17f22dd0a36359828d03a947be02e8577071547b606d80d9004147ae28586c90a3947a615782b11471478e36484e3022e47548d691e2a3cf138c8e851e58672035c8b951e383ba058c0c950fb88e611ac87d51dd82fe034c0ea479d8d82143c8ee843b0f461e9440788050f6a1e7428e81a70905478636084e323aa477e0ef87c103261c563b38714a3a307ac8e851dd82de195c21d84b28a43142c290437380760dca8edc5d10b9e151a8ecc1710041475e3dc87f38fea1fca8eac50b03be138c28e51d3a1423ee423490c2a3a3142c364851d239f467c1a151cd8a72005c11551cba38e4722251c51509454726028822a88ab144c28a8454a38f15d42b886b285870804161445986b61162373c7b30dcd47162d180a104bd0a5619c8294a387175c2ea85469eff3dfc8e18f6d07a23e5a8e1cf7f23860f3c7b851c387aa3dfe7c18f7f07ce3da264ecc91193a133c64a50fd87ae0f4c87e51c18aaa0da23b6c7b30ed91bf63d986fc8dff1d6437f51bf8a5a14bc33351678aee459a8dec6b90ca616ac26c86730bd6200c40287daa377035c07f51b98d7a0d028dbc50b0d8a10ac28f465b8cb61b2c35951b586ae14541c547418ffa1d02081c5ad0b5e326207ec103037e03f2166c32f05990d161958344a3670d5c02b838aa363026c1e051af8a2a04ec010817103a91cde4078736a35b1edc8d5c8050e19196e32d86590a8d46a60fa80c181ae040205ec0bd00120302114c2030451469e04d83c2a2cf080c8b350f7a1760f448564f7d9efa43dc8d290ea9efb3df41e983d11f113df688c83eb1ef946961ec83d11ed5468e04d83c4a343198422684c2a33f1d8c3dec7bf0f790d160f58344a33b144c19a86650d65466e06b81f501f546662398107023d465e2a8820aa32b027c29d85390a6a09840bc8020a3270614282519183f61c7c105518f8cbe1aca8c6c79b101e1c028c5c681064d4626298852b0711461e33684710c35461618581d48fab1fbc3ea5183833e03cc05b4371803a00241b851818ab200d42398368a2ff11ac084811ea2fb077c0dc851d0e2e203c3da517b823e45e639186fb8fae1bea8bbc14b0c8e45d638487bf0ff145ce2e98294a2e30cbc0948625059e191c3a3880f0fe145be32e84c281130224138826f1d1d022673e82731d65021e0448007010d17f61ac916e8bef17dc34e85fca2df168c05083c2a2db0ce4149516b80b600823e7c13b03a91de63fe87788e231c443c0c7e10f011e4e09a81d48dc31b843c946dd8dba1f3a395c7ff0e550a3e19c828e8e530d541b946f38ffa1ca22e1c35506e116fe3dd813d8fc21bca09dc139027a008209bc5c30a5a16fa098c13b026e0082097c131025e00828b4c65d02ee130a8b3c05d045506de0db81af0caa0c2433991658ea2203c400434386560d0a8b1c07300f200828b0c0a901c9457e7a48f3b04ea41aa7a4c27104de098c7a4515d9e3e40141368fe4a2b7080c1438258a2b340fc80382731e61455e13a82711eb9454e8a99155883e109c2098c7aa2a7292c64a84291489292e20e84210812292a8a8c05500b207528a7d14d229e00940148f08a29f4534749802f1cf54536013802d006639f28a5c1eb0681) (q (ReplayFast.packedGroup 6 0x1ddc28f81a509694b3e0f480c7259e14823d0c0c70f421e6c3c587b5080a1a24998516b83aa04348b552c78d764b1a0b9c0d301aa00820b8c17302e24cde03b80710041029e053816103294cd635d84cf0a3d445626683a908164452999c6c926614ab60f4841925594cc60f484290a414c8e18a926ea5ff092c94452fb8666035c97f9323051e0c7c17592faa65f13a40ca532d8256188c241532b8ea62032994c31304bd4c9e854839121394c968658f05047a40ea991c31f26451d3e290931d0e9e1f02991c2d705d64bfc04c80d7062649bc12f85350456001c05f5321813202fa58ec42708222c7298fc1df02ca1344913d227240d4b8e0ef92e2a5ff0bac97f531d82521894167531ba63609d41399002a6373d641388f2ca63340ec865826f1f31040e0818ccd0b6232523e2c6530f894c5e09f849494d7133c53553158ca6491a989c1e502954c463118644a61f04a4980410f9efe1ffc87783eb22410436087810d03a94c3632a9248a617111c2534b2989ca139c2668b28a61300ec042524f82ca493a982c27320714bfe06b919b25fe0c4c17682d7260a0a5402891c90a6a097c0048084a60f02bc52f530581ae0a2493793038012004404253018d8249ce0f29272a5ff45b414785d705d60b5c8e452fd84be16648fb52fb85ae0a4c97cc007002202fa527d2f914ae102c52752f9884a103c6594175866a05d40ea52f78d3217ea97ac069253d4bce1348d86a4a3092c92852f186120d0c3a9875ca5df0264976c59904b94bae12e809d013203fa974cc6b0822312a39acc0108222faa398c24b04f21cc439a87370ec20a143448342a5cf109c64d840b196d4b9615780a91e3d4b8e0b1865709a24afe18492bf03294b8606381db08324a2c96fc5bf01d1088e06d822305294b7601c80b6a5b70a3c96cc1cd05a94b5e034814aa5ab168412f4437886e42ea969c6530ce52cb69698b2d09e2325a969c4e909ca2c5a968c04d01014b3e20192cd8f161eea965c17103454b2627081e5258f481c8d28670a58b031c0628beaa48f1aec92352c386b60d6426046f78d72076c2d680a90ded49e693c8788a58305ec0ea52bf8e261d52405c1630caa202c0ca52bd9f0a09bc81447c582ca12ca36ec6dd0f89498e9318342a57700f41ba52b9a34a481a95bc1c702014ad601d836e829b077c08b814d23a94ace8d58194a44707ac91150f7a1ee425a958c7a50f6d4abe1a181950e261d8a956c0c701d14aae3cd87b50a414aa60b8817322c54a9e05a91aea54b05c40b98020a5471254950c47709514a7e094814aa53b1e943c351fd8a4205368fe814ca5373d5c7a683cf1ea14a6631886b2a52f0ea494ac5cd08054a4e0298080a5234a441f483d721294a4684d83d3215d0a9e06282a701d14a3e372928d8f6a146a945c4e90d76147a944c1630caa0c22943c59904b53d0e1378f428f2714543c952858d7a4a02941c6d50bf54a061a186730fd21d7293fc1e7056602b4917527d84960c2293dc7cb24f31e7c242527780d203aa93ac1e900d249ce29091fd029549c601e836ea4df0a3c14a85d504bd49b60b1926b832a46ac3db851aa4d31c9c3b752678cae0ea425a52658682498e906814aa4c30344202525f8cca131a92ec4c7098a111c283525b86f2189c0968484a4b301f492bc1f101f549567938f4304c63d4a917c343245e03a2929c0c701cd48ee2d586b909e2059432983a90ce648ec25a480b8ce61c5638a880aa4a305bc927c6570611493609181d4a497014411452498d7613942d89247a372147a922c55f06d9490e0ad8086a48305dc262523f8b8e100a91ec653096948ee3bb8808a47307b40d1523783d2171c907d20f0bd548d60c08665098948ae91592338ec61ef429052318d8e0d0a917c6f50ec548b606b916ca4571b241a15229831e3ed2913d1ad0329489606b91dca4471b241a19221a33e147a90fc1630329487684d83df1ead026e01c809b017d486e1ee8f4ca433065490bd1ad0a3d48563898194a4271a141a152118eca1f92907d1e90a4148363848762874b0de41d2520b8b8247da904c04d010547a63de87e2a3bb174c8b651cb8fae1b7a8e0c653096546e633991a58fd21eda8ccc23b2005465e3018ffea30f1d8c3de91eaa3071f243da404d809a013c0ea471b8dc61c6a8bec1b90f991bde07485eb0dee1f928b0c0c701d5452e2338faca1fb3a4c2358eb4902f174c14848158eae1f02386c1df0e190a3619c828c9027142c8be429384060a4a3cec6230f39204610191ca8a3b1b0428e45538aa6461a407c1db22c1201615691e89007144c8ee47ff87b243f23fec32b23711fd61a691c08fdf1b542fc47e183f6465a3dfc3cb23491ece01c91828f5700d48cc428586620a1228fc50b0a3d0b3e19782ce843707f410d428386620a0a1ddc3510775082e0fd820a858b080416247678656452a1a0c32b06810cfe195833e867b0cac19e4369869a0da2221c353088511061a98440896b143425a44038a22100a38cc7670e311d963b387648eaf1d9c3ab474f8ece1d3a37bc7670ded06e63df81b88e271efc38947838f7e1e0a3c6c7bf0f191dde3df87aa8deb1efc37a47598f7e1dda384c7bf0e1100163ac80048e4f1d6439346ef8eb21bba3a2c7590e891b8e3d986e28ddb1ecc37647958f661e523efc7e10fbd) (ReplayFast.packedGroup 6 0xf0a25cc73f0e59093e25c820a842b0ca410a845f049e34a468c8d4b0c0a041c0e4936d0ed9093e194824f042a117c8ba8c0b26be39ac08381c90c0a1db411882351be5093e10a845f065237fc6ae8107039238ac3028e570ed9085610a824f1ab912e63a0871e849f0ca41278d2b1c564d7c6e484711c4206842388e21066a0ccc193868104d6389a127cd2b19e237fc69584b926be3724083833506722eec1608e2b0ab60ce447f8335177600cc0e4876d04a2093c1094cf1a6be372471a81c88edb00cc2ad8cf1041512e69af8dc903920cdc19c8e351759085619484b91a321db46a58d29020e157401b81c90c0a33c49b6820a842707f410982150e351db62398d4a89731db425c8d5908e6384225cc76d1a26347425c846f1ae912e63b68d131a3a12e42398e70897307246b78d7d097208c46ab44b988ce35b40e484b90ac615b46b18489070934760e482350ad634746a68d6f1afa12e62ae8037069a07240fe860508ce082c6b6871f0f86162c2c884b91acd35362368d7c9a3b11bc2398d1d0342399a699c1dd255d34761998335064e399c340826b1ced344e9af8d5308e637623b6d35f0eda354c9af8dc7020e157401b81c91bb21814678820b04623712678c33506661c9439186fd0fae047c6c0861a8edb1db4605ce0d073a0e641c78cf11c12381401c80f500a6394a3b6c55d006e0d340e481fd1a3a041c60582350ad64d6410581430e3e1c9439187410dfa1db43eb811f06d20e740c281d90732344c302861b0c321f0c16284f10d6e163c4054d139a2638e49b34c0b9a3a302c1318dfa9817041c2ae8037069a07240fe833506721814699820b1816084c10a820f1776093c128871a9a671814083871f0e4a1c8c3a086fd0eda1f5c16182c50f5604741b4861b0c320b2c18181d909e21adc0ca86470fe61c3a68ec2631aad302e19a83370672302c1258bac8433042c3058444842f07240fe83350672086410b871d0db2162c045826099a34d7c6e446a9858a1d1438e43299b16362468e9375066a0ccc6a68dad020e00d430286a90fd61bf408f818506520c9a354c559006a0cd4199861b0cd20c9c0c281a1023e366c37d85530ed636a41b483cf1a650ca66d686050ab200d4083834d1a3a33440e486a90d420ca4334861b26be1f9c3f587ed1b0a1d0437e876d05860b1408f811d06d204a418181d901221b94385819509920f3c3418d339a66365a9bbc597078502460fe8091009200129bacd4d08e636b29b7c4ad08894db61188d24a6d3004405d536780724d9a8bacd5726be098c6a94e6b9bf6098c6ec4e5f803202fa72bc2311bb9394e0ad80809c7f17fc30c4e399a2603d47294e3584fe3772709c4ad0779347e14e82b31799341e084811c9a0318f430c4cf7866a0cdc19c8ce584b64da412c41c98392347c6728d0119ee37cc9ae82631ba933de68f81c91a023394709839d1a0e4db467b4e1383924d746e482631bb9373e2ed85bc9b4314ac29a85bc9a7f45d40a44d01a6da362c6808da09a67165c8d34d2f8fae1862684c5350b81341e122934a99cb33946d08e6b04e237ca672cce51a0e342471382711bb934269b68d09071e38fa684d36d19ee0cdc19c8051045a14d46844d0f871e378267bc38f19ed342619a833904e209ac12d8dc49a0f4db46c58d01871e3642672d36d072e0e747094ce18e4e1f8266dc0290fc1072668f936d0392157c19c83370a5608b402883350a5a00441308cdb19c20e5c6c88e3f04d63732670cda11cd609ac6ea4cdb9a1e33941358cec9567001c2e141c99a3e072419b833923de170c1b68007004600ec22f847908f608946848ce119b633946808d07045e1f84084818f22f51ab60058728839f14d41e141c9839e017c69f8d1f26da0cd419b833923de170c1b680070012008c23c847b26de0894116822f0a6a09841e28d331b9e1ab40e081c9034638e471a8d2f095a2c42356c379072e31e472b84ad1cbd073e69f8d1f26da07040e481cf23de0db423d936f0932068c6448c8b161e34bc26883971cbd073e1b6805f1a7e347c9b681cf03a207043568479092a2acc8f7806901f62902697cd2f1ac6063c71c4d3f9a3e0db469f85c2a6e7144406881b8a6b3041c9ac4d3fa6da0cd419b8339000e002401d803d045a14d41308d3f26e637341348d90a6e70cd419c826126e633941348ceca6e70cd419c826126de0f146e783d7072e11ec72f4d3f9a7e34bc1cb8cdaa6e31e543924dcf9b9e09a46cb4d339a7e34646978d291a66336c68e8d21069e0804083804701261f843718724a6df1aa40e4847908f6130a9b6c33706724dae2bb805d04594da629a801104594d9e040801101714d9631e84a8a6c712241c544b98972468a9b0c4891b67014c1c54db1812616441de4d81830a36ca68fcd811b6236049af935d1a3d36ce33483269b6336c41318db2a6bf0cd419c935aa6bb0cd419c9286a6a34d44105535b813209629acc11d22f21f829abc03326ab04748bc820aa6a7182c0858442a6a318646e0c7d70e45347e6e082751a3d4d3e01d85c2a69b181430c534b866e0ce49a4c05104494d1e19686550f914d163a3875a88a714dc1c48452a6870814101829088a7114c24a53418caa19ca2dcc5990b714a560689294a67f1b84294533d8d361aac2fa533b8c4604ac24253398f7a))) (q (q (ReplayFast.packedGroup 6 0x32ac645840d1ae935f664684271ae932b62398e74991b14546638cad191a102c6bac42d1c9d17b68f485ec9adf069c2904d6d8132166409b831704bd359e1c38385000e14ac2e147d18fae1f42697cd2f1a85358e2898d5d8b2e0efa6acc5130d0213f26a9c053070d34be28a838f1a620e741c3805319bd347635d867697771af4329928094d74a4494d46098c1219541624a678a16138430b851d23ae19124bdca6714d629a21dec6cd231d093e07c8434843323fc10c8bbb049e00ec74981090c06117c0118009077a3aac1e284ab088a1e5c37f897a877b00ec749845f00460ef24bdd17f031e25ea127c0231a3a08642ad88ff08be354c5dd8603028a00ec004827504d234bc13a855b0c06063c127811f0b821bf433487eb0c3534be22f8d591a5e097c18082c50e821f9c30d86690b8211ec7804d5988f63b6a6a9c03b04de3a5a68ec03b0212042c74c4bbb80762eec74982751d3a09a42cc8e94977723fc5dd845f0076008c68e8275007609a41378ed90076166475f4d4d811e0f5c7094d1d9d560ef61de897a97772eec01d85970b463472697c47b1d8d347613a8d1384d23b2a5ddc03b0b46165c759826d1d4525ee23d8eae843300ec75a821904ea3c1a10cc03b12f63bc447f845f0012165c1e284ab17761e3c10c8edc977723fc01d8e9f0212008c37c845f1776047a4bdc03b1d3e23fc22f802312f60ef60478109031e0f5c256811f0df21de43c783bd0a4f149c2224bbb831e25ee23d8f028f2b1e543a148ff828a0db23b6c65d097d1d262cc85c08e570c6c12f438184ba14d4114424f88d6180c084818f22fe1be43c78445095612b41348eef1d96061e2d183c4828b00f401d80070abe0dac0a2818708d6093c78390fd04ea3a42127c0070012008c0c3846b17760e047ce846b0a923cc4120852d021209ac7a5825f0602093c7b24381800e061c2359159000e061c13a8380849f182c12782c4870311ac13790ce830f061c47f437f8952129436886b2830f0dfc0c3415982b2054c0ea437f8a560e041bf463f89fa05dc28345a982ee131a2bec0df085d1296254862d09410e061c084a48a53090466d438184ea09cc7cf437f9e2e15f478441458a5a152429580230012001c1a9837f028a061c1c08f171e123c640fd86030a521c7c3c785a91e1e16343e185691e1a0e2c23f8441095612b40db8f128b530f142558441072e11fc1c58f0c8afb09c4785452984821f821c0c52b070212961c483971f850e062958275072e0e247d041b789fa0c9427f41879d3a3a4c13a8e7a828b14b42a4852b0046002400381090e56180c0a281871d6639f40db87970f1e1bfc3f38eb30c0645fc30d8553030a19a42838eae836f0d4c221844508fe12ac1c583c51d523aac2b4808f0b1a0f644bd83810e35061e301810906a607ec0c38e8f036e110c222847f09560e2c1e28e831d0a15a42c684ad0a523a2c3eb86fb0c3645fc3349192836f07ec3cb86e10f1e1c9c3f387e10c3618642be85a90a51061e30181870f2e1e3c39387e703171f842c38618830f09d430181090886111423f84ab07160f147768eef011e0e0468941458c0604242a4852b1a3a34bc30181090a9214ac0a286fd0f2a45fc0c2818f072e35320a2c7eb0c06186431e81450df21e3c3b641458fd6180c30c863f0c7a062c30d866b0cd2154c084835322fe04740c281870286051425286e1036e141c80541b78e86080416181b7058912962528442836f161c19786b70e5e06dc2b58045043614a436f80c90b4e204c64141b7859e1d243a9826d0611062e301810906a636ac6d3900d1aa60b0c1628d590fd6186c30c86b70caa18f431f876d0f2e1bfc8bf811d0316061c0c781450ce6201c404874b037206dc04882ce9ab3180c0848795088611fc1c58d4a9aa7180c3a187410f2a1f9c30c863d0ed93536221844508fe12ac1c584ff20351db630181090eda110a6a5c397203d34be120820b0e3e1c94391878f0dfa1f5c6054d1d9a3a090c1208f1e9a3b180c0848d1d023a1be437d878f0e46110c3f0847f071634a61cb8f229a3b050c30181091a3a1e3c3f393650c311cae08485490a56008c003872b1e623a441208f650c16082c38f878f088611fc1c583971ef5346617984a88e57152468c903f1e0e34a486e46db8e561b6a694c2410212008c30593590416050c38f878f1a3b110c23f84a09a33346413a8eb49a3314ac0038275072e0e24810437f91fe0dfc5ddd149207a09d47cd437f821214b42a4852b00460024003837f20763c147cc8d190c0604240118009000e110c222847f09560e2c1e29111224a011c0478d1286ff180c084852d0a9214ac1a98bbb1e5a3a340fd8d190886111423f84ab07160f147bb8f8106fe127c31e858d1a5e14a268cc7970dfe1c9c08e806d0415344e0fd860302120d4c36c80050df21f9c3cb8c0b823a186422181431815129623f84a4977709d4758860302122eec22187970f1e1bfc3f3917f0c36154c0c286690a0e40da5ddc2750c0604241a9847f071640740238d1312f60dfc5dd844509560f14811808f0b1a1c6a5ddc7970f1e1bfc3f3811d0c32050c5dd4d1382120f6481183c50956128422281430f2e33c637f811c981711fc5ddc63d094923fe7ea8fa304ea3c523b6c47f093d1cfe31c93168e5b14b429583890022) (ReplayFast.packedGroup 6 0xf1c72783d31a86033e07a842e812302441e28e4e812300940488d43079a0f940674091804a144c8d88e4b079212cc73140258122389401284b31cc6128c23c8e5b078a393c28991b11c9612b41d644b388f635f21e2c6af0d3e10bc4c8842c875b144c63c8411191d00960488e25004a2b2471e8d430082050c28a81c30396144c250847b08f2398c72d8d770346063c1d68e4b095a2c6c1bc8b20875b144c1df852d269d00960488e25004a392c654847b1cc6350c0e181cb1aee068c0c7851516162c3c1e283791c7900966a18d0d004a024471284b31cea01040a181c30396144c1a8808f0a02398c1d684791cb635dc0d18603095a04240c788ab088a018c304c6e10dbd14060488e250082050c28a847b094112ce22f84a38082050c1d6c5150941024673a8cbf1b5239d42ac83690ed61f5c0488603075a1862002c0051c790eb60208e75012235dc21c835d028618f425183ad08f910ee8eb8646875b180c2ac83690ed61f5c3b786ff0a2645fc30d8189830a3602067cd891c9502460678e750ab20da43b587d70ed21d043b7804119b214247078d770c0a1bfc2ac834d0f56041c30d861903b2059430482c50586137425981290f4e1eb43a587570e324c740489288819f39d42ac83690ed61f5c3b786ff0ed21d041a6804119b20eb472d8e0f0402181421d8e631aee1eac083861903b2062416180cf09d2186a067c5150a12144c6628caf025a4cb4067879f0e2d10ee73a876b0fae1dbc37f8559087619a423b85131c1e14046bb81850f5510ee73a8e0f0777181430d43ad9cea15641b486030ed61f5c02081430a2a3402020c0411cc61ca45208e4b087638941e88e0f1aee00d4237810719e21fd2020c3bb0ede1bfc21d8e251aee00d41d6845f1a0d001628a91cd070e36fc02081fd00090eee1d6845f0e5210ec7128a411c960f446d643ad8e5210ec71285a50d5e1a7c28a85131976393c2f98cad1946329c1d68e5b08ae11540098537236a26aa1d6c729087638945208e4b07a20eb421e8da71a1a0eec3b48dad8fea36a601a8d7687771ca421d8e250aaa290472583d10b1a0d4428a877907760fdc71e91cd00a636fc8da81fd0ac61f0a6d3c43b07363892660c0450db1329e6568a411c960ed46538ca4995b10ec7128cad1aed32ee2038cba997f11cc6bb4cbb8a2613fc65d851309fe13f42648729087638945208e4b07a209cc1918d77195a31d66419223186d10ee5208e4b0e520eb42898c751cb6369c66084c9197e10ec6be8d4307b213f427f8c83064630dc13991d09afb144c0d084fe994f109c6534cbf9982369c63a8e5b1cea1ca42d28cbf08d635da65fc5131afa3202651c513194632f4357869f1c9e17cc65f4cc19b4e31d472d8e750e5216945208e4b0d4e1a7c2898e630d06118c256866d1981369e63a8e5b1cea290472587290b4a1a9c34f851308f6398c34183d5095a19b46494c7588f2144c28a8bd788ae1154356c52f0d592b2628a8d528e5331d4731872908ee39bc5648d431cea35dc63a8e631b4e38943948a411c96145472d81091b520f1c727842f01ea34345eb83910cd238f41c28d098a5634226d4cc751cc6369c71280351cea1ca422f8cf12301369e23d872898eb2b246a18e6f18ea38946d2c55f23dd31d63948a411c960d741e78e251cea117c6bb803523021dbc70786ff020e0472394cac91a8639bc28a85131b4a396c22b84551c1e35dc00580130a6e17fc2978e75236a38f41ba8e6308e2290472583ad0e5238941e7837918e90dd628992bb06ea13f427f8e250cd206142ac861b23e61eaa6d2cac91a8639bc2898e750c06369473192bb09fa13fc7128669030a15642338d77006a29440904da59cea39bc5208e4b0a2612b42318da70abe369265fc417197d369e5648d431482392c28991ef1b4b32041e78e2486eb1454289845f08e611ac7128e5b06ea002c22b4d0788ee341c72d4d9b8d02140a564cac91b4933c6678876e9b2f144c0c3c0a1030d36266b18e6e9b0319a42814d019a02129a0dbc513036d35f628984ff1cde32847128ca91c960f6465dc1a11a8532a628983c1077e00242968728994329241e88e4a991b1a2428f40cf8196033c36c4c778fe6191a5ebc45f08f611dc7128e5b006a1564084860315890f1628a8513070a0e1c29a801107892b261378df4958b0474528d1f30c3525ee4bd8a51158613a45624a5189a213745644a418a2646c42fe8d631a86375c1368e6e93570e3471e43ad991a1abc34f8a410bf60eb44d58e2518ee37d428a86af03a6294407a8d0d072238f48e683871b7e0a540088bd725da09fc6eb4a519bea350c1378da4932335d42fa43ad94a2392c1d689911c4a26ae6ba8c769323145465585131952133473183b1075e26441a883d3078e350c72780f51a1a0e44015836106be38f46be8ca0875b294472583510a2a144c1d483ad075633144d5840b1c9e31dc6ba8e2507a60f3c1b0835f06c6350c7318cbb01ea34341c88e3d1afb11dc1c383851aee39d472d80410ac60424301871a9aeb074c0e1855f269e47bc07d4c778d5e1a7c2fa4a518a260efc1e08a490a5a00242e18e24948329042178e4e9493144c8d88d631a860fac7374a418a2a31dc5288a410816292263bc5151aea10642128c769aeb1454655840f1915323664685151afa)) (q (ReplayFast.packedGroup 6 0x4482777c43b0a413ba6296852b01f6035c2ec4ee38c4a191a770c181098d3b7e15982af16e53b7635f8edb8c4a3b1e2f386471d6b1fcc3ee4eab83de3a7e21681009d33035c1474e978f761f7c2f34e9598de0a6c6024e93856a0a7c5e74e9197460ad45ba4e85871e405a73dc0d703de040273bce7720220f647904e7787d60f447924e75813202ea738c011010139be0dd81c701f539ae07a8e67807202ea731c0530711396e30281070589393e296852b1c9d395e0f780fa8587041c1614e4f851208a4008825c9c97027c12e46a986a61aa2020c46b008138f60f291fc8e630a6c3984e398d4a4bda71ac1e7245d15ee01b857a94cf1adc5334e33899e4c523d0c4150f4138ae01993589c4b10649674e21a6364c62709c1df265d384635d92c89c1f078497a4e0d885249d2408d34b102136f614e8dbc9ab70e6c6ad487d83be21f26a1c1e91a85336e2688cda9c1300cc10546df88ca1b7a1dec3350779381e19893729c0b034494b4dff82de499a153c1e7054d1476285851c812313b40484df583be4a2a3b3c6c90ecd378e28991689bb30bac1934dd7840608146e3d07f04fe41526e1c1bb038e03fa4a9c9530812253a6e0c3930732403a6dfc29b0532231a6dec299106536ee006800f23b52c862358b209b732de420c8b7e9b6b49bc12c4d9b89ee366a6d6c625059936a604c809522d9369e28f92cd0809366e2238d9782ee130a6c4c06d2625360e35586a50c22476a6c0c05b070d114e009813908a535fe2b783889497015c0ea4a3f949628fc521841518f528fe2148411147d35ee06384190801359e0f780d503a935566bf8d551ace0e5c6bd4d559afe355477083931dc535fe6c08d671afe35ea6c0cd551dbd35fe6b3839f21c135ee6ad90f49acf0e6c6b34d77871e0e6480c4d6b9ad60e3c1c691369ad7444c1cc910c9ad315ac10d4d67873a0e448854d5b873e0e548724d559aaa3bdc1c78ee89aab0e641c68eea90ff0e741c8905290fb134490347af90fa21fc2a347918f5e1e426a8c1e103ca295a6a7cc45082e318a6a6c5fb048e17441164d438556031421592df236d34be2d686b90bd5349e04c825e9a371a74352868299f707c4401933719d7144c9604cdb82ca334a66bc1e908324cd2669c1df032932260ee921e97af1b049884b238eca0d12590c03300810b0e30282c2961f1b040f292ab265926ae28a851309ce134464447d58a2a144c5878b21099a2c8a36fc10926dd1ab63c784428a4f00cc8bd820a8a4b1b0498f44a3895a149c6a64457872e33d222ac4550a2a2f5a22ac4570946115467587d5135600a412085510a2a12840a1858f19a611ac9aa445788aa33ac25186030faa26ac01482410aa2145422f858f19a6082c9aa872302861f5c68044558946145428985250b1e335c22f847308ae115435686de99af1f544d5824119b61c8c3eb80290c0a154428a861926b218f40a184a68dbf145436f4cd3820e14923eac4a319a62b243ea4cd38c0a14923eac58f1b2a128c0198dbb0a9a378c11f820b0e461f5c2918b1b1c2e18f423986188f4f0c9405e46e188d618622ffc0510aff056c0424567973a10445c445258a2a33ea08ec5690ad6158c66986e1194236ec29189ab023a163a291c15b007617fa08ec5690ad6128c66986e10afe159c2b285230a4a14542848513004e1f5466b871f0e4a1c8c3c786fd0fae04743d38cea823b04242358443023a111430c861b02561904329927a99af09041054cd38ad215ac2c78cd308e6128a669c5690ad6128c2c780350af61f522bfc51519ae4734669457b8a4614942bd857f26a134366e0820a99f7381c8e68db499d714546de91cd1c6d328628a83849357145467d91cd19d5264612291c8915714f429785c08fab145465047c7813209722efc23f048233ba2d9cd2f1a59163e4d580051a36163c6bd89911b4a35822c7c9ab1a36144c6938d7f1a1a163c0028d4f0aa207ec45589ab1a360d443e387d51322358425983c51ae635ac33683d50bbe16ca2c7c58d0b1e35a46cb8d549a4f46c46b44d0d8c0a356a3e8c6190fa21622683c5131b3533fe0e981c3020133662fa842c999317846934cc5899a3322354c10b0c161aa24c8c991071e359265fc42d1c3532ee2168e44995b042c1624ca98c4a1f22653c59904bd328e1ce838f073238cc5648cfe994315ac2b48bd79b0647346ca4a41a30e0d0a4d5c9ab148235841c78004963714540ad84a694830f145204ab388f63562520c005072635aa4d5cd65135635845208d7b0abe292628a8ab3070d290613a8d4e93573594002899195920e7467148ab8a2a15ac2b48d51239a35923fac5151acd1e9e23c8bd68e531c040a54717873a33f2370c5150ad615a436fcdb9239a385a2ffc2450a03014404244a38a2a370c8e68e42876309bc6f840918a26135c04843ad84de377a1bad1e90bd502462718c8e804b144c8d840058a2639d401280911c4a29242ac8ca11c9639bc1e783d31cc6350c0028cbf09fe13f40c286691aee00d40208e5b08aa383c2ff83748083180c528917e800b024471280251492392c1e78e631cea156402081430a2a117c23b8e5b0c0634046bb80911c4a00945248e4b079e398c1d68d0d08ee396c0848e750c0600ac22f834d0fce1fb43c7844507620e4400243ad812238940128a491c96) (ReplayFast.packedGroup 6 0x14bc35886af0d5604d467d84950932043422d48e197122dcc3588b9d0ace3e2490280f91ef20de45ca879322f629da053c0a713f214b42958f150bb10a36765907b072e4222053d01103ae098c13889f9051a485c053823f04620ab411e8c69160a238407a8ceb01324a448404ceb81e603d401c80d7014a417c29886b10d4a1abc34e8e4f10220144840813105ba00846378ceb0a4a353a470cecb1c9e3af2053c1d7051a485c05281fb0a9217145b98b8911c22e7456e81eb0d922e04273840b0a3e1edc8d580a7032e06540198e09035e057c38f8da706fa1b6290bc271014a0ad4158921716e22b4c36281df16ce139c28f87b70efe0fd41ae8560a42f0ad497b428d93f20a348084f15a52e10b478a4f63a42e336a146c52b0519065e0cb81a503310a3606b81ef0166066c18c828d24dd27e60eb935513f208c41388f4904de393c79c4d47871e3de26a2c16323c1064e0d6819293f34d7c40285c505de0b5c189832113f22e2456e8ba517462d3c5b082630a221adc944832f0c4a4caa4fcc5c526a209c41318f4904de0adc5038d471a8a393c7b18a0913f627e435f8f3905964a24995c6552655461e0b18655230d4d7e18f8804851b1a94357869d0d56414c146535989d237d48d68198a6ab439c402535185620adc4f451b3a39a46cc147534580ba35fa99ac47f094d4cbe25484a708ee125298fc2b5056e28ea98cc17922c54c5e36193158252406a988c6c32035281e50382b71745347e68f82b5056e0a7c50652f796d2105c5b852d180b208aa957c5af16cd4a2e81d928b1d6540666938099063202fa748ce91055a0ac46374ff3a0323fca932cd69097312e415e52538b6238ca80dc1e324c9291629692ae83af10b452281d724a614ac03992d11c42499c1c9838920354bd687e841d187e0a6c5ee52df88f60dba968ca4524a603b407981d700f201f4122852d0a56176429886b10d5e3e8c74c81d5013204ec17984a6a4a710c4929424f8d621abc7d1824f0099444e04b9112a4a7291492981d6a4f729641598c6ea4a70914296852b24f60bdc92985231c420e4c1cc901b00a6020401d92cfa3e6405a964c03b0101148e73880392226148a93dc5e11a3e49ec71092670726398c80d527b9f46056c291ce710d621abc01c87b325a1075e52281d70a4649ea960d0171e5e0f4c81252bb853e0ac42c18b429d0b406c710838f1d0a47ce1398f208a4703c407c852d0a56148c2ec501f83ca38ca80dcf2304e6407a291c5610076148c80d4edfa3e60adc14f82b113ed201676f8805056a0adc4fe41d78a5a291493d81d725364abe29585d8a53746ec94bc0390bfd437601c90208bff035c1a390dd2035075e93d8a452022035c0eb80f3007217fc80d41d7a022035c2f080ff24ce075c94b929aa4f7490c5225253a466494c9338099062a4b72933d02d04e63c9a8cfc2b5053e467a8ebcc6f182a31a43128fa0a023475c15a829f05622cd2522ca45048e49ec29590230a5a499c80887c704e638846948088a4f714ac93d8246a5570b64116527ba0460a2477c519383020c42522c52d0a561764522927b25f6464c8ebd1d716e60a6c5a0527580ba08a28c9c6b10d5e035c93a8fa323264aac15692af03aa054c554806d1d433a8411c8eb0a55f0ab40f880f7155201b404452ab880e2dcc7928b9ca32749d474c80fd231e02642b0803d23254a6e2b391b4a52f0ab4948cc49082231a2829c05920a54a2e1ce9016a50300f405f527b885a178293ac52b1c9e499e8118ef99df240441338ff1072e3fa2522c43314893fce7f982651e5d494e816923304e6349c7934f6581b23d92873c31f01793be675982671d45291677c82eb1489406613982671e39291677c83470bc247cc80c8a45055e10545c450198a563ab48159233072e393c87390189fab1b0c0f18fd4a46740b41338fea9df3178477c4a4da4662916526840914893be676f82d905e23be2919c2b3082a3122917c62514cd3e8e0e38fa3051d47f63cd8f30a3e747cc5028299143147ce14e82af168147a602d8491071543f6634829b17fd347e68f8a3905362862873d0e721f93be677c8a551472278c8bd8a4c9df30acc6348aa9182a07a421480691c1e3be43838c4904e604f492951d7855a0a645e651b5973a3c345b94edf9dbe201450250fd8d621abc1c591b3002243f2873c6b10d5e12446bf801101b6439a8cfc5af1785464e21680bf01f9463e06b8eaaa30f1894094917ca2f7078c2088f0ca2eb014402782d4a2d31b040f28520a293102c7cd4e85a0763a1480f5113833602da886c12924e53c56296852b1e2943f602d90e7a4de461414750e1800e408280dc6b10d5e3a648708085029e075404f901aa1c31ac435780112036013286ec6a50d5e1a74408805105c2021280dd01b1d31414e168822a8bc3414c2f185e0a0a740ec2f2902ca07b11ec938502380ba0e22810c097033602fa80dc30b24dd404681d8d4b1d6517862f0902a9ce30024738500d83e23a7a805c13f094d3f5698e934506813f0e25384a908f21cfa7d1c30b013e49ba7d0c6c11ddd31de1a08c770ebd3e6e0f18f0c9f0307ac7774f7b83be3bba7b2c099051d3cc61bc84849e4b07ac7864f19839a03ea78ad1a90bb13c4e1cb839d21cd3c3e8f5919f0ecd3c3636492330ecd3c0e26c8ef18752)))) (q (q (q (ReplayFast.packedGroup 6 0x1b048fe87bb027a2f0c05680e700be091c16c820d0e9e2ea227cc4f92481293e5278a46a6ff28442058a16a6fb0bac30f4d3f9a7e19129bdc625268d49ee21785f6a4f30c541918a7f261a2a4a90bc5b109e21c560cb87150ced47f63608520a35b47fc28d461f80ea174c30f89f7a35a27dc1568299141927de8d689f7053627f28d6c2af05660a7459a461f80ea174c18f83210c3d463e83f839d20e145c609f82d4a10717bc7564fef86ee4cba30fc61f055e0a644ea8a0f142e27ac50e84e50b62079435d80af10160c4c505461f9fde420c30f8a02a1070a7459f861f8626187a82bc4770a0d27ee1898b328c3f415c4e98a0113fe27ec30f907788164c3282bc29d03d236e4599930d166d3fbe5a2829d141136e62128db884ff420c13f90569c7b076435b84e925723472310c6211739308627380ab1f092a3e547829914ed2e56158829f14d92e2615882b713a5281e8d6937492d3109c29147dd82521c143f987dd0295259e0f286c10a421ee43f982af144e4c3c3eec2431dc51a1e02f82468c430abc52a461f83ca0784501445b8562281a1dad1ad240d0ece5d182af14b10bf613782651fdd049e1328f2080eb01d40938321026d0ba62139216824f0ecc295918f184240447318127100a035c17e85330b8a0ab45c48b9d0ace29dc0f586c903e2116c5ca83790a421ee43da879f0f0a496c2028b4f03623cc431182e91d210ece8c7812705fa056c554412798420bf409382ad171245ec5ce4127a31e0bf4624805f18d210440938c5b02564c4c93987010d0e47f2093c2fd1842312463480750a92157c8c788050a56398c093805f05ba30540949170824f2dcc2e28e910b0e25a44b3814300be31a40f284110d823bbc83b93010a4238f48eb87dd0c3e188462d81b1024a049c3da80350e7e1e142548403088e318c1d983b50e3530964f182b315513086179918f18420bf46128074a22349e42024c258a56398c02f855f184a49ec21a9153231a09bc88882b31e4a2952888d15318d2312451c86c1018e16fa612c07d15522b1c03e81d7157d3086179911105fa463c02f82d91842332c9738c2502523ba2610cc21262e308a610cf9b08224c5c6105379883a2f728c6cd77205544461799110a2e307940a587050f72125c6288c3f09be107428d511185fa31a48c7805f18de3124208930f05b2305283bc12b26ca41d68c6814a9d2f13a478742fd856a0bf48c7807505622da474b815b14e11d6620986bf0b06179c3ac83a49d2f104c158805f1d2e3a445b886c524e604a416e8b469d2f0ac42d285c50b062dc420b81e51d2d1f7687a901501ea09bc7b742fda31e017c03a85a5056a0adc3ee8a370d8a28c420b9075263e0b9c17e8a1f221a276a83ac2b7056a28dc51885c520ea056c4ed5075882e079490b47dd856a1f7476ec42722e11f7603a87dd056a0bcc2d285c518d6160c16c8edc8fbb463c03a82f30d8a01f415a85a50b8a41d455585830bce1f743f986470c4a0b6454a50758d8a0ad402f85a520ea49cc09482d9222140666bb826320ee0e3c8384f399e7240626bbcd7720254d9609584849def139c9ba4ead9dee090c11f8eaca61704a46d6518fa61629149b2880500ea157c295918f085a03f46aa8f65017e001c1c4537583be487a9b9c5a5015e139c1f983a707522dbc9b9815d19a54dce34084c49def40ac11e8ef6a6cb4d149b28074a6df289c1598c14a6db139c64d52218d9248843b353678d821d3a54cca99182912161bc862309094d962af92f695332a647cd8c228e9f07943a7535f8d8a14829aac6c50a313b1e35f8ec68dbb0eac36e4d45822e3512291c6bf0a454d466bf8d54a61701d49858a449a8f160c6a3530b8abe091c10f8d7f25ef10b46aa500f873a0e5c80752979d5a404c1ce902a9e730a7c15a8f3920ea2f2a90bc5831d2d47661758f799ef2406614f82b515013de6554829b151d33ee7d181d483af104479240a7806e0da203ac52b148a14cc0eb80a700ea09c4131826f23b2398c80c8f991ef20e4c67d5019848a3a6403c852d2031476612382890a563b2c8448397204641ea76ecc6b1dba304a8b8c413188d44462c18c16a0eb07942e284271d2d3ce615a829f0b062f3a74bc6c51d2e148278ac4eb0ced3ba636492728bb31b142139272849f4c2c254407583ae029c03a852d0a5617641388f4904de0a24296852b0bb238841238e631ef20e4c4fc8f890076093c7294edb9cfe3d041cb8f469c9f11e41b74d478d7e45c23f1c03704151d663ac87e2949b422483a838f20f527e67cc8d471ee123867cc8e8f072e3de203ad0e700e9148e2c18eda82ab3c148808391222101d60eb80a702aa148c68f827104c6454c03a452384c609c42188d1f149a27e20aacd1f03ae098c13880a7056a0adc51884131c9e01d629886b10d5e148c03a8155029e23840ea843105164202727ca31082610c44fcd0810512091a470c039012e476496e45bf83d2148425cc5bf01cd029e0eb89f9014e238478a826f04e23d247278f39046207d477492051ef2012c2b6833b01be14b425c827d0626096a25cc4b904353c561778e2125f64aea6a7c747059d238605389f903ae09c47a4826f2022393c1458fa31e7208c46a788e119d5353e137827104620ad45b48b67081a33ee2168f8899d710b407e445b8a62) (ReplayFast.packedGroup 6 0x2d9c068840b09ca369c1bb8d5500be0b747868129168d0af60658aa300ea174c29586a5057a0d3c11785f70b4a157c1b1829b187a31ac4b18c470d6e4904204805f1cc635ac30b8c4f0756193c40486012682076461583191605193e20485c50f1a1e0c48492608c0331ac06886b70d4a1714969934118c230ac0c082d9182604a4888814b18b21c042238785098e0e9c94a43ab89b213c46308b031b36129a1b1c52b17963004920805f26220b640948bae869f0d3c14c9396869f2f2c1568b3e857b032c551861f00ea15242e286bb03ca193c11785f70b4a0af414d872109ca481c3da87b70f0a1dfc3f4841d069e25bc62580d11b4e4a541bb837b07562ee46b583630c0219ca1a7c07501962a8c30f864f0bee0af414d87210a56157c1a7924100be4c3c16c8c0e869f1aec27281e5240e1ed43c287b70efe08bc2e280d11b4e4a541bb834f0ead1c8615e829b0bee157c2958c3518824904208805f261e0b6460642bd81be174c9cd84e50bee157c2d2822f03ca1aec2ed85490a56481c3db87c10efe1d943fe8bc5057a102c39e92410e42398c5dc826f041600dc1fa464f83ca1aec03a85d30b8a41ec327829905362da446480d116ce139420592071b4e1ed43db83770f0a1dfc484d2950eaf0eac34bc37b0b6215242fb8bb91ad6184c1b1464f83ca094635d85d3046e139490387c10eca1ff459a8213178908de5e182ad166d032e17780ca8427102c84140cb80ea171432780cb05320bac0a3c331170e2e7c28886b7063e0b5c1898adb169a461c5af4115a032371a065c5d30a9217146008be712121adc288831f05ae0bac1898aed175e2cfc5de81d902c60cbc09486250caa4d1c3e587cd0d2e1c043a581b90eae4c746d680cb251208dc16082bf04a2051c08a82128c9f01d455189fb16ae0bac27285b10532079435d85490b8a2d64068840b1b4e492428f8377069e193c32887b70efe0dec1b18bb98bee157c8c6436383f609bc3e183f50e3e0d8c1054b5983ca1aec5ac8bb7a5724d025acc31316b12d5e14c82eb06621aec5bc80d1063e0b5c1898ad516923f845ab4bab820203546a649fb80ea2a8c5d582eb09ca1aec0f285d3176e102c4fd4bb78b620c7c1898aeb177202bc40549fb8ba64924841865513f52eae03a85d30b8a079435d850b17be0b5c175831317562cdc5db832f26fd2a8e03a85d31fde3b2c7818fc305e62a8a7e1ca8d05362a9a551cf031d9601d42f784070d4a171435d8fc305362a8454f84e50a321ed43c28e05252a498455283a706f24e845514fc39e063b2c03a84070ba63c945404f039fde0bcc76580750ba64e7c7818c6b05363002781d39f1d963fbc03a85ef0a5a14ac35286ab1f860a6c61e8c470b62408c25384a90ac211e423d8495038a130c1df8f0318c13f0e35b939f1d963fbc03a85ef0ba614ac5e58bdb17ce078c2d883410ebe1d743cf87e926ca3c545fb8bef204615847e1847920562ebc123812900be4c429d0c4a9088e158423d84bea73f01d420386bb03ca4e7c272851f0f6e1dfc2d885ef095215841ae847b07ea09bc81c539f83ca1aec7658fef00ea17bc20385d30a5617149cd829b188230d429080d10f721ed43cf878526ca101461c8377095215847e18479181a40ac9cec687261d4e6e5e19399a2f62f4a99cc3a90ca64b4c99c88089fdf01d42e98fef1d964e4e9c982ad05322a029c9ca6d053629c27f7c0750bde101c2e98fef05de4e4c156829900da2f2c16e8f0d02522ea29c9d393167e4e5e14d8b70a727171435d81e50a421edc3bf82dd27260a6c5b48b67168e03442d884e50252369c786839707220fd40528e20a2230de43139110a72b11dc2634fef80ea17bc20385d31d963fbc83dd07b055a0a645e7507b96860a6c5ba4fef8b8a1aac35b907b0b0e0ab414c806d17962f145e1930103ca16c427281b10246369c7f79142a0f71adc17f939305362da45b88b6701a2079427292071b4e1ed41bb87851c0a2dbc1bc907b16d94e4e59a8b3922f62cfa765c61f00ea17bc2e9852d0626158412d8f49007a3b2c1b7507ba0aa12a2765c1f500ea17bc2e9852d0a561ac435783130ac2096c1b58f49204203d407781d523d23be41318271211241ec1cb8ecaa10717dc2e9852b1fba492c84153918f8e097404e80faa71f21fc828538d82523c3275dc23f04623aea786c6bb24e535ae6b58f0ca047408c7318246a71711e424a502b8d56408c116805909293f767ee902aa0ab111c39f502ba05608c482a5201a49648029bfc62526fb19543ee87caa30f03440ec91869fbb08fc11c8fdc9fc313a40b18129102508f61218237047a3f82765c0891d661f1c1318ecaa483355481182469e2b1adc30b8f14a42f02bc08b92169fe71fa49694f499e923fca87cc75f06813c362af85ef21f1187e9be80750ba649049c280750ba64df4920938103ca187c14d8a0f26fe3c3230fc07526fa490451793870c3e49ea68ec4df0b62185c68e461fa6fa01d451885d3141a03442e2938103ca187c1798a3b23fa1ed43c2840506ee1edc3bf852d0b4a157c2db85ef147a13948c68d5504c609bc73883f504ba0e3c83f538983ca299c30b868d1c214e1e518840b145d4e1651b93838536285a9c0c9d50536276a920d37d00ea187c2e982b3053a2a045e58bc503c2031c20c82f3179e)) (q (ReplayFast.packedGroup 6 0x189e01c80848907189c09686a50d561e7c2414bb983ca045c8ff91d4975340741c89014957711242544799840a080c74c448389061e1e21c86108f0712fc0bf83c28eaf188c32347218ba6175406585bc8d2f1c845e8461f8eae0a643c18b6884ff1a5c14c829b16d5084e13f92328197084c17880ca85cf3b9c883839d21bd084e03a82e70426174c1a74475a70a0a745e542e785ce084c06580750ba611d411782f520f511d606582f100ea174c065847505360b9c17a8b4288eb032c17880cb04260b9c17a8b74822b1aec08a42e780ea174c23a861f05360b9a30fc475042601d42e9861f053210445e2461f80ea032c1098475080e174c5dc829d0f0e4e1a23ac6c1042601d42e986a50d3a11d415682991786187c3cc8bd10d060c6c19284c9176a2b9c48485188f3301d423a85d305320ab410980cb0b0e2f0c36084e50a321ee43f98ee305b62ea230fc22f0bde420a23acf2501960bc403a85d30196084c5dc86c116ce11d432885b715760c6c192851916aa2424569447596d21b042e286ab0c3e14643dc87b50f321e14930837706f22db409a8495093210e45b5861708e92ee61788b34975705dc0d14b578caa185c338478795821e1c2fb4ac188222da255dc4c91a3511d61af84748f0f01f42e9869d0bde0b941d5461f89ca2d9a173c411083a2f4a109c2ed019504562728518819701d42e986a50d3a084c08a80cb0c3e1a0c26484f509f60b9c7e1864f12de0a6c5508a9f14c62a9470281df0f0d25be5408a8314c22a2c36481eb015e3d8a385c1df1755187e03a82130ba60b9c68c939285cf0c84065c0750426032c2e98a9305360a6455682eb14f5045610980cb0c3e01d42e9852d0a561a742af85b70bde2aec5498ac105360a645568a7b03ea0b7c97583ab1cc609142048114842701d4352869d04260b9c2db85f7080e1c2c14d8b570d06132427a84fb12de30f46238c61160638140ec8787815e0594959878692df13240f2851b03ca142c27d84f509921ed43db878523562ee461c8e0512de2bf261ccb01015e4dd418d8c2897731e1419885c50d5630d461d8afb01a249840b2837706f21b9461c8123092e4a8a385c07505ce16dc2fb84070426174c352869d16ae1a0c26484f509f62ee40f18f0f17ce2f6c5fc8aed015e05940ca870b0f4637fc607c31b17792ee65e18bcb17922b9c0f28bab9756146a5abcd1916ad2eae3db80af2356336a5acc09d04b92d5e03a8b570532084c14d8b690ba60b9c2db834f16ce10440f2829905361a9434e8bab16d61a0c26484f50a362d645b74bab8822079414c829b09be146c3da87b70f0a46ac702929516de0e9c27c8ad3022e02bc0cb4b5fa3fa2d669668e0496af01d42e9821305ce0d3c0f285b70d4a1a742fb840716ae1a0c2648f0f0a362cd43dc806d0e0a4c4c09482dd17512d5e03a85d304260b9c2db85f7046e101c1a781e50d4a1a7483d91fd0f6e46ac254868309ea13ec7cd8bc915ce25be0578cda85cf084c06580750ba6194417985c50426032c03a85d30ca20b9c2fb840712de0a6c6268c6d03ca31cc8fe87b50f0a49841bb8c431c0a319c3dc879f26ca317c29584a916ae111c02f873f2056091a4b7c0750ba617dc2038c031f362f42173c0750196084c2af85ef05cd1cf67318601a0324634131907e85cf01d42e986510a5a14ac2e2896f053631346218c6d01a21024920873d00be398c1af8c5516ae31cc17384971832180462f4b5783ca10248fe930f0f721ed460c879f0f0a4d947028c5f20aa319a4b7cbd117da075c60146518ca20a6c14c8b768ca32f441568b44842725bc30f81f5019601d42e9852d0a5617147658b5905f20b8c2fb92010abe16dc5ab8b5f21062e845a9873d042604a45d58b91092e19425d5c1e509be11cc8d64b598642032c5ac8b97196a102464c4b97883a104463f4b599d9601d42fb896f01960a645ac82eb17412d6629680750ba6032c4b78ecb0952157c39e82990b8a2d6417581e5174e2e348fe87b90f6a1e7c3c293651c0a49845cb8b9b06ee0e44223930f0e7e2d4a5afc2991742102c5c64b5985d62d5a328c299172e2e343288b5296af0a645c24aaf849602bc9714aa39bfe4a747024a75898e071424a427f84e209fa4b7c0cb00ea3b2c2e985f70b6e2fb45f08c0308160bac4b749fb825236224b7c5f70b6e174c8418b4492c7079409491ac92131edc05791ab26e921ce068878d825a444239ed01304c609bc39e90708f0710245b34757978a102411b473d8f8e3daa390cbcf0c2e2f1a34bcbc7055a2cea328c0d10c0304a4888427fa102098c8164213a05e09fc13787c71f15032e03a85d30196084c9c98fc30c9e0bcc300464f8c9e0a6c550840b153d193e542840b1505180655180750ba6032c10993930bee157c2d28fc30d7608bc29585c50c020a6c4398aa1153e2aac92084e51cc6146432787b50f6e20243c2877f0ce6498432886968c0301d406582130ba63f0c54081d71509084e1758212857b10742088aae8427032c03a85d30426094653a82991519084e35d807501962a8c2fb85a504260a6453984e5063e0c4c9838a5f14de077c40542138ba629b454182131509032e551807501960af41798250875703f46a68bab06c7001c00881ef017d09462fb855f0ba617141a786bb03ca094414c829b16d2) (ReplayFast.packedGroup 6 0x230c5ae91db11e311346c148138d82142c1988ba5169e2d84312932b25fd200626881651025149627486c10a4a09cc9694621864218823eec909240d1e0e27392188e432f543c1872106b60d6425f89048f07173c3528bd9234211343c1474f878612fa390c8f723b518860a685c50c420c7c18982d705d62b8c5798aed159a2b9419786250d6e142c0f2937c8c430b7c0a680cb0b8a1c8416b831305d61d3c483890b18062f9c5d78bbd23b6360c35b8511065e1894310865508722fbc3e58d4d0f3e4cb45fb474f83b21b04388874f176624544898bf3168a476c6c187dd089a1ee443e8bfc8e9f1b040ec85c509d2481c3dc87b50f3e1e8c3a788010f8a22e43ee88ea90031b0428588f126f623b23e2d1db1b06353421c844d265a1f145fa474f96761f745d6472183b22ffc60386c109d2481c16b82eb0f722ec43ee8b40876b13a41da8e128e231b046c442df829a0b7c8cf8f3885bf0c840a6829f05620b7c5a182eb1d25179e2ce825a85bf053414f82b505be2f442d68f3885bf0a7c15882df05d62cfa16fc2eb053e0ac45a282df063e2b3216fc2d71dce2cc20a6c5d3029a179c56385e705be053415a8aa68327045c27681928bcf179c16f814d0ba6032c6658c6903c61b0c25490f90f3e174c4e089c3238632c466593651a9a331a2f3c5e7056a0b7c0a68c470e4212a47818d1b1606132427a81d918c230f40b283a90b5e103405781950e220fca2f3c2b505be0534065874f0bce1e642e98e9f0baa1a944b28c4718da470c2d684a9187a10345878c6107520efc21691188e9f0ad415882df029a032c2f387990e9e1a943558c6b160625945b88c4718da1afc8e185110b5a0b6460988010ca6275a400c625065e1a942e286ab0f92200433984dd13af317c630474f856a0b7c0a68c6b160631b462786bf0c2e485c61e45e7856e0ad416f814d146d0b7e97d82df029a174c2f38ac685bf174c0a682df0e9e332a4b4ce850fb309bc4fc474fa5f60adc16f814d14ad0b7e18f87d9029a4bec19082de8c431adc3a742df8ba617143108b2b1962333452a82df03b2144435b80c718460cbc3128129062630e4619496784e209bc78b47d9a5f6179a3a7c1d9022e185c69f45e7829a0adc15882eb140505362e9814d0e9e179c56582b51555179e3a7814d0ba6179c55f81d71551179e3a7814d05620ad42138a7105b22a543128583056a1b0428585c512ce298c18c832515362ab42d693470fb2179a4b3c2b50b8a077c17485af153d1d3e97d814d0ba61d3c56582b713c91d3e2e9814d0e9e278c15782eb14ed1d3e36085d322a605342e282b717120b7c2c189d70c4a25a477785ad03be46b20a6c5d3029a1d3c65b896722f631ba3a7c5d3029a032c15a874f12ce25b48c3931f163a470a55dcabb09292c762e992e703ca1b1429087b90f3e312c16c8c1724b6317409480d724e6017c7558b07177235346294967829a0bac3a7c5d307664bec748414d8ba6259c6088b1d029a08bc624874f18b3104420e8c7c8e9f174c13e80df0e9d312616c814da4022c7460881e50ba62a648da814d19712a662b38411055a31220a6c0cb12ce1e642e98b1d1196470c608920101ae079435591b5029a45d40f78085007203fa3a7ca9903ca47f43dc87f30d824c3c3a78ee300c631649324cb980be3e6c3c3d30f1829053636087871f362dcc62d8b0500da35340a68c50963b30444b380d70d8207942e985d50d621abc0fa9201235246ec02f80390bfe49341228e991f463d9412f81d526460c5c0918b1d26261c143dc920709d2104465c4c118196259c3cc92332536079421391fd0f721fcc15a86c121060b642c18ee3182212a2841c2b50d82470c2c191111dc6420c48d529b83ca0ad415885c5255e0ba2919c96701ae07d491992012352109c926c6b10d5e017c12293011f464932919c96724024a6c8d452018ba610b24b3c1e50ba6454c21a91fd0f721c144b3880524020b649b78e0f1e4a28e2900c5c505d2169413885e092cf0bac2e981e522a647f490087b90e0a0b5c4b38a051c1e2d3a900c1e505d60adc15885c505d216b41908a08a36b3ab48da51ffa49231028f0c1df0a3e1ee43db874b23560b3c0d68cd29b132ee40d691e098231e1c6a68c10961f13dc6c447878d4a1aac3c38b0ea3c3045c8f051ad93ce0c8c4e8518792e20ad44e551118d820ad44aa887512b6105c0f2843ba3fa188c21d48cb919625ac15688e291970ac415a88ca88b7081410192da8767116c1d950838d5604fc883873f06ae420a883c6ab06b6420e8e1820305a9420620883790a424b34930507f802a0e22838c0fd20ab47bc6aa478d81a210443c6502f83d2106429047a58a2237fc32b87a4832707640c98340a03b045c0f184ef0ffa064e3af87630e0a1c4c0c94d3f8252189469f5013881638127f7c5c10bed3f860e681009ec7073407f46a984021aa23e7c6b10d5e03ec05a819b01661f3a781c6a50d3a13ec3414ee783ca189435f84e9240e1ee43f98ecb8b06191a74fc5930b75384632a8e10901b16743e34193832605223d2c7a51019371e0ae84c69b5b164c2de4da78d6e185c3224d97801e007405f4d89889a365a6b5c12d1e61353635286ab0892184266dc5831dc5317e226861098b3078c3e08765068131560f8807d1d3d30e632a816322f9))) (q (q (ReplayFast.packedGroup 6 0x3f473186ab23b6114c55d8173037a03fa478c5cf0636096a1d5c2d907551c4634082128c430c840a3c1930536032c352814709521c44310897512e6313458491db161e31b46338c4303ca2e5c5af46218e2212a40a3819305360a64198814d0196188418c88f1080e27543e7834f16aa25745b347cf8bde053418c85e701ce07bc7a480f501de129c12382030f9d275e4b2841d12a127564b2893512a225760f2930c91f717440a6824708ee129c16c902a91e3173c0658fee907335fc997474fa3de11f239ac4771b05188635b8afd113a227c8ed8b0303ca188439a87b5082247f239ac89f113a476c57e85110b8a1f2432988f1160118863118d4d15fd113697f8163141a1d541399214828f07640c285cf03260a6c06586a5028e1704254862118da25844b28c3d0d6e13c48ed80af0b62202c6158735089a060426385fd06211cd661e8c470a0631841df8ef08c4312a406581930536051c310897512e6313462191db0816139c38588f118cd188636084a90196064c14d814703b2276427492070f6e1fa429286a50c421d3c8ed81d90d8213a490387b90f3e360c6a687348e9f0d6c1ac895f1dc224d239ac439089a4cb462b4621840a25748c9893283270b7c0a681930c422bbc5ee8735064643f41918bcd22922fa239ac14d03260b7c5ee862115de3014603831f179a078c3fe87630f7a43f4390c6b709ca481a310c2df029a064c3108c0717ba0c845e690fd0e2b139c787462185be05340c98c050c422ffc74b8bcc8327064c19087150326053441c8715029a30240658bdf0b6202bc60081d913a91c563888193829a1c540c98bcf18022f7c390832515e11c865f5840b0d92078c27380af0a3e1edc8d58c8906362f020c9c715029a064c390832515d91c86390819301961cd43a786a51e1e452426688fb15d623f45f28b0f23b51d3e0eb8bd28e6b1c8439a8f0f2292137c5f14735a7321c860c9832515cd064e06581d90e6a1b0c1a087630e261c840c989071216476c2e786a517b602bc3a78c89181d1d3e5ed84c909b62fe4226916f0e9d064e3618bdb03262fba390c6c303b20d043b187bd01961a946c48f0f10fa132427387208e6b2f0c5e580af178a076420584e723fa1edc8d5831b26ea2ed238ac14d01961c5460489d715e22f7c39a8c01179e078c924865506322f024ebcc09179e078c5ef85b1015e30044eac911121e476c5f5840b1c664d645fd811711e22fc23e2c1bd1ec51c560a6871513aa300a38ac0cb0e2a053435b87c51796078c3fe875d0fd2275c3528bdb15da241c48585b123b62c3c5fc84d925a5275e0a68bdb17de16c478a47c58e2a05343e289d71e1e13949cd49d783ca032c35288f311ea2f145e18ae723b6102c2d88b0f1c662f223e2c7c527123c3c2728bd48f8b1a5c5e38ae71c220c645da4715829a1c540ec80cb1796241c601890b0ffa1d7c3b1879f0eee40745f78bdb09e21f1238ac14d0e2a27565f08bed22922f4238ac6c103b2032c35284e9240e1edc3e0877f0fd21d9429287fd179223cc47a8bc51786476c20585b1015e0fcc38a83b5074e11346e340e7829a039c41b832113aa039c14e814d106e279c18f89d113c2039c4ea829d13ca053441b89d713b9276627492ff141a1d54139871326e9275e27486b70b62283418989d893ab05340738a8d13aa20dc19081e9150a106454989d714c249e454149d7950a106405484e91bea1edc8d59375062629fa41bd381053a0acc54040e793ae053441b871101ce0a744fc8a5c941b4bfc503d165268127e652b86bb1aa2291c52784e50b62147c3db87e913f227d418a9341145927e652385b114ae139435d8d51015e202c1898a2c81cf05344eb88370e22286c0a68c01029a302435d8beb083207849628bdf09ca02b428f87bb027a01a40734839863e2bc241bc909106e0a7414d8a3701960a7414d88411a3e210c8ed85cf0d4a079451e8a31145e17049c385b123fa1ed43db87850fd2381494a8a35074e20e44f78b0f1e2a28ca41cca2f0b62139435b8185015e0ed405e8f1502ba3e5c9ca8a32906f347c48480cb0d4a27e441c8a0d106e28748ed8a171d2e4e2478789eb1426133c5878a1493f30acc4fc8bca8e2b2f4434b8bc7022e13bc38a49f9921217141598bc517a21adc81787b70fd246ac71281e1074e347c1598bc517a21adc2e780cb0d4a2f0c2e084e50b6202b41d48bc913f22b9c18c9341176927e65e185b1030a065405e8f1502ba3e5c9ca8bc693af053435285c5064224244eb89f905662f1423a86c1205e38943db91ab06362ed45e183a7015a0ea45e484f91dee2b9a4fcc9d7029a0c845088a0d270a452450749d7829a0c84484829d0536275c51b49e380220e224ebc29b053a0c6c51489d7064a27ba4ebc1e5145e4e1c27380af140e47f2484c90914360acc5e74909853a0a6c51d47118642051e31082990b8a1c44175814717411c46310829906620b7c06585c50a1607943608711063e230c18982d705d62b3c570888d111e2b44312922f23b619543e58ad71a9a120c56c48c3863e0bac56e4813a3061482400c40b24911c4636081e50c420a6419882df0196171416b82eb06261c4440988c311d2239c5c68b531722476c6c180d1025211344008b9a91871b0414c84e9240e1ed43db87510fd24bfc2928b5b1182) (ReplayFast.packedGroup 6 0x43c3ff83ed07d243c23c1c0ab0f05281e503928894231b0c5084a5f987a13c463647a589a61e9252ec1e923f9293e0f5852090eb1fa4337466b8d621abc43a91f9045912e625c851e88771b0421d46438f9219ac3214a4d8c4a230a519c039010128b63618f8094371b042088f7a8b7f1b0403484291c1a06c42df41978e26065a50ac6051959114e2298411083a25e2509c6a50d5629d215ec2bd157a102455b4a118d6e31b2506cc3f262e307a500c4e9176d27e60be931893cf091416a49d5a4e64c44634496f92de27524f2c6c3068127565968cce92df2cb464f8b2d198925762b7838a91f71b043618c6891871b0c63b487580b205323e7c4e7099a2c9a3c4c1eb0f111f2e6348fd518451e260ef81e514c5145e20e84270a2e2c5464d8ab91b12321239ecc6903ca2aa2390c56f07091c460de8f188c3f187c253464f837a3f8230fc6ab092a2aec1ad91da8bff2a9c0ec8b028a4b15c412345239dba4a42241c1df26b1114e4c284091331053635886a50d5e1a740a6444d8b360f0a1d5d0ff228a0e3c88742518a0611f20ccc379080a1e243c2879f0f6a35bc79840978d621abc04ac097012a07520a3cdb904a1045e0738117028e06642e982ed10090a2e35886af05120a2c67d43a18d621abc2f38b5923090376003800901b909462088a0080af015c1c44199822e039c0a382ed13ed051e073815b01ce06642e981468333039c08b819906760d3c19d901103e2173c9c885d1053608dc1288385093209fc26f8f0e8333045c0cc85db0562039c1d580770742035c3cc85ff1d22232c5b48b710b0611342d28271263603d42f0444d80be07c435885c505d21d640ef8b6d15a605c43c943ab8332176c07381470743045c2ed82b1053e039c2e292bb20222d0c59f842705c22cc4291826704e24c6c4068ff085bf167412e41998332056c0734199822e066407382ed20222dcc7488c6901ae161c54c8eab05b62c140ef91d6851b3be413182710519066608b80e70ba60bb40cc907a84a3032c83885ef04a106662e881f103320e140ad82de86e7027c0ea42df8b9e174c06590710bde4e44128c19323de3d220ccc5d30c3e17440f880cb026a12640cc8251020241c406a838884a3173c2e885d30bde094411b829916cd0946065836d04fe187c1a786c10b8a0d7c26f85190f721ed43db87730f0a1fa468e865104a20ddc9a283a305be08f45b4425181961aac24a819304a20d6c102854685bf49841d183a104862cd2128c6ab092a064c228825b1a360c7427f4199819612642e785d10ba607c4731837303324bac30041998b9e174c0f886b10bde03d40788f491c961e4a0c9cef904c609c4526414da38e08b20a3c0d72019045e17880e7829a045c0738147172a2a3a0a3c14d022e4764073c14d022e039c0cc825103261b049c9831f06260c8416b8147152629845438a7d03be48ba0c9d39306260c8416b9393063e032c360814710d221ac8ed8d4d03250666548829914f1064e28580cb0b8a1b040a3886910d62a4c5448a7f14fa476c311832d0caa120c3e541478532297c53789d914f5039e25482eb022e05347e1864f0326051c18c80e7064a0662073c14701ce05dc27b92c30f9d06660cc829b03d62a4c5419253151506665568a9f154a2a6c2728115256237fa0a3c0e70bde0bac08b814d1f86051c32786c10326066468d84c909ea14644b787b505361e1454f8e05154906661758117029a3f0c0cc84a681cf12a42e780cb01ce17dc19285c081cf0bac08b814d1f86032c073864f0ba21a74253819911e20eac9a7873c833306645498a611d2e2a020ccc0cb053621d4438871083272a1414d8aa0828f2a4414d8aaa822f053416f81930532051c08b90111746230c189832103b22d845d286b7089a13c45c04117822e0c9408b814703260a6c16f82eb18de31c435b8319185a31a40f28c3f09ca16c439091a52681045e0a3819305360b7c1758c6f01962c14634811718a20664638831b185a092c6d68c3f1a3602bc27a92e318c50e9e0dd92b683330a6c634811718a21b040ec86a509d227649038c2d0f721edc3cf877f0fd2149463181810332131c1d38c3f015e16c494883f2833310e4223932d18b5045e08b8c710636351461641178d8247543db91ab09c6045c0ec86171c7a09cc0cc414788a6051c0c9829b063e0c64617832518e6195463592e903ca47fa229c14703260534229814703260a6c1758b0703b223ec18d92e918d6310461780af09ce49b247dc19305360bac0a38c73019625b44b891db18962c1c2548c6b053607642e286bb2102353462e46218b9e1702229c29920f62b7c5c583210626076416b8ba716c62d4497f81630252381c3aa4147828e0c940a384a90c42064c14d8299029a1a9434e8453080e17bc34184c909ea23ec569834f16ce1c2c5b748fb828e12a4229869d0bde1a94341814d11e217bc0738f4901ea23ea229c1470c42064c14d8299029a1a942298ad316d20d3c0ec8ac123fa17dc3db8b6723561dfc9b9495392a610742088c3492a7311c2048c3c88a7039c0a384a90c42064c0a684a711e2114c34e83ab1b2e032c01c80bf00361c466a691da88a7174414d80e70196370c07e934f00f2398c4a9871112ba114c1ac896512a22554961911512bd257680c8dd692a7254c4eb84538ba2)) (q (ReplayFast.packedGroup 6 0x1d61b1807515bf157c9a74ad98296483419e47cf8ade398a049c051012501d603a87ce95a341941c7906894c7175c731815b0d4a1abc34e881120a60b7453184a9094e353488340758b2616f403a83630bae398c567c42d0bfd1f763ee84a69597136c2738cbc951f43ec8814003831e047c00180b095172a3c54591d295873d6411a8f34957f0f8c1f49096953709a4831446f9536159a236c46f1f7211b47d6446f88e211bc8504aaf9ffa42e411a904695574314853838f21352a5602b87e4952717bc07e4363957e174c1b18a930bde2aac542cf4915722aba38dca950e3609041199058854b0a9415082b917fd0dd63628374847b08f45424a6994d22dc2536ca7714e20aa45364ac1968e2cc41548b4e957f0d8c6754abb83e203ec06b939095734574135915e955f3d6c802826920d52aae18d85e695433b641209004837b06f413682751d4515c62b8905f207608cc78245718ae23acc11a8ebc8ae309042b845eb8bd648c254ec1eb03be2b4a54dc413084e2e1a54cce83071e3a322f5d2110bd52a5675c8eaf046a3bfa549c36301f91c6e81b823b1fbd08f611e8ebb1d4115c67f1823b207515562aa854f207508a62a885570aba4402049c5710451012e02581fd01261c6a542ca931dae2a147524a93952646647ec4a93848208cc8244a8fa3a611ac2399098950f002c72f4a85848208d475b4a818c06186a53ec29b167108de1a78953083a0a6c11b4a799db229d6752826b1d7d0d8e53a836314f2174c4068a7d051929e653a8a7d0d4a1a7453c4a7d9afe0c9497c4363885a29f403a91ef1aaa15bc1b14a7d885a29f253cca790fc929f65208a750d4a1a7453cd27108f61a0a53aca750ba217bc2db907106c720e41b18d7e94eb36b42af8075085a2902152cc69054a2f2a534cb9d05522cfa531c2ff148b1cfc2534a4194823b4c85c839d212d29065208399073e3b3a520ced70736427241cc05702011f963f28ed71da20e3c76747e5a64e0e5c1ce9092826b12a424f813509291f768b882fe8e7b1cf47608ec907323b1239ed18f073e2a3a0dece7f04d639f20a6ce8f1a263aca073c5570415025e07385d305e6045c2e880970d3a0bac35286ab029a017c03e8e6309520c94341831b099213d49978123037a07343ef80ff080e14943f287dd0a361ee438293130e791f968e8833d0ebe1d6c3828751029629e23efc0f50bed053617982f101ce174404b86a50d3a0c9434190230ba61aac99781bd02991e2684f90ab07223b62073c2f105e6039a3c3d26704e23e241379266883f3ff413a8f5281cf039c3c3841f0bae398c03c869d012e1a94216868325be17fa3c3c2f3083e035c04b86ab1d5633ac68d842d25f2193c41c466ba00641a413590ca883f0bcc20f461fa0c609ac7fb45e99ff209ac8324517a176419c1358ffc883f0c9408b82eb012e1494352869d0b8a12a4341831b099213d430f851723a2107c3ad87610f0e1f943a887df0d86160c3c485e88bff290484b90a5071e42e2292ca690bfd053616c8525048e053433592f91cdd1f9664a80af0fc928362688c808fcb332c61986c302c634ca20fca0d1656107c36385af0fc925de9c584a68e7b2a7c5408aa515362abc531461f86360c942ff87dd0c3e1cf435f92070f6a1d444bb8bc315f6309c61d824b249d1f766308c2b160630f45e581650cae02bc12592be8f1316bc6478c3124a22f6a2ffc7890bfd1cf6634873d11f61f72506d1d11625260e006801b017d25de21185af241d17b69af85830bd91e1e53a8c970b5e332a30fcc4118d631bc6328b0708461c2a28bca69150e29f2174c55b031e2c8204bc0970ba6035c62a83250b26025c2e985bd05e6187c67582eb00be01d416c85a50b8a1e1c5348a850a2e157c174461f8c3e480404b406580ca052a2f5c6c70bd5187e04b861f00f202fc1228f648c3f164c04b85d30b7a175c2af9240812f0bc419287cf05e6045c2db85ef0ba20bac2c98a0d269e398c04b87c50d02187c00d83c314d6253c4c181d712ed025e3e78a0d0b6e01e403982f301e6365c05f80190036025c8ed84a905b235340a04a41948a2902545d14b1f6129161c983992125290684e838d215128363e785ef15251f3e2c98a450b79145e28b86c706861d843ef91550bd5145e6658c23158e23ec094926285d30ba42e28a691482132436183430ec21f7c3b187bd0ebe1fcc2908517151611f450684a7088e1f3a520c6c314812a4e12380fd05b24be40a64a9187223dda547c39b20e51f7661f8b0515221f7461647878f0e2aac6378c6b03ca109c546c6c5241d1e1e5468789151e1e1c21392908f0f1b049078786951b31a460986bf0b062a32548cc3f09ce2c121bac3750a352a3e1748aa88e1f1e7c3874a8d9dc63ad42f44a8b883a2ae2544c1eb0d9248aa543c6c306851f962f587e50eca0d0a542c5c514ea29f253fc6c70bd248449184a79951a2b0c9288a9c94eb1d843ef8a7914ea1b2453f84270bd529fe9b68b2e94fb29a41a29231199529e63b187610f7a1f7c8f58a759996325c3638a748a2f1b0c53c851714fa160c2f44a7d998613b464a4a7994f2145e28b8f2494f31b0c57b8cdb165529d620f85ea94d31e240f181dd14d129be254844b094d20566fa88152511204e31188128f0707a43c14a618c2e138496347ff9efe) (ReplayFast.packedGroup 6 0x1dee33d86b286e7096404e83728db725444a780208d2721e443b80208d17150429985c08cc708145424661a3b617d22fcc6db0435166e2cd8e271bba09cc1338cd11a55167e13282148b3737749ae8dc904c6362a279c7630f7a4cca220c5cd10e507fe3608587041e3b8c77787f1034e353a046c1ff011a1b621d8c3b11b3d0f761ce800487630ec46e982631be10ec61ee83b11a790f767348d7308820f7404c8e0b0b361d04162830109e5166e019855b0e3e082c6f8823f000913ce65384f28b1b156c6868a8089e739941388df08883041c70543dd8c0a382a1e5c10908d6180c22243958daa17d21c6c4f10b62202a1c1d1db0bf506d60ef92268357201c3f98da683174d3c07e417f8cba131a0bdc18124bd0516285851102f6117c1ca818b028a31ec1b684f282f70e54288850f0a1605ec1c68cab194a32d422384f50ed905ee288850d0a1632bc0a28395036a062c5ca85110a16265c65289990932125c2238abd196606ac30a83cb098212fc0e2817f02f61a8c1ee84950706008472c8da3004611049b8820a8797062c1ca847b079613ce72483c71c450f7633086630a8d0e561ca818b0a22142c73083dd1c460f6c63d43dd831605141ee85110a160e540c58e6107c631ea1eed1ef1a8106ae03681aa872b0e540dac5110a1e142c65541ab8d2606ac0da868b22ed0e560c5839507ba469c1e583df1a810f760c583dd08f6388a1eec18b028a0db471143958b3e165c2cd838d072a0f741e585110a16329427a85b119690f761ca83cb07ba0514284845f09e6126c1b68ae319aa0dfa279cb950a22142c6598617196a101c57186cd0bf10f2e288850b18f50e560c58e6c871b1444286850b195d062e0a28b9507320e4c1cf838d1c2a33cc1ca8d8d079638740c5846b1abd0f2e24483b982b612821cac399072605141cf838d1c2a33cc5ca845f072a38749b084891abe15dc6db8b9502b6363401982350fc21c9c3f683b90c0a38021dcc54d1a010e5622f8394831711043c787e70f2e1c9c301854d0316357a1cac4410f1e1f9c3cb87270c0615346af818b1b190e362e191ef269e0db466e8219176d05165ca852b071a157c0a28e6d1b560e4c1cf8e411a224d8401d80531b66397495a845f093211046bc80850f2e00cc1178ce0828b0ee429783951cb2051427992df1cc10e5623c836f256a002c6858459072a122471d43b98a920e4c1cf858d175214ac5da845f06d611e472383cb07724b7c3bd87911ca916361cf83930a562ec45d68bb3176a11e42c647918f621e425dbc4791a052ed61b792b5000e33e49b18d029767339c6c993611b312eb62a48ba9828a0dbc5d492df17592ec629691a6975b117c30184410f2e1e3c39387e709e635c40c5c03303152ea696f84791b3a3664279c3e109e52e6e02980848f2314342858b9a88831434287860308810e36295879107360e641c68d0b1cc638ea3c8ce23072638541cf920519e513ce286850f0c06118c2798791088113ce286850b0cda118c2794b9b8cda13ca2c6c2751a710ee6288850d0b1a0ee25cacb95173638b25cacb9500762cec73c8daf04e237f25d1c45f06dd2e565ca8d1497370e647394b95873e39ca5c6c1eb244118be19b862f0d652d7606b917300bb01745ae4b8b819617ea5c4c00d003602ea5c0d15104592d8e8379073072e3b025afcf951eea0e5c1c78e8b25923db25adcb5b201e2ea25aec57707112d6e7588ea7071e3aa259ac5d322e62cd41484b51802203641159172967317f459c83c28c1f431c85783d91ead1836307860d0d652d3e31886b30c1e12525a1c30d25a92cee2af85c2967303648b64b3581b2097a598d16506112cbe32f8310965b079c159834296571b1c0f58427245518a631586290a8d2c9e0f092d68bb301b42ec4b218d9a17ea528c5590f5618145284721870a1c8458ec5730d652c3e9a1802123da014414a4b018066082c8bc811894b30acc52c4affa63e31ba57bc53b20fd11b6236909b219211cc7d947539a1e37ca2f6c6bf084e17b239cc6c303d648aa090c29b04961b1c2e48121050a06a40d792f082431ce439b87530eb60c240d2923082371b442fd40018242000408d4acfa4523d62534d0031ffa0e4c7fc42a5854a29a2509d09d1eb20f4c858479d89961e722aac55d0aa928463608a1091f71afc47d48f18b9a498227cc65d09f11cd62bb927488a30d5c8b54363883648da04bcf7d01272bdc1ee83e507963da203ac093012e0d8c17a88f1064a346c03a873508a11f7600580130109114617a845109411cd657986a50d5611ec23b85610c221cd46dd80170109114604b836305ea4c0c03a844d15e623c468d85d11cc6125c27f8a1306b61144567856123b5024e1b1815b00ea174c04b836301261f72478c0750ba616dc47885ef06c64d3c2e88e63012e0c842ff8237846e1802531c3db079242523eec3210d561f7203aca6306c601d468d8acf80764b7a531ca630642025c80883630f9e2b3a531c0d70d4a1a741b180970d621abc53181f1029e0b6c0ea88111f45298e04b836300ea0c6c06b930324de158404b83630642298a57ec523055a11ba57bcaf7079a0f7c8784af79ee20f1c7c14aaf9fba2aba572cae522aa3162579c00d002a0212578c6c916e92bae2ec8ee916e52b968aa8c9515c7455420e84091961))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aec175888f0f020bb4431478180ce44323b6c11b04ce1db418f88968edb0b5c08d440f85a608aa133c11b01721e0413386d50a6214fc905426788c202a40c2801d001e02dc26485310a7e16ec13382b71eb616b43b6426781520d641ad899d139a103c3c889b902f6251c4e1865525c2159c13388148f23076c0b2819523561edc66b89c2881f103c4c347818642046a28fc9290e7e26ba230c85708c2216c18f8017003a14fc29c800f016e147c59a825f150a1a046ec87908a3f147c3db831f10620d6c1ac817b10a60c5c43086bb10f9147e18f883106b60d640bd885302ca13248d5878088c30c7c41881df1096132436284170a3e1edc8d58461107e0d6c1ac817b10a60594264878088c3132423047ef8b5a4d02230c46126e91e066698461815e211a05cc11b01720bbc23082e106ae0d6c522446188c20c4c29f82eb0a8a2cd2230c78110ba1184426885b0b06212c209801706aa003c1ab8435221635541bc80810932213a230c85b0b06212c209835506b610d489590f508c244c23c0c01706aa003c1ab82f9086a020c6aa40b982360c7c05c46bf8d7e271436289ca8d7f1afc36089c28edb16bc4c643efa166430425690c68173046c00e800f01720fba37bc8db09a2237a337c8970e7e22a232ec35906b61db21f7c35506b20fbc32e85310a7e0c842e0465d8ffe261c2e9842f0fdd0fbe1f785db0a6214fc2de835506b21ffc190898c87df176c298853f06aa0d6433485bb0ffe25e445182b7018e106c2e386f686c70d8c27784e913490d8e45384e11161046e08d85d306c5046e4b2884312aa2544207835506ae0d641ad81e9178e1324501895f02f624d41f7865d12ea1aec32a851f0f6e46ac3f4878107f6046c4b88bcd113e13dc4ac86170cde0f448744bcd8156487a5e5c42f0bf51e065e384c9108625544a8840f03d219744ba86bb0a3e1ed41ad83591406257c0bd89350a224d1c3c0897102370d8c217811a8f030d5c1ad86250c46246c39f895a8cbb0d6c1ac8a0312be05ec49a832d0a262f1c264884303d225544a8840f06c6031c28883390d9a378c32e889f0d66058c3c089710d8229b23c0c62f0c5a246c4ad812d251d0fbe5e384c9108607a44aa8951081e031c1f7868908061e1494643ef908625544a8840f178e132406381e90f020fbc1f8851f09721ed43c283911af50fbe4aa8843018e254420781e9178e13243c08a0312be0d541ac80a50156227c27b895907de16945e543ef86be0fba501cbc70992210c0f4895512a2103c06383a9140616943c080ad07e51e063be87810f0a1eec6468402940725441aa835914062f2e2178096978f2554217884312a2103c00e800f06b244544af8bb3113e02e4610436392d6210c15b8951108625544b5841b06aa0d644b284330d8a0d8c2d290f6977324d4329817b12bd1e861bc87a124b5043e1aa8359021e2612279c6c909e52ed63518134976705dc9614bab89d6134c4df4aeb86aa0d643ff897c959313344be4a03803a003c05d44f389e62cb229bc52b0a6e19823bdcbc7140508e602e82388cf307b40ba4577855e0ab451743bd9cee4b0211cc3bd047219e48f2927a877b08e433c87cf1592398c29a85730aee2cd41de8d088d9f07b45d546798472014c1c4805d1afe14d41d1829101b2035c99488048b27002c004819d03050e8e6bf829484ff1b043c1423980a6056c981862704720e2429a825d1e9108e62c9815b04fe08e419b82fe8473056c39a827f0b262f0411c811700a6021401d8ac900be0ddc6a983890a5614d42b986cf080e17c435983a31a1219e4244847c8d9f2c845e0459384fe045c199859302b6014c9818627150a097429a8e628473014c0ad93030c4e1cd411c82a48b27164c2b9848f1b65164e56486cf0b2648143bd45939592164c36a81368ef71704367c6cf0ef508e6137826504e608e45dc4ac18cf634220ffc62503fd29b60b184e7015e06d23b9cd090711159e27481df248d148e187866684734bb47eb82391fe109fe177827e854b0a941188bb2854b3cdc11f8f1a84ff0a94902934f1aa6101c24d8d53092e1cd402f837707462ed413f8299055a0d7c5e143a3869e4e4c5e581e504fe137c28d87b90ee60d7c1d142a5854a1b443e785fa854b1cd46a9849b00be0bbc1528523155e29b4575812905ba2b02291c2a50822148c2138be90542159a2c9c5930b2a1aca5e0cbc120212f2e59b829b16cd2f260949312978f0acc5b84bc1900a045c5ca4bbd85662d9a2aad1c30a8e16648b6454b8b261664916444d889a17f414842298452155480b854b20292bfe6d492dc94b32bfc98f8a5897732ee411c823f1fc52ee681d823120bd0e0e3688382976f032c74f409d8b3202725dacbb51fb608e480a4bb5847e08c48284bb384723cb25d8c60505892c862fb8117164217025d6cda9017d0276653825b013a0a525d4c12b20ea4cea5cac0d7052923fe47f836e95c716646934abd8d9a47da4a7c13325a121e631c91708e5b03e40ab8e70839f1cb42e180070012073c1c448778f2e110a439c21d0529201e15485ea8fe3145494c47a98d9a480a3c8c2d704551e2e1d4865702de37fc3c887a903521e2c2014719865e04a438c47ed8d7a059426e8d328f6313341d487918a3e4ac425a43078d1a0c1a074c29d018a03a23c1c4250f05) (ReplayFast.packedGroup 6 0x22c408789b7022713dc5d9410f8086010445889c9138a1adc44184ab130a1ae4087885b06821d742d88ff2821f078c42d410586ae0d6c31186250a3d024e1aa835706b20b9a021c04113920104021898480cb031c4cc40438082271435b888303b206141ad835909e2010c281817b128a02bc1c640438a6214fc2e08d97021d0106032804100860614298853f06aa0d641ad847d0a0617046cb809303be1aec1ac835b249202bc3268dc707690196020804309d21aec0ef92070f6a1d441ac835b00ca3a5c04b88f9130205ec97f893880cb06141aa835b09560942031c35706b6247c39f89928087010435d801f002e00741aa800f06b6010c431847d099213dc34988810ca621ec20583a90a321ed43d1923d034a4922021c0410d760d541ab835b03ca010c459847d099213dc903898913761ee43da86530e0a1d2c3c2933513661cfc496899f083a27ec094882703ca0d2c3d88e05075206bc0b4816d0802100c1bd837d0d220b3c03285f88087079402086bb06aa0d6c02187050f72481c264847c808701041ab835b148a079435d850b08be0d2c1aa835706b611f426492070f721ed43f980430f462f240a58897103e048c0d681b30256049427b8921123a249424a8653247a470430e87c9075e041432286470aca110c30a933e8087079435d850b06960d541ad874b0086041403181290c4a4c2c771931d0292191410081070a9a08ec2b58045004e45fc23e86f909921bcc3a087c3240e35a414087b50b964d1a031c6bb008604143cf845f06aa0d6c44b847d099213dc48e892500c60424013811f0df21e3c221933b072e1d5a082c6070c261912031c1e50d76481c3da87a3029206b491e83a9123d010e3a5835506ae0d6c0218fbd07223f02021c1e50d76142c22f834b06aa0d6c013847d0992481c3da87c10086041408f86f90e82086c089816f02da0a0440f80630db10a06312930b1762191210dc34b06b20d6c0bd84f71136206c44b816b19824c72021c7a30992009c22f835906b64704089817b09ee226c3378897268e191c9858719263a0a042b28107008608ec10d811f0dfa1cba089c35506ae0d6c4928ee3072e0e74871404188be0d541ab835b1116273c0f286c107e6228c26492070f721c143a587f30226129c39f893126162f247718041113e0524528839721c501061f986c103ca2f24771889f0292009c2a6804082270d641ad811302ca058c4df817b1299044e44581e5139e1b0445184c9240e1ee43f9874b0e0a117c1aa835706b622a408984a708fe1cfc498930b17923b8c2c0889f0c0a0e5c1ce861b21c61ab43f348a983ca1b0426491df240d228e1aa835b08f90fce1ab835b025604a41f9489f8d820d5c1ad864517ae21d631283f290c30d5c1ad88ed0e7e2402337c35706b6188c312866e90b70c7c05c484b935a1cfc492484390ea1eda41fc3230171205625585028fdf0cac198809712151f8e12e8a848fb7171c4cc479185760aac04b8900846308cc1188ecc8f030acc0548d328edb15743f146db812e22ea35cc9c909b226da2d7c6bb076910162e3897887e724c439f89b48237169455c40b987e6227c05c8975012e23d400e853f06aa003c1ac835b04ba046c4af817b0cba13d449a895912a202fc125835f015e3cfa08dc09711ea25544b283f3113e077c2028407003e005c00e800f09a2146c3da8785023511862668aa2880b259405c897506aa0d644aa841112a2101444f84f912be0ea488a90eb09f60d7c4ac440592a225941ab89550822025c47a80d10b9a142c05c89750662005c1aa853906b6077c273851b0f6a1e142028e0506f2257c4ad865d09ea05fc39f895902ba08b448d835f0dca413c16490d082ff0d641ad817e87e702e419289748237381436d40b9817216c44a840b993ae25444b284e50d7602e48dc851881730d641ad86551771025e05c811b012e4bec4aa889f12ea11844b583f3126a19544a885ab081a159c4b243f3812e02e408d92fb12ea11844b58955113e007c00b801d001e0d641ad817b07e6257a230c11b0172025c97d889f12ca077c912824912ea007c00b801d001e0d641ad8461102a24d40bd895f0ca6492436d446181724bec4eb43f3a4761b6a04bc0b925f602e400e853f06b20d6c04b895f02f611844b5825f2449025e08d889f12ca077c04b895509a2104428d87b70efe16944a883a9015e0fca230c0970a6214fc6e7409786b20d544a8801d001e046c05f8097157a10b208dc0b925f6255400e853f06b20d6c23089750236489412f895112ca275c0bd85b109ca1aec99c895e823702e408d80d7003a16bc10e83ee8b5f02e497d846112ea25ac2d689550a6214fc2dd835906b6232c2d7817b12be25441d490b28b5f232c4ba896b0d72171c49a8951081a34bc8de87db12be1fa45d984c90fdd1186298853f08c216f405c801d0a7e16ba230c0b9003a14fc23085af84ce4892230c0b925f625541ac84f912be25441d4811b01ae00744b585af21660c74465821d24dd046e05c80d7002e007429c811b04560fbe18c926e8237007429f811b04cf0c6412f411b8172489408d85310a7e068454286810b75046e05c92fb06b20d6c91686a50b52257c912896b0a6214fc03a89750b7616b4179811707dd02e608d80b904ce1db42308321063e229445b88b10832)) (q (ReplayFast.packedGroup 6 0x242c12f8b2d244a215a032c985134a134c180801d0a7e0d6404b80b904c2242c4cc83a9064613fc125907c80c71afc1968041003e0d5c1ad816900c625f44c28987080a2604423879d0a16132c32b91b702da25fa031c0630d7e007c1aa843300ca025c10085c7081a04d44d189b7120a214c26f82ab03d238946a18375014a1efa032c6bf003e019409a89a3136e26e442984df081614640f582bb1c4a1eec1ba813d021d05a635f801f00c606cc0b48251012e035c0328135134626dc4dc88ad09be102c0f5816323c6479c93588810572029492c88da84a31afc10085c7026a26dc53688ac8403270c4dc890d081611820b4c063036605a410085c70b9a2432100c6bf003e04d44d189b71372241426f832301720aa48e841ff86ae0d6c3118625109506ce28886bf065a010400f835706b625f44c28987080a26043ce84cb082e195c4bf816d26a905a603185110d7e0cb4020801f06ae0d6c04b816912fa26144c3840513021e740f584cb0cae25fc28e816d8e7e1ed4654891c82d3025c03186bf0082019409a89b7137207ac2f689b9056a025a09ac135099a102c3c54135865a010400f81050f4a2692032c68f0b8e270c4dc81eb081605bc3d840638d7e0cb4020801f131e26644ce899512f2142c3ce84230996195c03185190c4a1ee43de87cd0fe6172447e80971dc61774911404186ae01041ad806513760d642d486a3003e04d2032c9c51312267c020801f134e137c255806509fa0c8c05c91eb0f6a1e8c6ff831d12910196032899e8083262400f89a702d213fc4dd8041133d05a61ac835b02f625240b489c51166077c00f89a71312137c4cf840b24d905a645980af1311044e5da835906b6131c31f84be821f0f6495640eba34a4b4a032c01f134e2624020c35506b2134c1d4835f21dd007e00f89c501d601044888f25012d0106075801f00ca221c0f2804101721b24527829b239d03ae00f811280830c840204065808201940d340c780ea17d2032c01f138a044c3648a4f0f821d943dc879f03d612644d98343055a0a6c08b88e512220194159885c80cb035c439899f24b624b200fc0c70366019400f849900820b9446b81a702da0ab439c40c78366019400f849902da0104490862502d2031c075807d11ae161c0ff8901145a025a075c0410366019400f849902da05a408780c7932605b442781e914ba031c3dd813d01d61e444d886cd022e2f2a0b6c411132505a602f835506ae355402f842f021f007c24c81b31326010403286c103e205b44d6897f099a14643da87850f4638146ff8901127e035c18e8d9701f5007e03281b3008205b4334845f06ae0d6c253873f021e101c00f91690f6a1e140b4820122d21ee43f9874b0d820d541ab835b0c4a3b8c98586450b020e5c1ce86050c36438c3f3878f26a505a602081b300ca0d5c1ad84a70e7e043c00f816d080e4c3c49291690f6a1e140b44201924a05a648f891d1c0a21847cd8096803f01040b68065021e220420386c1003e005c00e800f10f61a4c26685190f6a1e14702886b1e1e025a087c10f0a6214fc1aa8357164217fa087c35706b6129c39f8065008210b410086c102da007c00b801d001e043c8b4851911021334349410f8d82142c0b6835506ae0d641ad87b90f6a1c146aa805f02d22204436810f110a21ec19785830b8e44ac88b84b10f9105a60b68bc9124a24ac48f891d084645a43da8785075248fc0d8930080cb06cc020835706b604144d7873f093224a4441806504a21afc4e1816911620a0438487f91d950a0624c888303b20d5c1ad873f125204a41aa814b00be4bda128c25103b2078c41f88b084a32664094816d136e14343f782810e8e4c7410691e51216034412842818eb60c844f280b880cb1264441835706b61cfc494812902da26dc42b81e100ca1c04707406590ae019428687ef04a31b940b7831b1289086e1aa83590ffe26120d9c453036508062088427133906ce0d9804102da4cd44db81430cd2117c1aa835706b20d6c4cc898506f20ea488291091f7e437c21e843f006a0d8456241b3a66a0104360816d06aa0d6c0b48321017211f452784c90f721ed43cf87850366080438588a5075212141bc81b10801080631189951ad60b6c49241b38c4625e46b582db123906b6360887c834f0c8405c416d89ea19720b4c4fb114504961ab835b0c4621d2089c411133d043e2a185310a7e14e41ab835b0c4618943d7873f10d9010e20889a080830104178810f139e010424c89b5008623a42c38113116e188c50d89a0822723a42c38499136a188c360831f0c8e02e43fd82ad1645043e021804109321aec0878113024a239446d8653099e05a43da8519082223420b4c8d70f3623442088485034e06b43d888cc82931e844684125822604944dd84cf063e3c3c05c41258082161c24c835506ae0c7c05c82db024a056c2038d54824b07ac516843b0c4a2482087c35506b611f4281835b0a62007429f835902f6097c2e08d971509010e0208499135e2724021850f138a041435b87ef11be161c08789c30fb6049402f899908260e943ac87710eea1fdc32141258fb6161c082835506ae35542038ec70b562612087c8df0b0e0d541ab815b1aaa101c087885700d63bac1bc8998821f0b6c4cc89290a8a11048f2890a80870bc4020c0410086) (ReplayFast.packedGroup 6 0x139c7a282631e55069e10281a51e920c9434541a5830205344798907171a260c48388f70036150427284cd032f244c48183c309f1060647b841d120d05fe2148738829b053418f8890829b0534190891282d30c1c166414d85de05341768868829b053427888f6829b053417588b8829b053416b88ea829b0c4c477890f0d6e07640a6806d253d053632a81630e021c0c3a891ab0fd24a240ca826d0ce505263458a84812f060404b41358d7a0ab419f41258cee1a1433a4115801a0054040411385f60be4043410f8d823b8a082c489239903a62ae854f2005034601d8082817302e453190af078e426a05cd0ad216e0f3c84b40aba25e182c86b4097840a1994188409383ba076c420401f83be139c21280ab097100765c78ad716d63a5c5c84017827e18e4997400f803a007c00b8355001e0d5c0748096803b0bcc00e401f803e0a7c15882b50db5007e00e82f3002e003c2bf8105003e005c29c822b0479007e0498017020a14e411588e3117e007c41a80b9082a234205cc0d110ce04a459381e10e0a1ee446f8f0d1dd2146c47480b909920c8c32e86f7111d034600e849b11ae052446f401fa3ca22ec08788670252234406885cd0a220cbc00e88df26260794208878d1e1a1c043828ee911ae23a437287b90172125c191815d0a36234c0bf801e821f23442e6801d0936235c3c688de821717343c64093812603a617a801c812703a400e8017020a14e4115835506ae0d6c6ad810b23ca043c089886711a2237c45f88bb119a110446b849711a60d7c26f809312c60e5c547411380da21ac107886c8127017c00e8357002e041429c822b06aa043c0fe863d06960d6c04990e321ca43a4301823b0ad6153446888cd0dba1622087d38f10fe0e5c826410b910a01b4471410585ba0072074c10501d2219a082c06d00d220d2075c761067903a6035882c812f02143f240658152018e1258f3a809706f40a64043873a41e2020c6bb240d007e00f84cb09c622b200fc8b109ae26da00ec043003a24e418d80650082018c02189850096007c021801d06b20d6c49c817b1301007e03284e10956007c1aa835709fa0eaa032c043003e25f2031c61700972634021c4530086012c1aa835906b6018c87690f308d63eea031c35906b6018c88f84731f89018e1ac846708d23f22025c043003e012c26480630cba025a025c01d06b20d6c025817b128a01941ad835902f600746f1889b03be05fc0ae80410d8214643db91ab06b60d640bd889b015e0652032c35b0096007c1ab81128097007400f80e901d624ec4ca806500821b040218355020a268430b8653009643fa082c01d063624ea075c01d0752250418d804103fe1b0428c87b90fe6010c6d389be81d326dc1d48998812f04d427580e9116d019618c84fe80c7137c26989b68087010403186c3003e0d6c1ac801d127a05ec4d18043114e059426d80af036a2692021c01f008626a400e831d1279018e00f80431352007449e83170171010e00f801d127a010435b85b106b60d640bd89a309b2269402180eb0359010e00f801d127a0c64453401d803e019402180410d6e049400e89a509ca16c44d288a710b64d048d291ea809713941e383d11086045200ec12500860c040208017003a14fc1a583550a720d5c1ac835b0c2e13ac0b48105012e0984116804b0082010c09284eb020a02e400f8063063e141a082c10f020a1adc0d58b568097448c89e90ff221e436c843905d0c16042c1b283670ada1644025416986ae0d6c39f801f093d049609280650082010c458801f114e185c1b186b70caa05a4530867102db0694598416980ca010402188b1003e229c08780970496224a092c01f0082010c4be898510b6043e32a81eb14c103a62648bb31755010e0318065116e03a40208125065a010c5d989c90992142c360898d1342102c28c87b50f821f243b285cd02d22452021c0631392018c4df816f00ca22dc0748041003e26a426580430f6a1f043a88309021e1d940b4c767012d043e125891480871b04021851881d30d641ad864d0cae16a44df406580c605a432a80e902d219540318185003e043c2828135008205b40b480410d6e19540b1801f134a077c50083b50b4a0294032416d8d6e0d541ac835b0c2e448c89e90ff0ce20f4c2348197101105a6031801f021e04d4020898d137e27240d687b50f4637fc4d04135826a13c427689a8826b2634277897c821f018c00f835706b6044a074c041003e26144c6897d03be2982032c01f00c60614283804106aa0d6410d8aeb0ffe077c530898c80c7018c1ad8de3003a003c05f806500c605fc0e381bb003e03ec0ad84a880cb018c32e84c906b6378c0208065116220c436081e9240e1f043b286c1021d0196020806501d2261442386c123aa1f043b2810f86422cb405c40e9808203a436181a681d30c8405c80630cba13240bf815d0f0229b442b406580c605fc0ae8041003e26944be827f1099018e020801f00c601944d189b713021b0453684df115a043c429842503d203a429089050f82025c3b28b2c821f0c0400e853f04be0c8c912899501722414205829b24450196032810f034d03a621281e914ba02b43dd813d01d1043e00f8f0f09962b22032c063003e261403280410d86007c4d284d30602007429f89991bfe04d43d685cd0eca))) (q (q (ReplayFast.packedGroup 6 0x29407286f501cd032603682a3040a032411991fa819301b41018205019102b6031806d00d60a8c1018205015a03261259040815b018c036820f00d6079c1518065045e0054102800d067a1d6c3a880ad00fe092c75f40ad86020cec193806d040a0b6c497824b023649440b6892309921b3a035c06b00ca217c031822f047601b400d8205001a092c41e809706320c4c428882f016e210432984dd02360532035c063045e08ec00a8203040a0034064406580c608bc11d806500c608bc036801504060814006831b064a226412590411fca083c119806b1129024e16d807e80cb018c117818506420c6c11d809300ca058c0d3883d015a04f4075406580c608bc036801504060814006831b0476019441e824b019341047f28367046601ae16d807f1d7d0196190831b00d61bd400d8185001a02dc031822f047601b41028065015b01b4062801b030a003405b8063045e08ec101811525ca203c1198f3480d7018c117823b00da1d8c03580c506f60cf4499406b8ec61d54031822f047601b442080ad1079018e036814900c6217c190831b064a210441e882f03ba058c0cb806b0eaa1d8c056d21324f901ae389806d015a032406681b100c6052442f8321032e0c94417831b107a058c125884103ba006c00680b7103201ac0fc820505b20cf441d875d02d21ccc15f82c102ce3c740ca81911e9609e401991cb0aa5059e031814910be0c9441780af108902b6031814910be0c840cb8325105e0c6c41e816300da092c42081dd00d60cc41bd82f105b20cf4415883b0eb604a439b81b90d2a0a12031c06d018a01ac00d800d015a0c8418d8325016e059c031816b1142108493f416b864a1b2445740e78496031439d876301cd018e03580ad06420c6c192801b001a02dc0b3836300da02a4031816b0ec61bd41538421126d05ae1a2894280c702a405683250036003405b836300da0814031416782ce0d8c03680c50662080c10281a7113a24cc054824b06f6348c79e8f3303720b2416c891882cf079c0ed889c815b052405681e703b625cc18f88b4815b05241b180ad1296025c18c8313137a22d40b280a912e60cf43b1871303020652056c14906c601b4062806b04960dd40b1816b02ce22d418f8973015a1bc409e87370ec2039e1428689165902b618f897300da092c4148363018a07e44e383450eb61d7439b8733050602b439880e504ee00a402280e686eb01b4062837b06ea142c4e3437580da0cc40dc837505b224ba1bdc06d04961cec3aa82850d1e49f21bac12905e222220a4c669040a2e240a4406b802a00341bd837500fe01ac0254375847601b4102814306ea223418c88c104963ea47f29061020e2c042ad906c86eb0dec473823b106602a4176837486f708ec419806d00360814006831b064a230405b80651119039e371872501cd0dd60c28669118e0c9c3f6809711b10d9e0368833041e20ea035c06b106601a443243658d16198a056c0ad13150d8e14e806c80b7016c5254361856a17aa1afc0a9056638d2183c30703450d6e05085a304b90d660f48a6086af04242224355a34e05ea1a5c56f1639003e00783828687003c2aa4341801e14da19fc00f0cc10cbe0078b0e8647003c9534307801e4a92182c00f0c510c0e00789f885cf003c95442cf801e4cda0b8c00f02e105ce0078172859b003c8e142cb801e47c215dc00f0cb50ae600791ae8263003c098412f801e04ba09dc00f02750aae00791628043003c01042a9801e151a0b4c75f0eb61d2c3a8816885430a841318f4285433fac1328f2685170a2c8ac428f84de09c47b8428b84de09c47ce426d80da092c48b828b0632025c1898895124609b448c428b922e0c6c4974281903a208c3f6882484db077426e87ed04da2eea13fc1e315b107ae0ef81ea84c3077c2d741bb851606ea128c5d310e508ee6de806c843736fc036420181322d0a0a2c1451bd507fe007827d00da47b2001c02d00050666208819883d71aec50041bd899a1c2a0ddc59d074106d635d89d8836737046bb41ad89da2b2a0d5cfe5208208cc0418ebe834f24cc0b1889c834b21e4253419780da0a6c14e884082db195435e934102da4a120c0c4db1315053615081dd2509045644c80a91079012e5c4868b009501b60a68203040a3a64036814d032e10ca036c14d034a04543cc806d034e10640cb8858822b06940c0814d022a080c10287992686205c41985c510b20bac102884103d60ad48338ffd04d617aa08ac1ab01be06040a68203040a205c08a88c70a66006c2a08205001a0c7c19080b70b762a1208ac14d03564d0c355845b0406037c0d6891905ee045412341ad834a06ac175820305e20bcc438939d12d906ae79281a4834f080c1028817133506960a68997030223740cb89c10b8e144410182050f324d0c147885500da1aac35280c3038e116c1888927128606941758960834b0cbc101820505761b1c0f3908b20ce411c181830505920b2c8be41978406081440b4181829a080c1028817029a1e640c0819700da216420c899a832f080c5574181829a1e6410189c1155e01b60c0806d10a90606215841b132d01b620b884880970814025406b80d601b4415414d920e06940c088f7029a23cc00d85412446139c27284cd032e22420d2c1a511ee08147a4868b0d02241c0d38891015e) (ReplayFast.packedGroup 6 0xec42598cf519d21db42ef8004808f02446be83b0805711cc68b4025825a02441d884b3000a00941ce8e1a804b00940028047023a02441d884b30a2a01bc015858f026a07ec2a88529073a1c7c39287270f1e12841a880910762117c23b8e2f1c3e032408484450e3a0edc371406f800a011c0a1802b026a090429487250dce15f40374135873a363a012c02501220ec42598cfd07ba3862096c4070d5e1a7c09685fb22a504b62038cfe82370624540411983b22ea208ac0911a0e0ec2072c7790f1e128a015c0e5006a00ac67140e59ac2009c67a40c58ab60eea053c0a724d21db205bc54f006a0da2056d181006a33c204bc76d0aba49a40534091815a144c04b80b7191e039421c809106360c94190811918622c4c61e81dd0a26323c32b832d022a325c2898c8f18f61454645850905ea0bcc55b8b7f02560ab4062833c822b07742898c8f0cae0cb463d85151916142431186c313ca1d8c3ad87770ea21f2425b925106120fe41ff8bdb04920d7c9128a42812302dc056809101ca10e42898c8f18f614546458509022a326418f83190ca630f461886bd02de046c55b849d192e188c17882db16fe307409a812d0ebe1d8c3ad879f0eee4d1c24383fb096d046e1958513191e194c63d85151916142409581e30ffa03163af87630f3e1ddc0dc848107fa12da048c091064a0312072c0ad016e046c34f86a709920c940488683012e16dc589847d01ca02b463d8515191629241bc8d65031e34c208dc0970992070c0e58115018a068c072c6af0d3e039423e411982ca05bc589831d186103966d283c50be502de05b831f064a02b428980e701ca3c92073cc3b099e310a072c0ad0a26254c5cb84cf03ae31e205bc0e5015a045405b832115f502de0eb80b681cb02b4289818509a202dc07281d71875039628980ad06420462062c0ad0a2603146478c9909aa320a062c0c509c2132c64940c5990e133c6404097815a132435786a703a61a7c0e181cb0a26039c0d180b7022a0314072811b162a171c34185a5012e29940f28a8d056e0ac414f89f115aa2ba407d8121848a2e5204bc6a7022a1a7c26480b70b8e1b1434185a50a2602b4588809701221424090836115f60c5c57c832d0cae12744098b16824302b404b8091016e06a4090849d162d04863118198823713240e581c301ce068c0628513015a02dc072858f031e10b469b40c58992072c0e180e7034604542c780b7015a1abc0e985150a26323c64a8b130b8e06340c7811b0b4a35740628d35095a12bc69d845d00320c8418d8c3d194e30c415a812106c229fc5ed83f7052e083422a411b8b1e13240e581c301ce068c0568b13031e32546a48cc90009045605685130206326464784dd1625040e08c8b19099e2c42073c0e70a2602b42648115193a046c0818c99191e1374589831f187a0ad46fc411b8a2602b426480e7022a327428980ad023205242678c791622105c18f811b1875052663f8b19082e0c7c621811b856a2a2208cc4d109d2324a08ac6a70d3e1a0a073c137064a02442648a870a261454062845d1b4a11f2072c417162a13446484091815a144c04880e509c62832072cb1109962c32062c53d0a5e16f205bc0ad0a2631e463d84d1161502b605680b701ca0f241e78cbf018a02b407280b7085a0f5c1e48da51a6d031605680e5079e0f5406283c51c5102b62898d63015a0efa072c0b701ca38641ed8cba81cb02dc21680c51c8a36941f18d34816f1abc34f85f50d5e1a7c2fd80e70a2602dc1df811501ca386208ac0e70a2602dc1df800507d234d421780f50e2d011e022804708a9039e1e783d707921abc34f85f5000a039c6968e1b085e363c6ef80f519ea098c6e592ef16ba0e5c70b40e79b4a039469b40b7816e0336357869f0bf502de05b85970a6a033465080e71c6103ae003936881cf02dc2cb80cd0b3237446f280e7000a14b48f7838f1c31039e1328d34819b02dc1eb80cd0b6603966ba842e819b14b48f780050a6a0f3c28a8385085e385c07a84568193181470140b78d3e02da062c0c507c20f5472240c59c9a0f2472840b78a5a150429e833e815b14b428991b107820dc40568e2907da34b2056c3e707d23522048c51301222c7c58984d3164902462898091035a320a04bc9ab0fa9024e1b7836d000e462203fc16507520fc43be87850f46100c34784b480d73f54094820d0d0e4c42032c4e51719018e19986d50c19012e084846908850056056804b002a019418982ed10dd0056031806d00d60a8c11780150406081400681aa80cb019403f80a506c901fe049806d049a012c056806300d60a8c032807f018a025c05b409380c601b403582a3045e0054101800d20863fd41078231012609b205bc04b015a018c036806b0546006c101800d1e1602dc18c8fa710de083c16d826c818b012c056806300da01ac151801b001a031418c80b71eb90316036820310de0b6c48b820f2095025e083806300da01ac151801b03f2080c0068605058a1d0c3a286fd012e02dc0d081850232000410384712001025e78f8f350412084438e407f904220a404b83190501012e031806b00ca08bc00a800d0286019c03f804a815b018c036806b054608bc00a8203040a003406480ad0496410475f820f00fe0b6c1768918815b018c03580c900da0a8c06281e7015a)) (q (ReplayFast.packedGroup 6 0x35542f8804a871b0094787436785e2346218bc30b062d0d26064874e862f066c193431582ce0e22153c6370c660aa2140c27d00da0ce412a830b025e011a050c2eb014109de21a91530f0d028617982a705023884050811704ee091414a80db02b6020401d8211073210c43c34281822e09dc0508280851f1584154427785e6091c050821d041a09da144c373094d084614792ce81430bcc0504121891a1842050c0a1022e0482050c2a70672091c110821d043e0a8c14480a105f2466c1a480990402012c18a92810402012c108834481430bcc05042a380ba0a320dec03d264102861b38247043a083406b82a7022e48b41c68e21011239bc72b9259073e12a423d847905460c5c05084c103790c5e5a184c303790a8e15a8f25062d06f61518583160e319462081bd18d50a8e1518c3e871b48b46d4803d23de02fc29683191a4d0dee537811086f33884044839d051e47cc9454367848e10b418e434596b609c40aa41ad89520d1423e848d049e06b218ac1f501ae09f40368339062a0c8c693853d0c750d864b38f0904e63e9218bcac70f96332a0d9c1910366098c1378f4707323cfa0d9c1b306f90aee8c6826f1ee63dac1c78f86854f0bcc1538245022e0d841c642a7848e088410e821f054e0be41a4834705ee045c15d83670abe369418b842f06f10c5e13e806d067216642dc82a90cf60c5c3f8801886cf0a9c17c811705ee0d1c1a48247043e087419c8371013e0a1c02381370cf60c5c025849300310aee1b3919a854f091c10f8221054e0dec2af8dad04fa01b419c82bb0b2a0d8a1bdc33906f60e821b8c05d06e10e8609b839b8cf60d8a1bdc2891afe0dc65ad826300850a9e123821d041a0dc413bca5904ee0bc4153427784ee0dec6a3931d025228e43a68709164d0dc608b922d06e233aa1c6c09d05210e0e8a9843505410dfe3f884a680330ce4143809f194e011c00c814086fb3fc41328f2c86f7287c15b8c1484ef0acc15a827686f3454c0c843758926129a1b9c27d00da0ce412f813b06e5053619c916d029a027e185809f194d0dce185804686e30d8457143679ada48b21b2c67b0cfa012a1b1c6490c96012a1b0c31b026d0d7e04f81da86a30ce4097816e869707040e88100868b12a4537847c838b07141818148867f0e1c7318491232a011a19ec2ab02e6028a0edc72d03b50cee0a8809486631a8435885f4865b04ec6c0415582aa3c4c772838f1dd9010e5b1832d00863b0a196c38f07223b22195c323094d0c7602e8d54836b2d845a08add173a06d45d24309980e2bbc5df81eb17fd0b064f98a2b14aa296c0da8a1881530acc15780a915a50afe2ba840e857701bc2dd42a7854e0ad461242a793b60adc554423b84760acc14e8bc2854731a458281bd18c50a5e54f829b1505004e009832e850b3acc816839f20750a0e94b82831d4e0e7c80a428387320e6c75842819b52399a13cc075052909de7ea8a2684db2ef44ff424d8fe20b2a125c55f0b8101be182806e841300f473a41998332082211dca2f0536283a119c2d926d508c60f880fe8423123c8e6420f9ce2055e0a88157008d082653e8b68840f02b411641f9979e0a7c63741e78e5a39c40edc151008d075e06680be83972b4c14d8acc823f072c08f41d5a00e455c86741cb8396074a08fcffb20023ffc08f8f1e83a7431c8598f5b023e43020e5c55704ea4d5c0848f5483871e1c20f90ba83733cac9829000836f07040e880fe835b060c02341ab8bd242aa0d4c55b1c11069e7cf8f0b04ea3eda0ccc2ad05322f120cbc2130a2d064692a80a505423ff4134906682fb068c193411f8212063c01680e50df2047a0bcc17d02f20082086c10d25f106367a69097079a42520c5c5ff0f9e29020c4c5f7030336942af818a82eb10a45444133866e04cc023416f83e2035c023416d8abe0d0a0b5c5f10f89016602c8055008d05a6016818f22fd018e2e986d5066607d406b91e500c6011c82983950a5614d4056867b0b81018e91286d50616027c97e4005800a018a02dc00500b5059e002834a82b3001433c414d800a05620a4c00506e504d60028b4e812b001404a412d800a183208ec0050e41046e0028b80823300149044115800a18ba086c0051acd040e002837e819f001422840cd800a05d2064c00502190136002804c815b00148e34091800a2042037c0050575012e00286b2808f00140ea402b800a016c1c440259652040a002c515004a0ee40378005194600ac28a80251aa60e3c69880471c620f4c2a7858f006a017c04883b108be11dc05b8e431c6e1da43b7876b0c0604243c786ff0fae02b4025917f02321862037c06f004a02441d8851508f60ee2037c6af0d3e01bc21685f500de00ac6968d61005a38bc04883b11ab211dc70f80c90fd61bf48bf81850229032604883b11ab2117c01280cd1c5e032430c863d16350336717854d000901be0668ae51c35011e357869f1ac63362015c0cf004b00940158d8f000a1fd46ca839719d100ae0128ce9000a0d7409a4025804a0f740154025804a011c03783ad1a5901be0488ab30761011e04883b1008e11ec69682751c51011e04881b7076100ae0128cdf04de33ba012c0910762144c259802519d233d42ae803719c600ac02384771a2e3414084806f0e4a1c8c37e87d70236047a037c0250122) (ReplayFast.packedGroup 6 0xc9c05e830d00c2101c2f8804b0c3a019415682af147a27bc5178a37015e13a435d82a5041a0b6c8f08a1e80cb049c3bd807b0566019203dc6bb16ce27f456984f10f0602a46fa815f09061edc399877f0fd209ec1fa812508e64d5a030c041017a007c2cc85c10a9204dc2e980190bf61ad43688061055a0abc4f78a2f015e0a94143814c80c3050c093877b00c20acc74b89e880c302f45b389fd15a62dd421287830152057c793848306b24d5a00fc041003e0c6400c8061055a0abc0824061824e1dec0a3806105663e6c4e9406196ce27f45aa835516d1007e0208019010e0c9c18681370ba60ce403d85f10096006400f81cd0479007e03d8407008216642e085490b4a092400c81270ef602f435d81f716ce27f446488c515a629c43c180a91bea06bc0af816109061edc00f914d0e66018436c919104f5019603289fe80f7010409b85d3013e00642fd86d1010e006419c81ff047a0a1c03d41ff8ef607dc4fe8a7116ea02a42df41f7856627a438a89fe8083342409b809f00320ce48f28041129e05ba020c0d70032010418c81ef194e2b8c98180fa808304dc02085f123ca174c00c8339064e0c3402581cd85a60d8c17f41c796de48d482b817a8083035c04f827d00da07340fb832704aa010403b83508083035c0fb81370032073411c85fd23ca01442e985fb0da21a6434d86b5013e16940e382ad0c4e254c3e281ff00824cbc5818c3d09e24af2020c525094e4cbc92e804083ff0ab45848c7318da310c2c380af09ce4cbc7ca4041804a4af402087b70fd24b4c622840b187507de18c81ef15c603fa0e3c1370032073411c85fd23ca01442e985fb0da21a6434d809f038e189c3e281f715b62dfc5c384f108124cbc95e41f7894e4cbc92e838d004a254c95e41cd826e47941b5831c838f2b845bb8ba10e2a2e12096c0ad0455049e5bb82b31411038e02580ad054e08aa070c3a91e41030e7b38f6f072e3a02053c0a70a4e041c7af40a185a6012a03fc35916d501ee0fb82ff05a2011a037c1271fcd015679182651fd1006605085d300aa0064037928280ab028402a80190bee01be912842e80ab01bc050801923ba036402a807b244a28fc21780bb054101560508019102e01bc8ee8055244a020402e8a33057501be0508019102e0874110820d23ba01540e681c7018648942e9827d00da0ce417880e30f521b342da867b0d020b2c1928407167201bc05e84c5025a1fc48d9811103fe00fc1ae828f00fe0bf4137826501c208647f642fd9db6098c1be8d291cf901fe1a4807f05fa136c4e889f500d627b217eca2313be01ac529428f85fa2d7a03fc9ef146228d405784db00fd041651e8a371452195414740e385e20bcc0508019244a174c5e580190142205c02e80e3064e47740e681bf038e174c19c869b0d324cbc25381a3092a369408240e3814200648ee81c7165e028400c91dd038e038c8fb86990621038e0508019102e0874110899101c50aee01d81b3885e06ca071c0a10032205c8ee81c7062216541258370803309f403680a105761b348fb85b70b32174c19c867b00960a9c04f87a901c60dcc59a915b194e088410f83430fe2076c6538009010203e400c437386360aea009c00700250aee05082bb0bee0dcc21742bb85e20dcc07180a10ba639c4653831915fe34241b58e63085e28fc15d43a99e460e3c79643738142038c06b825123ca08844c84367894a11f424584a686b307a41ac868d14cd0d560f490768693291c4ee8a2f1faa28820b6c375009501be2e9827d00da0ce42db806e81c7091c143821f043a083405085d305d60bcc178816d06320c941b985f723ee101c34c836706920ea41048089094e366c1aa82b3075a038c1d543ad80d22a9a1d5c069155a2a7c9298aa486ab0d5451b8a1f14764d9c4ed43a9848e0a1c175816d064a0d9c1b982f105e60ce4253837903420c5c0cf847d091a011a1a4c27d00da0ce472b81ef016a36a40d08d27004214b41a4437382da0c942cc824b02da0c645718247050e395c2178372874b122c333804a86e70c74123436b8abe1d22147c28f03ca276a1aacf2507490a3e5188a37145e200451e416d85e20bcc1758247050e087c10e8221014209f40368339051e05b48fb869b0d321b340fb8dd904ae0954185804709520324154856106d60a22064c611019211240a0416d851e0bc4175824706aa07dc110827d00da0a1c0b6855f07421664178821f043a02842e9833906e60bcc59080a086e717c412587f1063600621aac355051e091c143803f06ce0bc417982eb03ee027c19c80470b32129c246837308fa09548c543a593c2295c0358a24874319ec1868dd886ab02f4147c2f105e6091c14382210142174c13e806d06720d548fb8b5d0d361a643668dd904ae0c2c1d087110206129c24a844908f20a3a1d0c0a123ee1a6434d85f705e2091c10f821d0442174c13e806d067203dc5d68a87008e00f40a0856102420aa21aac0a105e20bcc1758247050e087c10e82210ba609f403683390b320d5438880fd0be20e840b6824b0cb20dfa1d0c09f0ba609f40368339007e12a41cf832705961a04096847c873f09f4036833904aa0c34010804b0222112c227863a86ab166417880a105e636941008ae306360d9c12385d30672129c082847d06aa140a082c1050916)))) (q (q (q (ReplayFast.packedGroup 6 0xd3a03dc0170106091c106820300f607246ec86cd00ea17d433d85b70b6a02b402582a7045a001c97c8b3b019501ee12381270e220174061808305e20bcc08b84a90bea1a6c4bb807a81870c6c12380171a124aac123805d002e001c0088b3b25da030a093c24700ba0b6400b92f9024e091c116852b0a6a47bc3e38192824f0c6c12380db9a124aaa067ce331679020e041801701b6033c6754101802e091c9b58ce500c1038607082c1053a0c22070c2b7053e27ac50e8a0b03d6285a067c08305ae033c07040e38922007a067c083063e033c0fa803d13062a1c0b98101080e038a092c1970bc2178c2f28263211104860128aed17b613c460140e381060c7c189832105d6038a070d0e70105033e0418017019e036e1758ede819f020c190808303ea0ccc02180e101de036c05980b503360684023849123d214ac29d80cf025e1d3c25040db8242036c04181f501c2101c07141218626020a02cc0590449038e00b92f9044a08f40da829f16662b3459f8b45166e19540ef924881c3010c00b82831072098c29a87c70e79036e1758083802e347c0418cea80f70554139807a81a307bc0d140cb802e091c9b580af96b609bc03d4083802e404412382d9002e4dac0218da501060a32021c01716b60d1413192ef0085020e3e3803d0a5a170a011c47b0a09006667b81bf0031007e07b80ef008d00665ac85350235005e00c801f0046005c91285d30026020c01c80d1047206ca011c019003e005c0578023010e0bec08b8013010600e41c140af8032007c00b8805245a3a6434e86a5022e0b740484023a45a3a6408b85d705c6264200fc01f064202bc00b8019100a48b474c80cb0baa16f4011401f815e007a061c04304ca01ea057c017102e008c02e83711b4a018617e826f04ca0df402a83971d45007e00b801f026e008c148804185de045a011c0170545007e00b8019100a48b474c8bb70545005e00b804105c2008c00b804105f6045c009801f003208e4030808301a200e406c4061802e010417d811703e6008c00c833901ae01dc1408295239214d4693825f06be03fa009c0110025010600c801700464bec0434023802e0bb400b80232336007c00c8061008101ee0618a99073a2a42030c0172336007c36991f704ed016e02d83868083045c1ca83b31c4202242c3858300c201a45024023802e439c97d8017803e01ec02080af002e036c16d802281b7174c00c829523ca036c11c80d101b325a4139827101c1008e00c80af0472010403d801f23ee1b3414391c90a5614d401180e301b24d3c2d889688047005c057807b003e47dc36685f704fa01b419c807701f20a04193825f02e2076a00bc07b003e47dc368869b0ba6006417f8121003202bc00f807b0ba647dc368804105fe088c98482c7047217f428080231c4212a41b082110452117c25380170ffe0a2c1b4838f0ed21d04161900904e2434a082c3270a0e140c23b817a81c7049c15682af147902be00f807b015e49ea06cc57704d902be020807b003e47dc36686d10ba6006413e806d01ae2d7472b9257064e095417f82230952129c39f8a6f08f202a601f8020808301ec00f85f70132036473582db01b201ec00f91f70d9a0c5c04c86d10bee101c00c80af015208f4093877b00823c945a38b6916da1e844fe404189323c9402040af84fa01b45ae80af06a1036603d801f23ee1b3418b80990d36174c06c80e3017a067c0828121a5b20a52082c07b003e47dc3688339050e402c02340e38bee39ac13e806d0672035c5ae80f7008e02bc09840d9803201ec00f91f70da20bfa054c01900f6007c8fb86cd062e036410480a881b300642fb833923ca2d7407b8059045614ac8f7834480f7006440280d700f60364216823081b30064402807b003e09f4036809901c62a1c05f92f9059e00f408282db01b1041600c880503e2035c19c8fa3052a1e4c4ae834481c709f4036819b016a0d4206cc01922ce026400f80bf015f00f41a2409d819a011c8e2819d0ffd01ee00c880501ae01ec0f7809d085a03fa04ec0990032201403d80d707de026400c880500f602d413e806d03de0ce406b819b008e04c4968853504cd01ee00c801f013a01ec97c80af05ba006440280d901ee01ec97c8099017e00f401c80af1782045c10080d7003e0ce418d8345239a18e4025867f0359036600c8099017e00e401e8d5500ba2f02057c2010132006440280d7067202bc365812d04f102be00c8bc1045614d4395407b8032007c03d809d885a2bf43c3406580ca012a03fce21011201fc1cb88e104e23c8a03dc327061a0c2c12a8257003e2a1c05f92f9007a00e404e8019100a035c16e81170dae158403d409d8032201406b827d00da0ce404e80f7008e050405782950d56032c09082cc815f0064054d1670689027600c880501ae35548b383a280ff09bc1398e211a96022203dc27d00da0ce40258295054e15d411540658c72129a030c9d3056e29da020c9fd00fe2dd200fc5990032007c18d867d0cf60c84653801100c20104402406184fa01b419c85d30b6e038c59a40418636329c008867b0cfa0ce403a809d057e012a00fc019026e342400f8313194e0b5c5a8401f9a1204dc04f8019003e010418c81ed194e03640998b508083007c0a180410b3217042a481370ba6169412480190672) (ReplayFast.packedGroup 6 0x4c0c976805480870104044804300de0184198808280c3010c03787a700860104037808900c2045c04085fb0d42020e01c80bd0176067c19d8e7080c31b4403080819cd6056c738406f811201bc36680430082005c04185f7066217d40408f48810702240378043002a010400b85b70cf64d3c04180ad019e045c02a80530185033e020808900de16dc9a780830b6a19ec3668043002a0c1406e804a81871b34067804a8103173c2f382df16b20c2c0f3406f811201bc07185f680df010c0448041002e020406e85fb0d4201bc056d2ed013e1664061406f8082064405680550732014c037803b1ca5037602180890082005c35885cf0f9e0154976809f01872d6410740818086010400b8adf0106048402a80c3008202240218adf0106044c00b805305ee020406e85ef0be234248f48db326c2123c254804b08fa0d1c023830f097a164a061c0410086005c56f80830242015417989090082005c0218adf010602242f785f1080e017c11d8d091b66123c061804b0c9a056c792883703ca4c3c92482d918310486976809f0b322d640f340e3885e010e1798117008201e4039807d0112005c02187df01e603d407692ef1c7217ec35086cd094e038c6ec90210621038e059868b0645010e1798117008201e404480430d9a17d4340867b1676015c041d35d024d015e03e85f500f22cec041404385e6045c020807d0112005c0718f490bee0cc41ca820506b6032c07c80f1094e0714023848d098e010c0828121037209c41378f968087005c0718f4906b608140208089066217dc07c81c501960bcc03e84a701e2011c24684c7024601cc03c833f022e17d435a8407072a0c6408e84c925be04940218057077a16c43ec41258082017c00b8f250a3249cc3da87b7052e2ab43c287e90249038e1798117008201e403e8089002e038c1ad80cb25da027c9ae80d3094e05040a386b50d361b542f8816b13ce010402f8017020a497409092bd057a254c14d838d0265048601281210086015c14d84f11605051e2fd804b01f20dd4023414183de051c0b6804681c70bcc08b8041011205046ec80a30d3217c46e1831081470cd403c807d0bf603e407884a70d16038c18180a3008e35741ba919c82830bcc020807900e601f4044814702820ccc0508054828f07bc34d85f102d603fc0f7868b1a1205cc731932f2595050604481ef05e6045c020807900e601f42fd80f11676129c34584a9024e0b9c15c804701460dd46ae919d09ee05f2092c5b1024904ce98a8bae824f167c6c2826f1a4101567a4804115be0152092c12725a604945e8412798ce4d046144125a0264b4c626411d85ce068a044c2f30111038605983228113010400b808900fa0bdc68f409586260962044c041012a022402f801705d60b647108f790516047474a864101c2101c4ea812918463c9460a40cb8b42032a08ec2b50b0607e2070ce210f0e17940704095802e010404a807d21ce347a04ac095008200e400b8d1f222639c451983330f66013208dc0b3065504065728212812b0bac04a40e3860604ec0234095808203d40448095024a084c070c01725e9025600b8041040a026412c82ab06322a1a044c0170112347c19080170112347c2d2831f0626038202ac0ad00de0e3c02a4089802e04dc33d86810cfa0104044831b250e2b7c056804100fa01bc1c7809480ab0154131826f1e81025608b84a709520d9c23e804b091236441318dcc811304dc34080410cfa19ec03e8da5014a045c10a808386ce012a03dc095017d0106020808324f6010400b808913ee0c840448041002e020c4fb842f00f5001636a833306260bb425484a708fa111c00283a4819f059c1c58631059501be037826304de3cfa065c30d04b502b61be826304de3d1a044c08905b202b418d8100815b005c12382d926d602b4044c0410f4e0222061c47505664e0a044c017008202f4684819f033601fa02bcc3d05362f6a021cc6d0536300a020c083008207bc00b831900860cc402b871102923d2202bc083008617dc198804106320c7c00b80b3016a066c00f825900ae086c196828c80af091c10182f105e604ec253404380820c940218e571a12015c056404380820c94684819b014a07bc6d282150056010a030c0610bf501fe123820d05b2072408d407b8daa4a0c030cb8b0c41010603d808300c2031c06180410112388412180171e920d6c04185f7080e06641a783270ca2072c54e837900fe0e5c2748df501261ed423d8785246a06e44788271019d030e0418061018e010406140c78d9a031a020c0410729030e04185f725f20294198807b002e0d3c32880c300ba0e1c11e81cb04c2057407140c3851a06f41a240a1862a2b041c44061818602bc04180fd0be22a4c03d801701420c8418d867b0b6a086c12d804b00c215cc126811c8143030c0578e6f1a1202840fa802b015902be0e081d101f502b6030836b015d028619383350106030c07e8d0900f6005c32885f11526169406582ad053208f45738227015a0282065c08301fa01ec00b8651064e0d3c2038e6f0b4a072c54e80ad09d238cc1888b8d06b6071a061c01725de029404192f901861b3403a867b0bf6032c6d2859b0652098c676839d1ba9030e97c8d090185032e04185f11b4a0c5402140c39b4a0e2402140ad802e193471c84070ace)) (q (ReplayFast.packedGroup 6 0x17da009c5010025018e038817102f20c9a009d30302620b52008c01305ba004407b80f500261b4400b833123ee17d42e8880d00da19ac1cb81ab1afe4384015401180222a12030cb4916fe2de459b810b16f5004610280130da218f400d80170bb60d0403091f70bea388411382df047a002400881d51afe01fc2a687e50b12453c1b787d308be11e439387d10416465a030c05900261b441028341003603c407c91c923ca018498182df0be9016600b8d251bee09d46c3401980561f92009c0190026006c00b833100c619ac912806d00b20c7c1ca92f91afe0e5c0d5405980fa0b6c03680170cd6016497c8397073a06ac1c4852b23de01e484f406d802e29e202cc0ef01ee101c05980b50336007c3c98059025e08f403688cf117a110446a407d894e0bfc09f801f204200f4053805d0151018e03180190176004c03e80c68177026410280ef01ee2d7405d825d000e14d41c4407d813203bc07b8017017a01f406680be80fb005c693852d00f902f604c8205002e02f409740c78662031c00c801b05fe402c18b801e817f02fc05ec03d0fc902a600b81ab0f1201e41c88a74814f129c43c82fe813b18e416a4081802e37146fb826b1b0d0066542801300364cf4063801900c70c4c0314019950a020471085fd0e2239bc0578017064e0c0404e814324ae07c40b782db1576035400c858b0a6a14b403f823d00560754082854d0fca0db423c845f023e3ec43548faa813b027402e82d505fd02762548017014d020638880af1cae035c040401381ea2a140098335061603e4078804702a203d45428013066a0c2c18980f901e2011c00d900b05fd004e07a8a85003603c407c8063015238841988205080e005c0638327017a011c0dd8149033a05dc0b880132612027455580c916fe161c64b40c99512039a031c01b00c6179c1ca40bd950a053c98182ff05a236d2054cb5d015102ee04c935b065a075a054c25b04b214d44f1408b802e06246848e630bfd02260c485fe80af4d7402b40738cf616542e0401b85e6006a01ccc1d19162f6c2208c7a80370bc4039801b007248941238089074e193c2fb80b7041a072408680da811301cc123805d003600e491284a7011208340e482030166066c05a813b003d0226123801725f20b64116852b00fb47bc3f24079802e187a039c2eb00f2006c810803901ea17dc71c80ed01e601cc03e85fb0d421b34345811b00a901f607a85f7002e36940c5401b80724894045801b00fa496407e80d50be2091c17280a88037022c00d80fd0be21c4401c9225048e12a402e80890abe170c4bb800705a602a2044c017011102de36680750bf5006e01c801b1c72022c0c487c51b86005c188837b016e2bdc2ff40b79b8601e40b9833d01fe35740f7824f09861a046ec40a380ba17fa00dc08b0be201cc01c805701422b7c07c85ef0036028a02bc0171b8a4bcc692401b81162b7c2f785f1002e006c34593770d0219ec1928a6b00ae22846ab8d25031e37ba051c4a9094e091405d80b70146376205bc4a9094e1a0405b83670af102ee03c811d05ce13dc23b8d5d067a04e408840b78d020b2c224847c815308340e4822d1582081a04fc18d07be0f1c7a8408b80722a1203fc5630ad615a41c49044807300e403f92ef0116369400b8b5d0fc9022e97780d70132166403e807901e60a2203fc0390b32027c03f808b01fa1c4454985f10152035c8f28221043a087c72b83a1016e092c6ec803f073e12a205bc5f126ba08141bf82ca815303f42f8935d25da032c00882d9040e091a045c03900fe09148f2807301164a1c18d80a8815b400c86290911f6a433456781070ab6149a054c017031234241c485fe811716645ac80cb013e4d742f885ef028d01fe03e81f124b21c4406b806e80730bc401c91e50bee0ce403f821f01ae03dc04c8221040a0cac12885d3072a0ce42fa86cd062e011c99e8201040a37645d68257007a158415480c9020501fe01c91e5043e035c2e9820524b2091499e85f50e2239bc72b84a916ba1b346ec825512ee0dec054403985d60bc42fb80390f8e4d6c3ef80f70a6a0c2c03f40398bee12a422f84a7267a0cc41ad80cb002e031c045830106160c6492e81050072091c388805d014f25dc3f2403988fe017c07880f9008e048c246803912de00944bd8a112036297c581408b9c42005c0ea854d05b20d6c06f822f04b609646ec8ce50a5a022c0c28081048e4d3c24681a7014e0ef4293810702124232053c54d015a029c78f40ad805a02c437586ef0df61dbc8bf80b7213100e684790c9007242fa044c05d0fc902060f78319029101561888326808743741d3404182e647d201cca150f2a4d4a00bc0170082010c02a80390102021c4fb9113066607cc08c40818086005c020805501021f7c80880f506264d6c080408381e600e404186268103010402a80f5008608e400b808125de369405640818112010402a80f501020bec08b9282815b180423782b105324de45ff408980aa010401c80430c4e03d407980810666020e810804c8103010c02080551b4a005c9778239046d01560208043248601540ad804080c305440ab830b0291015602080432606005c02a8f4904ba14b411c934f01b1015603081f10086010411c801702a20154037d2ed013e4d74069804680c3010c00b80410472) (ReplayFast.packedGroup 6 0x76003838a802700142174009802e004c004862700a6021c07a8de91bc20e4c6f94013810e020c0044011833e066c023400d80260042004c017003a003401d8009269e4ad498185010a5a117c96f8479004a11343f140258c1e00941f683d51ea100960e98fb6803b2b7c00640138b0e0174637400d802e0032008c05d16e5003601f9303001200449bb80248013005c0438af30fba004c01d81730a02021403f93030012003200cc6a500ea0152006c04f150a01647108db5061600340e18a6907263d3c13a90aa80274c0c5798013001208a42b0863d150a006401c8059003a2d0c239918106c61dac16f87d71c7e0b32009d3030026002402182d700622a12021c2ff2606129c31c887922ea0e045424031812a0bfa009c08725f60bfc009803b002e00c2009c7dd2606005419786ab002500c6018803f807e10b2018c4a7014621e2004c017007e3684028804315be021c02682dd0d9600249818075172a4bb403685a5007e00c4324875306c900c6177840700a60e2c24b936115162f546428c3700622ac2004c0870012012a021c051010e01340db8649008501460288321009901762c2858316e9014617f81a5010e0bfc19b82d30086013601f813680974d2c028934901ae0a4a021c07506c900fe002808680730a2c0ea403183c600c200ac799002900c62e48806805700146754025813e063485683d31ea500767fb909f04ea3d3200cc017034d00460088f5b24363d4a008c011212e0fac85d401187ca0f7c84f400f83ba293446186231695003607c80f1008d002e05980b50041002698180910cbe329a002c00505de001417a80110012002c0078da5003617bc00680050da2005c32480188037029410a40199b4a03dc684804b00e600ac00c400f80220024455868b000a006c2af800e8037002c00286d1001a0d2c1d3864f0bf604349a8400d809a002e00280110016003424e9244801b002c00880091a12005c006805700362a5492b401b8d1601dc0788030801b03f40ad800b802200244558d09000a1b4400d8017004a2a4c00e855f06d601cc2e09225022a165c1138b3b248a02bc737823d000e002c02580a10c5a018423d8063001a034459480c32189007601c81ef004a005c3f2800900223424002801b002e2d7439a8385047a122424b8a8b003900e601280110012342400b80af1cde0062015c30f064e05dc8df4025804a0044004808a804b017c00880091a120014368801b002e101c2f78adf2606398c02b9377004a012c5a1922500e20b74053802b092e010c01c8a89153e4e34621402b805611b461b8a89190500ae26484fd18ea12ec54540258c920012004c00905ea0012004c02b004a002400880050da20d2c1d3864f021a02840c08d548057009400480a50022001433d86d1002e17bc6d2802b042a012a015c62b0c5a0e143f24025809a002605b8011000a17bc02b839a800b0094176803f002200ac6d280091a12001400b819b25f20e243f2403f802200ac6d280a50012342401281f1000a005c10a8018805700440048d09004a07c40028017015e495c73787110056035c03787e50abe491403c847b2471002601282ed001202da006cb4d167e2e4c5c3840908810026008867b0b6e16d436680050bde002419b804b054e003459d803e801300442f784070d0219ec2da86cd004a001400d801700ba2cec6d29245000e00240068057157639bc388845f247204b49bb80a1244a131403e823d00c202b406180651512139c56940659732136c56d405d8cf6005c02e80a5064a4be410a80ba80bb005c02b925701aa0c543f24025802201742af8073004a00146d28a9300220cdc0c085f100c9017601280050022022468480170fca01748f4809d0709022600886cd0b6a16dc33d80b7007f0cdc00880170bde012c3f28af7054d00960028089002202a400d86d525f60c7c18981f506663424113823d0b4a005c01f81811b4a157c1b68407049639bc039845f0b2e00ac23c847b098e02b405e80bf018600942788ada81873b541cb90a6817f2e9c53d8b5317422b845b281290d822ca438640bd94e62e145bf901f16f900fe25384a9007e11f424487e4807f12a4345850308ee00fc97c80bb81421f9201fce6f0e2203ec01f81111006035401040a98642022600d82fe80fb16dc2da80c3026a01f4154407f80762e6a03ec6350af1018e26284c708ee1162021cc1b152e3034095827e800b001407a80ed0086018c03e800501da03d402180630bf61a840ab407d8d62055a031c005009b03d402180f3003606240264005802200142f780170f9e0222002c011000a17ec366808a8063018c0ab400582b601f490280110b6e14bc29680f901e217c402b84a7000a18e439f813f0096093c2918046800b004456f807d240a12a422f85b70a5a14ac00d930326ee101c02f91c923ca0bfc9768005063e2054018407d8022006c981937715e61f7407c80f115be17c4203805700be01cc025807d0b821d24684854b094e12a4731924b0c72117c17f8313063e124c0238183095600c600b807101d2029c03f8ad100622b0c78f4031802e00c41b487690ef209a46d88ffa814f284c1c78f4f07a6428a03fcb8314e62d249878b7e80fb16d4153832105fd01360528627042a013203cc07300a901c600b806d9e9a2a6c7fb40118022))) (q (q (ReplayFast.packedGroup 6 0x1c3b94001803a008401480011f22450481a8fd108e244fc0028efd008e08bc0d487250dfa1bb400792b5009e037c001400f87ae073c88e4005a06a090481a855b1f223f44238818f0a4e041c86c40018052007401088ff08be00048e680510ae2453c02f80051f4a3acc81f8fe30c0607f4022800f039e4092007c10906a6023c30486de800b23fc22f802100520004028801d239a15c400780170031000647f845f00520074010847f000a00b40008f991d1e090402f40018042007401488ff08be11fc002802d229e126401581cf0062023c1eb84ad000200fc0178109031e00940728ab50dd201a4058400187ae0002018d125224e090402e402b9d3a00ac7834001802e3edc3018109000221da016cf2f1f4a40fc015c1090c06110c3cb86ff02d1001647f845f005200849a7803b00a6011c0278533045e0154017802b1e5e3e940c7802d000a0f5c0e7805c805f3e7401f818f000a0f5c0e79126805708bc0138f1704de3eda014c01d00423e5c81c9147227623fc301845f1fa6450c084802908fe110c3cb87270a5206a40118f00805304241a99039005e07ec8e6805120b61c6c780804503521c7c3c7808d0db20f2c842808f0956061c890401d891211e400e40218042014c8c4934e8043024c010804b0026005c7fe4021808611ec23c845f0096004c010912f1de644a4895866d0a521c8c3eb80c521a9008601491ef0a5a152405283770056008401f91371df60904105871f0f1e02ac36f8357223612ac8d1402186ee02948f78549005600a433680311d3600847e640318062009a015c02922623bd489a8fcb0482082c30181090a4e1c7c391935703b21e3c3eb83cb088600ac0b2933b0e1e0652021c47b08be012c021801300b640a413a8f8480b7016c7c38f271d0e3e2c7888241004d016e00b90bd1ffa19b400b82e91f5d010e23d847900863e3413a90308087012c22f84790086016c0098275204d016e7948f931d1219b429487230fae03147b0404f809e1264028405583de0c1a028d34f0a5636ca021d03304ea3e3a00ad1392266005422f8479225a009c7e7401586da0dbc47f852b000e4d8c896400f9dfa3a7478380271e01003602a8728800b0144589800d15f6005c39c8175001e00144f8400d80a2010c4f88005001a2c5400a8a648087016c57a8051002e2c4c36084292662010c1708a6480b70184532805b00c2299400689f100a2005c0bf8b1280c304a458980510d82383400a89f1000a2c52028c05113e201840068a6480c32c4c00b8061162a018c5958afa80c7018458a8b13162e0b8c57a812905f2176456a405180c20194028806280cb2c4c00b8afb15120184007406386422c62030c061162e0b8c57a82fb14ca04a400289f105f22b540338b1303d2005c9898707027a10a48b08b0a80c32c4c57d800509e627c202dc2ed15f5014658a8b130856005c2d68669026e037c21b4015802e2c4c0288014804f00cc02d40199f6e4304013801880bf3cbc78b8f9d229e016c7c84019899200647db90cf00b6401202ed0251f8e016e0d487250dfa1c7c3c7858d079613748bf40558dca004c00b8144808701a40f087b90f761c1409e814b0362015200cc04300323ec4231803e8033010c23284712185002e00c800a809b00640264059803201ea02bc019062901560f092768097012c572405183ca076458940158bda160c2138014801308bc004823c808f00ec0284023845e0022000c18f0dfe1bbc39380030002019c0d4401b8c0611ac0848c0a8033005c6fd8d871aae00cc00d81c90ab637cc11a87e10e461f5c6ed8605003218642388def207a011a00cc1c91b0e37cc11a8d57041a1ac4350833300aa11c4011800d02b6091c2c18bcb0031008e6ab805508e237bc31e8023254237b202ac63d1aae07246c38df3046a00cc3f0871f0e82008c6f68ddb0586396c3028107003611e439187d70e4e15ac2ad81fd066e0ce419980c526ae19a40a182ff00d6255c34b871d042e094c6e240238392361c6f982351aae00cc3f087250dfa1c7c3c7801b0c0611ac2c6835722fe19a425584dd030a008c6f7401b8036011a028c0530afd013e01d9292809b07bc070404b800a28fa020cffd012e425a014c02900663a6a01fc0171f7100ae30186e0804309042c6401f848a002200ec36d06de14ac00e4013802610b200ccb7323a22e7200ac6911f41003e58a84271625002e005800f0c9e0e9c07e804b01fa091c16c822d007e14ac82a40119da60e5c852400b848e087c0078e7b01fa00541758a87001600f418e400ba042002c0108bad01320062006c15b03e20bb4178800f01fa01340069271148100360ad8153002200ac052800d042a07c424c819b003e016c6aa401182b60034027815308f247bc2998011016a066c08880408023003402791ef0a5a36940a980ef02b2349c0408010809f003423d8e6f2471013600280c120210036178800505b60bb40ad849d0932003c8fa80d501ae089411e846f0019003e002842c801b003400788fb15e100360078a9d1e4a00340268b74801f2e7c56d8b71173a160c007404d8a4210ec3dc8b4b0fe6043a025c10d01d5011e02b8058808742fc7d9846b219100260ad8008807f08cc39a40398072487485b4039957e3d341ed8f5280633ab47fe90b904823b4a012c1770981) (ReplayFast.packedGroup 3 0x147fe87e10e461f5c9a6908a800b0024823909708e63ff40209097006e1f8439286fd000a1eac84540059da606140028039013602e2002d09708e6190401b87e10e461f5c38f87410af607ec2ac834d1bce132484581070c0a031416182c51c561f0c164816303b2169c006880b140e01240464003a16a42f47fe80271f5d000600091ef0a5647a42999271007a000c0298051009e03cc076804d00b1000e00980011b4a00841428003264a08fc5504003804200046d28013050a17dc81e801522a6002c237400180420074000847b11fe491400b90c0800300042af85c3000e000c33e867b00ad000e000855f0b86)) (q (ReplayFast.packedGroup 1 0x393c0118faf1ffa42f40d487230fae1c9437e871f0f1e42e42a88033216a000c00d847b216d001684b8faf073a42f4769801f212e11cc01a85590012) (ReplayFast.packedGroup 0 0x12c00b8013000600140008a40800b42e40088003a172001401d8ba30076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28591 : (runProg 6 (evenMask 217) (s28591,get4 s28591 0) p28591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h86 h88 h90 h92 h94 h100 h102 h103 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28591 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R (R Z7211 u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4776 u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1999,(R Z5504 u112 112),Z1999,Z1999⟩,⟨(R u49 Z2917 49),(R Z6411 u89 89),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z189 u100 100),Z4104,Z7472,(R Z189 u100 100)⟩,⟨Z1148,Z4955,Z1148,Z1148⟩,⟨(R Z2211 u44 44),(R Z5797 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u94 Z3223 94),Z6721,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z404 u88 88),Z4348,(R Z7766 u116 116),(R Z404 u88 88)⟩,⟨Z1447,Z5143,Z1447,Z1447⟩,⟨(R Z2397 u112 112),Z6006,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3432,Z6879,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z660 79),(R Z4604 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1774 36),(R Z5282 u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2661 36),(R Z6170 u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3675,(R Z7013 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3927,(R (R Z7264 u82 82) u122 122),(R u65 Z34 65)⟩,⟨Z950,(R Z4829 u102 102),Z950,Z950⟩,⟨(R u36 Z2043 36),(R Z5629 u103 103),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3023 63),Z6554,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4154 u102 102),(R (R Z7530 u88 88) u122 122),(R u65 Z239 65)⟩,⟨Z1187,(R Z5004 u103 103),Z1187,Z1187⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z5817 u103 103),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u127 Z3252 127),(R Z6748 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4448,Z7813,(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5178,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R Z2479 u44 44),Z6042,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3489,(R Z6907 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u94 Z717 94),(R Z4648 u103 103),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5309 u112 112),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u113 Z2744 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3721,(R (R Z7044 u74 74) u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z88,Z4006,(R Z7293 u88 88),Z88⟩,⟨Z986,(R Z4870 u102 102),Z986,Z986⟩,⟨Z2104,(R Z5723 u102 102),Z2104,Z2104⟩,⟨Z3082,Z6595,Z3082,Z3082⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4206,(R Z7555 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1248,(R Z5035 u103 103),Z1248,Z1248⟩,⟨Z2343,Z5846,Z2343,Z2343⟩,⟨(R u63 Z3270 63),Z6783,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z562,Z4496,(R Z7842 u122 122),Z562⟩,⟨(R (R Z1629 u28 28) u30 30),Z5219,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2536 113),(R Z6091 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3553,Z6937,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),(R Z4710 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5452,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6286,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3764,(R Z7139 u74 74),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z146,Z4048,(R (R Z7398 u88 88) u89 89),Z146⟩,⟨Z1075,Z4906,Z1075,Z1075⟩,⟨Z2141,(R Z5743 u112 112),Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R Z6691 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z365,Z4243,Z7734,Z365⟩,⟨(R u92 Z1426 92),Z5072,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2360,(R Z5958 u74 74),Z2360,Z2360⟩,⟨Z3324,Z6841,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z620 15),(R Z4538 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u36 Z1724 36),Z5255,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z6132 u74 74),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3617,(R Z6965 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z763 15),(R Z4747 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1938,(R Z5480 u102 102),Z1938,Z1938⟩,⟨Z2872,(R Z6366 u88 88),Z2872,Z2872⟩,⟨Z3830,(R (R Z7185 u82 82) u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R (R Z7218 u82 82) u89 89),(R u65 Z20 65)⟩,⟨(R u22 Z877 22),Z4783,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u36 Z2031 36),Z5508,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2930 49),(R Z6422 u89 89),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z193 u100 100),Z4118,(R Z7486 u116 116),(R Z193 u100 100)⟩,⟨Z1168,Z4960,Z1168,Z1168⟩,⟨(R u108 Z2217 108),(R Z5802 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3234 63),Z6725,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4355 u112 112),(R Z7775 u122 122),(R u1 Z415 1)⟩,⟨(R Z1471 u30 30),Z5147,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,(R Z6018 u116 116),Z2401,Z2401⟩,⟨Z3437,(R (R Z6884 u74 74) u82 82),Z3437,Z3437⟩⟩,⟨⟨Z678,(R Z4616 u102 102),Z678,Z678⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5289 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2669,(R (R Z6182 u82 82) u89 89),Z2669,Z2669⟩,⟨Z3683,Z7020,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3971,(R Z7274 u82 82),(R u1 Z38 1)⟩,⟨Z966,Z4838,Z966,Z966⟩,⟨(R u36 Z2048 36),Z5658,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3045 127),Z6564,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4168,(R (R Z7536 u88 88) u116 116),(R u22 Z261 22)⟩,⟨Z1191,Z5009,Z1191,Z1191⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z5823 u103 103),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u127 Z3256 127),(R Z6755 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4456 u112 112),Z7819,(R u15 Z518 15)⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z6050 u89 89),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z6911 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z728 15),Z4672,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,Z5432,Z1873,Z1873⟩,⟨(R u22 Z2762 22),(R Z6226 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3738,(R (R Z7068 u74 74) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4018 u103 103),(R (R Z7317 u88 88) u116 116),(R u1 Z100 1)⟩,⟨Z1023,(R Z4877 u103 103),Z1023,Z1023⟩,⟨Z2112,(R Z5729 u103 103),Z2112,Z2112⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z6619 u116 116),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u15 Z314 15),Z4211,(R (R Z7563 u88 88) u122 122),(R u15 Z314 15)⟩,⟨Z1355,(R Z5053 u112 112),Z1355,Z1355⟩,⟨Z2348,Z5868,Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R Z6790 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4508,(R (R Z7852 u116 116) u122 122),(R (R Z588 u28 28) u44 44)⟩,⟨(R u94 (R u92 Z1645 92) 94),(R Z5238 u102 102),(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨Z2541,Z6096,Z2541,Z2541⟩,⟨Z3574,Z6944,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z749 79),(R Z4720 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1926,Z5459,Z1926,Z1926⟩,⟨(R u63 Z2815 63),Z6310,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3771,(R (R Z7151 u74 74) u122 122),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4062,(R (R Z7408 u88 88) u116 116),(R u36 Z159 36)⟩,⟨(R u22 Z1082 22),(R Z4917 u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2145,(R Z5747 u112 112),Z2145,Z2145⟩,⟨Z3177,(R Z6700 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z377,Z4252,(R Z7740 u122 122),Z377⟩,⟨(R u92 Z1430 92),(R Z5093 u102 102),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2364,(R Z5964 u82 82),Z2364,Z2364⟩,⟨Z3372,Z6849,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z631 15),Z4543,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1737,(R Z5260 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2597 49),(R Z6140 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3632,Z6993,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z767 15),Z4751,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,(R Z5485 u103 103),Z1942,Z1942⟩,⟨Z2881,(R Z6374 u88 88),Z2881,Z2881⟩,⟨Z3847,(R Z7193 u82 82),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7249 u82 82),(R u65 Z24 65)⟩,⟨Z924,(R Z4805 u103 103),Z924,Z924⟩,⟨(R u36 Z2035 36),Z5602,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2961 u89 89) u122 122),(R (R Z6446 u89 89) u122 122),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z206 1),Z4130,(R (R (R Z7498 u88 88) u89 89) u116 116),(R u1 Z206 1)⟩,⟨(R Z1177 u88 88),Z4964,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2224 108),(R Z5808 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3241 63),(R Z6730 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4364,(R Z7794 u116 116),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1499 u89 89),(R Z5160 u102 102),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6023,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3455,(R Z6894 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R Z692 u30 30),(R Z4625 u103 103),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u36 Z1822 36),Z5297,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2719 49),(R Z6198 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3701,Z7025,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3980,(R Z7279 u82 82),(R u1 Z42 1)⟩,⟨Z971,(R Z4851 u103 103),Z971,Z971⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R Z5676 u102 102) u112 112),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u127 Z3056 127),Z6572,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z269,(R Z4176 u112 112),(R (R Z7543 u88 88) u116 116),Z269⟩,⟨(R u22 Z1195 22),(R Z5022 u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2312,(R (R Z5832 u103 103) u112 112),Z2312,Z2312⟩,⟨(R u127 Z3261 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4468,(R Z7827 u116 116),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5209,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6068,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3527,(R (R Z6916 u82 82) u122 122),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1880,Z5440,Z1880,Z1880⟩,⟨(R u22 Z2773 22),Z6234,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3746,(R (R Z7089 u74 74) u88 88),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R Z7359 u116 116),(R u65 Z117 65)⟩,⟨(R u22 Z1032 22),(R Z4890 u112 112),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2121,Z5735,Z2121,Z2121⟩,⟨(R u63 Z3126 63),Z6648,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4224 u103 103),(R Z7590 u89 89),(R u15 Z320 15)⟩,⟨(R u92 Z1375 92),Z5061,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2352,(R Z5887 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3295 127),(R Z6797 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4520 u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5245,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6108 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3589,(R Z6951 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z754 79),Z4733,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1930,Z5463,Z1930,Z1930⟩,⟨(R u127 Z2837 127),Z6320,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3797,(R Z7161 u74 74),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z172,Z4078,Z7446,Z172⟩,⟨(R u22 Z1089 22),Z4926,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2155,Z5751,Z2155,Z2155⟩,⟨(R Z3200 u30 30),(R (R Z6706 u116 116) u122 122),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z386,Z4324,Z7746,Z386⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5100,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2368,(R Z5978 u89 89),Z2368,Z2368⟩,⟨Z3392,(R Z6862 u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z645 79),Z4548,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5264 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),(R Z6155 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3652,Z6999,Z3652,Z3652⟩⟩,⟨⟨(R u79 Z789 79),(R Z4759 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1946,Z5492,Z1946,Z1946⟩,⟨Z2899,(R Z6388 u88 88),Z2899,Z2899⟩,⟨Z3858,(R (R Z7199 u82 82) u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3895,(R Z7258 u82 82),(R u65 Z28 65)⟩,⟨Z935,Z4810,Z935,Z935⟩,⟨Z2039,Z5607,Z2039,Z2039⟩,⟨(R Z2989 u26 26),Z6540,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),Z4142,(R Z7525 u88 88),(R u65 Z226 65)⟩,⟨(R u22 Z1183 22),Z4988,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u108 Z2272 108),(R (R Z5813 u102 102) u112 112),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3248 127),(R (R Z6735 u74 74) u89 89),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4426,Z7801,(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5164 u102 102),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R Z2475 u44 44),(R Z6030 u74 74),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3463,(R (R Z6900 u74 74) u122 122),Z3463,Z3463⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4636 u103 103) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u36 Z1830 36),(R Z5303 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2733 113),(R Z6211 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3710,(R Z7034 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3992,(R Z7288 u82 82),(R u65 Z62 65)⟩,⟨Z977,Z4856,Z977,Z977⟩,⟨Z2083,(R Z5719 u102 102),Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z6586,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4194,(R (R Z7549 u88 88) u116 116),(R Z295 u102 102)⟩,⟨Z1200,(R Z5026 u102 102),Z1200,Z1200⟩,⟨Z2326,(R Z5836 u103 103),Z2326,Z2326⟩,⟨(R u63 Z3266 63),Z6775,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4480 u102 102),(R Z7832 u122 122),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5214 u103 103),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6079,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3538,Z6930,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z741 15),Z4700,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1892,(R Z5446 u103 103),Z1892,Z1892⟩,⟨(R Z2800 u102 102),Z6256,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3760,(R (R (R Z7094 u74 74) u88 88) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R Z7392 u116 116),(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),Z4901,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2133,(R Z5739 u112 112),Z2133,Z2133⟩,⟨(R u127 Z3151 127),(R Z6663 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4234,(R Z7621 u89 89),(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5067,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2356,(R Z5942 u116 116),Z2356,Z2356⟩,⟨Z3317,(R Z6804 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4528,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5250 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z6118 u74 74) u89 89),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3613,(R (R Z6956 u88 88) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z759 15),Z4739,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1934,(R Z5476 u102 102),Z1934,Z1934⟩,⟨(R Z2855 u103 103),(R Z6346 u122 122),(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3826,(R (R Z7174 u82 82) u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z179,(R Z4088 u102 102),(R Z7458 u116 116),Z179⟩,⟨(R (R u22 Z1100 22) u30 30),Z4935,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u108 Z2164 108),(R (R Z5791 u102 102) u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3211,(R Z6711 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z397,(R Z4336 u102 102),(R Z7753 u122 122),Z397⟩,⟨(R u92 Z1438 92),(R Z5129 u102 102),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2384,Z5995,Z2384,Z2384⟩,⟨Z3412,Z6867,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4592 u102 102) u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1770 36),(R (R Z5277 u102 102) u103 103),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2645 u116 116),(R Z6163 u74 74),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3661,Z7007,Z3661,Z3661⟩⟩,⟨⟨Z811,Z4771,Z811,Z811⟩,⟨Z1980,(R Z5499 u112 112),Z1980,Z1980⟩,⟨(R Z2909 u88 88),(R Z6396 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3863,(R (R Z7206 u82 82) u88 88),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4780 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R Z5505 u112 112),Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R Z6412 u89 89),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4108 u112 112),(R Z7473 u122 122),(R Z190 u100 100)⟩,⟨Z1150,(R Z4957 u102 102),Z1150,Z1150⟩,⟨(R Z2212 u44 44),(R (R Z5798 u102 102) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3224 u122 122),Z6722,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R Z405 u88 88),Z4350,(R (R Z7767 u116 116) u122 122),(R Z405 u88 88)⟩,⟨Z1464,(R Z5144 u112 112),Z1464,Z1464⟩,⟨(R (R Z2398 u102 102) u112 112),Z6007,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3433,(R Z6880 u122 122),Z3433,Z3433⟩⟩,⟨⟨Z669,(R (R Z4606 u102 102) u112 112),Z669,Z669⟩,⟨Z1811,(R Z5283 u102 102),Z1811,Z1811⟩,⟨(R u36 Z2664 36),(R Z6172 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3677,Z7014,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,Z3931,(R (R Z7269 u82 82) u116 116),Z35⟩,⟨Z960,Z4833,Z960,Z960⟩,⟨Z2044,(R Z5647 u112 112),Z2044,Z2044⟩,⟨(R u63 Z3024 63),(R Z6559 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z244,(R Z4156 u102 102),(R Z7531 u88 88),Z244⟩,⟨Z1188,Z5006,Z1188,Z1188⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z5818 u103 103),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3253 127),(R Z6749 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,Z4450,(R Z7814 u122 122),Z512⟩,⟨(R u94 Z1542 94),(R Z5179 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2509 49),Z6043,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3493,(R Z6908 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R Z719 u74 74),Z4656,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5310,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2745 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,(R (R (R Z7050 u74 74) u82 82) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4008,(R (R Z7307 u88 88) u89 89),(R u1 Z89 1)⟩,⟨Z989,(R (R Z4872 u102 102) u112 112),Z989,Z989⟩,⟨Z2107,(R Z5724 u102 102),Z2107,Z2107⟩,⟨(R Z3092 u44 44),(R Z6600 u122 122),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z300,Z4208,(R (R Z7556 u88 88) u122 122),Z300⟩,⟨(R Z1259 u26 26),(R Z5047 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2344,(R Z5847 u112 112),Z2344,Z2344⟩,⟨(R u63 Z3271 63),Z6784,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z565,(R Z4498 u112 112),(R Z7849 u116 116),Z565⟩,⟨(R Z1630 u30 30),Z5220,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2537 113),(R Z6092 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3560,Z6939,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z746 79),(R Z4712 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5455 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6292 u122 122),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3765,(R Z7143 u74 74),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4052,(R Z7401 u88 88),(R u36 Z150 36)⟩,⟨(R u22 Z1077 22),Z4910,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2142,Z5744,Z2142,Z2142⟩,⟨(R u127 Z3164 127),(R Z6692 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z370,Z4244,Z7735,Z370⟩,⟨(R u92 Z1427 92),Z5089,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2361,(R Z5960 u74 74),Z2361,Z2361⟩,⟨Z3325,(R Z6845 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),(R Z4539 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1725 36),Z5256,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2594,(R Z6134 u74 74),Z2594,Z2594⟩,⟨Z3618,(R Z6969 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z764 15),Z4748,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1939,(R Z5481 u103 103),Z1939,Z1939⟩,⟨Z2875,(R Z6368 u88 88),Z2875,Z2875⟩,⟨Z3831,(R Z7186 u82 82),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R (R Z7223 u82 82) u89 89),(R u65 Z21 65)⟩,⟨(R Z888 u26 26),Z4801,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2032,Z5591,Z2032,Z2032⟩,⟨(R u49 Z2932 49),(R Z6436 u89 89),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,Z4120,(R (R Z7494 u88 88) u89 89),Z194⟩,⟨Z1171,Z4961,Z1171,Z1171⟩,⟨(R u108 Z2218 108),(R (R Z5803 u102 102) u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3235 63),Z6727,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4356 u112 112),(R Z7779 u116 116),(R u1 Z426 1)⟩,⟨(R u94 Z1481 94),(R (R Z5157 u102 102) u103 103),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6019 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3451,(R (R Z6887 u74 74) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z682,(R Z4618 u102 102),Z682,Z682⟩,⟨(R Z1817 u103 103),(R Z5290 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2700,(R Z6194 u82 82),Z2700,Z2700⟩,⟨Z3684,(R Z7021 u122 122),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3974,(R (R Z7275 u82 82) u116 116),(R u1 Z39 1)⟩,⟨Z967,Z4846,Z967,Z967⟩,⟨Z2050,(R Z5659 u112 112),Z2050,Z2050⟩,⟨(R u127 Z3049 127),(R Z6566 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z262,Z4169,(R Z7537 u88 88),Z262⟩,⟨Z1192,Z5010,Z1192,Z1192⟩,⟨Z2295,(R (R Z5824 u103 103) u112 112),Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z6756 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4460,(R Z7820 u116 116),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5187 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6062,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,(R Z6913 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z730 15),Z4673,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1874,(R Z5434 u102 102),Z1874,Z1874⟩,⟨Z2767,(R Z6227 u82 82),Z2767,Z2767⟩,⟨Z3739,(R (R (R Z7082 u74 74) u88 88) u89 89),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4020 u103 103),(R (R Z7319 u88 88) u122 122),(R u1 Z104 1)⟩,⟨(R u22 Z1025 22),(R (R Z4879 u103 103) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2113,(R Z5730 u103 103),Z2113,Z2113⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z6620 u116 116),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u15 Z315 15),Z4212,(R (R Z7564 u88 88) u116 116),(R u15 Z315 15)⟩,⟨Z1356,Z5054,Z1356,Z1356⟩,⟨Z2349,(R Z5869 u112 112),Z2349,Z2349⟩,⟨(R u127 Z3291 127),Z6791,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4510,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1659,Z5241,Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R Z6098 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3575,(R Z6945 u122 122),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),Z4724,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1927,(R Z5460 u112 112),Z1927,Z1927⟩,⟨(R u63 Z2821 63),Z6312,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3773,(R Z7154 u74 74),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4064,(R Z7409 u88 88),(R u36 Z160 36)⟩,⟨(R u22 Z1083 22),Z4920,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2146,(R Z5748 u112 112),Z2146,Z2146⟩,⟨Z3182,(R Z6702 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z378,Z4318,Z7741,Z378⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5094 u103 103),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2365,Z5968,Z2365,Z2365⟩,⟨Z3376,(R Z6853 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z632 15),Z4544,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1758,Z5261,Z1758,Z1758⟩,⟨(R u49 Z2598 49),(R Z6144 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,Z6994,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z768 15),Z4753,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1943,(R Z5486 u103 103),Z1943,Z1943⟩,⟨Z2883,(R Z6375 u88 88),Z2883,Z2883⟩,⟨Z3848,(R Z7195 u82 82),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R Z7250 u82 82),(R u65 Z25 65)⟩,⟨Z925,Z4806,Z925,Z925⟩,⟨(R u36 Z2036 36),(R Z5604 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2966,Z6534,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z213 1),Z4132,(R Z7522 u88 88),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),Z4965,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2225 108),(R Z5810 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3242 63),(R (R Z6731 u74 74) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z460,Z4366,(R (R Z7795 u116 116) u122 122),Z460⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z5161 u102 102) u112 112),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6026 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3456,(R Z6897 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R Z694 u30 30),(R Z4628 u103 103),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u36 Z1824 36),(R Z5299 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2727 113),(R Z6199 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3703,(R Z7026 u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R (R Z7280 u82 82) u116 116),(R u1 Z43 1)⟩,⟨Z973,Z4852,Z973,Z973⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z5702 u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u127 Z3057 127),Z6576,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z275,Z4184,(R Z7544 u88 88),Z275⟩,⟨(R u22 Z1196 22),(R Z5023 u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2318,(R (R Z5833 u103 103) u112 112),Z2318,Z2318⟩,⟨(R u127 Z3263 127),(R Z6762 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4470,Z7828,(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5210,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6070,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3528,Z6917,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z736 15),Z4688,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1885,Z5442,Z1885,Z1885⟩,⟨Z2774,(R Z6238 u88 88),Z2774,Z2774⟩,⟨Z3756,(R (R Z7091 u74 74) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R Z7367 u116 116),(R u65 Z118 65)⟩,⟨Z1038,Z4896,Z1038,Z1038⟩,⟨Z2125,Z5736,Z2125,Z2125⟩,⟨(R u63 Z3127 63),(R Z6650 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4228,(R Z7603 u89 89),(R u79 Z328 79)⟩,⟨(R u92 Z1376 92),Z5062,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2353,Z5890,Z2353,Z2353⟩,⟨(R u127 Z3297 127),(R Z6799 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R Z4522 u103 103),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5246,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6110 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3591,(R Z6952 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z755 79),Z4734,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1931,(R (R Z5473 u102 102) u103 103),Z1931,Z1931⟩,⟨(R u127 Z2841 127),Z6336,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3800,(R Z7168 u74 74),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z173,Z4079,(R Z7450 u116 116),Z173⟩,⟨(R u22 Z1092 22),(R Z4928 u102 102),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2156,Z5752,Z2156,Z2156⟩,⟨(R Z3201 u30 30),(R (R Z6707 u116 116) u122 122),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z390,Z4326,(R Z7747 u122 122),Z390⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5101,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2369,Z5991,Z2369,Z2369⟩,⟨Z3395,Z6863,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z646 79),Z4550,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1762 u100 100),Z5265,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6156 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3654,Z7002,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z790 79),Z4765,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1948,Z5493,Z1948,Z1948⟩,⟨(R Z2906 u116 116),(R (R Z6390 u88 88) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩,⟨Z3860,(R Z7200 u82 82),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3902,(R Z7261 u82 82),(R u65 Z29 65)⟩,⟨Z940,Z4811,Z940,Z940⟩,⟨Z2040,(R Z5619 u102 102),Z2040,Z2040⟩,⟨(R Z2990 u26 26),Z6544,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4144,(R Z7527 u88 88),(R u65 Z227 65)⟩,⟨(R u22 Z1184 22),Z4991,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u108 Z2278 108),(R Z5814 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3249 127),(R Z6741 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4428,(R Z7802 u122 122),(R Z482 u26 26)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5167 u103 103),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z2476 u44 44),(R Z6032 u74 74),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3465,(R Z6901 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z705 94),(R Z4638 u103 103),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u36 Z1831 36),Z5306,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2738 113),(R Z6218 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,(R (R Z7035 u116 116) u122 122),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3998,(R (R Z7290 u82 82) u116 116),(R u65 Z65 65)⟩,⟨Z980,Z4857,Z980,Z980⟩,⟨Z2084,(R Z5720 u102 102),Z2084,Z2084⟩,⟨Z3068,(R Z6591 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4196,(R Z7550 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1202,(R Z5028 u102 102),Z1202,Z1202⟩,⟨Z2327,Z5838,Z2327,Z2327⟩,⟨(R u63 Z3267 63),(R Z6776 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4484 u103 103),Z7838,(R u79 Z555 79)⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z6080,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R Z6932 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z742 79),Z4704,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1894,Z5447,Z1894,Z1894⟩,⟨(R Z2801 u86 86),Z6260,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3761,(R Z7129 u74 74),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,Z7393,(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),Z4902,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2134,Z5740,Z2134,Z2134⟩,⟨(R u127 Z3152 127),(R Z6664 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4236,(R (R Z7629 u89 89) u122 122),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5069 u112 112),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2357,Z5954,Z2357,Z2357⟩,⟨Z3319,(R Z6814 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4532,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5251,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R (R Z6120 u74 74) u89 89),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3614,(R Z6957 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z760 15),Z4740,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1935,(R (R Z5477 u102 102) u112 112),Z1935,Z1935⟩,⟨Z2859,(R (R Z6350 u88 88) u89 89),Z2859,Z2859⟩,⟨Z3827,(R Z7178 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z181,(R Z4092 u103 103),Z7459,Z181⟩,⟨(R (R u22 Z1101 22) u30 30),Z4936,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u108 Z2173 108),(R (R (R Z5792 u102 102) u103 103) u112 112),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u94 Z3212 94),(R Z6713 u74 74),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4338 u103 103),(R Z7756 u116 116),(R Z400 u88 88)⟩,⟨(R u92 Z1439 92),(R Z5139 u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2393,Z5996,Z2393,Z2393⟩,⟨Z3417,(R Z6868 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),(R Z4593 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1771 36),(R Z5279 u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2655 36),(R Z6164 u74 74),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3666,(R Z7008 u122 122),Z3666,Z3666⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4772,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,Z5501,Z1989,Z1989⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6398 u88 88) u122 122),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3864,(R (R Z7207 u82 82) u88 88),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R (R Z7213 u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4781,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,Z5506,Z2002,Z2002⟩,⟨(R u49 Z2921 49),(R Z6414 u89 89),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z191 u100 100),Z4112,Z7484,(R Z191 u100 100)⟩,⟨Z1153,(R Z4958 u103 103),Z1153,Z1153⟩,⟨(R Z2214 u44 44),(R Z5799 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3232 63),Z6723,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4352,Z7770,(R u1 Z411 1)⟩,⟨Z1465,Z5145,Z1465,Z1465⟩,⟨(R Z2399 u102 102),Z6008,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3434,(R Z6881 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z671,(R (R Z4608 u102 102) u112 112),Z671,Z671⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5284 u102 102),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u36 Z2666 36),(R Z6174 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3680,Z7018,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3955,(R Z7270 u82 82),(R u1 Z36 1)⟩,⟨Z964,(R Z4834 u112 112),Z964,Z964⟩,⟨Z2045,Z5650,Z2045,Z2045⟩,⟨(R u63 Z3025 63),(R Z6560 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,(R Z4160 u103 103),(R Z7532 u88 88),Z247⟩,⟨Z1189,Z5007,Z1189,Z1189⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z5819 u103 103) u112 112),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3254 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4452,(R Z7815 u116 116),(R u15 Z513 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5183 u112 112),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2515 49),(R Z6046 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R Z6909 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z726 15),(R Z4660 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5311,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2753,(R (R Z6224 u82 82) u116 116),Z2753,Z2753⟩,⟨Z3735,(R (R Z7051 u74 74) u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4014 u102 102),(R Z7311 u88 88),(R u1 Z91 1)⟩,⟨(R u92 Z1004 92),(R Z4873 u102 102),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2108,(R Z5727 u103 103),Z2108,Z2108⟩,⟨(R (R Z3094 u28 28) u44 44),Z6604,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4209,(R (R Z7561 u88 88) u116 116),(R u15 Z308 15)⟩,⟨(R Z1260 u26 26),Z5050,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2345,(R Z5853 u112 112),Z2345,Z2345⟩,⟨(R u63 Z3272 63),Z6786,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z567,(R Z4500 u112 112),(R (R Z7850 u116 116) u122 122),Z567⟩,⟨(R Z1631 u28 28),Z5221,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2539 113),Z6093,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3561,Z6942,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z747 79),(R Z4716 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1922 u102 102),(R Z5456 u103 103),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,(R Z6294 u88 88),Z2806,Z2806⟩,⟨Z3767,(R Z7146 u74 74),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4054,(R Z7402 u88 88),(R u36 Z156 36)⟩,⟨(R u22 Z1079 22),(R Z4912 u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2143,Z5745,Z2143,Z2143⟩,⟨(R u127 Z3166 127),Z6696,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z374,Z4248,(R Z7738 u116 116),Z374⟩,⟨(R u92 Z1428 92),Z5090,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2362,(R Z5962 u82 82),Z2362,Z2362⟩,⟨Z3327,Z6846,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z622 15),(R Z4540 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1729,Z5257,Z1729,Z1729⟩,⟨(R u49 Z2595 49),(R Z6136 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3619,(R (R Z6970 u89 89) u122 122),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z765 15),Z4749,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1940,(R Z5483 u103 103),Z1940,Z1940⟩,⟨Z2878,(R Z6372 u88 88),Z2878,Z2878⟩,⟨Z3832,(R (R Z7188 u82 82) u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R (R Z7225 u82 82) u89 89),(R u65 Z22 65)⟩,⟨Z917,Z4802,Z917,Z917⟩,⟨Z2033,(R Z5599 u102 102),Z2033,Z2033⟩,⟨(R u113 Z2952 113),(R (R Z6438 u89 89) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4122,(R (R Z7495 u88 88) u89 89),(R u1 Z200 1)⟩,⟨Z1174,(R Z4962 u112 112),Z1174,Z1174⟩,⟨(R u108 Z2219 108),(R Z5804 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3237 63),(R Z6728 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4360,(R Z7781 u122 122),(R u65 Z447 65)⟩,⟨(R u94 Z1482 94),(R Z5158 u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6020 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3452,(R Z6892 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z684,(R Z4620 u102 102),Z684,Z684⟩,⟨(R u36 Z1819 36),(R Z5291 u103 103),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2706 49),(R Z6195 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3686,Z7023,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3976,(R Z7276 u82 82),(R u1 Z40 1)⟩,⟨Z969,Z4847,Z969,Z969⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u112 112),Z5660,(R (R (R (R Z2077 u100 100) u102 102) u103 103) u112 112),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u112 112)⟩,⟨(R u127 Z3050 127),(R Z6567 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4172,(R Z7539 u88 88),(R u22 Z263 22)⟩,⟨(R u22 Z1193 22),Z5011,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2300,(R Z5825 u103 103),Z2300,Z2300⟩,⟨(R u127 Z3259 127),(R Z6757 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4464,Z7821,(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5188 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6064,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3501,(R (R Z6914 u82 82) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1875,Z5436,Z1875,Z1875⟩,⟨(R u22 Z2768 22),(R (R Z6230 u82 82) u122 122),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3741,(R (R Z7085 u74 74) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4024,Z7353,(R u65 Z115 65)⟩,⟨(R u22 Z1027 22),(R Z4880 u103 103),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2115,(R Z5731 u103 103),Z2115,Z2115⟩,⟨Z3124,Z6624,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z317 15),(R Z4220 u102 102),(R (R (R Z7565 u88 88) u116 116) u122 122),(R u15 Z317 15)⟩,⟨(R Z1364 u28 28),Z5058,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2350,(R Z5870 u112 112),Z2350,Z2350⟩,⟨(R u127 Z3292 127),(R (R Z6793 u88 88) u89 89),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4512,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5243 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R (R Z6102 u74 74) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3578,(R Z6949 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z751 79),Z4728,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1928,Z5461,Z1928,Z1928⟩,⟨(R u63 Z2826 63),Z6314,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,(R (R Z7155 u74 74) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4072,(R (R Z7410 u88 88) u122 122),(R u36 Z161 36)⟩,⟨(R u22 Z1086 22),Z4922,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2153,(R Z5749 u112 112),Z2153,Z2153⟩,⟨Z3194,(R Z6703 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z380,Z4320,Z7742,Z380⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z5098 u112 112),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2366,Z5970,Z2366,Z2366⟩,⟨Z3378,Z6854,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z633 15),Z4546,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5262,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z6146 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3639,Z6997,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z785 79),Z4755,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1944,(R Z5487 u103 103),Z1944,Z1944⟩,⟨Z2884,(R Z6378 u88 88),Z2884,Z2884⟩,⟨Z3849,(R Z7196 u82 82),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R (R Z7254 u82 82) u116 116),(R u65 Z26 65)⟩,⟨Z926,Z4808,Z926,Z926⟩,⟨(R u36 Z2037 36),Z5605,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2976,Z6535,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z221 65),Z4138,(R Z7523 u88 88),(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),Z4980,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,(R (R Z5811 u102 102) u112 112),Z2241,Z2241⟩,⟨(R u63 Z3244 63),(R Z6733 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z470,Z4368,Z7799,Z470⟩,⟨(R u94 Z1529 94),(R Z5162 u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6027 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3458,(R (R Z6898 u74 74) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z695 u30 30),(R Z4632 u103 103),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u36 Z1825 36),Z5300,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2731 113),(R Z6200 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3704,(R Z7031 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R Z7281 u82 82),(R u1 Z44 1)⟩,⟨Z974,Z4854,Z974,Z974⟩,⟨(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R Z5717 u102 102) u103 103),(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112)⟩,⟨(R u127 Z3061 127),Z6578,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z284,Z4186,(R Z7546 u88 88),Z284⟩,⟨(R u22 Z1197 22),(R Z5024 u102 102),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2319,(R (R Z5834 u103 103) u112 112),Z2319,Z2319⟩,⟨Z3264,(R (R Z6763 u82 82) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z545 79),Z4472,(R Z7829 u122 122),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5211,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6072,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3531,(R Z6918 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z737 15),Z4692,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1886,Z5443,Z1886,Z1886⟩,⟨Z2781,(R Z6244 u89 89),Z2781,Z2781⟩,⟨Z3758,(R (R (R Z7092 u74 74) u88 88) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u112 112),(R Z7380 u116 116),(R u65 Z126 65)⟩,⟨Z1063,(R Z4898 u112 112),Z1063,Z1063⟩,⟨Z2130,Z5737,Z2130,Z2130⟩,⟨(R u63 Z3128 63),Z6659,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4230,(R Z7612 u89 89),(R u79 Z331 79)⟩,⟨(R Z1393 u89 89),(R Z5064 u102 102),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2354,Z5915,Z2354,Z2354⟩,⟨(R u127 Z3299 127),(R Z6802 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4524 u103 103),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5247,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6112 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3595,(R Z6953 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z757 79),Z4736,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1932,(R Z5474 u102 102),Z1932,Z1932⟩,⟨(R u127 Z2847 127),(R Z6338 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3813,(R (R Z7170 u74 74) u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z175,Z4080,Z7451,Z175⟩,⟨(R u22 Z1095 22),(R Z4933 u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2157 u44 44),(R (R Z5789 u102 102) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3202 u30 30),(R (R Z6708 u116 116) u122 122),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z392,Z4328,(R Z7751 u116 116),Z392⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5118 u102 102),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2380,Z5992,Z2380,Z2380⟩,⟨Z3397,Z6865,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),Z4552,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1763 u102 102),Z5266,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2635 113),(R (R Z6158 u74 74) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3656,Z7005,Z3656,Z3656⟩⟩,⟨⟨(R u79 Z792 79),Z4766,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1950,Z5494,Z1950,Z1950⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6392 u88 88) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3861,(R (R (R Z7202 u82 82) u88 88) u89 89),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3903,(R (R Z7262 u82 82) u116 116),(R u65 Z30 65)⟩,⟨Z948,Z4812,Z948,Z948⟩,⟨(R u36 Z2041 36),(R (R Z5621 u102 102) u112 112),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3018,Z6547,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),Z4146,(R (R Z7528 u88 88) u116 116),(R u65 Z232 65)⟩,⟨(R u22 Z1185 22),(R Z4998 u112 112),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u108 Z2284 108),(R Z5815 u102 102),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3250 127),(R Z6746 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4436 u102 102),Z7806,(R Z483 u26 26)⟩,⟨(R u94 Z1536 94),(R Z5169 u103 103),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2477 u44 44),(R Z6034 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3467,(R Z6902 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u94 Z707 94),(R Z4640 u103 103),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u36 Z1834 36),(R Z5307 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2739 113),(R Z6219 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,(R Z7036 u122 122),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R (R (R Z7291 u82 82) u116 116) u122 122),(R u65 Z68 65)⟩,⟨Z982,Z4858,Z982,Z982⟩,⟨Z2095,(R (R Z5721 u102 102) u112 112),Z2095,Z2095⟩,⟨Z3071,(R Z6592 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4202,(R (R Z7551 u88 88) u122 122),(R (R Z297 u86 86) u102 102)⟩,⟨Z1207,(R (R Z5032 u103 103) u112 112),Z1207,Z1207⟩,⟨Z2331,(R Z5843 u112 112),Z2331,Z2331⟩,⟨(R u63 Z3268 63),Z6777,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4488,(R Z7839 u122 122),(R u79 Z556 79)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5217,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u113 Z2534 113),Z6088,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3546,(R Z6933 u89 89),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z743 79),Z4706,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1896,(R Z5450 u112 112),Z1896,Z1896⟩,⟨(R (R Z2802 u86 86) u102 102),Z6272,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3762,(R Z7131 u74 74),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R Z7394 u122 122),(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),Z4903,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,Z5741,Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z6667,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4238 u112 112),(R (R Z7632 u89 89) u122 122),(R Z349 u103 103)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5070,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2358,Z5955,Z2358,Z2358⟩,⟨Z3320,(R (R Z6817 u89 89) u122 122),Z3320,Z3320⟩⟩,⟨⟨Z618,Z4534,Z618,Z618⟩,⟨Z1712,Z5253,Z1712,Z1712⟩,⟨(R u49 Z2551 49),(R Z6130 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3615,(R (R Z6958 u88 88) u122 122),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z761 15),(R Z4742 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1936,(R Z5478 u102 102),Z1936,Z1936⟩,⟨Z2866,(R Z6362 u88 88),Z2866,Z2866⟩,⟨Z3828,(R Z7181 u82 82),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z184,Z4098,Z7464,Z184⟩,⟨Z1129,Z4953,Z1129,Z1129⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z5793 u102 102) u103 103),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u94 Z3218 94),(R Z6714 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4340 u103 103),Z7764,(R Z402 u88 88)⟩,⟨(R u92 Z1440 92),(R Z5140 u103 103),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6000,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3418,Z6872,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),(R Z4596 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1772 36),(R Z5280 u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2656,(R (R Z6166 u74 74) u122 122),Z2656,Z2656⟩,⟨Z3671,Z7009,Z3671,Z3671⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4773,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,Z5502,Z1990,Z1990⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z6399 u88 88) u122 122),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3866,(R (R Z7208 u82 82) u88 88),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u65 Z19 65)⟩,⟨(R u22 Z876 22),Z4782,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2030,Z5507,Z2030,Z2030⟩,⟨(R u49 Z2926 49),(R Z6416 u89 89),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z192 u100 100),Z4116,(R Z7485 u122 122),(R Z192 u100 100)⟩,⟨Z1167,Z4959,Z1167,Z1167⟩,⟨Z2215,(R Z5801 u102 102),Z2215,Z2215⟩,⟨(R u63 Z3233 63),Z6724,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4354 u112 112),(R Z7773 u116 116),(R u1 Z414 1)⟩,⟨(R Z1470 u30 30),Z5146,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6014,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3436,(R Z6883 u122 122),Z3436,Z3436⟩⟩,⟨⟨Z676,(R Z4612 u102 102),Z676,Z676⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5288 u103 103) u112 112),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u36 Z2667 36),(R (R Z6178 u82 82) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3682,(R Z7019 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3966,(R Z7272 u82 82),(R u1 Z37 1)⟩,⟨Z965,Z4835,Z965,Z965⟩,⟨(R u36 Z2047 36),(R Z5654 u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3037 63),Z6562,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z256,Z4164,(R Z7535 u88 88),Z256⟩,⟨Z1190,(R Z5008 u112 112),Z1190,Z1190⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z5820 u103 103),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 Z3255 127),(R Z6754 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4454 u112 112),(R Z7817 u122 122),(R u15 Z517 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5184,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2518 49),(R Z6048 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,(R Z6910 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z727 15),Z4668,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z5312,Z1871,Z1871⟩,⟨Z2761,(R Z6225 u82 82),Z2761,Z2761⟩,⟨Z3737,(R (R Z7054 u74 74) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4016 u102 102),(R Z7313 u88 88),(R u1 Z92 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4874 u102 102),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2110,(R (R Z5728 u103 103) u112 112),Z2110,Z2110⟩,⟨(R (R Z3096 u28 28) u44 44),Z6607,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4210,(R Z7562 u88 88),(R u15 Z309 15)⟩,⟨Z1341,(R Z5051 u112 112),Z1341,Z1341⟩,⟨Z2347,(R Z5857 u112 112),Z2347,Z2347⟩,⟨(R u63 Z3273 63),Z6789,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z586 u28 28),Z4504,(R Z7851 u122 122),(R Z586 u28 28)⟩,⟨(R u94 (R u92 Z1644 92) 94),Z5236,(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R u113 Z2540 113),Z6095,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R Z6943 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z748 79),(R Z4718 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1925,Z5457,Z1925,Z1925⟩,⟨(R u63 Z2814 63),(R Z6298 u89 89),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3769,(R Z7150 u74 74),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z158,Z4056,(R Z7404 u88 88),Z158⟩,⟨(R u22 Z1080 22),Z4916,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2144,Z5746,Z2144,Z2144⟩,⟨Z3175,(R Z6698 u122 122),Z3175,Z3175⟩⟩,⟨⟨Z375,Z4250,Z7739,Z375⟩,⟨(R u92 Z1429 92),Z5091,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2363,(R Z5963 u82 82),Z2363,Z2363⟩,⟨Z3357,Z6848,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z630 15),Z4541,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1730,(R Z5259 u102 102),Z1730,Z1730⟩,⟨(R u49 Z2596 49),(R Z6138 u74 74),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3620,Z6992,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z766 15),Z4750,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1941,(R (R Z5484 u103 103) u112 112),Z1941,Z1941⟩,⟨Z2880,(R Z6373 u88 88),Z2880,Z2880⟩,⟨Z3842,(R Z7192 u82 82),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7248 u82 82),(R u65 Z23 65)⟩,⟨Z922,(R Z4804 u102 102),Z922,Z922⟩,⟨Z2034,(R Z5600 u103 103),Z2034,Z2034⟩,⟨(R u113 Z2955 113),(R (R Z6440 u89 89) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4124,(R (R Z7497 u88 88) u89 89),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),Z4963,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2223 108),(R (R Z5807 u102 102) u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3238 63),Z6729,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4362,(R Z7793 u122 122),(R u65 Z450 65)⟩,⟨(R u94 Z1483 94),(R Z5159 u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6022,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3454,(R Z6893 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z689,(R Z4624 u103 103),Z689,Z689⟩,⟨(R u36 Z1821 36),(R Z5294 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2707 49),(R Z6196 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R Z7024 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3978,(R (R Z7277 u82 82) u122 122),(R u1 Z41 1)⟩,⟨Z970,(R Z4850 u102 102),Z970,Z970⟩,⟨(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112),Z5661,(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112)⟩,⟨(R u127 Z3051 127),(R Z6568 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4174 u112 112),(R Z7542 u88 88),(R u22 Z267 22)⟩,⟨(R u22 Z1194 22),(R (R Z5021 u102 102) u103 103),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2303,(R (R Z5828 u103 103) u112 112),Z2303,Z2303⟩,⟨(R u127 Z3260 127),(R Z6760 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4466,(R Z7822 u122 122),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5190,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6066,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,(R Z6915 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z732 15),(R Z4680 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1879,(R Z5439 u112 112),Z1879,Z1879⟩,⟨(R u22 Z2769 22),(R (R Z6231 u82 82) u122 122),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3745,(R (R Z7088 u74 74) u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,Z7355,(R u65 Z116 65)⟩,⟨(R u22 Z1031 22),(R Z4881 u103 103),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2119,(R Z5734 u112 112),Z2119,Z2119⟩,⟨(R u63 Z3125 63),(R Z6644 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4222 u103 103),(R (R Z7566 u88 88) u122 122),(R u15 Z318 15)⟩,⟨(R Z1366 u28 28),Z5060,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2351,(R Z5871 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3294 127),(R Z6796 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4518 u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5244,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z6104 u74 74) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3579,(R Z6950 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z752 79),Z4732,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1929,Z5462,Z1929,Z1929⟩,⟨(R u127 Z2834 127),Z6318,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3794,(R Z7156 u74 74),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z162,Z4074,Z7444,Z162⟩,⟨(R u22 Z1088 22),Z4925,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2154,Z5750,Z2154,Z2154⟩,⟨Z3198,(R Z6704 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z383,Z4322,Z7744,Z383⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5099,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2367,(R Z5976 u88 88),Z2367,Z2367⟩,⟨Z3380,Z6861,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z634 15),Z4547,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5263,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R Z6154 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3641,(R Z6998 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z786 79),Z4757,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1945,(R Z5490 u112 112),Z1945,Z1945⟩,⟨Z2888,(R Z6386 u88 88),Z2888,Z2888⟩,⟨Z3854,(R Z7198 u82 82),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R Z7255 u82 82),(R u65 Z27 65)⟩,⟨Z934,(R Z4809 u112 112),Z934,Z934⟩,⟨Z2038,Z5606,Z2038,Z2038⟩,⟨Z2977,Z6536,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z225 65),Z4140,(R Z7524 u88 88),(R u65 Z225 65)⟩,⟨Z1181,(R Z4982 u102 102),Z1181,Z1181⟩,⟨(R u108 Z2271 108),(R (R Z5812 u102 102) u112 112),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3247 63),(R (R Z6734 u74 74) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z472,Z4422,(R Z7800 u116 116),Z472⟩,⟨(R u94 Z1530 94),(R Z5163 u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2468,(R Z6028 u122 122),Z2468,Z2468⟩,⟨Z3460,(R Z6899 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4634 u103 103) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u36 Z1828 36),Z5302,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2732 113),(R Z6202 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3706,Z7032,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R (R Z7287 u82 82) u116 116),(R u1 Z45 1)⟩,⟨Z976,(R Z4855 u112 112),Z976,Z976⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5718 u102 102),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3062 127),Z6580,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4188,(R Z7548 u88 88),(R Z294 u86 86)⟩,⟨(R u22 Z1198 22),(R (R Z5025 u102 102) u112 112),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2321,(R Z5835 u103 103),Z2321,Z2321⟩,⟨(R u63 Z3265 63),(R Z6765 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4478 u102 102),(R (R Z7831 u116 116) u122 122),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5213 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6076,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,(R Z6929 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z738 15),(R Z4696 u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1891,(R Z5445 u102 102),Z1891,Z1891⟩,⟨Z2790,Z6255,Z2790,Z2790⟩,⟨Z3759,(R (R Z7093 u74 74) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u112 112),(R Z7382 u122 122),(R u65 Z127 65)⟩,⟨Z1064,(R Z4899 u112 112),Z1064,Z1064⟩,⟨Z2131,Z5738,Z2131,Z2131⟩,⟨(R u63 Z3140 63),(R Z6662 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4232,(R (R Z7617 u89 89) u122 122),(R u79 Z334 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5066,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2355,Z5918,Z2355,Z2355⟩,⟨(R Z3316 u112 112),(R (R Z6803 u88 88) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u108 Z609 108),Z4527,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5249 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R (R Z6114 u74 74) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3596,(R Z6955 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z758,Z4738,Z758,Z758⟩,⟨Z1933,(R Z5475 u102 102),Z1933,Z1933⟩,⟨(R u127 Z2850 127),(R Z6340 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3823,(R Z7173 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z178,(R Z4086 u102 102),Z7454,Z178⟩,⟨(R (R u22 Z1097 22) u30 30),Z4934,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R u108 Z2163 108),(R (R Z5790 u102 102) u103 103),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3203 u30 30),(R Z6710 u122 122),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z394,(R Z4334 u102 102),Z7752,Z394⟩,⟨(R u92 Z1437 92),(R Z5123 u112 112),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2381,Z5994,Z2381,Z2381⟩,⟨Z3399,(R Z6866 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4590 u102 102) u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z5267,Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R (R Z6160 u74 74) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3658,(R Z7006 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R Z810 u112 112),Z4769,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1978,(R Z5495 u112 112),Z1978,Z1978⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6394 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3862,(R (R Z7205 u82 82) u88 88),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R Z7263 u82 82),(R u65 Z32 65)⟩,⟨Z949,Z4827,Z949,Z949⟩,⟨(R u36 Z2042 36),(R Z5622 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3019 63),Z6548,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4148,(R Z7529 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1186 22),(R Z5003 u102 102),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z5816 u102 102),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3251 127),(R (R Z6747 u74 74) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4440 u103 103),(R Z7807 u122 122),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5174 u112 112),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨Z2478,Z6038,Z2478,Z2478⟩,⟨Z3488,(R (R Z6903 u82 82) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u94 Z711 94),(R Z4644 u103 103),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u36 Z1837 36),(R Z5308 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2743 113),(R Z6220 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,(R (R (R Z7039 u74 74) u82 82) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4004,(R (R Z7292 u82 82) u122 122),(R (R Z87 u74 74) u82 82)⟩,⟨Z983,(R (R Z4868 u102 102) u103 103),Z983,Z983⟩,⟨Z2096,(R Z5722 u102 102),Z2096,Z2096⟩,⟨Z3073,Z6594,Z3073,Z3073⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4204,(R Z7553 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1247,(R Z5033 u103 103),Z1247,Z1247⟩,⟨Z2342,Z5844,Z2342,Z2342⟩,⟨(R u63 Z3269 63),(R Z6779 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4492,(R Z7840 u116 116),(R u79 Z557 79)⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z5218 u112 112),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R u113 Z2535 113),(R Z6090 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3547,Z6936,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z744 79),Z4708,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1918 u102 102) u103 103),Z5451,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6284 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3763,(R Z7137 u74 74),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4046,(R Z7395 u116 116),Z141⟩,⟨(R Z1074 u86 86),Z4904,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2136,Z5742,Z2136,Z2136⟩,⟨(R u127 Z3154 127),(R Z6690 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z353,(R Z4240 u112 112),Z7733,Z353⟩,⟨(R u92 Z1425 92),Z5071,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2359,Z5956,Z2359,Z2359⟩,⟨Z3323,Z6839,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z619 15),Z4536,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1723 36),(R Z5254 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2573 113),(R Z6131 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3616,(R Z6961 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z762 15),Z4746,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1937,(R Z5479 u102 102),Z1937,Z1937⟩,⟨Z2871,(R Z6364 u88 88),Z2871,Z2871⟩,⟨Z3829,(R Z7184 u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z188,Z4100,(R Z7471 u116 116),Z188⟩,⟨Z1130,Z4954,Z1130,Z1130⟩,⟨Z2189,(R (R Z5795 u102 102) u103 103),Z2189,Z2189⟩,⟨(R u94 Z3219 94),Z6716,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z403 u88 88),Z4343,(R Z7765 u122 122),(R Z403 u88 88)⟩,⟨(R u92 Z1445 92),Z5142,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6004,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3420,(R Z6878 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),(R Z4600 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1773 36),(R (R Z5281 u102 102) u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2657 36),(R (R Z6168 u74 74) u122 122),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3672,Z7012,Z3672,Z3672⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4775 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1993,(R Z5503 u112 112),Z1993,Z1993⟩,⟨Z2912,(R Z6410 u89 89),Z2912,Z2912⟩,⟨Z3868,(R (R Z7209 u82 82) u88 88),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28591 ok28591)
