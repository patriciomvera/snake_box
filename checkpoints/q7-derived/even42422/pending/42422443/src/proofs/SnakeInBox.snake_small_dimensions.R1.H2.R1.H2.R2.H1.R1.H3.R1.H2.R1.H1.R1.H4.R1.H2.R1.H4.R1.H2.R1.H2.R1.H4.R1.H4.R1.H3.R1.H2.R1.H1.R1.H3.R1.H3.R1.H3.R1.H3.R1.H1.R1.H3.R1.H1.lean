import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 936846584397054000) (lf 57349)) (node (lf 1826977) (lf 864774701002719248) (lf 1826977) (lf 1826977)) (node (lf 7047094343) (lf 860280996711710732) (lf 7047094343) (lf 7047094343)) (node (lf 16040911047) (lf 7674737322161552801800) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325701) (lf 3440993) (lf 6979813432) (lf 92919001325701)) (node (lf 26940786663433) (lf 1080947480969445400) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813078204559) (lf 1004413778718703654) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 909804095509397516) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7674566190327676371080) (lf 878294296514854936) (lf 1062963868517138500) (lf 7674566190327676371080)) (node (lf 91277957943849737030778894) (lf 1080956277062467624) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544200348022960848916) (lf 14965833788) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781943) (lf 9003001981259928535060) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598984) (lf 954870335600754742) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1405154423445192728) (lf 1135024766727454806) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6241820701) (lf 630578717843881992) (lf 6241820701) (lf 6241820701)) (node (lf 2105567) (lf 91264028901414) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3178809) (lf 115454224334896) (lf 1335435)) (node (lf 270361) (lf 864786795630805008) (lf 270361) (lf 270361)) (node (lf 99739700883462732043010058) (lf 1062972117002059788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 738667308729532428) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3482023) (lf 990906273405468728) (lf 13624270987)) (node (lf 92919941079177) (lf 783712102170083356) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843434513) (lf 990896932791222314) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 8117513225325939146764) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 1116999920173121560) (lf 8707800060372300988486) (lf 14161207443)) (node (lf 3288670225) (lf 963875885051199534) (lf 3288670225) (lf 3288670225)) (node (lf 14430134471) (lf 122609505796164) (lf 14430134471) (lf 14430134471)) (node (lf 8389615707) (lf 765702103586127908) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127819) (lf 13087801420) (lf 6107127819) (lf 6107127819)) (node (lf 1126004372998078634) (lf 981902372551442508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138553297895580) (lf 738665109437841416) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658034801) (lf 91266444984358) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 108858631045168) (lf 10000375941)) (node (lf 2751766533) (lf 927820693310636048) (lf 2751766533) (lf 2751766533)) (node (lf 51132458688581) (lf 1004418175557320724) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091627) (lf 7674611223571009454092) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85771571798154) (lf 3506557) (lf 1062958370958917692) (lf 85771571798154)) (node (lf 1053937981793255562) (lf 1135012669683630108) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 122608834625584) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316500) (lf 81368424251412) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537312403) (lf 981891931620196380) (lf 9003074068540780544074) (lf 10537312403)) (node (lf 16308920467) (lf 981890284097585206) (lf 16308920467) (lf 16308920467)) (node (lf 16644751512) (lf 122608834904134) (lf 16644751512) (lf 16644751512)) (node (lf 68727732084797) (lf 90166933258276) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569877) (lf 138551552901244) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 9298276025712291807322) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 7674611221371986198536) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 93462515351594) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 1098993765584617520) (lf 11208417415)) (node (lf 127005338443943) (lf 864786796167675928) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344237589254090412032012) (lf 945860936114782244) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 76970377805836) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892968591) (lf 837759150552727568) (lf 1099008059235991612) (lf 13892968591)) (node (lf 4094042125) (lf 7600842277067709333544) (lf 4094042125) (lf 4094042125)) (node (lf 8043744303020015894674) (lf 1004423675128807474) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 990873288056471572) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838659603) (lf 105564794544174) (lf 5838659603) (lf 5838659603)) (node (lf 31339772796967) (lf 116561118134348) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 1098993770618060882) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 7674737337554715590692) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990879889489084564) (lf 963886881576763476) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042086981) (lf 122604673859592) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 1062924286098341896) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 891806191687614506) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 108856349229104) (lf 155659)) (node (lf 1826971) (lf 6715317483540607893520) (lf 1826971) (lf 1826971)) (node (lf 5436383241) (lf 105012756250636) (lf 5436383241) (lf 5436383241)) (node (lf 15503777959) (lf 936823496263729160) (lf 15503777959) (lf 15503777959))) (node (node (lf 756688309476966532) (lf 3539297) (lf 114354578554936) (lf 756688309476966532)) (node (lf 57727112241161) (lf 8855364980474223640600) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 1062954526560845862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663541484) (lf 1062926485121695756) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 936836693155217544) (lf 878304192119652376) (lf 1098993765584617540) (lf 936836693155217544)) (node (lf 131403384938639) (lf 9298140890235679752232) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 115461539381308) (lf 14295916693) (lf 14295916693)) (node (lf 66528440393833) (lf 747687702123823140) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893321) (lf 1116999922186387510) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 1117024661869101168) (lf 1531963) (lf 1531963)) (node (lf 68725718556749) (lf 7305541231908302716936) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056415) (lf 990883183661023270) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 134148203708464) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 9150368766067990708240) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 1004396185324437524) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 7674584201973245181964) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 129749620686904) (lf 7453250302387237781643)) (node (lf 92919873962120) (lf 864791194482688028) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436448785) (lf 1062954526829281322) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 738671706776043540) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 9003002008747719229510) (lf 7748434236364146507923)) (node (lf 11216124826914795094032) (lf 1135012670891589678) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430036119) (lf 12818645060) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 90163980402724) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 117660629778499) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 1135026961187029068) (lf 4094124061) (lf 4094124061)) (node (lf 193522637176912) (lf 7674584199774221926408) (lf 193522637176912) (lf 193522637176912)) (node (lf 17249050865) (lf 9002956955159259398182) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3244363) (lf 945866977925742640) (lf 1105927)) (node (lf 15369314469) (lf 7896134284241535614992) (lf 15369314469) (lf 15369314469)) (node (lf 51132458688525) (lf 1098983322371915796) (lf 51132458688525) (lf 51132458688525)) (node (lf 131957302051044) (lf 76969572433932) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3154255887) (lf 3408255) (lf 111057654333500) (lf 3154255887)) (node (lf 4094042155) (lf 1080949679992700956) (lf 4094042155) (lf 4094042155)) (node (lf 102157552558725185994768402) (lf 120959097602096) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114419) (lf 81370840170516) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876933) (lf 1135014318951071772) (lf 1062963868517335120) (lf 10268876933)) (node (lf 8929061901273685835922) (lf 1116992771199696950) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 1004417079669555274) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329235005) (lf 909817289648865316) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 119859854393420) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441922720) (lf 860268901815189512) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892515) (lf 74770817613832) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 891806189405831210) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3424597) (lf 129749620686896) (lf 1122313)) (node (lf 127005875364007) (lf 105563317436440) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 122606553202724) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 76972793724940) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429028706310520840) (lf 107212048007184) (lf 990900775847247940) (lf 82209907429028706310520840)) (node (lf 7315365925) (lf 7896026211044618059816) (lf 7315365925) (lf 7315365925)) (node (lf 1744981) (lf 14965768248) (lf 1744981) (lf 1744981)) (node (lf 8121147507) (lf 909808493555908628) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282175639) (lf 954870335063883822) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 136352327729228) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1098999268176199772) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 8707773020082839044132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270363) (lf 1135023667417153620) (lf 270363) (lf 270363)) (node (lf 5839118407) (lf 1004417075240370184) (lf 5839118407) (lf 5839118407)) (node (lf 7852564549) (lf 936823494652952584) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 8117504234619358806058) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 120952453529648) (lf 1204357)) (node (lf 1564815) (lf 8855139796094808195088) (lf 1564815) (lf 1564815)) (node (lf 1477224662940811272) (lf 909832137485139980) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 8121098345) (lf 1062924286098735112) (lf 8121098345) (lf 8121098345))) (node (node (lf 5033271307) (lf 3309923) (lf 129749620391992) (lf 5033271307)) (node (lf 31338833158153) (lf 8043744270026546003992) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465229) (lf 105014769418282) (lf 5436465229) (lf 5436465229)) (node (lf 140753663525072) (lf 7674755338759085572108) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 3422724115) (lf 89620398833688) (lf 129749620686916) (lf 3422724115)) (node (lf 1071961176664227982) (lf 864791195690647598) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 14966128700) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259515448) (lf 8707610890496253411364) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805780617) (lf 107214866579514) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 963883575726948428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 666607515668217864) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023615) (lf 91263492096038) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 115454224400432) (lf 1409392645)) (node (lf 303139) (lf 105562780565520) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 81368088805396) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 747674507715854348) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 3424633) (lf 115454224400444) (lf 42333143965709)) (node (lf 3959808043) (lf 864793393505976348) (lf 3959808043) (lf 3959808043)) (node (lf 7583965201) (lf 105015306240048) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 747678905225494548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182728842672787832836) (lf 105564056289308) (lf 8117504252211544850506) (lf 10182728842672787832836)) (node (lf 11289668611578869858322) (lf 9150666020136072118318) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711868629) (lf 134153237332036) (lf 16711868629) (lf 16711868629)) (node (lf 16980598971) (lf 936838887815643172) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 131954281152547) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114716) (lf 7896161339924160348238) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 193522637078560) (lf 747672308692598792) (lf 193522637078560) (lf 193522637078560)) (node (lf 17248952513) (lf 93462515286058) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 1098989367538040880) (lf 2617434119)) (node (lf 30239321546759) (lf 864776900562878488) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535388872717) (lf 105014366797860) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 909804095509233676) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 95668450910254) (lf 1062963868517138492) (lf 9731956875)) (node (lf 2885984269) (lf 8043735265026314502172) (lf 2885984269) (lf 2885984269)) (node (lf 133605092925651) (lf 129757338239024) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028069) (lf 936830091722686484) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295474325) (lf 105564391104552) (lf 1062970465587101788) (lf 14295474325)) (node (lf 16443023509) (lf 954868686601748538) (lf 16443023509) (lf 16443023509)) (node (lf 12765696388745191309338) (lf 1098989372571549770) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 114852675792889672658288700) (lf 90166933291044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 138551552344140) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 860280996443275272) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 990866690986606600) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 1062942977796046890) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2751602697) (lf 3359067) (lf 936846584397201458) (lf 2751602697)) (node (lf 8486322021408760414342) (lf 981890282084319256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322785372643846045710) (lf 1099000915631702052) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129722695761) (lf 909804095509331980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 963877532305375248) (lf 936859778536783940) (lf 79724190736521)) (node (lf 11068532865974057336844) (lf 954868685393788968) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 64327135158341) (lf 114362027737144) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 7748524305053594992660) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 1080971124630487086) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220161190) (lf 1117005970171428942) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241869853) (lf 129757338239080) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 8707809048879858073636) (lf 1056891) (lf 1056891))) (node (node (lf 221199) (lf 1135024766928781398) (lf 221199) (lf 221199)) (node (lf 1035945575865442498) (lf 105012488110088) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906676901) (lf 1098953083654209544) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 8707854088174666743850) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 4563894320) (lf 1204359)) (node (lf 2214830105) (lf 7600815242275805528080) (lf 2214830105) (lf 2214830105)) (node (lf 58829174317131) (lf 990896930777956364) (lf 58829174317131) (lf 58829174317131)) (node (lf 108807751488355205487820840) (lf 6125057699778824273932) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403029131) (lf 3285391) (lf 936859778536783928) (lf 10403029131)) (node (lf 57728186064937) (lf 756690504405811228) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965263) (lf 1004411579963850794) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 9002920912068589207564) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 963859940656201752) (lf 8707773038774536716358) (lf 10403094675)) (node (lf 7583703087) (lf 9297996778346138517550) (lf 7583703087) (lf 7583703087)) (node (lf 65426781003847) (lf 134155384815676) (lf 65426781003847) (lf 65426781003847)) (node (lf 140754200477940) (lf 765702101170208804) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1946378251) (lf 1080971125435793466) (lf 1946378251) (lf 1946378251)) (node (lf 138001260109995) (lf 981901273039798348) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944788) (lf 9002677715489687502856) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105473) (lf 91266444918822) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 134148203774000) (lf 4630814725)) (node (lf 1368227) (lf 981890281547448336) (lf 1368227) (lf 1368227)) (node (lf 44535388921925) (lf 1004411578487455764) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 765688906225369100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720901) (lf 3219847) (lf 134148203774012) (lf 86321394720901)) (node (lf 129205167055019) (lf 963875883843239964) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955422773392) (lf 14965768240) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867093) (lf 765693304540315668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046451145187332) (lf 927848736091652124) (lf 8117513259410799607882) (lf 10182981046451145187332)) (node (lf 12282388627) (lf 9297996782744185028662) (lf 12282388627) (lf 12282388627)) (node (lf 16644751572) (lf 945864786217418822) (lf 16644751572) (lf 16644751572)) (node (lf 16846250171) (lf 1062939679261065252) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 136352328081528) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 9150566961834990714964) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 765686706665242632) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 93465468076074) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 1062963868517138480) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 6420223625954293252120) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458639373) (lf 891817740586237988) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 1062926485121531916) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 878287698908119056) (lf 120953259130940) (lf 11745222795)) (node (lf 7315218445) (lf 9298140883638609985564) (lf 7315218445) (lf 7315218445)) (node (lf 133604958691475) (lf 105015306321970) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712114405) (lf 81368424349716) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910035) (lf 819750800632234030) (lf 1677910035) (lf 1677910035)) (node (lf 134152365310100) (lf 1116994970222952506) (lf 134152365310100) (lf 134152365310100)) (node (lf 138003542139083) (lf 990907379560972370) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 909817289648930852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506840682637) (lf 1080977171206242382) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 122604673761288) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 74771354550280) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 990885382684442666) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454791) (lf 3539291) (lf 108856349261880) (lf 92918464454791)) (node (lf 31338833174565) (lf 927825091357147160) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967755) (lf 122606687027238) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991999184976) (lf 76972793757708) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114908697043081) (lf 1116999919636250640) (lf 1098989367538040900) (lf 114908697043081)) (node (lf 61026184060967) (lf 1116998271979421736) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995510293) (lf 12818645048) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 936830093333495828) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 1135014320159031342) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 1135023667215827028) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398229021) (lf 1099008066416705644) (lf 51133398229021) (lf 51133398229021)) (node (lf 14093889000144529899582) (lf 765703200144965670) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1319067) (lf 1117024662070427760) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 860268902083624972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 990866690986770440) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 97860293378096) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 97863514603568) (lf 90117)) (node (lf 1269911) (lf 684626313297985552) (lf 1269911) (lf 1269911)) (node (lf 5436399625) (lf 105012756086796) (lf 5436399625) (lf 5436399625)) (node (lf 16040911015) (lf 891787499989942280) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001391241) (lf 3473761) (lf 129749620326456) (lf 92919001391241)) (node (lf 57727649128487) (lf 1134990677303197720) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297862) (lf 1004418176765280294) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 936825693676273676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936828446616682632) (lf 783715955561054232) (lf 1098992666072973380) (lf 936828446616682632)) (node (lf 96218744414351) (lf 1116985074618302504) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509764628) (lf 108864469516348) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577650871) (lf 6272640672762163413028) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345582600) (lf 963877534855512118) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1405189058262908968) (lf 1080983770222166106) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 8389369933) (lf 630578718380752904) (lf 8389369933) (lf 8389369933)) (node (lf 2105535) (lf 891803990382477350) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3277113) (lf 120952453562416) (lf 1597579)) (node (lf 270353) (lf 783705505100316688) (lf 270353) (lf 270353)) (node (lf 99740291179273090748661770) (lf 1098983321835044876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 738667309266403340) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3506545) (lf 114356189265976) (lf 11476885643)) (node (lf 92919873962120) (lf 7822203199355556839452) (lf 92919873962120) (lf 92919873962120)) (node (lf 663629) (lf 1004423674591936554) (lf 663629) (lf 663629)) (node (lf 16443662547) (lf 8707854071681992327180) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 1135014318682636312) (lf 9002947965552190685254) (lf 12013756563)) (node (lf 7583703081) (lf 981890283560714286) (lf 7583703081) (lf 7583703081)) (node (lf 16577650899) (lf 122609640030276) (lf 16577650899) (lf 16577650899)) (node (lf 8389615675) (lf 8707628904894762926116) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 113262583898190) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078618) (lf 1080981565829988428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827035) (lf 738665109706276872) (lf 1827035) (lf 1827035)) (node (lf 1056889) (lf 1098969576328691750) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 1062958370958917680) (lf 11074117765)) (node (lf 6778331173) (lf 954842291477512208) (lf 6778331173) (lf 6778331173)) (node (lf 59928551710789) (lf 1004423673115541524) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 765688909446594572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85771370446980) (lf 3539325) (lf 1098987168514752572) (lf 85771370446980)) (node (lf 1053944578863022218) (lf 954848888547278876) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 114354578513968) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936101522781798484) (lf 936830091722620948) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321931657349) (lf 1080971123422527516) (lf 945870277937086544) (lf 86321931657349)) (node (lf 102816619585683) (lf 1080969475899916342) (lf 102816619585683) (lf 102816619585683)) (node (lf 16644735128) (lf 1062958376529264710) (lf 16644735128) (lf 16644735128)) (node (lf 70926889558077) (lf 1062939679261130788) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51131384569869) (lf 113262784528460) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953567392) (lf 9298276037806919712880) (lf 12953567392) (lf 12953567392)) (node (lf 1925351) (lf 765686710423339016) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 936842186350592042) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 120953259130928) (lf 13355901063)) (node (lf 100616656707719) (lf 7822203197156533583896) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114947084) (lf 990896932388569124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943823) (lf 909804095509299212) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842263877932630150) (lf 878304191582781456) (lf 909835981346619460) (lf 7600842263877932630150)) (node (lf 7315365937) (lf 8855220874082240544808) (lf 7315365937) (lf 7315365937)) (node (lf 8929188018558074372242) (lf 122607492726834) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 81370840268820) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838921751) (lf 107215270035502) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 117660629778508) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 1099000918718709842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 891802893152731172) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 981901280086278228) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412128261) (lf 891817738707189768) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 74771354583048) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 8707755008982864412714) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 111055640920112) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 864776900026007568) (lf 1237135) (lf 1237135)) (node (lf 7046995977) (lf 122604942295052) (lf 7046995977) (lf 7046995977)) (node (lf 1108016365720617126) (lf 8707800026287440527368) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 756688309946753158) (lf 3162467) (lf 115454224400440) (lf 756688309946753158)) (node (lf 31339370061861) (lf 9298086838244058185752) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092016033906830) (lf 1099000915765919782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124990160) (lf 7674737324360576057356) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1204243) (lf 105564056256536) (lf 120953259130948) (lf 1204243)) (node (lf 855780147877691534) (lf 9150666016837537234984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206611) (lf 120959097602108) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393785) (lf 747687702660694052) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88520954912905) (lf 1135014320695902262) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487979) (lf 1135039060378615920) (lf 33539064487979) (lf 33539064487979)) (node (lf 51132995575837) (lf 7674476113383164837896) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056383) (lf 91266444820518) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3506491) (lf 108856349327408) (lf 1089541)) (node (lf 10805780625) (lf 9297942718657935556624) (lf 10805780625) (lf 10805780625)) (node (lf 120410416439435) (lf 105013292957716) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 738667311682322444) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3309941) (lf 108856349327420) (lf 1155085)) (node (lf 11342758024) (lf 819740899189112860) (lf 11342758024) (lf 11342758024)) (node (lf 925777) (lf 1062972119015325738) (lf 925777) (lf 925777)) (node (lf 16846315731) (lf 7674584206371291693076) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 878301993364799516) (lf 1062958370959196230) (lf 1220629)) (node (lf 1466419) (lf 954858784151928878) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 14966128708) (lf 16577650839) (lf 16577650839)) (node (lf 16980599027) (lf 90164517273636) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 117660831973462) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 1117024657037197388) (lf 8389107771) (lf 8389107771)) (node (lf 193520221159456) (lf 738665112659066888) (lf 193520221159456) (lf 193520221159456)) (node (lf 17249050817) (lf 9003001991155533185062) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1006706695) (lf 3293515) (lf 990902974870536240) (lf 1006706695)) (node (lf 15369281669) (lf 8855364976076177129488) (lf 15369281669) (lf 15369281669)) (node (lf 59928551710733) (lf 860280998322323492) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554573168874) (lf 76969840869388) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301739535) (lf 3473791) (lf 1062960569982206012) (lf 5301739535)) (node (lf 3288686605) (lf 1116978477548535836) (lf 3288686605) (lf 3288686605)) (node (lf 102158438002440724053245970) (lf 122610311200816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 1098959680723877908) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235077) (lf 783718705078321192) (lf 1098992666073170000) (lf 117108257235077)) (node (lf 12013838485) (lf 9298276005921082507318) (lf 12013838485) (lf 12013838485)) (node (lf 67626072694859) (lf 1004418179181199434) (lf 67626072694859) (lf 67626072694859)) (node (lf 68726792364093) (lf 936838887815741476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663780156267462668) (lf 131952334995532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922720) (lf 1004384089891045384) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990891) (lf 74771354484744) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 936842186350624810) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1677795335) (lf 3359063) (lf 134148204068912) (lf 1677795335)) (node (lf 6715398561535624495238) (lf 927847086555775000) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028331806791) (lf 1062954526426628132) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 1062926485121597452) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 927831143100301328) (lf 108858631045188) (lf 82209907429036952849072140)) (node (lf 7315169293) (lf 864793394311282728) (lf 7315169293) (lf 7315169293)) (node (lf 51132995625029) (lf 14965833784) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 945837291111743508) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429659287) (lf 963877534318641198) (lf 14429659287) (lf 14429659287)) (node (lf 135801968418983) (lf 138551351017548) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869909) (lf 1099000919389798492) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606910172) (lf 8117504231320823922724) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270359) (lf 981902379597906006) (lf 270359) (lf 270359)) (node (lf 6912860231) (lf 945860934235734024) (lf 6912860231) (lf 6912860231)) (node (lf 7852564517) (lf 945830694041911304) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 936842187961401386) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 6979780656) (lf 1335429)) (node (lf 1826959) (lf 6420223621556246741008) (lf 1826959) (lf 1826959)) (node (lf 1477237857751449608) (lf 1004413776973873164) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 66528037642281) (lf 666609713886167052) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033287691) (lf 3342691) (lf 134148203774008) (lf 5033287691)) (node (lf 57728185999397) (lf 9298140881439586730008) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434573) (lf 105014769451050) (lf 62127843434573) (lf 62127843434573)) (node (lf 1990771) (lf 7748542315054057996300) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 107212584878104) (lf 134148204068932) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 7822239238048180518958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206549) (lf 129755190755388) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259417144) (lf 765702099828031524) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 720660063086346376) (lf 927848738104918074) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550600218) (lf 1080977167783411788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455517) (lf 666607516205088776) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958111) (lf 936839987327336486) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 120952453627952) (lf 4630618117)) (node (lf 319523) (lf 927847086018904080) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 105013293056020) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 747674507984289804) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167521805) (lf 3449251) (lf 120952453627964) (lf 5167521805)) (node (lf 3959775243) (lf 105563585871900) (lf 3959775243) (lf 3959775243)) (node (lf 132505178595473) (lf 12818251824) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 747678906567671828) (lf 2007157) (lf 2007157))) (node (node (lf 83418980732527781374738436) (lf 107215269888028) (lf 936859780147445834) (lf 83418980732527781374738436)) (node (lf 11289920813158002606098) (lf 9298239972726016966702) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430150809) (lf 134155384815684) (lf 14430150809) (lf 14430150809)) (node (lf 16846315739) (lf 945846087204601892) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 131954281570416) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 8855401038958056620110) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 747672308961034248) (lf 942181) (lf 942181)) (node (lf 1157563659344281792) (lf 93463052156970) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 945870276460675120) (lf 4765048839)) (node (lf 56628540153895) (lf 702645109854011416) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140365) (lf 122606552842276) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 936825693676109836) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 107214597963811) (lf 990907372917112892) (lf 9731956871)) (node (lf 7315218469) (lf 9298113862040845713436) (lf 7315218469) (lf 7315218469)) (node (lf 118211795902611) (lf 134153237332016) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 945837291111645204) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408773) (lf 107215269986344) (lf 1098999263142936668) (lf 14295408773)) (node (lf 11946721428) (lf 1080969476168351802) (lf 11946721428) (lf 11946721428)) (node (lf 121510733439179) (lf 1099000918181838922) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 1062939679261163556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 954876383787122766) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 105012487651336) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 74773770403848) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 1098971775351881770) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2751668233) (lf 3391835) (lf 936846586007912498) (lf 2751668233)) (node (lf 8486322024707295297670) (lf 1080969473886650392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920481182758551566) (lf 860280998456541222) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722695729) (lf 936825693676208140) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697059469) (lf 981891930814890000) (lf 945866977925742660) (lf 114908697059469)) (node (lf 1433647) (lf 963875884648546344) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 115461539381304) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 7748542319452104507412) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 1116988376039227438) (lf 14429642887) (lf 14429642887)) (node (lf 1107989974220161174) (lf 1135020368680943694) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398294605) (lf 134153237332072) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056879) (lf 8707854084876131860516) (lf 1056879) (lf 1056879))) (node (node (lf 188431) (lf 1080983770423492698) (lf 188431) (lf 188431)) (node (lf 963883583311200390) (lf 122604674154504) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547813) (lf 891787497708224520) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 9003001993354556440618) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 108856349261872) (lf 1335431)) (node (lf 2214830097) (lf 8855193839290336739344) (lf 2214830097) (lf 2214830097)) (node (lf 58829979623499) (lf 1004423672578670604) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 6272631652368769122316) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3375473) (lf 990902974870536248) (lf 11476770955)) (node (lf 57727649128457) (lf 8855193845887406506012) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465169) (lf 936853737262678058) (lf 5436465169) (lf 5436465169)) (node (lf 7986896979) (lf 8117504218126684389388) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013707411) (lf 963877532842246168) (lf 7748569368537659473990) (lf 12013707411)) (node (lf 26941189333009) (lf 105564793831470) (lf 26941189333009) (lf 26941189333009)) (node (lf 47834326425623) (lf 108864469516356) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 7305676355290286866468) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 1116999922454822970) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 1080980466318344268) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510666338460) (lf 6125057697579801018376) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067577) (lf 1062940778772791334) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 936857579513495600) (lf 9463472261)) (node (lf 1400995) (lf 1080969473349779472) (lf 1400995) (lf 1400995)) (node (lf 51132727140427) (lf 1004413777510744084) (lf 51132727140427) (lf 51132727140427)) (node (lf 8389533805) (lf 765688906493804556) (lf 8389533805) (lf 8389533805))) (node (node (lf 702640716170477700) (lf 3375485) (lf 909835981346619452) (lf 702640716170477700)) (node (lf 129205167022219) (lf 981890282352754716) (lf 129205167022219) (lf 129205167022219)) (node (lf 131955422773392) (lf 12818350128) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434676557187077582389332) (lf 8117333085738890510356) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321931657363) (lf 954870333855924252) (lf 9002956974950468698186) (lf 86321931657363)) (node (lf 16308953267) (lf 105565330702390) (lf 16308953267) (lf 16308953267)) (node (lf 14363033752) (lf 1004418178912763974) (lf 14363033752) (lf 14363033752)) (node (lf 16846119099) (lf 7674647265562168016932) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477269) (lf 136352327729219) (lf 33537319477269) (lf 33537319477269)) (node (lf 1581247) (lf 9298140914424935563348) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 765686707470549000) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 1062942977795948586) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 1098992666072973360) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 864783497632743448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551661581) (lf 1004411579561197604) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 1098955282677366796) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 878294295977984016) (lf 1062970465587003452) (lf 13892706443)) (node (lf 4094042149) (lf 9150666010240467468316) (lf 4094042149) (lf 4094042149)) (node (lf 133605361377491) (lf 122607492431922) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114389) (lf 891794094777925652) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910023) (lf 878301994572759086) (lf 1677910023) (lf 1677910023)) (node (lf 134152365310100) (lf 8043735281518988918842) (lf 134152365310100) (lf 134152365310100)) (node (lf 121510733373595) (lf 1004423677276291154) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180253) (lf 936838887815807012) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572181645) (lf 1080977173353726030) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 105012487749640) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 891787497708126216) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 93465468239914) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 111055640952888) (lf 92919001325703)) (node (lf 22542605918217) (lf 954846689524023320) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300559) (lf 105014501015590) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225344864161882050265136) (lf 1062926485121630220) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 114909770817677) (lf 1135014318145765392) (lf 945870276460675140) (lf 114909770817677)) (node (lf 61026049777679) (lf 1135012670488936488) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045589) (lf 129757338239032) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 9002947938064399990804) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 107215270101046) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136297) (lf 981902379396579414) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 6051162634893771505672) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 801731996492890150) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 1135039060579942512) (lf 1319063) (lf 1319063)) (node (lf 5436399685) (lf 1004384090159480844) (lf 5436399685) (lf 5436399685)) (node (lf 7047274567) (lf 74773770567688) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 97860561813552) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 4026990640) (lf 155653)) (node (lf 1269903) (lf 6198808649475800924176) (lf 1269903) (lf 1269903)) (node (lf 7047012361) (lf 105012756152332) (lf 7047012361) (lf 7047012361)) (node (lf 16577781959) (lf 8707754990291166740488) (lf 16577781959) (lf 16577781959))) (node (node (lf 684626317392527492) (lf 3490145) (lf 108856349327416) (lf 684626317392527492)) (node (lf 31338833174537) (lf 7822347312344609701912) (lf 31338833174537) (lf 31338833174537)) (node (lf 8191291231262545068174) (lf 1004423674323501094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347153) (lf 990868890010025996) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936836693155233932) (lf 878297595049787416) (lf 990907372917112900) (lf 936836693155233932)) (node (lf 131403384971431) (lf 1134999473396219944) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804051) (lf 122608834625596) (lf 14832804051) (lf 14832804051)) (node (lf 9150697582724241866934) (lf 747687701318516772) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84122774184073) (lf 981891933365026870) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511308765289750265880) (lf 1117012567241195610) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6241755165) (lf 630578718649188360) (lf 6241755165) (lf 6241755165)) (node (lf 2056439) (lf 936839987327270950) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3309881) (lf 6979813424) (lf 1335443)) (node (lf 10805813401) (lf 7822203192758487072784) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233316286277107722) (lf 860277698713649172) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 7305649320498383061004) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3539313) (lf 1098993765584617528) (lf 13624369291)) (node (lf 11342758052) (lf 8855220867485170778140) (lf 11342758052) (lf 11342758052)) (node (lf 7583965261) (lf 105014769811498) (lf 7583965261) (lf 7583965261)) (node (lf 16443662515) (lf 1062926485121990668) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 878294296783290396) (lf 8117513257211776352326) (lf 14161240211)) (node (lf 7583703057) (lf 1080969475363045422) (lf 7583703057) (lf 7583703057)) (node (lf 14430134423) (lf 120952453627967) (lf 14430134423) (lf 14430134423)) (node (lf 8255332443) (lf 9002776810074652622884) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361555) (lf 113262785462350) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998013082) (lf 1080983764853276748) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827031) (lf 738665110243147784) (lf 1827031) (lf 1827031)) (node (lf 1056881) (lf 936839988938145830) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11074183301) (lf 3490121) (lf 1098987168514752560) (lf 11074183301)) (node (lf 10773348921001831055364) (lf 963849490866470928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 42336231399437) (lf 122605479460884) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399416036) (lf 8707628891700623392780) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798148) (lf 3359103) (lf 945866977925742652) (lf 85771571798148)) (node (lf 8633913991695749628042) (lf 963856087936237596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 114362027737136) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566740) (lf 945837291111579668) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537345173) (lf 1116982328255512604) (lf 9002956978249003581520) (lf 10537345173)) (node (lf 133603213631667) (lf 1116998272918945846) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 1062972120894373958) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 90164517371940) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 116561319460940) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17181450430) (lf 860264503768612872) (lf 17181450430) (lf 17181450430)) (node (lf 1990887) (lf 8707628889501600137224) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 1062942977796014122) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 1062970465587003440) (lf 13356032135)) (node (lf 127005875314855) (lf 864791194214252568) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114897932) (lf 1004423674189283364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 936825693676175372) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 105564056190992) (lf 936857579513495620) (lf 1187857)) (node (lf 7315267597) (lf 9297942731852075089960) (lf 7315267597) (lf 7315267597)) (node (lf 8929206032956583854226) (lf 1099000916571226162) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 1098959680723976212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268893331) (lf 107214061273134) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 119859653066828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 122610311299164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 8707755005684329529380) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990878240020267148) (lf 1080980471888609364) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 1004411577682149384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 891787497708158984) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 7674755355251759988778) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 114354578456624) (lf 1106053)) (node (lf 1564823) (lf 702640711807500304) (lf 1564823) (lf 1564823)) (node (lf 7047094281) (lf 891817738975625228) (lf 7047094281) (lf 7047094281)) (node (lf 66528037642341) (lf 8117513223126915891208) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 756688309946753156) (lf 3195235) (lf 120952453627960) (lf 756688309946753156)) (node (lf 26940786647049) (lf 8043735262827291246616) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 105014769352746) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 891789699013197836) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1543675923) (lf 105563317362712) (lf 1062970465587003460) (lf 1543675923)) (node (lf 1071961176664260774) (lf 9298239969427482083368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482325) (lf 122610311200828) (lf 16443482325) (lf 16443482325)) (node (lf 66528440295481) (lf 7674593222366639472676) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805780629) (lf 105565599850554) (lf 10805780629) (lf 10805780629)) (node (lf 94902964506261946789871642) (lf 1135043458425127032) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 630578721601978376) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 1062940778772693030) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 111055641018416) (lf 1409359877)) (node (lf 12953329817) (lf 864791193677381648) (lf 12953329817) (lf 12953329817)) (node (lf 129206509461643) (lf 122605479002132) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 8707601870102859120652) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143932939) (lf 3342709) (lf 111055641018428) (lf 42333143932939)) (node (lf 11342741640) (lf 7822239228152575868956) (lf 11342741640) (lf 11342741640)) (node (lf 663569) (lf 1098983323848310826) (lf 663569) (lf 663569)) (node (lf 16846315699) (lf 7748371182666264117268) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496403) (lf 837759151358033948) (lf 1098987168515031110) (lf 15944596496403)) (node (lf 32439284424723) (lf 8855392014166615818286) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 129755190755396) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 891802890870849572) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 119859653664858) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 1135039055815114828) (lf 68723570860061) (lf 68723570860061)) (node (lf 193522637176864) (lf 8707601867903835865096) (lf 193522637176864) (lf 193522637176864)) (node (lf 17249018097) (lf 1062940778773151782) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 111057654333488) (lf 2617319431)) (node (lf 1026913085091496068) (lf 9150666003643397701648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132727140421) (lf 1004396186398179364) (lf 51132727140421) (lf 51132727140421)) (node (lf 138554371817700) (lf 76970377740300) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3154239495) (lf 3506559) (lf 1098989367538040892) (lf 3154239495)) (node (lf 7315267627) (lf 1134992876326453276) (lf 7315267627) (lf 7315267627)) (node (lf 102158438020455122562727954) (lf 12818645040) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549875) (lf 81367887446036) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295441557) (lf 819747502097350696) (lf 8707854110164899299410) (lf 14295441557)) (node (lf 16443138213) (lf 105565599137850) (lf 16443138213) (lf 16443138213)) (node (lf 67626072629275) (lf 1004423676739420234) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419804) (lf 945846087204700196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 131954482479180) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 1004392885984198664) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 891787497708060680) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 990885382684377130) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 1099008059235991600) (lf 22541666230281)) (node (lf 8486322024707362447522) (lf 954868684320047128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 1062972118612672548) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 76970377838604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072136) (lf 927848735286345744) (lf 1062958370958917700) (lf 82209907429036952849072136)) (node (lf 7315365901) (lf 105564391178280) (lf 7315365901) (lf 7315365901)) (node (lf 64327672045651) (lf 122608834625592) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 990873288056537108) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 981891932828155950) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418967) (lf 954876383585796174) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869901) (lf 129749620686911) (lf 6241869901) (lf 6241869901)) (node (lf 1139548161054703836) (lf 936838889426518052) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270351) (lf 1080981571400237142) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 1004418174752014344) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 74773770502152) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 8707800044979138199594) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 129749620293680) (lf 1597573)) (node (lf 8191210140627507527822) (lf 864783497095872528) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 936853735249412108) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 666609714423037964) (lf 7584161833) (lf 7584161833))) (node (node (lf 5033517067) (lf 3211625) (lf 936857579513495608) (lf 5033517067)) (node (lf 57727112224777) (lf 6420223628153316507676) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523155985) (lf 105014769516586) (lf 44535523155985) (lf 44535523155985)) (node (lf 8255348851) (lf 8117477196528920117260) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 927848735823216664) (lf 1099008059235991620) (lf 5570453523)) (node (lf 3288719401) (lf 864793394713935918) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269653364884) (lf 129757338239036) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130805) (lf 765702100364902436) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269787) (lf 954870335869190202) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 1135020364117164108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053766813) (lf 7748299118475156291592) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 91266444886054) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 6979878960) (lf 2483200005)) (node (lf 417827) (lf 954868683783176208) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 122605479100436) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234301610) (lf 747674510937079820) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167620109) (lf 3506553) (lf 6979878972) (lf 5167620109)) (node (lf 7181131819) (lf 927847086824210460) (lf 7181131819) (lf 7181131819)) (node (lf 16107839694) (lf 14965735472) (lf 16107839694) (lf 16107839694)) (node (lf 68727597867123) (lf 7748380189865518874644) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981044251920580612) (lf 89620667269148) (lf 8707800062571324244042) (lf 10182981044251920580612)) (node (lf 11289920815357025861650) (lf 864793395250806838) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711868569) (lf 1004413780866187334) (lf 16711868569) (lf 16711868569)) (node (lf 16846315707) (lf 990882084149395492) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 131954281152579) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 9150666037728258162766) (lf 516155) (lf 516155)) (node (lf 942187) (lf 747672311913824264) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 936842186350526506) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 990906273405468720) (lf 9597689991)) (node (lf 56628540203047) (lf 8043483061248158040088) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162573) (lf 105014366863396) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584210991) (lf 990868890009862156) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 878285499884830736) (lf 115455700910140) (lf 11745239183)) (node (lf 4093992973) (lf 8043744272225569259548) (lf 4093992973) (lf 4093992973)) (node (lf 133605361361107) (lf 134155384815664) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980582645) (lf 990873288056438804) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822122132367603810436) (lf 927848736896958504) (lf 9003074078436385194076) (lf 7822122132367603810436)) (node (lf 16376021156) (lf 1116998273187381306) (lf 16376021156) (lf 16376021156)) (node (lf 138003542139091) (lf 945870283775557712) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 1098968476816998436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88521223348365) (lf 963883583041880142) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 122604673695752) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 1062924286098276360) (lf 1597603) (lf 1597603)) (node (lf 3424537) (lf 891806189405896746) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79790579942186610048679940) (lf 3473755) (lf 9003001997752602951730) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 1116998270905679896) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758518798) (lf 105014500917286) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129722499121) (lf 945832893065166860) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114908697059465) (lf 1080953530431176720) (lf 990902974870536260) (lf 114908697059465)) (node (lf 26941189349415) (lf 981890283158061096) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 122609640030264) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 8117477200926966628372) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 1116999921649516590) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220062870) (lf 1080980471687282772) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398294557) (lf 134155384815720) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 1062939679261524004) (lf 1007727) (lf 1007727))) (node (node (lf 516119) (lf 1117012567442522202) (lf 516119) (lf 516119)) (node (lf 1035941177349128326) (lf 1098983321566609416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 134156258156708) (lf 936823494653018120) (lf 134156258156708) (lf 134156258156708)) (node (lf 3326245) (lf 1062942977796407338) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 111055640952880) (lf 1597575)) (node (lf 270365) (lf 9150341744470226436112) (lf 270365) (lf 270365)) (node (lf 58829979639883) (lf 122604942589964) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 738667307924226060) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 3441009) (lf 1062960569982206008) (lf 13624254603)) (node (lf 57728185999369) (lf 9150341751067296202780) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965263) (lf 945860936517435434) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 936825695286984716) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 981891931351760920) (lf 8117504250012521594950) (lf 14161191059)) (node (lf 62125695688745) (lf 927847088032170030) (lf 62125695688745) (lf 62125695688745)) (node (lf 1540295949585891350) (lf 122608834625604) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8389615731) (lf 7674611236765148987428) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107144219) (lf 1135014320964337722) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 1117009263874179148) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135028616763703452) (lf 6272631650169745866760) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067569) (lf 936839987327434790) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 945864778902454320) (lf 10000343173)) (node (lf 1466531) (lf 1116998270368808976) (lf 1466531) (lf 1466531)) (node (lf 59928820162635) (lf 936853735786283028) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194637) (lf 765688907030675468) (lf 7584194637) (lf 7584194637))) (node (node (lf 702640716170477700) (lf 3391869) (lf 936857579513495612) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 1080969474155085852) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131955422773392) (lf 14965833776) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250681444) (lf 81367618945044) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876947) (lf 963877533110681628) (lf 8707854105766852788298) (lf 10268876947)) (node (lf 12550824083) (lf 927847088569040950) (lf 12550824083) (lf 12550824083)) (node (lf 136353804877976) (lf 1004423676470984774) (lf 136353804877976) (lf 136353804877976)) (node (lf 9298289549712696230074) (lf 90163980468260) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 136352529645688) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 9298140915524447191126) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 765686708007419912) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 1098971775351783466) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 990907372917112880) (lf 11208351879)) (node (lf 100617059377319) (lf 9150341748868272947224) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625468941) (lf 909832139095752740) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 801717703512834060) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 878297594512916496) (lf 129749620686908) (lf 11745222791)) (node (lf 3288637453) (lf 864786797241417768) (lf 3288637453) (lf 3288637453)) (node (lf 133605092909203) (lf 1004411580500721714) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 909808493555843092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3691192343) (lf 837765199141748782) (lf 3691192343) (lf 3691192343)) (node (lf 16375906452) (lf 9298276008120105762874) (lf 16375906452) (lf 16375906452)) (node (lf 138003407855819) (lf 115461539561554) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 90166933356580) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 720662262378037388) (lf 1117005970372755534) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704884293) (lf 122604673794056) (lf 5704884293) (lf 5704884293)) (node (lf 7852597349) (lf 936823494652919816) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 1062942977796112426) (lf 3391773) (lf 3391773)))) (node (node (node (lf 84122371432581) (lf 3375457) (lf 114354578489400) (lf 84122371432581)) (node (lf 57727112241189) (lf 963853888912982040) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967751) (lf 122606687125542) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991998988336) (lf 1098955282677465100) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114909770817673) (lf 878287699444989976) (lf 990906273405468740) (lf 114909770817673)) (node (lf 91277957943850287122169894) (lf 954855485617045544) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135043605) (lf 134153237332024) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8117513229723985657876) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598996) (lf 107214598144054) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 1080981571198910550) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241820749) (lf 6124949611188743929864) (lf 6241820749) (lf 6241820749)) (node (lf 2105591) (lf 91263223595046) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1135043458626453624) (lf 1319055) (lf 1319055)) (node (lf 7047012421) (lf 860277698176778252) (lf 7047012421) (lf 7047012421)) (node (lf 7047274535) (lf 1062924286098440200) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 97861098684464) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 4563861552) (lf 155655)) (node (lf 1564827) (lf 6420169578360718196752) (lf 1564827) (lf 1564827)) (node (lf 7047094341) (lf 105012756185100) (lf 7047094341) (lf 7047094341)) (node (lf 16577781927) (lf 8707773004689676255240) (lf 16577781927) (lf 16577781927))) (node (node (lf 756683911430455428) (lf 3514795) (lf 111055641018424) (lf 756683911430455428)) (node (lf 57728185999399) (lf 7896134288639582126104) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297806) (lf 122606687420454) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731837136) (lf 76972793823244) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 936836693155233928) (lf 878301993096364056) (lf 1062964968028782660) (lf 936836693155233928)) (node (lf 131403384971407) (lf 8855364989270316662824) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416787) (lf 122609103093820) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 747687701855387684) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 1080971125167358006) (lf 10268893333) (lf 10268893333)) (node (lf 1405189058262794264) (lf 1135026965750710362) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389369885) (lf 630578719186059272) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 945847186716229670) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3359035) (lf 129749620326448) (lf 1597587)) (node (lf 10805813393) (lf 8855220860888101011472) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 860280997248581652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 7453223273088327909388) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3178869) (lf 1062970465587003448) (lf 13624500363)) (node (lf 92919873962120) (lf 6863008536317934354460) (lf 92919873962120) (lf 92919873962120)) (node (lf 7583965261) (lf 122606955855914) (lf 7583965261) (lf 7583965261)) (node (lf 16577880275) (lf 9003074034455920082956) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 783715955829489692) (lf 8707854103567829532742) (lf 14161436819)) (node (lf 62125695639569) (lf 1116998272382074926) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577650887) (lf 122610311200836) (lf 16577650887) (lf 16577650887)) (node (lf 8255266907) (lf 90163711967268) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361547) (lf 116561320345684) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 1117012562409111628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 7305649318299359805448) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 9002947947960004640806) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 738671712145571973) (lf 3162443) (lf 936859778536783920) (lf 738671712145571973)) (node (lf 11342749829) (lf 1080943082922934288) (lf 11342749829) (lf 11342749829)) (node (lf 59929625469003) (lf 1062972117538930708) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399416036) (lf 9002776796880513089548) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3383707) (lf 990902974870536252) (lf 1171471)) (node (lf 3288686629) (lf 981870486714155036) (lf 3288686629) (lf 3288686629)) (node (lf 102158438020456222141603906) (lf 115461539381296) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 990873288056373268) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525703317) (lf 1116999920441557020) (lf 990906274210873424) (lf 117108525703317)) (node (lf 133603213598867) (lf 1135012671428460598) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 1099000917913403462) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 891802890870947876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 117660831105100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750441922720) (lf 1004379691844468744) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892547) (lf 74770549178376) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 93463052255274) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 1098999263142838320) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 864793393237540888) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 105014367158308) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 990868890009927692) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907356971112272592904) (lf 107215269789712) (lf 945864778902454340) (lf 82209907356971112272592904)) (node (lf 4093943821) (lf 864791195287994408) (lf 4093943821) (lf 4093943821)) (node (lf 8929206034056095482002) (lf 12818284600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 891794094777991188) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 927848737299611694) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 131954281152588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1062972122370768988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 8117477209723059650596) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489035404) (lf 1117009268907638868) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630279) (lf 1004413776705437704) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 909801896486076424) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 8707773023381373927466) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 115454224302128) (lf 1138821)) (node (lf 1826967) (lf 7822122127965194256400) (lf 1826967) (lf 1826967)) (node (lf 1477237857751449668) (lf 1004411577950584844) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 8121032805) (lf 9002956938666584981512) (lf 8121032805) (lf 8121032805))) (node (node (lf 2885787659) (lf 3260771) (lf 6979878968) (lf 2885787659)) (node (lf 57727649128485) (lf 9150539907251877609496) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465229) (lf 860285396771553322) (lf 5436465229) (lf 5436465229)) (node (lf 140753663541456) (lf 8707754992490189996044) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1812111379) (lf 107215269855256) (lf 1098999263142838340) (lf 1812111379)) (node (lf 1071961176664260750) (lf 9298275998224501112872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832803989) (lf 12818645052) (lf 14832803989) (lf 14832803989)) (node (lf 66528306077753) (lf 747687705076613156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876937) (lf 107215270133818) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665770) (lf 954876376337989708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718491165) (lf 8707493781512778776584) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 1098969576328527910) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 114354578554928) (lf 2483101701)) (node (lf 12953329809) (lf 864793392700669968) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173398212802) (lf 105013293023252) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 9002749775282748817420) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946296333) (lf 3252619) (lf 114354578554940) (lf 1946296333)) (node (lf 1400875) (lf 9297978754052024352796) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 1099000916034355242) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 8707601874500905631764) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 878304192388087836) (lf 7748569370736682729546) (lf 46731190542357)) (node (lf 63225878470707) (lf 9298113871936450363438) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 129757338239044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 909817289648767012) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 119859855229018) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 1135043453861691468) (lf 8389107741) (lf 8389107741)) (node (lf 1585337443753263136) (lf 747672308155727880) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 17249018049) (lf 93462246850602) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 1062960569982206000) (lf 4764803079)) (node (lf 1368103) (lf 9298239956233342550032) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 105014366699556) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554573168868) (lf 891789696731316236) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5301985295) (lf 107212852977692) (lf 114356189265980) (lf 5301985295)) (node (lf 4093992997) (lf 8043708243428550230044) (lf 4093992997) (lf 4093992997)) (node (lf 120410953392339) (lf 129755190755376) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662549) (lf 81368424316948) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537312389) (lf 105564391890984) (lf 9003002015344788996178) (lf 10537312389)) (node (lf 16443138197) (lf 927847088837476410) (lf 16443138197) (lf 16443138197)) (node (lf 12765696388745191374874) (lf 122609103339594) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658419772) (lf 990882084149493796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 136352529055820) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 1004393985495842824) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 936823494652854280) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 93465468174378) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677860873) (lf 3424599) (lf 97860561862706) (lf 1677860873)) (node (lf 8486285992611741450374) (lf 963875883574804504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 43435743043599) (lf 1098983323445657636) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 891789696731414540) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 954870333050617872) (lf 1098987168514752580) (lf 82209907429036952849055752)) (node (lf 11068316686594471133196) (lf 927847087629516840) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 51132995624981) (lf 122609103093816) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1098959680724041748) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 1080959579020197934) (lf 14429642899) (lf 14429642899)) (node (lf 855784546461073558) (lf 1080977173152399438) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389369947) (lf 129755190755432) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609204256988) (lf 8707800041680603316260) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 221207) (lf 1117010368419266646) (lf 221207) (lf 221207)) (node (lf 127007486173319) (lf 1004423672310235144) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443613413) (lf 1062924286098374664) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 9002947950159027896362) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 134148203675696) (lf 1138823)) (node (lf 1318945) (lf 756683907336044560) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 945860934504169484) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032745) (lf 666609714691473420) (lf 8121032745) (lf 8121032745))) (node (node (lf 9597722763) (lf 3260777) (lf 108858631045176) (lf 9597722763)) (node (lf 31339370061833) (lf 864783497901178908) (lf 31339370061833) (lf 31339370061833)) (node (lf 663631) (lf 122606955561002) (lf 663631) (lf 663631)) (node (lf 7852679251) (lf 8707773006888699510796) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 954870333587488792) (lf 7674755370644922777670) (lf 10134659219)) (node (lf 3288719377) (lf 7822257252446690033710) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 134153237332028) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 765702100633337892) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946378259) (lf 981891933633462330) (lf 1946378259) (lf 1946378259)) (node (lf 102816351084699) (lf 963886874261880908) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053717661) (lf 8117233999950018412552) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 1062940778772758566) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 129749620391984) (lf 4630683653)) (node (lf 1351843) (lf 963875883037933584) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 122605479165972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 765688905688498188) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 3187075) (lf 129749620391996) (lf 86321394720907)) (node (lf 102816082649227) (lf 954868684588482588) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027440272) (lf 12818284592) (lf 14027440272) (lf 14027440272)) (node (lf 68727597867109) (lf 9002758786880050085908) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981046450943836164) (lf 107212853313564) (lf 9002947967751213940810) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 7822257256844736544822) (lf 12550856883) (lf 12550856883)) (node (lf 16711852185) (lf 1004417079401119814) (lf 16711852185) (lf 16711852185)) (node (lf 16846250203) (lf 90166933192740) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 131954483134576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 8043744303011894837332) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 8707610875103090622472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 990885382684278826) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 114356189265968) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 9297861658262689251352) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59929625468997) (lf 122606552907812) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960495) (lf 76972793659404) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892722831) (lf 734172510832263184) (lf 1098993765584617532) (lf 13892722831)) (node (lf 7315365931) (lf 9298122869240100470812) (lf 7315365931) (lf 7315365931)) (node (lf 120410819158163) (lf 105015306289202) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641205973) (lf 1098959680723943444) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 1080971124227833896) (lf 1099008059235991656) (lf 1237015)) (node (lf 16376021140) (lf 1135012671696896058) (lf 16376021140) (lf 16376021140)) (node (lf 121510733439131) (lf 122609505992784) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245805) (lf 891802890871013412) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506840682645) (lf 981897981551394894) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 105012487716872) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1098953083654111240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 936842186350690346) (lf 3490073) (lf 3490073)))) (node (node (node (lf 84122371432583) (lf 3490139) (lf 4563894328) (lf 84122371432583)) (node (lf 26940786663461) (lf 1135012669415194648) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858300615) (lf 1004400584578973734) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 990868890009960460) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88520417976457) (lf 1080971122617221136) (lf 1062960569982206020) (lf 88520417976457)) (node (lf 26941189316623) (lf 1080969474960392232) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045637) (lf 122610311200824) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 9002920916466635718676) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026202252887867526) (lf 1135002774548742190) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 1117009268706312276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 1099008064269221996) (lf 68725718605901) (lf 68725718605901)) (node (lf 974959) (lf 9003074047650059616292) (lf 974959) (lf 974959))) (node (node (lf 10551816850932691550222) (lf 1135026965952036954) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1035945575395639430) (lf 1099000913752653832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 945830694041976840) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 1098971775352242218) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 114354578489392) (lf 1204363)) (node (lf 2214797329) (lf 9297915697060171284496) (lf 2214797329) (lf 2214797329)) (node (lf 50033081278475) (lf 1062954524816015372) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 738667308461096972) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3457393) (lf 945870276460675128) (lf 11476787339)) (node (lf 89464347826477860678582280) (lf 864786796436111388) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436465169) (lf 1004418177033715754) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 8707800028486463782924) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 1080971123154092056) (lf 936857581124190278) (lf 12013723795)) (node (lf 62125695688721) (lf 954868685796442158) (lf 62125695688721) (lf 62125695688721)) (node (lf 1540295949585793046) (lf 122609103093828) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8389615723) (lf 8117333094534983532580) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959644171) (lf 12886237260) (lf 3959644171) (lf 3959644171)) (node (lf 855786745484361882) (lf 1135023662652096588) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 138553297944732) (lf 738665108900970504) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056893) (lf 945847186716393510) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 990900775847247920) (lf 11074084997)) (node (lf 1351717) (lf 1135012668878323728) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 945860935041040404) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 7305676342096147333132) (lf 8389501005) (lf 8389501005))) (node (node (lf 79174300680324) (lf 3416479) (lf 108858631045180) (lf 79174300680324)) (node (lf 1053944579064422562) (lf 1116998271174115356) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16107839632) (lf 108864469516336) (lf 16107839632) (lf 16107839632)) (node (lf 13724936103172250681428) (lf 81367887380500) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 117108257235091) (lf 981870486713819164) (lf 9003002010946742485066) (lf 117108257235091)) (node (lf 16308986035) (lf 954868686333313078) (lf 16308986035) (lf 16308986035)) (node (lf 136353804877976) (lf 108864469794886) (lf 136353804877976) (lf 136353804877976)) (node (lf 2072701) (lf 936838887815708708) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 138551351337084) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 9298239996915272777818) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 7305676339897124077576) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 801734196187250730) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 115455700910128) (lf 13355835527)) (node (lf 96218610196615) (lf 6715398552731947221016) (lf 96218610196615) (lf 96218610196615)) (node (lf 100344827939109294114947140) (lf 1004413778584485924) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194319) (lf 76969840934924) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 878301992559493136) (lf 134148204068924) (lf 13892706439)) (node (lf 7315267621) (lf 783718699239850024) (lf 7315267621) (lf 7315267621)) (node (lf 8929206034056162730178) (lf 1004413779524010034) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549861) (lf 945837291111677972) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 878304193596047406) (lf 5838675991) (lf 5838675991)) (node (lf 1499191) (lf 113262583201868) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 122609640210514) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 1062939679261229092) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 1135020368882270286) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5167947781) (lf 105012487815176) (lf 5167947781) (lf 5167947781)) (node (lf 7047258181) (lf 74773770469384) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 7674737340853250474026) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454789) (lf 3408225) (lf 120952453562424) (lf 92918464454789)) (node (lf 31339370061863) (lf 981868287690899480) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912858267791) (lf 1004411579695415334) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991730552880) (lf 891789696731480076) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 720655664502898824) (lf 756694357796782104) (lf 114356189265988) (lf 720655664502898824)) (node (lf 91277957943850287122169870) (lf 981877083783921704) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308438262509879364) (lf 12818350140) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781975) (lf 9002956945263654748180) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428896601853558792) (lf 927848737836482614) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 1117010368217940054) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369941) (lf 6272523563778688778248) (lf 8389369941) (lf 8389369941)) (node (lf 2105583) (lf 91263492030502) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 6420151563962208682000) (lf 1564833) (lf 1564833)) (node (lf 4765294601) (lf 1004393985764278284) (lf 4765294601) (lf 4765294601)) (node (lf 6912794663) (lf 1098953083654275080) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 891810587452260400) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p36752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b2139c23904e50b0e11d82c289cf0f6c27344e187b61382135c23904d50fde1eb83f68a5f1694297436f877e0dba1b9c3bf06e50d2611e8348858b08ec16243f587ae0fd21f8c3d707e10fce1eb83f288670f64219443587b210d2272c3db09c90f161dd83c487870eec1e145678b46159a2b1c5a30ac515862d185608acb168c2b243f987ae0fe2915c5f123ad137e1ed84dea40708ec90145d58baa48aa938c22923c946861df91a0a4df1984347526d820e0174137526b82fa49a644087d591661f52187c26b04e2180c18748019166200240ec8b31039499e02e8214a4cb198434452638456041a75bc1a903b93ace7598eb6a4c308a41e4525f8f9e22aa92ec6070e31496e32086430bad49660d9919086131e5c184821487f3019430483f8a4af08f4398872b0691495606e80d90051494e00a85bf018949461df86f902d20dca927cec7204606f472a4f9f86420c8c51d4eb58e5e16543b444e387b6138a759ceb31d6a13f47cf4eb389ea13c4759524d878203548c9524b846e00fc90c85b9018949260cd81c6a48f13d488252438366034410a486d8f46490c261887110e6231c45f887d10da16b40f5851ca48b1e8c2c09235043a22240e387e190661f82921c1a30e52130c2a752418456064a91fc731074148f62d28538a477197432d85d6a4730efc0b4836ea46f2204458c8b3116148d610e85810b5948ce9198a5b06fa2b9a919c37f06f62992913c44308b63a6286bcf01221e13cc8a744e38d5e138a7d4d22714e93e8e9098abe9d6f3adc7d484f31f453b9677290d709e642e2918d0391d9613cc83044e3824e138a917c7a9237a485c2eb522d87b218cc2eb522b8b8e007413843a3877a0e8a914c1f90406064a913caf906f22d12912c201041e064a911d215044a080c0f05221823a139290fd217243148762d2853ca4370d2401482b703620e9290cc05904e1137e2d185a509bd485e30386030f2d0cce11a8332a42b08940c9521387522d52908c2e305da3872907c3db023a138a906c731074546f63d491bca4170f6c27147c390f61f0a904c03d031e02221e3c3bb045a0f1a1d2c3bd0749481e1de8731074948160d481e2a40718cc05382c286230f041885201877608a41e151ffa3fe391471d82cd1cf539168ad82c91c8947fe71b8e4b05ae39628b9c2e122e547f618691fb8cd219942eb51f9a3f247ec74284431d4547ee8fc91fb08823a228fdc44723f33a5c74a84571d012eb62298451087e43d25d2cba50ade2eb28fbc449088a44328fac03323e717941f2483b90f620ea3e7c87b0f9d47c61bf86c0a3df0f3c22c81bf233e46e48f6c83d0fa320c43e851eb8b7616f439e517d8c1245f28f4c65507720c7c06482fea3cf035408251e58f560f228f1c6550c7619f28f0c7a5096216ba8efc22f0791477612687a70f2d20461eb85a70b4a0fe2084c8b71021040e08481fd02050c7618e8a20a3b7175c3638644a3b3049c2734365876e0d928ebc0430189475604e8430a3a716943278029034a0852402c8c7100947462d781c5239f21fc3eec8bf0fb90936396872b0bad031611b824c8183030400780c484df08e413751cd813a10ca8bec23922f9472e82c8443208d0f2e1dd87af079544068e59101238a43c28e5d1cb088a110c74f51cba26a116c74851c98e5e16543b551c7833a15428e2c44b08863a0a243c5a701c2121a8e1c09d086922164438884a383010408b8028a37f0ef439c91bd8cb61e5a8ddc5a3077a1cec3cb41e781aa08bc07f41e583ca07e40f351b989fa044409b51b786f22cea8dac5e1048946ce05185c90b8e170c16281ad005146c607c80bca35f1cc43cb51ad90d6231c3e951ab8b7e16e41fa51a9837204da8d3c1790269469605d81cf03aa08528d1c7470d854686381817506e5211e42388b71069062e42388b70fd906160c581850429467e2f4803709fa0f928cec4f5022604da8cdc21d03ee16b43f188c710f9466609b91978fe21f3644c87cc8faf057c37681810e261f5c44388b4a32b07f40fd83110f1a0dd28c9c661062146463978562811b026c05d408b811a0034045469187b24642345c68b0efe1a428c8c633014e10ca08cc7390741045e08c81170429463e40888b7114d121e3358486a31b0f04187518b8b4e19ac245476f85ae3c7a3b6c76d0ef61dba8c4c1690325461e2d38486912b22dc423485191422142431c4472065212e0b582148f731ee443147b78f6e225240ac7b910291fe645c87f886170f0418547bd8f7a212a3fbc8b70fed4616077918391061f1e45087c68c9f05bc0b980288c97193c2dd864aa30305c40b6802882cb059c0b2802887930eec1e4517f8e5e06ac2b1517d80ca09c23e0c827118e22ea3dfc655094e1e9406482230b5e21f444187c10f7e21c43e3889f0aa203ac225867ca2f701e403f8028a2f345dc71b82eb1f7545de16f82dd058e39128bace1d1e720b64789517385ca0b2c7e8517183f6080c0f1516fa2de4234222909aa2df112422c9086a2db1e043bf83d707b2122a8b5d16b213a116c843516b88961114848516987b245a4865845b215945a62258445216d459e0fe820503c545963c1877b03520e8a8b1c9b711ce0c7c4b151618956128c2568a46a2bf1e0c3c0915d80ba018410a515b85da0b8c16b8e36a2b30b5c17182e91e25) (ReplayFast.packedGroup 6 0x220a9acc57f04424d5e2d6922f0ea14d562738514a6a7097c96c52a98f3e4aa29a8d25506214d3e1ed83d90ac14d360708310a69706a40f0534983e603b29a3c6f106c94d16243920324f522963ce821b0c7602bc45252e1a5c221629a1c1af04294d061e4877d0efe4d028e8c8830eea4742446c2050ac91ede3db888ca67f0974186830b0f1a4cfa9a0c25d06224cfe1058374a4f7038493d48378f6e20da99ec069049e0aaa983c3bd260d4cee01e921100514ce691785aca66f08140834183843a04bc0c19234a66b06d41d151cba39640ba999c86f110121ce439887ea663032c075532f90d621f42d8532d84ce0d0c014532b8d521c12994c7b123bd4c9e0d281a722f54c9605b93238172474a976c19b25d94c860348180a63f06940d38028a63b06b410a52ed875a4bb298dc15d03014c6611791e4a62f21cc42b47c98c2a01c43e453158352481a934c5b1030749a40c153138efa1e143b553119caa39342208e50a61f111481b530d8df61e5a985c4172613196423953078e6a0e8c982c6a90f2d4c0e11493018f620f2297fc65905fd4bf63db87ee8fd31dfc18847bd8f7a1fa297dd2fb08b2112481652fba066111482552f98f8e220c2d552f78f764bd643e85aaa5e7161c3cf85aea5e31e1c1d252ef83364bb63918392a5d718a415f52e985ba3902425c5a510954b9e3d8868e9087210c44152e5828604ec01452e38b2614e2970c86f0a3d4b7e03780eca5bb088c03792db8b6249a40c052d986160c4433282c2a5af066c0e492d58fba21fc2d552d38fea20f2968c06f01de4b3e8c185b0a59b20143e252cb87ba105c87852c9810608ac95c92c78416064a962c729082e1542961d18106e94b060678474a52f161c94b52bf8e76159a94bc21d09620c9405791e1252e220c0f887c701d54af61f492bb8de2058c28f52b981064ade11580fea56b05a41b952b39c5239041638e52a563010405e529f8e6a06b41a383a6918718e43ce858f033a1c8420b8753253e15423f0c7e111854abe0b48374a55b016413752ab8f3e160c31f92a9a48616ba953c1ab0ac94a963298472a54718241fb52a18e42154294fc84511814a5e10e9296a53b08940a381dea537088c3299287a50e19f243cc80505fd1f663ec88788d030e4c157918c8cf71a043b9867aa53303548c65297a3c24a568e781c8a527035493e529183360722947c03b251b0274061528b889e3932944c1c9239e16ba943d27f0b614a161f48412a50719349325281a422021a93fc885114549f6330918ca4f719ac8c6527981aa021a3e4c0ed0f9219fa93bc7b91071153e390854ea4eb16b4921c753245f22a443f521fa30603b290dc88f10f9461611184a9016646142d7521180aa015c10a51fd80161fa28fbc4b1230a47828fac1f711212296075867d0f931f2445251f38cbe12228f7c721238d478e2788ec0a3b7395c83482d91f71474644f867ca38b1984186482d905a22228dec239245d46e611e921a86130f0418451a5808246928dac5ef23b51efe2b687be861f08e4187486d8dda21b28cac3c123f93ea611c921e9c8b08748e848cd85c23912465c7a30b5923263ce91e2918f17ac8d148c58b46490a45fc44b23ed22f622d91f491731cb48de48b785d24842459d2331f510c76193831c915f0f3c8f948a1806e47ba346c7b10d19221e0ff919490f708c48da4877887a4712419c03723710cc611a833085ff0ee417f442787a6109a1b3c3b706cd096e119825a84af08cc12b425984660962211c3d308450e3e1da838e86030ee418042fd87720bf2122c23104890cd611a833487cb0f3c1f244cb87aa132a263c3d5098d13261ea84c88fcb20cc3f2482d906620b240fc833103d1f6641987d88f9320cc3e441f7910e07da3efc8870fbd214e443885290bb221c42e4845910e21da418c88710891fd641887f4903320c440c400b90f6002a432c87b10c9227e450889e90b7228442d48439142210a403c8a1100d21a6459886890df22cc437484191662102454c8bf117921ce45f8872909f22fc4274829917e20a2401c8bf1005223e463888e8f77231c3dd4871918e21c2435c8c710d521564638854904f231c413481b918e206a44cc899115120be44c882e904722644114849915e2122406c8af1019202e45c880a911722dc44547b5916e1ed242fc8b710bd1de64658778912723243bc4891919a1de2447c8c50ef116de44785b6911b22342db488b911616da3f5c8930b6d1fa644885b683ef1fa40fb47e78fce07da3f2c7eb03ed1f8e3f281f68f771f8c0fb400b8f76002a3dac7b500150e561da8394871b0ed41c64391876a0e421c9c3b5072510861e98420884b0f4c21244cd87aa133292cc5a324b1492e150924aa47f0ef491f51918b46464290cc239243148b611d922ca41b0ef4906522187b648828f0c22323c149ce11791e6a3ab0f648ea51d98d5e47628e1c3d92385467e1e7919ea357016c8d551cd87b247328c9c3c1232504661de8118a2ff16548bf430d87820c32189c3c10625122e2d3848a857b08ec15e42c184760b0215fc23b057d157e2d1855e886f0f6421b443187b210c2217c3d9085d12162d384848907169c24144898b4e12221b8c3bf06e10dd61df837486ef0efc1bb43a7877a0e9a1d0c3bd07410e7e1de839e84e308e4138426d8472)) (q (ReplayFast.packedGroup 6 0x102c5e447d997be08fc12783bd077e00ec3ec8c490d4a0d2400c8bd1880e354461e47d9a81630fc34b803917be09f443d87f111321b043878c2e8c3f512c01c83cf17be17f413e940b04660ef41df887b0fda1fcc3f887cf1076226430f84fd233e102c20383fd17a21f645f58d551a7200ec07c805b010a05e409a8cf302161c3c1a486930d811f6642f81130d2e467409a888b0996133436086c30432057c20d87210af2471c38787d903012f4642f8bdf0466305c5e28c15181a044c34b805b1116132c266851708360fcc23b8c108c3f00e45ef827d10f61fcc3e7823f2816093c1de83bf0c3e305c611811309e61a94205813506922f140bc801100320a94044461f80722f7c13e887b0fe61f3c30f8c7528160ef41df8c9d195a044c27986a5026e102c1a481b917a2101c008801f017a03e464d461f80722f7c13e887b047e502c30f8c7300220064a2b840b17d5515e5ef824f080e35546a8c0f9054a021a30fc7f30f9e2f7c2fe83bd077e044c2798135081605e430f8349003200445ef824f07820eec152808917a60bd456e461f8d261a941e78bdf04661fb442f888b099a187c31085451aee50846a8544b981231d4a255455a8960ef41e086292865514e2a38424a8a30c5c592544f80b250f2a13c6a32415508e08981349a5333f41a78cd69a37172c1624cbf8a1a150a639c3bd077e502c1a486a51ac1316638386c097bf31cc5ef8c5897c7141c9054bdf9a522f8ca138d1b197e2f7a5f1ccbf17c5350e00680c49a7f0ef41df83c1057e508c15e4d299a52509c69f9451197f0a849fa4c5998e6350c62c8cbf289d51461ff8bf0a89f3334a0182c7194951362e1864497c7509c1fe840b17c5340e3378648997f31cc62c8cbf19760b6c67f4cbfa84e0ff46818cbea89732541678cfea89317bc37285cb0c89511e2dc94458b861922a21c3bd077e510608d8348a87f03e4a1ec03d031e021262cd42718aa3164633543b831e076c0aa54378bde1d8c37254358b86193297ecbf50e1e2f5a681c2db1a052f7e2028bde9adf4bf430c4d439a8635bc633543381360b12a18c00d017d35be6b782df1999350ea1894331a8634b416f8cba9a87509ca1a83fd1a8550d6a139437077e0f0402c82730b8650d2a1cc3fd197d50de1fe8be2a86b0ef41e082df05a60afc6465433a84e315462cc3fd18b150c6a1384050816346aa17c3bd078250ae31980a705892d26a158b48a85b170c219542b86fa2da23dfc1a30e521efaa14c0cf03ed509e1df83c1284b18240328272a847170c00b8272a843189c8e1541f810a005c05e541d8e0e150aa0dc1450a85506623b8690a82f1484a0ac05b07ed504e290853aa82314342d0540f96220df4530540d8d461b92a05c3bd077e502609386af0691501e3138644a80b2e24644c37d168531ee51e8317164d31d61de83c127fd31ce63a8c7b1912500c1648c72a8070ef41e092ea991331ec1718c88a3e31a6408894030666205c08487cf114e47c409a540386f20deca00c13524be1b029ffc09b0579465e01a8135232e09129fec521241d4fee34e811509954fe644c87f0a7ef460c9e953f5877e0f049f9c05904d547ce25991f2a7e30ed4391888e89bb17141fa84dca7df08ec11c830c89bb137429753ed8f620f1a9f5c7ad0d114c163569304a7d31c8c3a947bf863e1efa9f3c6290c894c260679308a7cb1ee42db53e38efa1e3434453e18dda057c28f535d8446032c9ae85b0a7bf08b41e153578f3e4d5a9eec0d101a600a29edc1a7034a066603e8077005102b6056819903914f660cd872307214f5e3cf856f0b5d4f562b68417092244c2998c223093e4cc29e9c223095a16c29e8c22f07954bbe1d782b125dd4f3e2c381c8a79b057c376851ca79741041ff9034a79304ac72253c785223cda9e2d3c505320a2c7ba53c59e720a4c83453c3a7864f147a0828d20254f1614d82951e4d4f0e6e38ddf051e368240fc5b106ce207c44453c1a30200a419c8372a77f0cf41d151c1813608ec8e053bd8136030a9ddc04305594ee610e819d0ae24a5694a85aca7470df49d1436786fa05743778366a76f4edc17582e51e6d4ede72b82df1c554ed69da8e4905be387a9dac2eb05ca3c9a9d9ce6b05ba3d0a9d8cf7520d20b7475253afa40608ec2b380a3035e0b0c2e68028a75b18ec3aa53ab82ea14ba52bc56f14ad4ea639092a8a74f08840c053a58dda1c429d1c15d271d4e860d281dca27b47e445f90f508b644f2090c125024208529cfc72325554e7630a8412a737133c2a04ad98b0616142b68ad8a733122c25a539782a207729cac1e3240a069c1615393845e0f0a569c5830b0a15f45695391801e005c044538f8f464b6e11092daa71b1dfc1e4538b801a4e2600b80c2a70f0ef40d48214a70b06a41d253838ef61a3a98dc06f26354e0651e849f16e14dfe3d2863b0e4215bc3a9537d8cd60384244537b85a2313a9bccf291c960b447d8534782c64d1a9bbc09b26eb18a41605373a4e2128c5b453718582027c04d8104a6df125c5b8536d904e0e4a5dac4ab175612445da51d18b1e18e43ce821d094e4bcc8e892a8a6d7032c10d849f26d34bcc0a5d18301d504fe09f814b00514d9e11192cfa59e03b29b2c03b01754d36335934ca6c71c843a95361807a02129afc16d06dd4d76239935b90b6) (q (ReplayFast.packedGroup 6 0x189c2174cf180b60fca5e3c5a50b4e0ff4607840b07e6016c5e34cc78f3e1d52654c73b036a0e92652d2fb2621327611c82370549326e03292a294af15fc35c88cb246e1c4252aca5714a932563d491ae97c704845f14c7381221124a294c6f8b6a1332432c865102d3186260856918c1319e0de919c98c71cbc2af4c618abe151c2248b9898bb151c5cc4c558c521922624c627086530fe16085c304dd30ce3198434984f19bc25a4c258a8630143d68796984716640d585a0983316642d08c178356159a602c5430dee14ea5fec7a70a852fe614a887a8847024430e842297d710147b244238896108a433c867178b1f4409a48c78dbe1d9a406c0a5014e0e923fdc70327551fae2dd85b908ee0fd400b84328f9b20343fd4253a4ee0f92128c23304a2094c8fe461f822a1a7426645e7a85222422dbc09306a50ece63a8c948723189c32641f7866a20643f5410b8b76172c3724093a816024c1c88c5517fa31840858c6f069e309462884f318ea312c0fb8c4f17be0ef41e083bb05ea2c5458f8a9f075a1b8459441f798ea312c0ff820703c22f7c1e083bb189e0bd42868b1e8217024c1c88bfd021631d4625410b8126502c1c88c610d2e07dc5fe8c5509e20ecca218c25077a0efc1a480110216007c01b85b70c3e31aca108545099a219c3e885e68c3f024ca05839118c207dc5fe8c550766510c61283bd077e0d24008810b003e187c4638c508b6f318427886970c3e1b0c3c5820718ba159c31085b70e7e00dc3e687b9026e13340dc857b0b3e318a2dbc3cf17be08cc2db85fd18cd187e01b84f111561f3c2f3c1370372030a1d9cc510b962fac62582c9189d0e461c883b3069a0d2c0fb940b0bce302467f8c750c3e32522f3c5e717f230cc63a8c27059230aa2f3c7830c6e1e2c3b385e7178a044c34b84fd006e07fc1038c0703ba231c45388ab10be1f3c266919d0a8a07042cf8c18978b31d45e28c9305c632325e2c2d7059a32da2f3cc171a1231d466382c919390e461a68c231a2e31d41c843b3869a0ecc2f38bc5183e344c63a8ca90592333a5e2c1f717892fc63878fa2978b500c359940b077a1e0c3c883bb06962f146138c9d1922324c01b8bf1233a1c64652870f24252fc634b84fd0f9e22ac360870f19492f165e28ce7059232ca5e2cbc5196e2f7c17a86b30f061e441e083bb0e32343c3878b26978b1acc1de87830f220eec1648c2b198e00dc27e869702261c64666870f24261b0492f81368c3f0b2465d41f783ee17a42f185e79a5a0e1ea018cbb19fe0b2464a41f7812607dc2f28387076735dca018d170723334c1648cac870f177c1a68c6683ef31541a68d308127024c2f685e7181251546964093a8162f7c1de83bf0c3e0e1ca25803903ee0ecc60b8bf9022613cc0498c230d4a0d246028011003209e412287f30f9e04d40bc817b010a2f12049d44b070e187c0fb83b317f2502c60b84f3022600e41de83bf07761a5c5f8824501261fcc3f887cf113204d409b86c10d8608641c84bf197be09dc60143b3a8162f7c1d98d5d187e2fc413b8ccc97e313cc0898039048a024c3f987cf026a04dc0bc817b03722fd45f84c3fa8163574279811300722f7c1de83bf1ae61a941a48cf90022006413c82450fe61f3c09a817902f602145f84c3d803e004405f4c15802e02fa5fac03b283d2f4693b84ca83ef0e1c0fb8bf9076730ac63a82c7184d07de0fb944b070e187c11f940b076630545e884f31ab92f465ef803901ca09e412287f30f862f443e78039077a0efc5f88bf5069230f408591a897eb172c3528beb17e930f601d83bd077e0d24617c01f01850e461be8391075a2cd260ac6b306b90e46359940b06560ef41df83bb06fa2cd459f819b0a2a15a40e487db104e0e449ec86950d85304638385408767301c16d8c0283ef187c67c4093848a1a5c27a811307aa2f7c11983b30fda1fcc3f8885f0f9e226426584cd233a04d436086c30dda057c390857b033a08643cd87130fae22d4026884503ee1ed4049855097a301340bd8074918f13d434b91a28fb30f9c24443878c3e510c2e58387181233fc5f582cf19290e1e5ef8039070e22b43fa824504ee09e46594387a88616f42e58693069e502c1c38c171846301c27886c3118e1cfc3268c1e870f510c2e5869302360d3ca058041070e1f645f58bf50d863044649874917a23282608c2cf058e32da5facd17059e32b25f5c3bd078250ca5e8c1db0a1e063c0aa47d9808213a43ec8d6109d650ec6b447d989d2010427884f7287635621c3c0410072510c349811b069e502c5f5824517a21fc441187d917ea13a460884f109ee0e1c6ac4c1197ea13a401c8beb048a1fc441180411ac213ac6b4838783b605540bc838697eb1b046b947d9a8861a4c1958d290fb21b025f5cbdf04f209ec5eb4bd1869e08fca058bdf049e35746b98cf9055213c41df83bb2466053457847d9a8160cac69484f119e5187e11f940b17be09f4a2580390c3e0d3ca21869310f61fc444c8bd10fb2102c5f58bf525fa303627886c097a3305c6118bd118091f6620387830f221c645ef824f054a1f625e8c4f117931c3c36047d9877e0eec3ec80f919e2063c45947d9831e022a30fd44b17be08fca05824f077a0efc30f8c3f17f21f642788c490d4a0d24008801908162f445e447d98fb2) (ReplayFast.packedGroup 6 0x20e42128003115d219e69581011aca29246af84eb148a353c0248443006e044c4334a49820235940248a451a9e34ac22185a50b460f6c8ec8ce31022311401b84f90222219e54288ae9023142469844c58b760b0a080c4c5107a1f446958811188a00dc08084e91789204628781008a33016c40844c5820213a40248d2b148a353c22188af006e143c6224133809a1ed2080c049148a353c69584430c6e04043c487810b4616642cd81b90a3230740ed8c450ece00dc5d98d29115e2e646af883d098a1f44099451980920bb468844df8e3248f209cc5a50b4e33c2024cd2b009204e42748a451a9e141c288850d1abe31146b28113006e11042a384df07ca16cc43384cc89bf04e402485071abe14446228037022613a454240498272137c6b2850f09be359409c85051ae2012460e8d75188a137c6b28d2b027229146a785a50b4e357c08985190872355c25b80f917e62e441ff873f1a820fc42cec5b92869146669580371aea04e42748a85233d137e6958569027229146a78a49088205346958d7509d216942d18c450a2a00dc8cf83db23b220f467187d1022204d209cc5a50b4604e46af83db23b234c427084df1a52338c62280190b8a1a4c6ba88111a8214646b284fb148a353c08085a71a5611041f48b8e8a33168c60885990b3634ac39f81b90bd21b0c92f88328273012460e85a30b3a35d434b85191aca16642cd8d2b0e7e06e40ed85e909e2311401b8ad7027114662ce8d75148a353c2a384ed0a3116766b8893f0b3a359249fc5a31a7116765228d4f0a8e14642758d2a8a3329146a785a31732110469540499ae229146a785a30b3a14646b284491a5601246948d5f0a8e13ac5cc40498092141c6af40498a3214446b28a451a9e151c52480ab04124a742748d2b006602441e981010b4a168c2d38c45037e044c49f8acf02661f2c1f487b51a8201241f945198ec6143428c48a18ec6168c28985988b3b35d44508d6514aa2a342ce4bbd888a0f922cecd311abe1a5c5228d4f1492168c6958445006617a427883e510722264361873f028a1672546c50f14ab31a46228bbd151a2952634c0ab184f080410485a31a2d304627e8d2a978b1414a118d5e977b29146a784451a552a360de8d10914322840198d2a914335d452488a1151a357c0a68d30951b29240a68a451a9e35d469584f70f123182450cc451a5613ec0df8a451a9e1124450919f19c620f45d187d11abe044c0994a85978a20f228dc3510ecd14662d18598886f168c2d380a70c6610da237c51b0a3211bc23691f494f718dc3aa4a5589d2143c282850d188a34ac6af8d75006e467c0898d609493168c52a8a490e7e167c0dc859909d2169428785050a1a31146958d5f1aea00dc2f481130d2e04cc3e788ab18b21502524ca851ae2292453d8a8514aa1e243c08a830a1a1d9a53dca8514aa04043c487810b4616645468a7f14f6130c6af84df176f1a8c3b34a8d9ae229266958a490886353a544c491093a2a0253cca79094e2a22545c7730b5d2a165458a550b462a1454987631aea143c6958d31151a13c46af4a8599f2353c5458a550a1e04042d38d31150a130c6af4a8b8b46169c67c8d4f176e2a4c545841715052ede6228cf91a9e29542d185a70ec635d45db8d2b09fa2a34542ca7b082e2a125dbcd7514aa2e4627485051a56357c01b85e902261a5c5c84bb18b4a30425d1c5a50b4633fa5d0c5a50b46169c1f883f30b86005c21b4b978b4a15025c8c13515af497c3614a8782a2078252ac78114aa2a1c3c48768958b0dcc1ba833b152309942eb4a879aca2a1c2b7856d15052a1e6b285a31526160c53f4a559aca168c5438a9114aa15c42c38a92952316943708a90950f35943c085a5040208241e481e102a22a1c548c6d50a792a1e2d18a710ade29da53ec6e10f121e043b441019a56169c2d28101150e168c5488a7d082e29246a74101972e13a45628d2b0202051c62280370a0a14346af8d750d2e044c43384ca82032e5c56285a30b4e167c0808ad71a22143c91284b7096a020c03e80f90c86031460e82e718d12b5e3c9878115ae1a245d14ad78b4e309a522c5a30b4e47543488cf9183a329c16c8d708203355c3c9878102021a1c56b41019aae29143b1850f244a34ac0418101042748ac1ae41019aae084c2d282010b4e040403b83f307f6350256ac0cf25fd2b165cb8201029a08240f08b97029a48946228d650f261e243c085a515aa1b843b28b9119f2353c5628c1d01f2355c3478ad789562e8a562c449037e2b1256acad50b4a168c56b4b97972e2ec46b285a50b4615f42b58ba097632e5c6958bbd0b46166c2cc87810b4a08040ed8d31183a357c1e484f11aea1d8c6b8845b16c52e5e6958bb11a9e16945248b969763168c2d28bb70b4e2ec420b8b969ad335742d74bbd9766311256bcbbd0ae22b5a56ac5a50b4615bc2c38ad49ac347b40994b918b4e291425b8d569493168c2d391d519f2307422d8d70948b16942d38b91148a12445244b918b4a169c24f84a917212ece27e84f31aea34a46af4ba38b4a169c5d98ba3092212d46ab4d5da4fe19fa6acc1eb0b61355608e84e69aa3226444b4d398ec61662698c5a50b4634225e3cbc7183934a635184de9a2f07742cd4d09823a138267fc3db23b12ffe60783f917fd33e62d185a719e7)))) (q (q (ReplayFast.packedGroup 6 0x2ec41fc8b59052617845d18ba7006a044c12287f30f9e20ec68e84f3026e16d40dc8bbd17660f3a5dec03b013646c25dcc4f50d812ece2798bbc9763146463f8059041e1e3c195837304e231fc1508c5b19820b6c6824b07892e2c1a1fcc5a50b4e0fe25d7d3f904890fe666e83f918ed2e9e2d285a719060fe469d4ba58b4a15045d0c6db0a751ee60c787b8971f16942d383f096bb16942d38be507f22f3a3dcc5a50f72144429d4b598b4a169c67683f918f129562d285a717fd29262e585bd0c9922f604d82c0914313ac2208c5c898f131c0024811800a05fc26347f58d82354430c47b783b6168c287859a82ff05fc30d81db0b46166c287817e8d771a2425a461b82c20f3a1e9c22323ed0f3e5e38c0a82ff1e243c0817f0ed60f3c0bf83d306a2186c6bc8d6b0e96346230dc61b0e8a1d2468a461b9ace1d1c68643d3879e05fc3c987810d1200143c785a306a21c6430d83d319aa32d43878bc10ada2eba1e9c2010f020f241e986731af233ec3878b8c87a7186c2d183d3177d186e6b38ccb1ad633dc339870f17850f4e2b68ba4879f05fc0b08bfb1886311c2d385a323aa30ec22387890f02080461a876b07921d2c5b5417f82c20804104817f17f6010c0f08c350186026c61482c9185905fe3c4878107a6186c1a8876902fe00143c0878f19f2341c6a987490e3233bc3878bae82ff1e043c787190f121da430d83d30be200141e7864d0b9618a45d9817f1a321aec657417f8b4613dc0bf870f0fea33a42a38749175105fe2d18ba702fe05445ce461b87a600143c4878104121e3c686835106961da46b583a30e3233dc3878b5907562eba1e9c5f1000a1e243c0881107a6228460d8a4914aa48ac1a8834b04ea1da46b58ce119ee192c32685dd0d321c3c337861b0f6e1862450c3510f121e043b4881108820f3e2f8864d0c520f3a423c1510181204667c80050f121e043c785a31a9a341c1a887691aa61c6467787490e1e15b45e047d78a0e34a235dc2c919a90f3e1048789074a00143c0878f192e349c6808351069634cc38c876919b633ac3a4838b0e1e2d720b0c16119f21f5c1e78161086e0b6461444df8a1634a21e7c7d709be05841e7843705b231321e7c0050fae05841e784371142143c5c783fd08162e845f243cf800a176c21b884705b2328c64b83cf1022327c27588bd107222645d886970d752ec621b8351195d1aee3a286ba908f001421b884711430b6464b48478e0e16941fe840b174215040c78be48faf00140b08ba11a8a0ff469744df82c210dc26f82eb05a232aa26fccf902c3211c16e81610fae211c26f82eb19a1137e28788a109bd2e4625a8d20908f05843eb88470d66143c26f4a45896a3522423c8470fae05845228b91114233525c8c7d705c234641a88c52948b31b41a88d78908f0b941768cb88feb358c3878cf48e1318a416145b588160ff42038d3702722fa20b0c00502c2131e61b84c7187204e42058bca898f0ff461b417f8ae22b2a0b0cb91148a00144088bb9079e177c019845902c205fc6a58d5309d61a5c1f28835098e222c118823518be0d2c66f44c78b4a169c2fe85fb19020fe469a417f800a177c263840b02fd131e22c803309d631cc42383e482ff0014408817e82c32e445228bb9000a20440b0840b02ff2fb409c83fd1a7505865c88a45177200140b0817f0843102c5f3417f948a05846a98b91177200142da84590066177c27583e5107222645d84161972229145dc8459006600142ef84eb07ca20d442f87810b4a1e3c30f816119ca0d2c638817f17ee063c212417f907a1fd40198bf882c316d45228b91177213ac22c8033000a177c1f2883510be151c26684c702c222540488421107222640bf86c10e1e102c5ec417f8b4601a40c786c10e121c3c53f938f02fe11a43e9886b0a3d307624f80cb26cd2ec6360818f17612ee60028d1f1a662ee43878cea982331f41fc8d1c977334cc4088d2309da151c3c0878f0e3216942d18bb9029a15025f9c05901112f162d285a719160fe46a34bb38b4a168c6aa4b91972220446ad4b919a9a29145c880051ad62ecc69384450bba13a41f2883911321a5c62c80051a4e16942058541031e2fba5d9c0331a4d2e460028b8f1a4e102c5f744df8f021e3c26f4a55846208d4632834b19c129262d285a70bfa17ec64283f91a7929160028a45149229541a88c6505ce343252aca550f122e445d98d29171e102c5f64bb389d631825c8c4491a5202ac3c482010412168c691854718c216040f18ac6971f16940c7853a959f0b7465e4a8da4fe19f252acd290156352c6a68d1f08b213ac10082090b462e642b881e31585292669480ab040208242d18c431876077c620854714922b442758c36949330ec6218d2918821e242c08c60948b14443eb4849852621ea3ebcc3505c230b230fc5470c3d00163eb8849000a16940bc86db0a8122be2d185a723a9219e34b8ad72339218607c84b6909300140bc85a50a751f5e00281790f731e042d2878f084b1c642a04101a46e1c4a024c15f04421e7c93585ac80130dfc3eb4005948a353c024861d1a56110c0808d651492357c2a384eb00061ee46ba8697099a00240028425108e22ba3dcca491abe04046b28a451a9e151c69584eb0092000c30f8ce310ce0d3c62240038886187443087b91092) (q (ReplayFast.packedGroup 6 0xb3417182e50efe0f142dd87870be61d9c8408e791f9e026c16083051f3209fc6ab824915ed355e17182e51cf20f1433a83250c76355c8678a3f1ad703e41554d67829a0d726b2c1010b61358e12e92ae9ac31bbc3894d5f836a159a6adc32115ed355e192863b0646287c8ef8afa99ef19ac25a474383520e8a3a0c24b0b7e16ec86e8d570e821d0c1648d051e46026c1608307060a0aac01d87950f260d741aa811b22f600a402b91a48e87092c86e8d570e823d0c7bb877f078a1e1c3b385bf0b760b246828f2301362fe467482c11e2219ac183827f19ee2bda3a0c24921521e343bf871922ae35b41e287870ece16ec32882e105923a947fa809b19d20b047d6866b04fe2bbc57d8af915ee1d0c3a0870b15da1de42498d0c9aaf17cc7ba4d5588fa12d244ec6ef0cf21c4c458889c9aa7089c6a8c4b5020d353e06a830a99ef0b247918d0501361e543c387930efe0c941918cf724c206a45768691142a2bec57783a31ed202e41138749082e08547b98af50c9e159c2c984e29a33220c686c89f0cf1092e2dd824b0ce60b8c1668d0d0be6341479e8f1701360a641608305054a34626a6cf4b01f2368a686c24b059a0b8c33985bb0f0e1dfc3c687670e3234346828f551e7a3c5c04d870f05320b04585830505493436124877f0ce60f14686829915ed343616682e30ce63f046748f9105062c32125c77f078a16ec12585f31ebe3d4c6828f4305920a64791809b05820c141528af70cee0c947b7840b142a03e46d6424b8efe0f143c6871904963d4c7a18f7705920a643878f2315f22e2415283051a9d092e1248d5105921dfc1e2824b15ee0a646a68ce91f89092e3c6877f0e321e1c3b383c50b7e1e543c9832506320c8c6868cf7142a2b7457c81a9270a089c06a83a3056e085408f824b066e00a40b28057246642442058de09aa31e343bf8719078a4384841870f0532092457c4d4f86322c9a6a6c28305323e5a6a5ce71088639b26a4c0d5044e041a6a2cd451eb2112c7114d4588b6110c7134d41888a39ea69cc09b017d34de00b80849a6307e410280fe9a3316ec5808d0505c60b347a28f170886113c5fc8f491a323d2a695c0f91a5300ec05f4d198f0e11e440684329a2b089c0ee4b0d960218fc5864d1188f24732686ccf724c22bec1d58aea9a0f016c1fa4d059a0a0b8c1708e2c9a0b38841728f5299f711f48d54ce98b7616e46744cf7864a33d41e4822f143e0ebc5024cf595f60ebc54b4cef844e03fa5e3c111178d33b617290d099d30c1413780170581339605182c099c70c1415f4be397c60b8c1648fec97c743441668fca90cf13d443347d78fae2f8a670c22124d1337e3c3938299bb08f49964cd5843e4b425e4c5dd17912ece01b8bb294af1e6c52b4cd18ade4ea2665c49f26b933069db93b099731e749d64cb5843a4f3a657c79f26b132ae10f931a994f12b496e4ca3a7ea3ea248dc21d1235052e111814a97cf15c45f34035806a091264ac3bd1929319e0188c66993f0ee4a144c99819e4c2a645c1a32589321e1d7929691930c644644c4782e2311a608c703182132161d693d8990714249fe4c81843a4bca0bfc12b02fd31fe06b91f298fb1eac1e34c798b4645fa5aecb5d190d31de7f582f51f4931ce16d82c71f9d31c60fc8205020931be4d1848f133d31b616d82c71f9531a61fe8dde98cb4f0c14582991b5531862a9843498bf4b6415e43658dde0d9262ec09b012e463262dc5af26b611d22b1c1ab0ac531663c687870d6248ea26ec06307e505be00c816f09b9314e30083f4989b017c10a4a41894612b424b8a40988f098c1ba4c45852e30e614e93c688e3032c24f8470986b089c0698214985b31146168c39080a30d2616cc45185a37d42008dfa988b311c61c8c451869311e6168df2988b30e420690e4986b30d487f4c39881230e2621c3fd080e3d82620cc4107fa0fec8a54c41a25a101c8914c3b8bfa096261cc40b07fe447a61ac40d080643aa616cc2d1c120ff47004c2d880e0fec7014c298b4e035c10a4c1b84720f5c304824c9823141c9d5491b8ae216b248cc9191236175a5ffc633014e165421a4bfb8cc6175a0a5c31f019212c40a591e08cfb18ec3ce867c8ab702942ad843497f3026c1614bf7845623140cc85a326852fb63d783c697d308949648083017202dc0b281928d030654102868097cf06745ec41c7843a071a5f2c223093e4f5a5ecc21d03912f3e3d193a4979710f42348b92978f1a641994b598f46088499793cc959f15bc541481190be132a1fccb591022315c1fc8acf18152f1601a919904890fe65ac83f9178a10046904bc587f22954430c5a710c12f0e286859a90232d645ae881107f12f063d193b8977b17cc8eb4bb18542021a5aecb5d07f12e9e2a38c6f18e52d761fe8c7c96b30ff41fc4811902229562028be0902317cc28c43f987f22d7420585a50b4e30421fcc13907f2316c4088d3716b203e452a82dd19812d6609c88111a6e169c25b43f982720fe2408c139091a16d468e43f998fe0fe42dc8519854200fc06243f98a3231fc02c8bb107f22e8c5d38b59177a316c40882a1007e0d345e2870f1a3a2efe34b81130bbe00dc27986c1115602243e791a6977b14645de8c99059e34125dec51918fe01645de8161098e295468e943f0b692ef628c84371a6a) (ReplayFast.packedGroup 6 0x1e4110824b0be217bc2e085bf0f2a19443c6837d054a2d0c0ba91a127820cac19b8ce316a60ac4385870d0a5e33ec9928abd0752066c1c6882b1052221444985ad12361c8c2b48b8324b22e2a386c50906b91c2e386870b1fed512e0af943b235b46b40c053c78b2e1da20f5c1eb1ab63e5c06a866b1ec24f1c125512f882e44baa14c70f271d4c96113932502094f1e1918aef00d217bc31b85c10b721dfc328878d1a0e4f1c52d822b19d22bcca14883189321e84308867910624a129e3c77f0f1a50a431b8651278d510e87f8f5d01f20b7474341eb849617c42f7877f0f1a07aca21871924bd510e1928fa90cd628cc24e84bd0c223db416382a5060a3faa9e3c49d04424eb20f5c4ab1ec2092c0f585ef14df1e343bf871883d701fc041807900d218dc2dc8b070cd6035468381ea907f17c42a4c25d054907ae31b8b070cd61e942f885c10b7e1e543c38651054a0c1412e93c714ca29ac53a83b70dde18449d6867903da07ac10b821d1146226c41f8a51110a21744478a6f23a650cc2398549034e15a420a856514e14f1e31b93c70be212d49eccc43058e3f7e7ef83fd1fad2c1e9ec8b069887310c7ad543b82be50eaa14c7192245508e19b920ca81702d4704c5851aad36a6704829b051e36a2948c15d06c93d86a14940b0cd6508c6ad85b91ec233dc0818c2d1bc2030c00683f49aaf08741d4929097b318dc05a858508c6105420b8af51aae06540da8bd907522baa6abc5650b220e945788aeb025e355a704cf6d051a3822a11d4290b724b14a05866b284550ee1f486ed0a3d207e110881ea86b1e942d854338f4a16a297fc12f07524bfa44ec7a111394c962e085bf264950a6125940b0be20a9c12f866b18a6508e25a8c2ca8173e5c12593fd8be20ab27abc40b080a3d5a9fccda91eb6102c7b653d9a7624f1a9d6c61127594d768ef8fe394e62c1e18c8a60948f00e41f2424b8b82291c12582c705be08fc58385b926ba19ac1568d07054a0c148bb8ff51fc603e42008feca6bb1704523824b05ba0b7c16d823f160e0ab41528e7b01f203dc9ae53d7822e05da9e7c39704294f1e110865109564eb29dcc6ef06fa1c4a9d8c3190c222c9a9d6c7a51a3216c29d5c5890ea94ea637185f4a6bb03c403f80790b8216fc2dd85b90f2a1e4c3c6866d04e64d748bd918106e64e6e0918214a6bb035c04c809d18524394242516ba2d639ac73084431cc54d669cd8542a5fb06d40d684e4948f092c52392fca68705d41ba532f9afe38fc2028e42a5a300e4122514980320212418c831114544867fa8fdd07fa3f8a747cea51d1e3a22705ce0b229210148904a47a5a2291a996c4ad0f464b7244ec61111394c6e708911107fe44aa523cfa90cd612e4125931b1f520b6c16f866b148e434298dcfa90cd6092c16f82db064a28cc24c84b921a14c2e7fa8dc508163f7296ec2230b6247668c180e6960f2c1c97e824a9f3712d40814ce98b7e16f43ca87930f1a05ac5fb852f0a6604842724b07960e4c4496e4b0784964b749858f9701aa19ac16382df05b63f44674809b1f3609dc58380c300763542583c0fb21a24764583530ba5ba3e5c06a824b058e0b7c16d85bf044e02dc05c930b0172089c06a85bf0b7a16ec3c387931fa22fe49c381a90746047c8dc80571ec14c463bf91de8397072c0f481cca6171e543c99181270e085496c81a504ce00a2463c7870efe231a96ec24b25ba4bf2747c3fd1d1d4bfe0cd9244a5fb0b6c97dc2df05ba39ea65cc587190248bc65c52f3903a0d9296ecd5b25a31dfc93080c0a5930fd406e830aa58b452c03292a38cd6314a94bc5170a8135ce2dd85b923ce35ca93fc5430a8214142975269864a28d292fc325147948de0d6917aa35300ec8d4803b1a720c2a90dc1890111484e14c827f1e1d2cc65988317149947de50e8325161547d667b8f969f533ea41928319144147ce12482aca3b3127457751cd95ee471e1bf8a72a363018413851afa35e377c1418db0a35f0a6c1408f94a1db3dd48768daca2472be41918b88a1d743ac89147cd98761f341944d739ae604127cfc09d017d38b67af8e2d088a3da250dc0570a5d284e50d832506320c8c5094d5b9ab63e7c1928a14a353036405f51a79ede0b947144f7786323dda8d1cb8916861bbc6f951998c762daa7cbcf9706320c8c56e517f836a0e9a7cbcf9715ed452e032826ea25b125c5b750ed88163d7a78dc63b0c7a2c125f5d0ed17d60b3479084051e35448e79182cb1c59378606c8de0a1db36b41668d9ca1d70b941668e1a94973dbc1668f1c948f2b8c525848f148d2b8e24d8b6e94af1bbc52b4a2796de2e2411180cb093e1e8c23a935b0b61286e5718a1b062a289a571c31706422b8a872c0630a520fda870c64f0a813ea6a288a3a9f2f0c545924d5b9ab63e7c50d4f778c7a2c6a7b0c0d50cd6354a7acc4b918590dde02c805706ed19de3d18675844216c2339c6770cea19ca33bcf750cee3dba738c47d1c4f01941fa4beb9eea2fac6d646738ce63db269bc00f1a6d380e1158d509c0305d42a0483f87d24a1428f886b107d37ee3bf878d0db21c626fac8430b6137ce3d18d649bc3026c1854d79a4d616c26bbc3e90a3d35d610580fe9ae7035c3364d71880a102c8764d6d8e52486a6abc19b1c891d0609084e68497092c3a082e31ea2))) (q (ReplayFast.packedGroup 6 0x22f47414419964e1ae458f42459fda0b1c7b7423182b6197c118945307be37ec12243df94d61244534424595be056c330823128a6512c34585f10c6e1e7c13a865f0b72194420c890d14d629a453a8e270b06341c2d4824507be21f443f88c105b62154427875325821c7ca2c441982b608c4a29866114c108c656f815b083208c22ecc00d002e089c06144198f1a1dfc34583eb8bde1c62122c48f0ca22174429945d258108c6a298adf01ce056c32f85d90ca21e7c110895104ea1a2c31b82450fde160c2d6887d10fe215442788a909461c344dd8b71019e316c98483e707d610641ef8d8b04620b6c34a87528e1b056c32f945315be039c4a8868b048a1fbc2dc85f10bde202c71380691a0e4e8c3868b3c90171e7c2c182210b5a21f442a887f109e09d432880cf18b64c241f383d128b51fbe122868b0be2088432f85b90ca22d7c5b480cf1c4e125c6838a2907be21f416388050602093c152424581ca197c3308b1b0b061a2c2f8863704ea08843cf866f0bb216e42d6887f109e2c7419484911016389c3f78d0707be0b74122803908c92546110879f02b6197c330865122a2515c18a8aef12a2033c5768583092216b462d887d10fe0f9c42a884f28bb4c24a2dc41928b30fac31f85d90d160f7c6c586b50461515e32f866116362b7458e84911fdd0f7e34585f1107d08c611882dd111611943f683df04894ce699c93e895bf37ec56f815b0d0609249d48542a8ab105c7f34adf82b6198456f94532897296c18a8a6095bf37ec56f4ff787d21bc47fb52338a0a159a56fc15b0d06123432f866128a62b7c8a8caf9062a2c9a56fc6510f1a1e6c919837f0c2e0c540398b1d16364e3c110863f0b0607cc0ab8c5b15be4542919c79b28aa48cca258adca8ab1e6c56e8aef15da033c110863f0b06316c85483fd2121512e5778aed019e08842c185ad18b621f41f3885519322bd41f4944b15e5514e073932902b551462a0944ba64a150a7f7c68b0be219842dc8f0d255a3fbaa21c8bd0582027c07f42558e3e09540fb470d8a861c342a05095a14642541fe90889b1717bc6208d8aa75b044c5e253ab9ce2341c15352f98f1a39c413980610a5d3c3678692f8a64b133c3fd52f99eda09dc7d2526da55a49b2786c28f05063c32970c29b05020a3478752859bf628f2713cc2d1c4e0a9a8bbc79b0d724eaa875d17721d549662c491f787ba11928e7c0590109362e2f786832205126e32188c681cf056c38580e70cbe28c4570849b0ea9331e2be863f0d72331c16d82c91a0a22f4791449b8e16056c32f8a330cc2288406786511402088424d8dfb147a28a443e885508ea0f9c43f884f049216ec31b86430d0628fc2c1883f185a0b1c16e8d3708ca0b041fe8fea95c328cc2488a3081cf1c2c0ad849b0cbe198418b8a61163a087c065849f049237ec5938a2911061f1c58d80b301ce01a41564a958b2a4a9a3f0c65f096d1d5625b868a8397072c3f0875494531e8c2d84a23a5f2039a50fd26b0b55126e0ad8661093627fe4ff8a19062a288250cca1513ff0c8418b8adc8937056c330808b260637ec24d8a19062a27fc5038a2900e6185c51180c1016a363250cc15b0cc24c0c0608a19118e287a50cd3030cbe198432186831431296619b91a08937056c981808b0cbe198418b832114b22b8454a806f093602bc0608d8aa3473fac2058fd69b1712dc6c54fef8be21a0c6d44adf87ce49fa50fca1f06420c545118a071fde28aa50fca1f15be285c5028fef8c7e0ebc05a8e7a95bf0c5c56f8a95016618fc1d78e7a95cb159c28285a09433287c5728a19142e28141d780b5092239ca572c31715c22b7c54a849501660ebc7394a1f95ca0c5c50f4fa79fde0bd47d34f6184321e6c2c39339198d33a62c280b11d3533868e78d569887058c28e489d89562272526cde125b126d619191f69363473c2d6484396160c84526415b82b61c2e3bf83c48dd71bac70f82c71c711bae16e82cb1e291ba66c58e9d08163a0a20fc319064a28a2125c4ab275907ae938864a82b716e47b0870b1f2e19ac683815b1ab603540f5824b0bde2bdc5398b6f0b8208ac6748b7d092e08ac03485c10b7e1e543c9877f0f1a062438c821517ee2e249ed8b830c2e1e8c55e891b10864a1220ec79f0afe16b20adc24b0bde1e343bf85d90be23d840f5870b1ab63e5c2dc866b1a0e2dbc38c8af702f219448918617239a26d44d8817900d2088424b87a31aca512c9c785b119c2468ca2186e90dd62df40f9815902b621f401b87fb10aa150c23984cf1706107420f91fc8e17092c2f7877f0f1a1c647b0870b03d6310c1254ff7a5c211d2671c573082e43d2621c5b9188619ac68380690be2338c5c484bd22c220fc16e916116de28ec3d180cb25b9338e0418a7298873ea40418fe28e1b1c343fd470b83d63d84034824b0be217bc2dc87870efe08843858fa9147619ac5718d0716de12f4065883f05ba039c3e3888327a616ac3cf85690ed22e2a41fcc431ed91c2e12585ef0efe1e3438c81eb1ec201a41258b890e1619ac5b78497274620fc5a1470b83d63d840bc824b0a8615043858b890be22c943288cfb054a093c6714cfb89462d9a671c7a3044201a49c785b103e621f44028301058e0b2c79f80f91c3d1c2e0f58b25077216ec2dc866d01ae2e243d18f6100fe) (q (ReplayFast.packedGroup 6 0x52ac4a991fb26a64734a5480d50f1a36a419d818306ee089ca57c089007604123e6cb43044228a444088b10f464e8c40f8d6100d61f32a56c06916b34e8c5a141838f462d6457b8b7d157a01cc9c0818316e94d4e1108651095652a49a95317949603543c69316a9574c44a5054a98cc233daa50c2210cc219ac3c69161097a28a444087d50e16356ca5094a9267a2d0c1be8cab147552a632883250c22092c31b863b05be0b941668543147e19cc74e8feb28da010c04653538c22092c17190ce8683174c2e88341067e4d4c01454a7859a3c5aa29c6cd0ecd4ed68b991fe9b53039c08191d71b522bda9d9d3b5276534369558b68997318ec3d283af190232e4441870f1a19491663281ef24891d0e19f8742a74b164ca294b418f0e1e3459f8b41166a13549a3c33f0d612d661108a29110222c43c3878d16b24d1c9d25245825e4912a51c90f06fa25ea080ca290dda0402a50c66101ce1dfca5094a323f5529646f837d11a9528e330870b1369528611d8239061607f41e4949f93660c9447249b5936e0c944734953936e0c8c4a94843936a210a738c6011ce1527624b83e90b624d6c960549b80360fd2a4cc0cf092e1d4aa4bc169256a064c1a582aca92b052406154938ec61932a40c13d03252fa611c82370545206e111849f0b610d960a28be884ab196c3c3833f2901065e377815d07721e6c10c881b0f76223c1b38365032e0952a48c543278f1b849e3548f89b631e2a46c49119314cd619f9334a917475c062803f020551be0d4946ea9130dcc1b8817104dd521e326868aa90b06a4a3c5483a34214f2a40d47907424bce0d882c08fc74bcc3f1547f8416041aa3ec20b02094d1e2609346a4d71e8c935547b83f20f22a3cc65b0f0e0e8c1d2823d067e0b04011923aa8ef09cc1555475a42a51ce0b58538a8e31734336546f8f0e4e14a3181dca8db1e1c3bf85970d961d92a35c6230c8d51a60d49467866e0e8aa32c239047a0dc2a31c62d117951763c3877f28b951863c3877f0ecd517e0ca8566a8bb1d9ca2dc6230c912fee3338bfaa8b30cfc1d14d41a196350485b5457802a008c061545389aa158a98bc25d262e0dc2a1dc66b0f1a47ec0b7917aa7b306a4906451d9162147435993a4a67b097499e53818f0e1e3426886cf0d614d1e35986b0a68308ac0418d50a67b0cec1b846f18efe1e34378531786760cdc8fd802325b14a1611e83db0d5e175a443d34104ba221a935c81f267a4e8a854c00d002e3fde0e980c29fdf0cec1b94fed80760222378c6c90e31147637881630f0e1e34437881d0a393d8e19d92b4868b0d141d14c65844204bc935923498b73d8c1ff8f5c97cf13442a14b9581961d4a525c23b0472353a28ec51d268e130419586b0943f1bb43894a1987ce316a404c0e70c911c3663282972785106620c8b288daf1c3418a8d8a89372c7c18a8af0848b091452540e78dae123424d8a1f01ce056c32f877f0f1a202434585ef17ce1c649c0480982b6287c24d866110111b5e24d8a1f02b6198436b8275101337ec8a846d781ce1b5c7fb8a1f093637ec57c46d78936287c073815b0cbe198436b831725091b5e3bf86510f1a2c9c58e8a210446032c38c86d10dae14d45948b1f16421e7c2bf83e918b5123e3cf848e8937126c50f815b0cbe198440483150e1920260ad865f01ce287c24d848d0cc2202418b8fed15c1202658e8a19093e288224dca1f02b6198424d831510122e544638b28972b056c24d88090cc20c5450f8617163616e431f8275215209fc14b8fad255a3842404c2750d063fba24dc0e710123fdc0ad86611012039c50f8a1915da2e5424d88c0972b197c57787a30ca21e345ca85a9110221f4434885525820f9c1f48af302d614bc29984c115e21ae427f4a199fee2b72404c7a3143e039c0ad865f0cc217042df85b90ca21e3450c9317062e28cc12491f3019e0a9403d8081049e09cc9e092b5066e28bc1588301101222142d885a9042e08742b48a0b028a069c0f053178f46288458e91f3019601a496e80b316354be60d581de9fef020c8f947e18fc21a2a7f6cd8b17ce1a2a6c5c49715dd13fe1ee84fe97cf020c9fe4b958b062bb25c0c8bd0582027c95c4adf910a21742d49235261215ac5058415152a28e2071c0e30429287e073890d8efe0f1a247c5830b51039e3c3877f172a039c4868a1e8463087456f40e781ce123c118877f17012e56247823101ce056c3bf86431703477c53b4adf8b5621fc05a87dd17cd287e6fd85429377027c160495194524d6c64c448f82b6123c32187870efe2544368876692a3056c24786430f0e1dfc2a1890d8dba1d9a247cdfb02b6198411894531182092432894530462056c32f86611182123c345848d12a22dcc1108b8d145221f442a92c107ce2dac64c8b87110221bca1d8b810b72150c48684cf00d21fec97c82a692a3056c3308b28891f056c11894530bde17c4341848e907f341c34ad3d9107e0b1c7f5448f82b61984460865f0b7616e43bf878d16522dcc5b5848f1c4e1a540348d0707ba2de4486871917192436110848f14524e8c440887d168e21bc42a943b19322e049928b8691832ca418a8afa90a7128c24b8b949017322c98b8c98848b0b7c12247ef8442057450f475382c63fda34acf5b058e0b7434a8fd68e1b2c742478b1a8d2b) (ReplayFast.packedGroup 6 0x128c24b8b5e9353039c40d82470cba197c08189a91a0e0a847d38c770e1e425255cc0e7103614740c1854112a22ae4156865d0f2a1e4c07b80f100f200ec0618099042a05d413982a49573206c073810300fe1c2c4d4c65f18de2d0432e865f0206341c3c6923b02de1f349ee81fb0209254632d82bf0582028ca3c485398ee3e9c387907d05923f0a385cc6d1e960b2478e451d90364c640cbc65f0396039c3c381970a861c2c28e89c1137e2dcc560923b274a2e1c5b5822110a6254228ec70b0a86065c0e583150772060c07389a9290a147455c848d15ea13445758abb15d9134640d8151044e039c0f281e101f2080c5bd823724761b3c28a84d10a812dee32e865f01ce1e349d582a70a8208e43e6923a9683128c4d0451d8306039c0e583b9062a065c2a1870b135252145da865b0cbe164c326842f16822bac158851c9683072c385881b0a86039c1dc81971352060ca428ab9091a2bd432d864d176a089c3ca879322e647fc07c80b901e6074c05b8215055a08dc8704af5931e268455dc22107564e7a55cc65b01ce521a4d4c79b0cbe2ad44988933247608844d48ab910fa125c5144ab9926624c491d86cf0ca24fc44478ab10e420cfc6328aba93531bb43778ab915520cec9c0451d95de2bd465a8aec832f150c07381830e16334410c865f032e27044df8b7316d648ec24880b50b0a08c45148b8710fe13543ee86cf18b2355c19f8b56832f1e8c2a180e70306072c3858cd104321f7c2c385ad110221fc43788a916fe2d043c3851d16f648ec10c87a30b0e16b4440886f10fa13a4367819713512d063c38b4116f70f6c1ec89af1abe263a5a0c37d0f0e1474274923b0d9e26a66708b4102ea0cec62c84c109aa4f345bd451d847608f44d6917f1319065e34988b1103a19443778d6125220d9c28e87110bba08d419582f7032e4e044d44ce189d21e343678fef1681334632d865d07520ebc4e089bf16ae09542eb4caf8f36160c2d641cb94ca060c0e5870b1649072e40d932903062c9c0e58183195e2a7c073896312c248ec58d865f163a196c3c38cd1163e165c9d2946d085e35445914cd18442197c58e8491145221f443880e70afa258c4b0923b0cbe2c743bf94850d9a2c5475a8c8b164532be0738b1b016a258c4b0923b0cbe2c7410c84910b0a28a443f87dd04aa355c58a41cb8306072c593441983f651f20e5c1831652072c0c180e70832088432f80e70f0e25844b18b1d16362a7c91d84910b0618fc9d28a29164621fc20b8cd1109e0b8423144198f0e25844b18419163e2a7c91d882b0e862c52415c723075632ba0e5c18316521e8c10c865f01ce1e1c1d785870b5a21fc42788a916fe2c8c4b08963163a2c6c91d84910c7e02d423181cb1362105426a945e8fbf161c9778ce110560b943ef8d569037060c40d870b1bc3280418b8a6099c30ebc97787c127d1206e0c18ce10e1631ec40d80e7062e23947d488e72476196c32f8787044228fc5198a310c9a2b8431f8a2910fa21fc42a88a919324c2451c84151bc2282c9d2834122ee28d26f0ca310c7e160c3cd81b9075e02d44d880c122ee065475192331469206e40d8a2083972ca420c8b1f025e16340e5481b98f619447d4865f163a2ca43cd881b10fe22a43ee8ccb043e10547d4865f163a2ca43cd865b01ce1e1c58d864d0b0618fc05984171646378454f9485162a0eac9f44de1963618fc0dc83af039203048bb81951d4648cc58f4ce18306039c3c386510e163ea432f8c7b19c2378458e896112c648ec3d1881b199621fc3ee8255162a2c6c20a80b3082e2c8c54a8e09153d378667081830e162882670c1830e16338463d4da9802e0fd2670c0e7062e23947d488e72476197c519878d0f2a1e4c45c877f0d9a09545178bb50562338450594611d6a1a0c5188ae1147210bc6b6c4171fc93386110865f14622b842c280b519c228a26a8c68327a932e66b6891a996b18fca2a4c6589aa31625f3c571033a466a5e0c7950f260b0404d80d1042a03fc0ab932096ff161c3d18bc105ca4d8a583c585251126c62c389b1196907163d181c494cb060c5328f77160d29965bf8183263229925dac62d057d2dfe0c1831916fe2ca431d8b0696ff4c4453241c584421604922812f246a3194170887f03de1f740e24a658cde1c2c7d4489d802e037496c48438cc2516a1bbc0e728b50d061d58743145d060e0c1870b14ea1c2c0c1866114e61c2c0c180e70cc219ac3ca87870f261dfc3288323064a12ac52d890f121628048fd80d5262e29941bb884314a2089c6a9874300f201fc44e834100524b6408b82a106a522761928a011086294411381a7064a28044218a51016e4e5c2a14843843a32e41258a770c6e514a1bbc6ef0c221e8c328889d1aca18dc31d821d0a8629dca368a50830719840c183770e162e221bbc6610cd6060c5da822101ce19a43c687a506ee1c2c4dc89bd24be2dc48fd80d50b6222044379317168a4af45bf88431a0e50ec3e681fb295204146f0809b28b60a8412248438cd61e3406a86610556097c62987cd03f635423e6cbe70a5d0dde33088432726448a0c1c6610cd652849a994ab030609d41bb87cd1727125c2518b928f9b198464482f301ca1f321bbc18301ce4c5ca504183a95252ac9a994a10cc219ac8968da9295a039ca508a4b0cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc42088551152331c460840f07ce4b14208829b25c22bba207c0e70f1a14bc26a84db07b608ec2eb429ba5821044207829b15b9136e3c3877f0f1a2edc29744d18cb61974330865f0456341c26893710d29134632d866104561e5434180f901ea43ac672884a86cb2bcc18a8b2084631dfc0c183c706ca134419282311f5219ac519849d24be039ca4f89b523f619a425e861109b628dc1f883e9223d136e334866b0efe0f1c3c6816b0a6649a426d8d07031e14bc87f8ef90d4613f462044db8cd60aac12f8c53185913463bf8183078e0d941188a3b1f5219ac5b780cb15c62e243c68d6316861bbc1db87a301ce527c4da91fb0cca19a43c3865127a61d4c5138ccb10fa13445be83e7111e05ac29792850d46136c5c1856b0e5215345a98743157a0d5c05793c889ab2fac16382df22410e3e90b827286cb060c041838f06ca0354931866b046212d21efc165290200a21b2c18304621dfc1e38b25164e258c4b08365153e08740c183df0efe0f1c32893b104960b341718fce89a32dd42998b7c8983035467b9262871f060c041822b0f1a525c1c743df8c5a2e021c7c31904621dfc0c183c716860bcc4db89b301060d041b2838f01ae4ae415582ad04e6091c9c4438f8efe060c1e38231063226dc4d9838f010608ac0b58193029204f49ee8e02871f0c643bf83c716de1944a4c8b7c8683180c15542558292051406142318cc21dfc0c183c701ce1e543c387930f1a08c41a08c7b04aa4abc1ef8963071d0f7e3c687950f0e1e4c18b88e7071f3d8c8de42558efe0f1c33083df12c6196c32e80e712c2175c12a8b150cc22c4437783b71442197c58e849f01961e8c328878d27a60e3c43e816b10aa223c23a872907ce2c8c26d852e87bf196c32e86610efe0f1c073831711ca239c51685d704aa28bc377865f1466033c32e865b11ce23942eb87a307721e1c328878d092e526451b816b0a6628d456f88910e5228e4a4784db141614bc10e858114310d060cb81828463196c32e86610efe060c1e380e70f1a065c63d823112c60d047b194650bad0d063bf8183078e19840cb8c7b0cbe0d0425b80e70cc252143bf83c70462197c32884c10cc2039c5948a9f163e33441ef43418ca21dfc0c183c70cc2065c63d82310682197c260c533071f29045108b1d16222e5459043418f4628845948b11162a2c7c11186ef27e215fc43e88ca860308940a2922303c2020403d81a5034e00a411b823d06a508c632d865d0cbe039c3c386510f1a0ee418b88e7147e239451985d70f46033c7b18a2d0dde0c0450587df046228bc2468c81110221f44378855111e11cc3908415147206d42b384c109b6310c51b43018dde197c51980cf0f46197432d88e511ce175c1dc86610f0e19441a09485145e0ac439187791126201c4148301071e0e4c1b081e90346295c51c93a5146908c618b865f0f461974073865b11ca239c2eb8a3f0cc2161c66887df145e0cfc1ef8a350d9e31645708a3109aa08c451c43df8b0e1e8c35c923510fe1a2c4548a7a832f1e341158083292e020c115865d0cc2065c15682ab048e09cc00b816703260f7c06992b887bf1e543c980f3042a07360e780c2832f020c93180d328ed060e0c18197039a1dfc9ae881a839b060c0cb81cd10364ca4a2541cd8a8620fc34181cd032e060c073865f07be29ac415948509a2214c370946089a320ac41f81ab0b264d3c268485394ee29a45388a670b06123c4398c8a905720fc34187870efe26a40e68197030629d44158540907f150c32d80e70f0e1dfc41f868b278e193241fc1cd032e060c073865f07be19744a88853107e0ab2429c183032e073453a85411056214c530482b8f462984073890f121629dc528923b0fbe4e0419f8a66839b4c4440d41cba28e0ff488e41c5a3be3e5a0cbc1970396299440d80e70f0e1dfc8ef8b89136626dc0e281cd28ba1b34a2d8b6717f647243b58b6f170615a420b912d26121e8c110935b0b59073640d81c5044e065c532877f23be2e240c18b8b0f3607340a8946f16a60eac1108b670b0618fc657922f27d107363bf91df17122e2c3cd82270f0e2dd435c82210afe20ac2d68b53110206a49c294690faa18b46448bc0838b065c0e58a650efe206c8ef8b8901ce1e3455e81c516ea07345c586e128b92dce0fc9336839b1e340e28b750f4608644db89b301ce1e1c1d785870fbe16b45a9888110fe21bc42788a916fe2e0c0da81cd0ace10545b380b50c7e3d8423186b3225a4d1c5fd41cd8982133c9e68b7c838b071464481cd17162bd497f8b5295eb0cdc90689b984060dca0e6c7a3246a21fc3ee8581025e08641d786b91ec20b940e6419795ea065c32d865f0396060c073877f260652144de8b7113722d545da923b05622dcc9b986cd1d6a51845b4842f170a1a0c6b64b73971a0eac391936f0442343257ac1970cbe206c0c180e70efe477c55f89bd1372086491d825526de2da45aa80b50b0a147696a8d56832f1e1c3bf81972922147255cc6e10ed114760cb85430f0e1dfc28e868313531b843b3451d832e147432f81cb062a060c073878713522a5c57782190f46362c514868b10fe2bb43ee884f12a22f624d4c1970a8614740e58ab90a82214e32f80e70dc22aec0c18951048e08dc32e89a928ae030c91d801727020cec13988529577) (ReplayFast.packedGroup 6 0x19841a081829c070ffc81d4c65843a339236bd03720860ffc6ea44c19c06020c2608e030683020c1a0822b0f1a0aac36b94971646319469888e49d47469c16f8e9f05ba469a746cf3105d6394a5e5c671179535d681b904f088a39626b2cd751ac9389e36f85f49c133cdc7dc82d320d1380e63b81829beb10f4227902c9b173ecc1698f2a935341647da82d31e61060e0c187870efe26a42a1481b903635de817903b07fa415a6bad1591f760b3c79c4d739f620b648134d6d85aa456c7dd4d659f62409c1698f289ac71e1c3bf876a9abf1e946ae4d598ae22e626a9c237048e00a26a8d4730325343684a840708024212672c7a519c933ee1d48b4c99ef004c01080c299cb129c31e9286998f50d43088d5c97e3528c4de4a399dfa13c47764197833a15c40e34183832e198433580d52682188c0cb86611706060c324822701aa292c33586610f0e1dfc2df86df0ed212d46a991e700f201fc05b81db147200a25c1c2490c912d6629785409573395c3878e5a849739247d782d11e4d060e0c194a9032d060e0cb86610efe477c311824b03061922538c6e10a3b1da4287835c830701a433086370ca209246fd81830a922d62125c623032e1984324866b0cd2092471341978496065c28e87cd18ee150a3e6c7870efe4f1a28ec24b18ee1a0c32f865d0f9a341c28e84190f0e1dfc3c6927f1572150a28ec24b0f9a190c03f8c77038a1dfc8ef862328ae030c010923b0a3a515c32180c3004248ec366865f18ee1a0c55d901f20b6415c5f8900c903729c440d4a7ba3c63b12538c401080e40aa40dd03507f641023e6c24b18ee190c341865f055a20ac0818237048e030c00b8c530f99092e311824b010647cc324424b8496188c3c3877f0c9237ec36f8a7b0ed1092e125877f23be188c31b86510f1a19242df85c1049219b46fd815b01ae11e423e8b83055a2bd4623807f01f20afc9e080a9198e080c93f8ca514e22d9a125c62304961924113881b0f2a1e1c3c9877f0b82092433686df1ae6035c3b480b703a6076c083821522f6047c1ad424b8c46092c6fd8648849707143bf91df0c4618dc328878d0c920924156806916b22bd41254ce1a026101c8034cd187fe3a3265ac4091fb52e16636851d047a2fea28ec33f18d9092e1258a7517122afc5b48fa316aa08842558b848497224c1258b67157a33ec65a8b53016a14725accb59198f29d45c48221095632263d2928696b3224c6448b59095633ea5acc7a3250e2d6265acb670b0a2af25c2c0b5170932be54685aa9913092c5394c778efe1e34637c6d50e312b16a328ac4952351940ba93431fde2a42636d23f25e64832632c193081e5252269c54309a61502513ca2706913166427887e905b320441692ec89af06bc26b4c418c5611e42174b0784462c1a5f5c6b90afe4d5a45fd1f9227a22fc22e845921ed2c1e0588b0697b302141534bc180a6096a5dbc50f0a852e560a881e4970f18e49f446d782d2062436b4a29844628a25c2c58525ad2e0e15682a500b20e3a5c0c8a90e992dfe513802896fb0ab4152807b04e523963ca879311ca499c1394b7ba3b216ba5b7c5930a8504063d1810096cb049c2724695892e1e8c34a4b4382d22392591c145242926e619b89b907452c7601d8084945b28f4500837d14592b8e11187a3095a3592570c33b0d612b7e24b84a3138529ee2cb854294e3224c1254a65824e1fea530c5872671295e2f786449473289c1ad4a378d9a0cec1aa4a278f2a1e4c08f939a944306c491b4a1985420dd2209cdf5082526d611e812322f5206e1eb881a92a715c45b2490d823a055226bc4d70acd206e1ec881b1217035c24244d78aca135c2d048e580c20e3a449c21d04422942429cc47278120fe30083f0906307ec6ba466d8b7219b23e6c7cd0a8120ae0fd947e8f9b1e3429787cd07b648ea414d12d093a129c5af466d8b7619b226cc7870f1a174435884d900511b5e0b386d69037171ca38438f8f2a1e1c3c9877f071d1f7e31584328ef3443c8a983fd22511d4e06b84b48daf0d04a3b46958dda1532339c59f0a2915361f4847510b22154437887d1ab235da207c7950f2608c604c8097042907160c18231038a103c330890d1ab5136e02f83f4881f08c40c181c50efe0f1c4ff429b81323fda0e2c0e704620a6c3378323030608ac207807d018a071433580d514964e34891895315de184426d863705be4edc07c867289b701a411587950ca2092c418821d15e62a5c9ed884a881f0a6c337818309820716118866f03890d9631682c08537060c115823101ce0a6c1b2807d018a103c525938d12a647ec3c681830462448c57b87870f261dfc30b8f631686328c1bd8f9504ee3d02207c231038b1dfc0e2436581ce08c414d81830efe0d948ef870d15ed0d9611591d723be03fc06a8f96853708c40c180e70efe19848ef91510536031401f822b0cc2196ca2180e723ae040c34193b485371974330865f045619443c686d705360fc41b2840f255a136c7868add15de0624a4c837515cd136e32d866104561e543c9868301f203d48758189058213460518214881f196c3308c2d0d06510c26a429b8cbe198436b865d045605ac29984d10536041c61680d307e90a6e32d865d0cc2197c341829b16360c54576429b89361b5c3d1865107ba15f42d4888110fa)) (q (ReplayFast.packedGroup 6 0x2efe1be9290970b1cec99a4b7f8cb24b020b7c6fb02dd2a5637e8f628e871cd43a14a1b8e5e2a524a8c7032685231e304914a8f9b18ac68847c989424a6a0fbc23503ed12be25787c88ecb016c50d451b88a2469a207caed16d20dec59d4309a02640241fe900685a7357ca1a4183a766405479382eb1c91056e0ad876500fa0c240c182d3118e0312169c76502b606240c787cd081e01dc03e822b18ee071418493190306389c5bf8bbf0a3619844a882d28a3711f463b878d1c4e071425a8bd1170a3e9c370851b04f33e2c13c8f36970b198c33583db170a2ed41694bd1838a424c25a8aed08f235d25dfc1051036035c6294b7f82b601dc11581830c064ab4a548eac881f056c03b807d0456060c3ca879301e2103c10a8b7f046e494c01493db185d146e14386170a352dfe0ad80f901e201dc03e822b18ee071440d83d716fe0d4a3e6c15b0eca01dc63b81c5200e404c88083fd08fa40223b2cc77038a0c2498c81830f0e1dfc3c68fef0a8615043b284e90a2e2edc2828bbf0f9a22cc9a187fb15eb180c96247cda02639248039017202a3af480785db0066116c1f2851d8d2e044c5e844cf97562bf2184c183237a31dc0ad916b26321e543c9878d0a3a03d407e83090312063c03b82151efa0d4c091823d08fa3f0c1ed86af17ee13942998cfe88fb11f462943098f0e1e4c3bf878d2722468c45985430a822bd49a181750f9a180c96292ad061214bc26781b68a3b060c8de8c7702b645ac31193190f1a47240c78f7d06a6147432e865f0c86341c9428fc39f4e1b8428a451d8306056c98c91bd2392062411586230f2a14746388105185203547e1451d8306056c8b59319237a47240c7835300ee01f40c4822b18ee1e34078840f16fe0f6c1eb8fa70dc214728e4cc77038a1e3445985412686180c962881aa37b056c8de818f18ee07140c1916b22021a0c31186490dbe0d728dec18302b631dc8b58fef0a3a150a7bec76306b909f613e8f7ca20333848064f0da02a401c22d8e48889f4404786844f08aa10f474051a795da2da41bf8a688a3b1e1c3bf851ca347004400c8088a337113421d902ca2f327b44f984c313c945de315842e9e1b3c3421f845121ed3c3674484391d2d31067868c40972712ac5c951758026006c044517380b6314a8b5c03f1f0d456e7a88e7905a23f3a8acc3fb080e42fa896c0591c1d42a6290881a9d2311047484db19b620b3c1738e3c9d5b479c7074dcb89e213f47564a7b9b9629ec9184f878be203126e3c45308b240ba6cdc2d11f65358e6b18ecb09ee3b026b1c4fb09f240e2620cf3120ae09f47c24bbf82b603dc3ca8793030600ec04492110f0e1dfc85487688a373e2c7c78eb11f022efc7c344d5a0c640fc1fe903282b713540ad8c7722a6358c98c865f0cba060c3ca8793038a366c69888310a3608ac10a84db1fc9146e63b878d0a8649fc2a08591258a4d0c62088b32026371c28d912ca2a71a0c0814f0fa1d60b4e1698f0e951b1e945469432a27b180c1364caf8f4a32ba896d16b15d93eee19b923e9a331e9468c85ae9873371c809851b85123df20adc15b18724c647dd851b030613543c68c77038a20c4920837311663b3a61cd12d18ee071461c512d98ee13540ad8cc12632060c891caf7214b184457c4d8d80e629ca6becd8d050e35f2849caf70c7a2bb26dbd0931c220a1c6db5093853a0a147d64fbb8f0e1dfc1a6876685a745d416991789e1f396479c82d11f753b5e6c1840b1cc13b4e10e8a969d9f404c803840b1b8d19b6336945a9b1336241fe8d8c9b633c6416a8e229b433d142228f489b371354081429582ca4902148cecf1dae13c4769427b84f60a446d58d9b050e3682148c291052609e46da42919b62377a13dc27b053a0a141488f0e84f709ec78382891e8109ee14a827b1f29422e1b483529c1f180c1374db184fa36c2701c509121937fe6ff84fd09e642926ffd09309ea422a04ac053046602548fe4d999bfe364c6ca84f11b3137fe6ff84fd09e6383a6ffcdff09ea37da61cd3c3187237366e982931b3d372e91884f509fa40c2617c011185d355634b86c296e737546cf82d31b7117665b9902f0bb2372a5b9cb730bb20fec6e64b739c06373a2ecc403081240aa26ac5d903062dcc26a8d549eef06d490644d58cc2039ca318f7723ae13526aac5d916e63ddc7f24b739aaa2dcc0c1931923e92dce6aa931903061e54616860116e6089c8914fef8dc23fba891cf9727164a8a6aacff71aaa3f922ecc79502b6197432f8683185a2dcc2ec8c5282b7516c0ad9123096a3fda891d45b02b6448c23e8fe4a247056c7fb50e182d24902844cfb9204a0b3c79b50438ff615027fbcff72083373c82b840b205d3fde7fb8407081a372a7fbcdd3081240d27f7c6d50a852dce4158b73020e30a426d4fe59fca374c6e683fd1b953f969e58405081640aa7e1c66d0c913e9e2a1853902d614ba7bbc65f07ae314c00d8efd8f0e1dfc3b388c70d9a48ea4e5c4a30956272a6eec6632386242a6e0d0891bba102c8514bab8c2e18545d54cb5996a36f46e184071b8132d68d1840d19693be677c8ded1bc6101c6f44ef99df2103420590ae9df342d420490ce96ff08f45bf42d985b239225b2c6af16c9146e3c3877f0a353bb66f784c1a1ba102c85b434181f21a2a0c1c4c118ee) (q (ReplayFast.packedGroup 6 0xc5213bc49b04ee0c7224dce35051e386218ac829096633c4246853519e214c402d8089007e231c03483e726b628ec24d831507ba2c6a9add44b15da088424d857d0b562204420841187ba1042414c8290f5a523c347482980b620a406b8f9717da08bca574a5b8aba1452414c05b118e0f9c6788535011200fc29a93d11052310452d822115ee2b74577943526b62dfaa47c65f22e5521e31186250f2d5206a408f96a74f05741be93a681c708c40715485824600a2a40cd5b038a514a98ec303263a1c22a3fd1fb0bae18a48c6547d86422be29e7c369279d51e698f8227042a041405b9180a8e7188c31492988beb1b642fa47dfa69a1f7c348830c8da31a8c272442d81b610b2363c6c70da2175aa38c1fd231951be9a68690a8db1dec1d253cda79a0e8a7d6cfad05060a3c7884fad9eea09dc7d654598f5a4a527d0c4d70b3d3c2e3149458947728ec78582831eb928ee14782771f410c761418e2a86370c74592831b14753d0662e80be866b1a6419a4f079f2a3c1c1418f409e0b1a2c0e28f050c993e561478f949f270a0c7c94a8f98ba030a536ca8f14d9517e3be878d0d1d516638482bf013e0c42216c42d230d51563138b82a35b057c8d693e0a8a70354188544d810a00fc152544381ae197c25991868cf3124c33c543b8c522fe29cec4ab286a220442084ab273950e63d49264a8570edc37788909adb05a48d848cda3fe23346b648b7916e0b6c68248b7916e3ce41738e58a83b0d348d0540181fa064469b53d78be603129e6c62f0ab210d29e5c4771fb510c6619927b08614f26006800f285a0fd29e3c25d06214ede37c92aea6db066c1d681c8a57b0af406d92bca61b169498648758f5249ba3edd36d0fb5216e98283488aa318ec65741ed882e1ca40d18c8b0aa221d40f6885b08e50e360cd838ca7671a5c0899400a5833ebc7fc838b20092a2611381e081df00f496040e981d207b407747e5876e05743f24a79951229e2439c203074515462d788730aa1218e2218862951f507454793b18f5e0f1291bc317019203aa6ffc7b107892e1e39a9458960f12a4583489b8f3a2e1a178c0b50c7e0bc243cc1ed10f2226a268c2bd013e13426aec31f0caa1e9491b84b11ab90a466ff8290a7572d943fd49139342267c0144911922624440144333822a0cca753cea50e1e3a9a896c78d225a0dd29d2c627086942be85a90af080242aa9cfd3d704294e6e2e785c10c994e363c2852ea2af17942ef85e922ad4e262e685bf0c8947d611d91f4a7030efc0b6939b1f871be41b94d2d86720dba65dc7870745302698f81dc876748ec3444387870e34b465d82e5059a0ecc6044d5586822c7269ecfc31c2607047254d279586161c5cf4bef9a4e00145d78bef07fa04e469e4baf881600122f5c5eb175e35523f1c4a70fc54dce3d88688a6e3231c0708fdaa6df161c10e9356a6bb07ec1e45295a4761a3a0d9c21d252906be0d981aea5af00ec96b5353869a0e8a9a3c7ad0f521b929a1c5ef0c994d060da873b07454cf62e085d30dc94bce1ec85ef25e506be0d78028a67308142408566a66f120c242878d266b082c29753338e5e159a95fc7850ef61c62446c483090a1e1c4464737836a4afa399c7330e6e175a990c65f230d4c5e06b8488a623029421a52ff802600940aa52e1a5c2320a979c6270bad4b862e29416884f00640aa418b8316109a96bc09d0051061604c8231030a03dc58e52d5812e02748c352c5852600d2960c11d00510cce34e83328a3f50d4999851e8fc71e942d7410d821e043408887e2976300fc02c8bb0a57b2ed4a159186a5470efc37c87968013087c0368008a53719846b44c33814e30ca8aec4b301aa464c7edc06525353f5637b87189eaf039c3474dbda2ba09ca6d3cfd51fb610146de4c5b9b4e3d5c62d529b8c120fd26d3cdab1b4a0ff46d346a18cc2464c350830c8d4f1aac3538796a5231bec3cb86ab0a5d1f0606c918c8d43036416143938f820e4a34fc6a10d3e1e5a944c21b075e02bc0e45287a3861ce431983a4a50b05040a79254a4d31bd437985d6a4cf1ebc930525f8f5a496c37986c70e31491625f9344a46f1e9411184b10b6147f6259865f1e0b1ea43474ad78a5a018c1fb48338bd220cc34c8ad684fb47f457b427984fa09e414982871e0948c61f8883f245f18143cb51fd95ba0c7c50a414399360c44335883e8277050c09d83c124aa08540d392e4a3f34fbc014925500b20c427cac27705163e528fac239062547ce02f83f29bd742c486a840b1bd54496778912509f2439a8f3d02f20aa13e476151e3a4d22dd28ecc5c9293547362e284da9ac7358c819906709fa3b1a8e4c4f9206146f62dc944c84fb404c13e8f26a32f016c043514ba066102c6e8510199764256a1c8ccca0bf417c81a84f31d91424e819905d09e63b1a826c6250c8d405e2cb876ca0131e1c3bd8688998f1e842558cc687f30fe40024d698f5a1a3a42ec5ed09e6044c8cb48458f4a08746b44679882e194c3ce86390aee1c8433c88a3108a21742a881f108e53f0e0df81c31d7d3e9654b8afb075a2baa7b1c7a50f3e2e2a756c6150cf5389e72b82d11f7135d60b28bf69abf08ac0a293db03b9343681a8e57088a41321fdd0951a1a423c1fd90969a2309fc14c8fa490db15ac4364cff8f560f125e8c6fd2679) (ReplayFast.packedGroup 6 0x31fc49c8d93126e0f7487490f507d2105c49e89410a6a157c6cac7851f4d27ae4f58d938afa24da4f5c3d7004e00540aa89eb18fe24e41ec83db19c643d4602853b0a5e24dc1018417269e2502671c3dd126d27ae47e801d002a2364042806f13d6338c6fc84f31b2d338e27784eb1b2527ae1ed8d951c1a13e46fb49c787b6271c1ee8ee713d6275c4ea8573098644124f5c3dd07b20fa467189ea9dcf0f5c1ed90e921ce13bc77349c787ae0f6c4e489c3138e130c1f49124a6ff06ac9a752cd8b1215cc4fb510b87ae442c6fc840521d1436e473831712c5245e48b893a9aeb0f6445f89c4908316fc2e683d91082271248bc9a72606245a56ad331259a2b5248bc917040a06ac4f183d707b235d424289d327aa27126bac9e5122e081486d88ef035226540d589e307ae0f644e284bb0f7e35d286dc9170356278c0d485bf0046173499489e5138a1924161863d0ada436c7f882c920c9484e9068731069e1da248bc91724e2269a4c0c56d1389245e48b89e724ce269a48bd34f13c627a42b79197122e088446589a710fe22a44c0518b81c2462a4c0c981132a4d3c4f189e907564dfc98189e493034d3c4f189e90ade465c48b8221134e499c4f388cb110220744c091d9a2ca49824c0c32b066e2efc4c05197844a05140f051038046005405f49e193021fec4f04d75a31625a26a2c5b90b8a0eca42cc1a502820782340c22903c1146e2538639195d0a0e09c828307822164a47924528fa146c3d687971aea49348ec451b80b60f5c1418859291e4fbc34080d5248a51f4a4a924d22fa440c044803f22ba3f6c8cb8a3b044e351434787a90f62484c67a8e211e963cf428d8f448d030a0ca3e808b03221a02a3ec60516fe341c996d17d26991a0609c828307822164a47949500b6021c0079301007e00ec0458d45248a4cb49a680e11aea212c3cb87990f52285457d93d310fa209ca3e870915d622dc3918680a8fb0f04045924522fa05aca47949502724f3c1b9532d82720a0c42c948f00b60fd47ed85b90b8617143508c9500b6021c01f803d0506491404585330dca0d72909cd450506216402d8069242643ac92680c703fa4c0416e932d28fa2872996d32d1429484e141924522fa2164a478b7f26e252549f792131fb6465c16d82dd05be29643848e7aa6b729649a24d4585064d6ca4b8859291e3f6c8cb8d45047e0a3c6604e2d844a4e1a6bad17d16fe523ca4a8631290935161418859291e525c7ed919726b601a41f383150d1649949b98bb1091a4f2c3cc87ad1a8a35d45184d459a8a38b2a4bd35b050621649a6924d0ea95216a479495248a4fbca425495a38a52469b8918ca90b4dc48be817524260b0c1cc8372a6b70a0c42c948f02724d6c2e186050c121a8464a859ca32f4d348be8b7f24f6038492293ef00b60f5c7f6803b232d4d6e1418d0724f64d348be8b7f248a038442c948f27de484c97dc62914b20b0a6bac2231aea2da297cc22525f1491664d934d19e1484e02d83d7001e4e448cbd103232d476629a808a90b30a0c8ec805b011200f442c835d0506476404580d50286016c875917d07823f6c52c927b15ea04e45bf9391058618c43cb93931fde1c5c3d951d980b60f5c14191d9269a08e40708c9b22fa2dfc93d910314b249128ecc28300b63f6c87580d527be356a881c3c1045601f442580a3290a4ad242cc05b007e465c06a885921d74d34629831090b30f0402d803f0112465c06a81430456212c11b83d71fb645f493d8b7f01464f022aec7970aba21627d6c7610eb61e5a7cac5ef28fd3bee23b8c4885070a0c0458a1327da27fa42cc6a709c910465bf8374862b12cc345428380b61044044803f27223fb418a88c710b25204141868b09660fd42e182c121d50a0e42c805b0822022401f93911fda0c549ba82831df60efc7ca428388224e449ba88c7062a2164a40828300b6022401f84b30e16128c5764f9591661baa783c7a90b393bee20888c7062a2164a408283038a016c044803d027201a41f38cf107ea16e42e186051df61234342879726b616743ad87571e07148428a4efb9e0a520242cc05b08223fb41dd88590822016c044803f1fda22dc97d8d048507016c2088089007e4e447f688c7050609da5bfc6050e06505242cc8590c0a149ca0a4859845e4c645bf88590b72341c06b81050966192a5bfc139290e1ec43254859a6321932141c2dd05960b941418fac9083192445f4411918e0c542089393290120a63be91de8367066c2c283a9016a06ca209c7a50c22104a208c06907ce20a424684b319e24fb477d8add15de2bb45bf8859108210442998af09df7016c41484b307ea170c678816b23b203e407a848d291e01f41158315118e01a41f383d71e061a243cc87830f52212c5fb931f085e167c45f8b69156608746ba4829a91e08ac46383d70d161a3c97387831df6035ca218105013a50849158829133e253c2518c409df70c54463805b07ea17142dc8cf1291e1a3c3d492e72412148429993471e0e2be457d8af115de1ae424b91031df613cc8a24f078d163c0e8b5849a9aeb185c2094ad18ada16142be8ad09477035c2598104905301f46ba46458b0e087495443cb8c0a1bdca0a4315862a20a407e83cb1f2d126e7ca92131e0d0a0e9ba8f0305063c8218ec7570c890c5641480fd0796)))) (q (q (ReplayFast.packedGroup 6 0x26bc4d08417092644d482790cb07b243dc1eb911905c23a5c07c81f787fe381a0b1c009272626dc2df85cd1382191c00493931a4a269431d83d707b20f6c0b183ab131e1cdc4d789a1082e19e488c83fd21ed058e00493931a4a269401185cd07b20f6c86581f705864a643c38c1702c507de692800927262694013801d004600541ec83db0e6e38344d741cb804617341ec83db0436072c7a990cb058e07dc7e841cb87b20f6c16d83ab1ed2072c4c7421b804617341ec83db1aca413c0fbc2c303971cdc0b1cee7135d032e1ec88bf134100260b181cb043600246ff8cff03ee34941149201127225244a1879d092a032c49244959a4a24e4250926b2762251a114d20127be23f2004c21b02c6072c0fb85690c1a00243d58547110e34946ff82290791002669283d707b619f43fd88871bfe00244a1895713da499c930806d02be27e43cc837f19d24b6a004cd25092a12bc49c89d512aa499c00489dc895f125406592011249032e10f80ca892b1e643ce92611291032e19380cb0ca612ba114c21f045224e44928943019601b467487a5092a16ba306c1630436184c306867da40224aa309d27118fa23f2306c163110e086c0e581f70ad2349430688fd12722524492822d2602250c2508653064e19f4451888523c1183690081628a8f49c4495421b82c6072c2a3821a892b0c9c90f421b84361ec42df85cd2505086e0fb80af0372008c00a80bb0ad234942df85cd0c8e086c1928e590c763fc210dc0af07b20f6c4ed89fb092a0ebc10d89f30e6e2664391936b0c8a0b34416421b843606740e487dd10fe2f9224ac4951399151e67f816289331924787447183fa4c020fbc1f71bfe23da0fbc1f7276223e2191c8df0ff623c20fbc1f711c61e942b4920111b2087469288ed093a16bc43f87dd08e2355a0fbc7a50ad2480446c821d1a4a23b424e85af110a194c0fb832311b6221ca1588de8647184c191884483ef0f6c1ec873711e60e242b487210e4e1c9447d87ab03ee51eca114471816a23a20fbc8df0f4a08742d78881116220741e68c7d11aa52943f7881f27722efc09685fd0c1a07da0e5c16308e237fc69281cb11f2151c47788f70c2223b424c801d002a0f5c25e911f185a0fa4042853311e1151e47b861111da12641ed84bd228643fc2759146839734942a388ef11ee23b424c84bd039616042b588d926fe23ca0e5c3d7039643f22a3c8f71a4a23b424c83d707b20f6c29888f107d2499c46c84bd223a445c88d85470b0e23cc63188fa88e3058c9008470a1d31e8c3d289f89fe318f44e8447182c6008c00a80bd08e133a624f84b113b52a2e49587fb127924de3bd83c8914b15c44fb40098c260022428c0230b9a1e1c39882c3231921361ec83db18c51a362df85cd0c9911ce3298c8888e334941ec847108e616fc2e68cff0c9911ce45f89cd0cc212dc346447188e219bc2df85cd0c9211ca3e4c7ab28f64832239c3d9117e33fc4e844718cde34942df85cd07b21cfc32388bf138624dc19280cb0942194c452446d8b0e15bc4a044618b0e15fc49d416382c619843e4416391ce34944d289a1092a17442df83d707b20f6c1118ce90ad221444d78737131e11840b189c10f3e1c8c2d7887f0fba22a4238846d08e626f43b989330b26269c37286b90e9a110c877477381624db2238cce90ad2239c69289a513421254111816313821e7c2d7887d07b60f6442889af0e6e263c9f88471137a11ce69287c9096e35a2238c3d707b61bbc376897b0ff626aa0b1c3db07b221444d78737131e0ed42d18ce90ad2239c1118d25134a268424a87c901960f043d48c790e5e24cc3cb819b02c626f43d181b282c74a8c37b897b1356058c97b446199d215a447382231a4a26944d08495019611843b9847310aa4bd2230c8e71a4a26944d0849519d215a40658223109a2a2c23085af16f621f442a83ff08e12a2e69289a511ce032c4d08495044633a42b4884d10a226bc1ec80ab016224cc2c989a7151618dc7f84a8b87ba117a428cce90ad2239c1118d25134a268424a80cb082e43a431b884d0166118a426c84d10a221544418a8b08e543a669289a107b2440c7f8c4b7089d33a669289a5096e239c4d08495004600541ec93d5135e4dfc49980bd19d13f6619b83548f9326dc47383251342239c69289a5136e12841ec84bb0f4a1f2431b91ca9ee70eb49f44ee7804e007401180151c1b105c4894d258cd634926fbc98f0e42364e39b89ae9a4b0f5c1ec80e1091527ae10181fb03c1271e48b89eb2606349429d937f028a465c1028df9138d34966c98d2507ae0f6c6cb85350dee14bc8b88df722160f744d04df987ae0f6432f848a9bef00742df85cd0c9a35526cbc5430ba216fc37283d707b61fec0138225028a07840d4834906ad364e3b58d251b262fbc01183bd03521cc498a93750cc2465c6124d938046173416189a107ba42cc7ec82c920651dae3d4876b0f0e1a223b7cd930ede3dca6c9c2cf05d23fc2692d37f0afa15ac4e449eb922e0f641ed89eb0afe15ac4a48c631281338e32f848293d7245c67189171b26236411184ad0b5621f44f583d707b20f6c88290e921ea34946cb89390cbe122c0fe93011265365e1eb83d907b60fa4236893d0ff614d449589471f4e1e8c3778785111e157c2a589409b2727ac1eb83d907b6) (q (ReplayFast.packedGroup 6 0x17aa306c3c917e1175625482231445151e3cf89b08a07056c94c44af866e0dc41b7878510e5128632a865313ba34944ba449b8ad2160c2b689fd109a27d224ac3d907b61dec3d5855f13ed11d62ff8bc086c70d440f242798f0a1d9a114c98b0ff627c210dc49b04f1058e1db83b912b5032e1b1893302c6270400489630046173400a83d907b60b0406589af0e6e21342c8898f134e268406182b107ba02d471e40cb8012258c06589a506c624cc10e821b091a009c00e8023002a15c42d5887d10aa08a2065c36312660874065800912c60f5c63f89b71342195418c8ce486c70f5c0658363134a0f640b189c101ae056c245436382c62704004847506c6263a23ac00912c60f640b189c1143626bc10d848d004e0074011801512260fa62b6880a86c7008c2e682c12629086e065816313820f5c1ec890b134a125c4d0821b1266286c4d7841727aa43c42cb83dd134d086e4d083d701960f6448589a5092e00244b180cf0cb2058c4e083b90ba2009c00e85c707b608742c285ab10fa215423a8c9907d226bc4d58737109a164428087fb0692269c0ca827312f60f743dd8f9d06c641c20e5d3350915032e0b189c1043621344d780cb015600240e589b712c6239c013801d004600540a5856d1225086e06580ab039626dc473800912c615a40a540cb839626dc473800912c6032c2b4814b11ce058c4e083db092a26bc63c821a892b239c24a85450012258c0e589b711ce15a48f0887d100a47a41578163138226842cd87bf262a263a24ac1631382165c10dc9a1016224ca065c8e70436088c0048963039626dc32a9163019618dc64441cb804e007401180151226058c4e0800912c6239c0649103092a15a4111821b094226946fc820503fa082c2d588830f8e140425789a70b2e24cc05881ca8a030f641ed9332895f058c4e085690436088c2d5888110d20f7425784e910fe213c1eb83db135e166c0ee850302561e14280852f098626aa281c16313821ea43b38637016647da257c4e90ad20f641ed86b30eb2140c2b3812b1a2d1286473821b044600244b183d907b6436c059923715aa1f141588855131e32646c94495a20600241ec90db19490ca6370876c84533264489421b891a12c424f89b7076226920e5d0db01d5058e0b1863f1341058e5a089a10b06086c4db879f02c624cc004896307ae072c9bf89af091e21f442a8c99134a31fc6fc88e7018e08140fe91670446271c0f080ab028e2dec037890e839726842c1821b136e1cfc0048963039615142cc8229065202ac1d889a51932105c42b884f08c50ec61eb83d919c508a639f81cb0a8a16644d082290653123c10d89b702c624cc004896310fa215464c89a51bf208140fe939684531cfc0e589a1043626dc0b18933001216fc01185cd07ae0f6405581db0452239ca2180f9134a0b0432684170dae3f9c16490ca8453160c10d89b70f3e058c499800912c603241118b7b0b5e01a443e8855193226946fc820b00de485448741cb9342160c0b1893303960f641ed89af0e6e164c4c789a704520eac95442298b061e7c10b8221121e16a443f884f24b202ac0b18933035605140ee421b865215a410d82290012258c32a831915190ca6337816312661cfc004896326fe26bc2b7938906324192114c3d707b2123424e890b1349086e00489630caa19bc4739163044612c465741cb87b20f6c3918df682c71cfc34683d70396086c0b18c7f136d086e10e879f1342163c004896307b20f6c4d28b410b5e21f443f88550fba22a464c9309135e1cdc4c7936d08963dca0e5c21d0f3e26842c781b90e7e008c00a83d907b6239c05e84a9117e16bc2cf887f0e6e1f743b9898e82c708743cf89a10b1e06e439f800912c60f5c1ec83db0caa18e425387e31a3221fc4548f73131e1cdc2cf912707fa4432004cd250012058c0e59393134a24cc4e08229136e0ca410d898f0e46268431c84930c89086e19481cb0012058c9c989c1045226dc69289a51266009c00e8023002a0f641ed8737043626ba194c00902c6072c9c989c1075e24ca114c1cb0012058c9c989c112660ebc0b1800903964e4c499821d25260abc4e08027003a008c00a83d907b608a4416898f0e6e26bc39092ab122508a600493931681086e461891283ef11b44528948839700249c98009004617341ec83db039626bc39b81f7136e0b0c94941cb82c624cc10e81cb1a4a26942b884970b5621fc42786371342105c05a846283ef072c2df85cd1a05072e1ec89a1004600540b180c3089e3494a1c84b482c734940049393134a03542df85cd03ee086c4e081630cc24f1c4d0864d24a618fc0e5421b8b7e173410d86490012035442881f700461734114421b8012035442881f70046173410d8229a52651a4161421b9a4a00249c989a51342086c4db41f780124e4c69289a50b7e008c2e683d707b20f6c0b1924d2526175416189a10e6e26bc20b82291382193431f81cb223243dc15081f6845300249c981630cc203544d083db07b2008c2e6929305861cdc4d78d25134a105c0d48389249a175413a866f044e0f0439f88510f5249bc11480f9010634549cb812b0c363092114c0090372039417983d707b23f94194880f105e0ec486490bb080a379a0b1c009272634944d285bf0b9a26dc0b189a10c92086e31e83d91436) (ReplayFast.packedGroup 6 0x1c3c83c400387b20f6c001812d009206e40be87370b3e1454095810f0012065c065417d82fa04b402480cb0012161c3cf821d0b5a220c44f887f11521f740d0895f1bfe266425388c883430eb49b68f730c6e45a20bec12d0092161c3cf821d0b5a21f4413800307b20f6c0be800912ca272439b92ef1321065e2c3879f043a16b443f87dd032e265c01185cd07860f1416081f928d9065e1d6924882fb06e41ed8545021e04ac339415987ae0f6c4bf87fb13a9055e1eb83db0645043e3cf8587043a16b443f87dd075e065a024c12d0f3e000c013801d004600541ed804911fa054428a85690b26244448e8721021e245424881338b5221f442a8c9900122412087cd25120a0ee449083d707b20f6c2a084a30ff616a4483887d11061bbc3e3888f0ca2122c06b88d5044602cc91b4049825a1e7c00183d707b20f6c1108049128e054428a85690b2616b44e789f5110221f43ea8855252e27bc08789dd026637e424589f90ca2071428d413387ae0f6c3fd898903fa082c06b852f11f21df43068caa821f128c035cc99009700244ba4049844204b43cf800307ae0f641ed80490fa61f5443588810cee16b424685690a2a0544237846d0e6e4d3c2af888d125e080c3c2893927e214bc23593e112790126096800307ae0f6c821804906fa19f45f8404984421e7c27483cd07ae0f6c02585150ad216b4440887d1162012443893a7030224ac469815703de07d40af81590b26260c4be89850a5e1c84950854f0dce223c20d806b0e221c4c2fc84cb0d6e4f92025c12b02a205f40ae892a809308843cf83cd07b62074025806b009205743778bbf27720d9c0be8711046a04442ee82890bfa0134095802d233a14543e585690fee042444585ad187608a443e865727e101263cf804b00d621bc27483db1256054428a85690b2625f44c28049022600b409b87cb10be132c9f08405143d01ae34d86b50e210126110879f0b5a21f443883d707b20f6c0be804902ae07bc4c192a10a5e105c3c6897f00de122c06b88de8097207411083d707b6012c0be815d1256054477583ff1de1012e110879f09d20f341ed812b005a14542b485ad10fa2224025810f026e1f2c0848133038e068c0d0822911a601ac3da42298dde2efc19a871082670f341ec83db0e6e164c49788cf1256067c0998366809721c42b4802d09d20f641ed854f038e1cdc2c9892f08de24ac9f88713177e1f941b382fb0bf20444025828904b204dc3e787fe838f0f5c1ed89852772101420590e6825b13a41eb83db124627f411087a3045212542b485ad11021f5440e88b1025a15043fd898b06fa2efc9d393b9038e1a040be8833080a439a0e3c2290f4608841be93a727721a040be802d0bba219a096c3d907b604b40ce819b13ee1cdc4ce412d924608844fe87a3092a15a42d68881116220743ea800309d20f5c1ed81c7025a150428b87fb13160df45df93a72772183c3408699080a102c36190e71022229a0e3c2210f4615a42d6887f0fba22043ea822902fa071c1be898b0a1e0d5c19b83a913391256491822913fa088400183d707b61454095815112921d3444087d502fa0df4821898a84530f5c1ed815f02ba08a2001c0032402032a001c00313fa248c35989490a1a1e8c11083d707b60024065897907721c7445a868106fa262c3fd89f102be1d3443e849517ce031c06480cf11f6277c8b691de892b0ee44fb8495269e477c0ca88fb01921eea3a6c7a3044216b42c289d08e3b1e8c11083d707b20f6c442891b0cee27dc246934f0abe22340ca82030f0a277c64f852f02be27c2340c7a307ae0f6c3888bcf03ef1bbc114400389d207dc340850d000513361eb83db12b61fec4b5446f87ae0f6c37686ef1515000e35980230b9a1334237800901960d341608003105e179e1cf83a103f224da266c79f07ae0f641ed858708da23f44a38737269e157c110892f032a080c10287850e361e1c1da848b0a5e24e449e815f0dda13340048928899b19642f3446f8f3e008c2e683d907b600241608003075e1dbc41788fd0c6e1cdc11089410b5a1c84428400387b20f6c237871b0e421c742af89f5128224747b0812d2166431c869800309991a060fb86b30a1a4dfc3a6812b0f3e0f5c1ec86810b5216b4065848d0446088446a9329121629e2340d37f0f3e21fc45480cb0d0206a43fc863b0fde1d441d59303133107de28681f702a2215c9bf80230b9a3b842b78009019625b434081a9132e0ac41608eb890af4dfc3cf86b3004617341d5800901960b0434081a9132e2424390856f04423aec2d682d710a32e0443f474d8ade160c4e441f78a2207da237d36f26ae088447e41f78f3e0f5c1ec83db03ee3b7476d8c311dbe3b842c3846d11fa4d3c2af8221032a080c10287850e361e1c297848b127a11bc49c41f78f3e1acc42881f7075e23f44a082210e4216b443f88a90e9a0b8c763485187b20f6c9a7855f03f21dec422c3c9019520be1d783ab125d20b693880ca90331cc43b4481387ae0f64407c4b5097e202e06b848a8ff31d343f7c7230e42265a3e2c7370b351e760a58e45091a12a41d889cc8ee7105c8f7461f84121e5a129c0390bda1104129861e8e4f17b496847258bd21a641998819115a303236bc6f906e119e61b0833310261fe423a461b83520e7a309c03909e2))) (q (ReplayFast.packedGroup 6 0x68204ac00300d6265404a89e9025e20b41ed83d90e6e166ca2b8840825f000c0168009019625a4994815711dd0256001806b132a00b43cd873f07b60f6439b89e30aee1c8409783d70b3202540fb887d10e21dcc4e98d25019625a41dc888f0ca21954245847113c90256001891680d707d4001806b012a24ec065891703da16620e3c3d90d1a45020a5c5830872110c428848e812b052c0e385d10b7e000c0fa86e5071200b4013801d004617341e685c707ae0f641ed86b90b1207a41a48009058a09cc04a80cb000607d42cc85a103db06843bd9260812b44fc8a7910f225241d47f98fab0d3a04541f083e30bfe188404a41e987ae0f6c3fd80030a71052e0a5806b005a071c001893b0d7211843cd872303da0eac5f5875103d20e4a0f6c06b00120ac4494414b83da4dfc0e385d10b7e000c0fa86e5071200b401185cd138a27240a586b900120b144b282b11fe507b61ec83db000607d42cc8c170ef6498406541c783ea01ac4a4802d000627a40e389f710da27c42cc8d96838f07d4035894900060f5c1ec83db1b2a305a035c06b075a00b43cd87230336087453089b10c6e02ac0f6406b83ea06e40018229063e0ed40168023002a0f5c1ec83db13d2071c4e889f70e521e8c0fb886d197221f44f8865110e2322c4ef9337046a122c03580bd03fa07b43428844863f0c7c2c7858b13d10c7e4e8858d138908a60fa800307ae0f6c0e541ed800607d40dc85a1005a0f646ba88bf043a27441d68bea833f0f641ed90f5227213cc77a412f805a000c1eb83db025d058e4798157001225b20acc6ef08dd055e2548223145202cc44187c7246d052e2b589808267130c621412f8dda1bbc4f0406b805a000c1eb83d907b604bc035813313ca27cc43689ed097e4cda099c12f00d6349487481330e52349487483b5005a0f5c1ec856d094e16a4442814b1122194425f848282971bb437784cd0f7e055a099c00307ae0f644f1896d11e615f425385a901920c7c6ae86550446052c4418caf0f8e112c22d80ed080a438a097d0e90006119c25d80090266194c249812f13c625b4479857d063e088c665814b195e02ac43b413393e625c424883e8825f15b424881ec80d743a41da802d0006274c4ed89d7138621b4253856b0e5205642d486ef110a224432a800912cd012e00183d707b608d43c68fa6805b000c1eb83d907b6279c0cf89cf0afa00b419189f921d21284253943310fa21fc454804b1336058c44d812e80970c8c00183d907b61cdc02585990265012e1ed83d90e6e27d44e7832313f2129c00189e70afa50cc43e8855009607bc03589dc83df056c11a4163939e0c8c4fc84a70006279c2be943310fa1284874802d033e0f5c1ec83db075604be4fe8a1b13ea1ca40b1888e805b012c4e7800313ce0f5c19a859b13ea04bc63f802d13b904be4a3833513ea067411481ef0006279c4e7857d13f243a42538e45025e09644904335928e273c1ec83db0e6e266c19190e903650c8e0259329137908a64a380b5139d07be4a3821d0096000c4f389cf0afa0f5c1ed89fd0b421074099887d18fe21c44ee877313ea072e6ca81a0809723e44e784a90006279c2be82230b56220c3e380b3246e012a0d0c3d907b6159c611855e833f0ee402541638dce3e9a099c0030ba216fc37289cf13f2000c4f383db13fa4e242c48639021b453488684f122a900b61ec8573082e0f7487a4003805a000c47c800912ea03241918921139e126c03780b30ba901360ad94528007032c98c8002805b0c8c19a800303de1cfc27483d707b20f6c2a087fb06ce106c24681330cee21f442a81a1005a510c2358677110222c440e87a307ae0f6c1be86ef27722efc388860f080a102c34c86c321ce229c42f93fa805b123433b88811162207444482210f520f5c1ed87fb0f461cfc274849502ba0df440f846d0466013401684b7177e4ee41be83d707b61fec2d283cd1a4a37e432f81cb02c6031c10887970dce1f94388810d0d32177436188a702121ed40cf8228892b01bc46f41a180060cd41eb83db0a821fec1b3841b026612343d193a30342237c25b8df912fa031c05992dc834307bc24693a3130a19dc43e885507b2510c0d0446b930a06864bf897d193200242664133800607bc1eb83db0a821fec1b3841b026623540d0890708de11ac480446f8c2e0dec571446b800607bc1eb83db0a821fec1b3841b0266007400a80850b8e12dc69294768267247424687a3004e0074011801507b2510c48a89110ada04ca20dc3670b7e17341eb8f0510350d9e1eb83db0a821fec00183d908d64cdc1b387a303de009c00e8023002a106c33b85a9123a15b4488441b8f4607bc1eb83d907b6220443e87d5185a01a420d891d120e068448f8915076e184432991432266152c447441b83de0f649d38985130e25fc20d897c83970f5c1ec83db0f0a1e1c0e5446d844235e2235c003097e056c409441b894e19dc43e885527aa105c952850d226607cca14913686cf125c25589da866b4a5c191c25900050bee2cb851484b331f4065423587ae0f6440541f78f46246a0faccff019507be2c8884c838f0f5c1ed86ed03ed068e375824a834317442df85cd0b8e0f5c1ed86ed0dde24643fd8906832f03549e3400380064f7c065417d8caa331a096c0832481043e32c949c8093) (q (ReplayFast.packedGroup 6 0x144499e43b1925a02bc4704241848208e411d8d4f07610ee693383b8879b23fc91c894c877308f411b8bed06a60d5436d92fe87630ee412083b1079a12ea1dcc3b9048208e411d93ef06161dfc0fe8c9d0792253a1ebd00107163ed21e6c239047647121dcc241047208ec8e282410762292c1e683b911ea127c4ec43cd846e08e462043b984820ec4258849d11d50ede4df83ab13190ec6070866b23e90cbea538f5284a308dc11d8251056a0cb671082cb1e2d0ad616382dd1c75094611b823b26f1090612089608487149c1fb4241846e08e412082a512950906121890304a225641dc83b112ba23441bc823d046e08e411d8f3d20de3f041208f9084a308f411c837106de1df49ae4243847a08e4121923912b1090e5f682b3124e0ec44ae8c7d12ee1c8c4b9822d260225bc3d083b9076e08dc2e085cf0472191c31d874f1176209c64282431e220d847a14243877225cc116930112de1e841db83b112ba31f44bb87230c761d3c45d88270b82173c32382b304a2090a159c23d046e05141a942518762257411c8927190a4bb41b082c71f19090e11d8fc5058e4052120c2b505660cbc1968243048209421dcc3b112ba0eac1d4897724e2249a1dbc6b3047a08dc1aa43b5829a0d621d8c23d0476179a1d6c23d047648fa1c9c00301ae0efc0ba870306e630a44da809902090d9e3c2877d28f60e8a19ad46f1a9d0c8e3d18d60863f000c04182948637148464d427d806e17a48f8425987460e7c31888bc846b1c5438b879684531a0c342869e83ef326c0facb7f255d07be37a860a83db07b48cd904b087240ca0f6d04720aa110481741e99a7a493a0e5c21d0b0a12a40588b7a83930c6c13e41c78ace158439785a0833f05d4381927e833b3944816845b209d06560ca8de3080a42d20cac3ff07fa37b20b1c4052109052e113939682671eb4932410d8cb25262065cc691bb502f61ff840b212d02563d6871880d73014016404b9faa14ea016c7a718dd009e3c387688047102c7f0401d97421c6200ac6f906e900263cf85ac8007032c9d881f5004600b400e80150006002403583d907b6264439b89c88007008c2bf85450ba216fc00186e507ae16643bc40238012000c4e2401d8d7200564e88009802a002424683b115bd005604a857d002a0254035802d000617442df83d907b6007437280270b32168439b899d0d72071c89d90f9244e13cc0ed8ef6803b025400a801d004e0f641ed804b21e643e427a8ee900463a0485683d905c240b2025c3d907b6012c89d84fd1de6008c749904905c24312025c3d909e213cc77b80231d32414417090cc804f0f641ed90f5227213c489f401d802a02541ec801d033e0d447b390c705b6412a00ec01507b21d8c00e90f7215a0f64171902c8047076ca2b401d87ba025200ac0950afa0254011802707ba0f6c1ec873700d631e4497821d0a020654397802d0f4616a443f884f0fba0f6c1ec8737125e007400a93af28ae02d471e846505ae0722013c3db0046000c1eb81ca8047002401383d718fe000c02585990b7e008c2e6801507b2193405f88be809700246fc82051a4a008c2e6804b0582481a025c00907ae31fc692806b005a238c0ab895e804f009c04a806b005a000c3d185a9110221bc025899313ae02f42cd85990e624c5411281a9077a008c2e6801505820514a3481dd12fe02fc377813301aa212c4ea40bd805a1e8c04a80030ba216fc12c86e513be1ae4390814b221d012e20b800901964ca40b1802c804f000c2a14009812a01ac016800307ae0f641ed802713321cdc4f9857321d2012c8bc87fb130e0edc37780bd091a16a443e80090a96223c32888128013025401383db07b201ac4cc8737000627cc2b983dd001243d44168598817b0f5c1ec83db266e276c24892ca8097009c1ed83d900d6266439b89f307ae012c4f680bd266e276c248912e817b009c1ed809507b201ac4cc873713e615cc00183dd220a43cc2cc841713b607bc25f404b804e43a4004809507b60f6403589990e6e27cc2b9802d017a012c24685a9110221a427f404b805a0254013806b13320f6c1ec873713e615cc00480bd0006012c88290f321f644242cc8763087a441a025c02d012a009c035899907b60f6439b89f30ae6002405e80030ba216fc025882d0dc902f637683db07b21cdc4f986b913f61cc4a348987026621ac43e88cb0196085c8f2404b87b20f6c89d84392289002601383db07b201ac4cc873713e6250c0ce80950ae600b40018023002a1e8c91a859b10fa21540048971291a276c02580bd11ee04340588e8509e61e72097d16f1ccd04361ec83db227244142228ea0804f025403585bf0b9a04bc0fb810d004e21344cb857303d9009e2b481f7025e02541ed822914f607a4095802d0f4201ac0018027002a0f6c63c8501125e05540ca81f9040a129c72280ab0162238c0c780fe84531d7c0f4850103f221120fbc12f045207dc1ed83d90e6e07a2114c1f707b60f6439b80030b3107de04a85bf0b9a15f40f6c64907b24194431904a83d320b4001859a825f04bc08641a18f0a1da2097c319064a0024065931911b9043604a80030ba216fc1ec83db0dca4e240978737259a166431e83db021904be2e885bf00061b9401687a1012a01ac1ec899d0b061ae431c9141222a45540a585990e36) (ReplayFast.packedGroup 6 0x2463b98d210b4e2e4a047c7930f02169c67c86ba8017002c60588af1a3e05fc1048bef0f261e042d380050fde24fc09c8d2f1a3a014c69086871795014e430817e8017014c0b080310015014e048808f086d002e1048bef09be348c089817f027234741fc805319d60014143823307aa1ed400587ed0ffe105c23a8c5706c20d3466d417f82fe08245f7820f0f021694100878f0f6e168c287819308491ede405812b0f6e2ebc0b08c0a82ff05fc5e68bdd05b62f523dbc2090f6e2fba0bfc17f0f021e3c38c8811172d204e34c8361178e463c5e448118b4608245f7850f2449168e1048bef0b4a168c40988110a75204e10785a50402064c29d4811828a166a0bfc17f1017080410781931749086610c91ac8ff32e1c23747ef841214345f747e58bbe2eca3ebc89510be2e9a21bcd1f086e325a3e9c6110c2a2a723e0c5df006e0f923cdd19f006e2a123c4c7270bda4b4c523420984121e6a1e7c953156508263e08569040208241e7878903c10f3e2b4820104122a1c1e747c18ad208248cb879a8adf2c142b78afe8f77005c043479b8f761e6c2b48a7c879f0f3c2d1856a8f1315a43c4878102a21da436a921c8ad71f042bf856b17511f065cf856f17311efe5678a7e8f770f3c2d187a18ae22b342b78ac68ae315c42c38ba88f370f3c2d1845d88ba16046ac445d958e15ac56144218b9616f432443cf88ba0f3c2d38421087611045c8445d99f21172210c3cf0b4e347c2268a44879f1e4c3c0868f0f36169c2d183cf085e347c3cd85a70b460f3c217800508b2304c25b80f908411e6e2208449087615a43c987810d1200142d38c0b1a4212dc07c8be10f42315c0bf8209151216942d3938b07e61e6a3d0ccbd01f22f841638c9726ee45743cdc4051a390f3e1e787738f261e0434743cf8ee6189c2e183cf171e1e6c69a479d801a30523cdc7730c4e0f3c00283fd1a3d0f3e22483cf000a170c22085a50b4e0fc425b8d1d01f229523bcc6970d32348c5d18cda8ee71e042dd85cf0b960eca22ec5a30b4e47543b98d2f08ba302a3b9c45708b230823b7c4e50d461cac3b447518ab2296a2a4c54904ba2f44123824907d2146c30f436786ce26e41b9877b26b91d3e36c86c908dd1d366b486f109991ccea26808a8997044c27984ca8e5302bc9b4471d88ba40da389c3f718590f3611e8239079903ae11180ea8e231f7494446ef80c63132376c5830fc5077e2f381de8dd7029c31982c08d8f06a454446c3844a48a40ee46b981be00a235bd38b01fd1ad6112820303ba02dc05c8164826b1a8c97e920c800f231c2438fda8003000400381348d3b01040e6469b8e5e1d9a346caa914a249ac55f46818f021dfc1278bdf042a457c0b4816518ba09ca0e6c099039919f600983bd0b5211c407b80f1067a0d4c1d18789022d1806300922e8007000ca2c4673800651fa32bc00328f119460018f948c9f000c36346218006351230fc00326a103be00180ee8c1f000c96b460d80061cca1d9c003076506be00181ae8c07000c60445ff80064a522fcc00323f117a600193228bcf000c98f45d78006497a2eac00324d1174e00192848277000c09d45d180064b0a2e6c0031abd0a5600182948b8f000c77e45bf80062b122d6c003152116ae0018d528b53000c510458f80064c9a2c5c00310a50f7e00183de8603000c180458980062fea2bbc00317ed066600181988ae7000c9ed454f80064f722a6c0032781152e00192e4827f000c09f45478006470228dc00323f514060018cdc89ff000c99d44d98006496a266c0032475130e00191b88943000c8ca449d8006477224dc0032369125e00191d2849b000c1264495800646020b2c00302c9124e001864e88e3000c8bd4029800600a2237c0030bad107e20f8b3088db11b416392e888db3c741658e2888631a4421891770f8111ae11e82392471068e45981a288c32f7c5ae8214885b081c30f441d843a151a129c4eb04a5106e33093c6882f178496243e982da34b21f1c66308590f8600182f3048249521ecc4970a990ee62e984d8876f377498b43b18d461f5a128c4ad19a9055e30188e48043408427590188027055c00983b7004209444cf91fd0922268a0abc3b900250086010866f048208dc2e085cf04760c643248d648043004c1db8021263226ca010c01302ae08f411d83b7247e00842e791fd265210cc50d898d0482267c4d183e913590ace06b918684a326cc253899e803738dc1678e1c8027055c1db92710566094400d82370472004c5ec42b3929e08dc11c821a84a30acc0abc3b102ae08f411d83b7247e090415882370042004c12882cf05aa263498c80bb1c39094667b82508763055c16482c707c1055e11e823b076e48fc0ab898d047a08ec1db923f0482008400983b9017623841d883171c6d055e11d823702ae0ea478b83d919ee0ad21ecc23b02ae0ea47d843b9a6320eda0abc157076e4c6449841578482008400980bb07b224c446b83b9128a055c49a43d9875209421dbc24107b20ac41db823b2736105c7e843d987c60f644c64417847608dc1db824105623c5c16f86371ac90f8e1f1823d04760e7c0d48cf687c709441dbc3e307b208f411d83af076e186c49843e387b226fa1f0c241046e08e411d8f291e2e0bd478443db8356164c94e43d9846e08f41aa83530772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x394a21802b05ee09dc15682a502e235a407e864d0b3a169c2f786f901290bde3d687310c861754100865d0bad09de3d682e105b62304326879f0b7217bc13782770e323f5470c8add15de1b9c57982f705f20f62015c6eb009e0394a219393000218a415f937501460b6c1709377019e00ac1528e2b1fb6043671283fd1c4500ae0e282e105b6004c8a8802b0c9a1ea427f843709b21c0430386ff04ee2b9c5798add021a2bba072c04f2726000431482bf26ea005c7cb80e50c961cc43d386490b72039c15285a304e50396027939300024ddc31482e1019e0b6c046802b0c91023659383191711013e0008629057e4dd4051809f2806004c23a804f011a071407287a90e62190c152843705470864237408d802e0ab41528171011a35a20b8c0130f0e039c2668345071d03960278dff000218a49bb82e1019e0b6c63d8e2b0e1e4d0c717408da80234dc03ac18902fd013e000862926ee0b8416d80cf1f520f1467f87af0c8e107c015c5ef1c561c3c7174001916e518c0b888b701360af445e85c328c6033c16d82e3278a1bac2e6808d01ca4e4c15d82a31b5a1a54006802b008209cc7578f5f06be05ec1c088250f9e1f0c03a804f00023d94279831b1ee11a5617182db1ed222dc1a180d304c60194030848b1eca1a5435ac4c701851a5607d822b1ede11a433ecb71167a0df45354343802600a413981ad0686096215dc09b057a004c01d80790b520aec12c408d916e026c694808c85770cf4014408d8d2a22dc04d82bd117a170c17182db18d6033c00982a31b5a023433e8de102f63abc9588041039e09643dc82bb0b4d19f633e80bb02ca06a490a87b90a9519f60068041231209ca046c8b701360af445e85c305c60b6c63581f903f607f412c84171d5e05ec6f08225011a003433e4695916e026c15e88bd0b8648041e1808d26ca07e400682a304b219f619b82728b9b4fac2e693b11f51173645b867d055905c606782e3278a11d49c98f9727d605c223ac9ff1bfe284a0b8c0cf2726019c7cb8cf502371ea434440cf90b60b6c16482e305c23c547a193771c3d019e113939322a23e5c00985cd077e033c4a881710efa1e1408d84b30b6a019c23a820501a2034c8b381dd0a962eda23ac3bf044e004c07f8695040605a40b6939108e91a5611380ff002605fc2b9854080cf0efc11380b9016e03e4079849500ce19662f3817e8237004c9c9915102e21df40e2868f1f2d043e08d8028819f4e4c56e93931f2e231c63f85cd22a2004c5778659019e1a5457987fb0d6a150c284810f06b91ad60b483bf044e46843fd853316ca049c0d588c50f7205fc0cc854b1039043e8a887a32896088456e8aef021e2bcc608854282e33e5c0b892af12a212cca2582210f462b74577810f15e5173611380131166051435a92150ae6173405580f10b6e05fa0b8c3bf06ea082c0b8882b083200ec32b486190b60a2c14c8f5090b73cf416382df05ba3f0484193771cbd215e3a2874b20510aee1a182bb005121567518e8d20b1214e7988e5305ce407a426c1ff04220412422c11f02ed0f56a028a7287a30f441ea903c848b09144d4446da56602ac2368f3105a23ed2420c60d0ac91f2e08981bf00621f5c3e58136907b06c4419c1ad0051151e2a3938a887f3934817843f205920be40d91731fed20b6124864c903f472c6fa904f087240da09cc22701aa04e407f481d83fa4b1a408c3bf02d205fa039c22100e64e72405c3c102d6089409d884b032602042f347ef827a05241f047d1845603540bf4367866e0d9a3e0c2b703624bc48c647b980c201740bf45578aae1b423dbc69709951ed61cb817e8f4300fc9eb479b95ea5244463447588ea07723a0c7410f363bfc27b8eea8f3713ac2768eee8e8328e478046bb81fa03d40b4925102fe15dc35d87410ae6028c0db4797814605fa3c9c0fb09391bbe3c6860505660fd2002c0050ddd18060028600845300141144235800a08d23c7c0052639038e00280e28f030014a43455d800a15723bcc0051c591dce0028fac8e8300149e74657800a195a386c005273d134600284d08d83001442d4185800a061235dc00527011a9e00292908277001409d4231800a08c234fc0050d4d1a1e002869e8b6b001491845a7800a36f22d2c0052501168e00292a28a8f001461a44ff800a325226fc0052609131e0029386893b00142a34121800a048223ac00509fd10de0029306884b00149084417800a46921fcc005117108660029216842b0014651420f800a1272104c005237d045e0028116840300143cb417f800a08520b0cc450e1a373209cc005017202dc0b282250782035410a8e2d0bce097c5264091800a1a9c3a0408f8f521b5401687850dea175c3b34053800a1bbc1fa400b95b21e82002c1390b4e16940bf8cf1001608245f787810f1e131c00280370b6a0ff4029808f181e34d4048853b247a05e438c84df1a7613cc0898a850fc9024600580050b6a014c2d385a502fe33c41fe8c0f011e34d422285df0272131c01b806904122fbc274850d0a0a1f046a38d3b106a20f441c86970226217c3e8889917921e6c265919d04321b02005c09100a6302c09c8c37001634cc1048bef184e1414691816111561f3c6338d0082c3024409c820917de014c61384e9000a002c6998779179233aa09cc7b902fd) (ReplayFast.packedGroup 6 0x3d343f2927709950a36017832d1a0a506471085ef1eaa3d146d0943d282e3aa47a68dcb0a3a467a0e6c86d005f0b7c16d802f05ba39ec86e81cd05b600bc16f90dd058e3f4416e8e7b013621cc868868b22c1073685b84070816434407c8dee80c301043c981cd0f7100d604d841703aa018424e402f805e00042348035051917362f79492851b4d3492684b6809301248614035802600041e0870b0c5200bc23480350c260c0c16d809b1a560a342e690b50bc242e40ca90ab22ba1824872831b0182105c6f581b91db213d49d646138bde07ac32645cd8e16000418182db006a026c2348d2b051a00bc1e08013032a17ac8ae86090b9a08a432845eba17e102c6f245cd832a17b40608d39037201042f5840b21be3b8c2e690be8bd706542f68d911be237942e6c4fd178a0c6c0898dea88d31c2c01a8001005e0b6c234924d0ef111a601780010cc21a3c385803528760b6c1e080130606223477c809b002600ec02c8d390052030c07b81ad0bd2195c8b284c70d02211201ac035000200bc9a6924d096e11a201ac02f05ba0b6c0008e79006a11a48ae84748547216c73c403585b60b7473c828f000200bc330870b0c520f0400980350e7e1ea443a81eb1cfa0a8c13084d90d3e39d43098e6c854700bc32187a90002198416e82db0782004c2e68d85080a39bc64d860918364c3426c41eb8c861ea41148757054500d616d82dd1cf239b4435800105b60b7438586291cda07ac12f82610bc20a3c1fe8e6f287a505c64d8e171cea145c01a864d0fda17bc42f87b71cf907ae16e82db0b9a21aa017c70b0c5200040f580d510121af4385943b000207ac06a862905b60f0445780f90c9603ec324828d0e7e16e42f787c304be1e4c45a90b51bc642e476c802f080a42ac64d8521216213d42f548b9a1ca1ed245ac73f05b60a3401c8195116a102c86f90bf1dc613f42f58c9b0a42435245ac195007236446f88de509fa17ac64d85211bd51f0e3e1820323620da490648af8d7a1c2c00081eb05b622bc3258ef9013650ec1e0801301ee16a4238878f023e4832457c30501360f040098ef9007603dc02c8fed0bf205943c748ad81aa03dc02c8fed243217e40d688108d7b00040f580d50e1618a440482db05ba39e400081eb01aa22b413085e105ba0b6c0098e5f1cda00e4325873f0842194473e870f10920ff43f88e6f11321af4362869709fa39d46418e16915b0b7416d85cd1b0a229e2058e6c8b9b0b6c16e85cc9013202418847c3813600041e084c702fe030c1cb804106b50a36147828d1bd907ae38582db0002229c0f5934d09721de63e18ef8841f175410741eb914e1c2ca1d809b00020c0c16d81eb0026356c12f8779097e3be23bcc03b163a4d940b28778914f0b7416d8e7905ba0b6c73682dd05b6101c25f8e728e170b1c16d800124f61c2c8e28fdb1f9231cc1fe8fc68e17000445382db058e3f1c000927b09721c2c2038c72915751cc32448a7a8e6202494c48a589fe1932451cb6706322c6a44dc2bb1e892256212808491230a9c580488f85920b8c791488d8b72170c2e280031e09222e71484071c45222629483f2865b0cb416482e11c3522166bd840b1c4521de7a882e11c5521ce85b840b1a5637ba438c3fd218121ae2058d8488d30b6c16e8e7908d239ca42dc85b1ce521862ce8d0688d30b6c16e885a83d7030498181ea87b31674139406784de181c27f859c800311a40008f4508d2000403382bb9b46102c7a8406780ce1bac00084691e920f649c9886110d6518c45e80f90566170c7a58d0705763d1a435c06708d234149ba80a3013e000462883d91ea221ac152887101fa05fc7a2886387fa218c7a34871800211a4436cf4b080e3d12435c46900020a0c433cf4707fa3d12234c06710ce000416f846926ee3bb2433c00105ba11a47368d85081639e2234c2df07b24e4c03386eb00022184433937728c622f407c90cb0566170c8688d0721820aee23482bb15dd21a6115810490cf0b7c00082dd1cf600041ec806726ea027c73c85cd054a028c603885b1ce603f40bf8e6d07fa39bc431c60921c9216e2038e6c8b9b0a0c23ace6f07fa39b21ecc475055a019c3e180010b9a314403383d91a09173603385cd0f8700ec69c46958076016407245cd8002019c16f82dd180e39ec1ecd375013e028c1c0cd37068706240c8817e84ef1c3c73e40e5917a026c2e183430579019e03382ad01ca000478b82cb1c4209dc07c82f99e960ad67a284071ea109de03382ad01ca000478b82cb1c4200ec628806704ee0a92072c001058e0ad40338fcf055a0a9402c8fc701ca03e4203870a81cb0b1c15a803b19260392033c00100ce3c5c00082cb1c4211d47a88f45080e102c6a6406780020b1c15a84751f9e3f1c203840b1f9603e46dd400180ce0be416482db00020b8470d8f21055a03e478e84071e31019e03382f927263e5c17082c905b6000470d8f21070203e46ce840b1e310e063d680131eae000c34785c50b96033e3a78a6e80cf0b2416d80011e420be49c9915105b60b2417180011e46033c14c870f00ce3c9454b8cf50ec62bb42c28f1e868b086413942f988ea0b2416d800118960b8470d82ad054a00ec13bc05901cb02140c8804f831200ae11880be8003004c375800126ee4dd4a018629002e028c15f804f2726)) (q (ReplayFast.packedGroup 6 0x22ec05f48dd89a62d6245dc68b078203ec1ef80c30bd2150209cc001002609240868c5d048e04e4435d299017d17ae2f58ded11c637a22f5c5eb217e100c86745eb91c6237209cc001002609240868c5d048e2a3c05f80010542352411381390969105e20b8013000209240868311061a081478582470c3e0cf431488ba882f17ac000841705420984435927d24f6136c0ca82c905c24cba435c0010bd6098400982490c52238443548e3880210346f248e18f5a1d3c45cc5d50e3121ae009800104920984181867304be21ac2f588b9021a0f043148f050d0a480c31480130c9a09349868c9b091612da0c6c187031a05fa45cc2610542105c0098249021a0f0406a9473020620c495c867322ba1a1432686a7011e15022f5c0130002092408682470bd622e2447c3c3111e51c22f5c0130002073415088df253249ec7ed8f58832b06542f590aa91bf00041248c5491bb101485e486da30e3f6c616470b9dae39a220bc24700261c2c62e886d082e02fa436cc5d04c2097c43685ab253230f23f4c3c3078a07f43f448db8026035418880e70a360314007803f25b234c45c348d7859a3f3a18bc31711ad2366009889b0622464c0e6408d811a501246bca2f075628fa46ac7810ee6193218bc317162a0eac59448d39a623452468c5ab277e0af2467cfcf059a437241ac835119e0c5c59983af1549233e50883af149d232e6f782cd1b7523267e382cd216d1ce61d28739005d23166f782e51b091fe63fc88448ef31de43c2802c864b28c41928b6684b3026c12c82bc90cf09dc1658866823348fc08c882c9187026405d48c19ef20b2c71948bba41a193245cc3110c3e0814186888f1e160cf490641cd8cd2073245acdbb05963612457ca6f27d522ae5a3837d14ed22965aa83ab1719226e009820503fa174c0ee488f8be24f9a445c661049e2f7c009864110ea1ea4309835709be11bc303826909fe1b022e3c0130f52171c3444171a6ea18a415f8017014619340b8864126ea0afc00b80a309fe508c303827290d71f0443585aa910b3e8c3878e4690ef0b6c18b8b29075e2a7a436c86d0b5521ce17182e11d4d202640482e305c239aa13bc2771cf11f5e3eb82c905c238e2436c70910d706b403048679f9e1c3c7e948638d0a093c5ef801304e6170c2ce82190c26495c1ab47939f521a143418845049e2f7c00982730b86181c2ce86130e321dcc63d91970f263784516837d062e2c4242dc24f17be137c1b5878108dd21165188317163520d61928319140e0ebc51548099cbe0b9484147f9a76a1bac3f2cd4105ca352a3ebce5f05963f023e1c59f0b42183491947b78e0605d4118854c8f2741dc83d844120fd1e3e04683d4865f2c541d48a9e811b023418c832e8ef31b543d387668e17039c086451d8be222aa197c37d16210aee0d6817e821b0714378851a80c30ae4017c01304921fe2000c02f021a0004197809b00c214741718f451a560aea28ec02f021a0004197809b00c234ac876450184e2179c24a817e82730f0406a825f093a0974182809b0026030c09c85e70bd205fc0f08c9b108a122c9e69202856b00642fc406180020184017850105c60ad2280cf75080e3d7a030c001005e3d2c1718f6e800304340008061269a105c8d484b70a01105e926841680c30434000851d00c200ec07c8d2b1a72025c62e927d06ed1a4e10281fd03c1018628e8001005e0184349870b24f612da385c10d0a3a00043308013078218a43098c5d017e1af6020835c8d27457462d40618a3a12fc086800106ee147401783c101aa51cc94c80fb00c21924a1d85b90bde316c45c835a8d03149c100451d821a0004280851d0cc23174694929301ee0b1a28ec501021a00041bb8c5d1a52317401d85f9078203dc94c943b0f1e06b408f920d0c95140601793f90a0236942068f5c8a03101c2048daa899707640e9817e864333d419082da865f00bc447832e88d313fc8dd8598882f0354a39880880c303ec030432d81aa0f0405c81a927b2131c28087b90926059442242dd96f20ebc55b4035813600d495842db94160ebc51f42c78cc2317401d85f9078250ec3c781ad023e4e0c1d141cd8f1a1dfc07381c50c4651ac3278718821b00bc16382db10ee00040e682dd22ba043216ec02f058e0b6c43b8001039a4574170886685b700bc43b82dd1c460b6c2058d7a85b700bc682832d058e0b7471180130002073406a8877078203f41fe8e250506491429482db02fd0be608b84c285bf0f2c01642dd805e341400081cd01aa0b7c43b82e105ba226a16fc37706210b7601782e11a0a0b1c7a281cd01fa000406a832d0782004c1fe88631e8e05fc14182db814616a438442c7805e21dc445802f10ee0b84436428d80b63f6c87541cd839a0b840178e2b110a0a3401781cd05c238ac682832d0c5200041e08e2307fa389402d924508fa50f429382c7269a3c2c8d588a509710b1e00984bf0c260d72146c02f039a0b844458e2a839b00bc44d802f1ea23d141fe8f4700b600040e6934d07e6145c017828d065a3414a0c8f491ea2388431485df287a14847548f4d022613cc5d9883510be1f5c3db8f4f0b9a3d52146c02f05f107360178f5110ce00bc7a881cd00ca182464d8517113600bc7a2802f1a0a0cb43148013051a11bc34994191e923884a1e94171d52) (q (ReplayFast.packedGroup 6 0x402782a1118217f43eb810d048e092413a80132726020c03c82a3091a03f407a81710bbe0ff4072847d0fbe05fc2c781af0822198c33784b307e6341c2ce86ff0a42023c7f787730d1a150c274851506961a6416580b5079e3f3234cce7d1cba09dc34c87f48cc7198c3dbc3cb0f2700b4325432f980e0b2c64942a380920b3411482a2863311c42a780a8854704e40b882a3080e0b2c7e542298092000402782cd0fae0a84086824700260b241708c011c860c641bb8fa90f261a1471e83fd1c7e016ca1e87330322180c43b808f18f61c3c72382290eae180426c431980920b2416682e11c863004000804f0fae043412480132726020c03c87b701fa03d471e83fd1c7e1f7c0bf858f0b520cbc18c88630966341c2ce808f1fde2212431cabd07522d4a3efc52921ca0fcc2e188ba8f6f012416482cd05c2390c3c9ce41080e38f2166c001009e0434a0186eb26ea18a400b80a3013e0afc01782cd1a6e1e4c03ad40100e91e4e08693df1f5219745c38001009e0a8412480130bfe461c3be88e50c151e3e11281dc859b013c04180010542043431482bf095e4dd4051802f013e007c00b94030492315432e82cd000204349ba80a30c520afc017824918aa004c44642cd81fa05fc32681770dfe13fa027c0490f1e012408682cd009e13023c7c8a70e9b0b8c170886a898322d409c840b02e10b3602482c905c20b34192cd7f1c7a102c72142cd821a013e000804f11bd05c673682cb1f8d04e673c82cb1f9d039673782cb1f91013e1248171055501260868001048e004c07283250272130402481f90406081446180990bce131c02d82bd059901261928139021a000412384c10e9a3ea405d8049084a013c04240bb8f061e5434440498982064400083250272091c26080e51a6e2c7405d805b03b20124166c8cf11921e3c1fe82cd218101262608139163a016c0868001048e1d3469b83251f52171c15080e528c60af412c93eb095e0d3463d8793009241dc38790b88f27420486e90d921be1d14455404987fa01223a6d20127be507a260c139064a039400082471a72118209cc32501ca0434000813901f21edc5f188cf080e232209cc32501ca043400082470272026423087df0579118646588c90982102c46b413981ca04e407980fb032a1d34431817e864b0394055810d0002091c9bb8325118a1e4c15080c1017e211404c80971a6e05141128301102206240bf8461070e024c6498cd919ce0f741ab82f506c2143458948e587e606444254793864a03940008247032a02fc3a687930462218e872860905551e4e0008247064a039408688c51df202fc00b8c3d01823ea434286830492004c0fd81d50f26023c15588630b3a216c7e14793864a039408688c51df2030411281d50002091c05f8099002e06547cf88e30a8250743c982aa91c7076447148c5a4020302192c0e50002091c1248013064a03e407980fb032a1d34462817f0462030c2f380650555238e2a08f030a85231687285290b86137445dc4b30c911d361c38bdb0816343a192c0e5000209240098139106a0c943a6888d1e0a341c436c62728850c960728835027201e4000824928aa0c940e28835056651146834835a15e456486783fd21791e3e7e78fc707fa3f22331c78f1fc504e677c80e5821a00041238249002603941bb8fa90272171c43b83170e860ecc3bd8d39270904e6000866301ca04341bb8fa90156091c9bb86830d0a030405f8c3d0132025c09c8d37028a08941808811106a0c5c3b1835701261b0241ac739262a1672331c0e5021a0ddc7d4868b01ca0434000824900264ddc1bb8fa90e9a0714347877b0f5221dc9c2831681cb03946b586628fbf06a406146638cc60b8c164810d000204e43db8ff517c6101c7ee47b780f2004c04d88bd057a18c42d488d08cc703946b586628eab124c26e4663821a4ddc9c982c90002092400986630e9a32d44468f050c4e510c55d8d0707fd1bbe00985a90749198e086937705920004124813928b62e0c2e186270566341c5c983ff9fbe3faa192c6ef005a46f4a3582b31a0d04e615580e585c60434000824704920a8409c832506ee3ea43458475284a4f2c64d80651ce21c0c2d680e50d121dec31a43258272000415082e3021a091c00983ff049e2f7c07d832508eb4c6c6b88dfd07fa38121ffc001054204346168249284a326c7ed806523421c0c2d6866325aa0ce42d54139849e2f7c00082a105920434123824900264ddc09c8f9f06ee3ea40119425193618247ed80650f6e468432f81fd10b61a144364377a40233fc6ff8834827304349bb800105420b24124801306ee04e42598fdb0047369c1ff80231b7d0ffe1fe83ff1b85105e326872b08dd04e63a6888d038a3c14313813886ef00041278bdf05420434123801306ee2e0c2e18627027203cc07d84b509160c96a128c9b00ca1eda09cc86d185a0acc26d410d80020924009810d082e04e49a694530eaa0c92227c4751cf10c9600081391176004c124810d28a61fa4188830d013e4d3420b84b9064a1f7c22748bb802609240869453048e30f430f4139882e04e400082a11176229e46284c105ca229c73c48bb8002105c09c82e305c20a84435cea51b1e102c744413984be0004150841700260924086824718ba04e49f588bb18ba21aa45dc0130606) (ReplayFast.packedGroup 6 0x3ca472582eb204d241e3d68c9d054a232c38a87810c2524160008d8a92071ea40ad868e8bff1ea432185fe92033f6c40d48ff800232349bd8c02887310fc22884391ca123f611b824707bd0b667d782d9202923ee5348b6927c22d8a09cc13909b123e61398f07068923de7ed8fe491eb29a41b3c3671691239e07b88e691e7149c24148f186424ad2477c6250e7923b60378a1c88c31a1c23048eb83fe08340c948e981460b0a473c0f1022e11c2472c09d0915237e0c388ac91b705241ef48d98f0219223a6c7030b1508261de820104121d32432c86527f50aee0b282ba862f03c407b803b0ae602dc18b48d78f521bec10045e9816e4e6c2f448c1877a01fc041868f01fa03d42598541273623042d480a902fe33cc03a91ba91a33b4484f8e6521321f2c85048cf88723a521d9c7ad0db21b2436a86630765191e3c086469197497438c86f904e5232609084e6918b02dc2f448c3a8121452460c5a9092605fa45dc73b22fd22d63c0873c915b08c406140e7802e039a121c2430f011bee30083f70df61362453d4252342326a451c69f2415223e0ff821101fd223600283f691171ee413548858432169a43bc0fb01e605fa439c32104010c361e0830d231a01743f7487180ba09c215ac01705691f963f28d8908163342435c00507e5219e700817e908b1be401648098f4e168a3fcc2f304820f0410083110642181c13847f58e0615023f7c21904e11f9673f8e87080a361a3efc51509a600a23ebc4f90e811ebe3a084fd21ad1e6e312874d8e6a11ba15ac00d05691c2e98686ff08dd072e0f881ca8e03012c2a1469991562e32317c49f16bd13061108a0088c31a7c28a444f808634e220fc53b0f4e3f521e7c12124150dde602820086cf0df459d432f993612fc61643258c020fd2190c7010dfa11ba18bc16502fd0c5630682f7835e1592172c2c30b960d22171c62f04010b8603f80c285071d3c312823484ef3c2c18641cd8c5211ba09cd30d0a81039e00f817680eb14ac2a0404981461c22000c283039a000402482e10d1602ec07393b51bfe27fc09c803f01ea03142dd82c12722028c03a40e785c20a0c0e680010092475c16680e726e609dc4ff42e18506012450993931f2d04e614181cd0002012409c8461059a229a09cc283039a000402481390e9a0b3645e85bb23ad0a0e009800100920b341708283039a229c009800100920b34170934d0506475c2dc80e70622136c0ca42cd8002012416683c1007e2ec49258bf3018a03541348d6d0fa216ec073918d01460b0c0d685f8859b0a0c0e680010092004c230819500ca45f464d8703114e010c04d854c85070004024801305060b34170c03f018a039c30f8311003249e2166c283269a0b8c0e6800100921d3423a91d70b72039c26d831085070f040e680490002004c14192650efa0b3401f8bb1249601645f9929304d235b43e880a30a990b3614181cd0cc200043a682cd00863d02141c00105060b849c98bb085c30a0c17181cd000201243a6847523ae45f47ed85bb06ce2fe493d428385c20b8c16483c1039a00040248d5b059a00fc9258bf3050603141348d6d0fa23a3c89085bb01ce02644568bf8859b0b8c0e6800100921d3423a91d704ee45f464d85bb14b22fe20e6c00100923e1c007916b245607349ba84c105920b8419241cd839a37fc0e68661078200040248f87001e00348b582cd032a3be434282e5269a0c3478583f50c021cc42ce42e58f3645f497d8c9a859b073433083c1000201247c3804522d648ac00982e10e160b3446c830d11b6464c78586290642207425782f711650b360e6800100923e1c02280110be248ac44582cd0be251cc32642cd86420b3444d862924f90b3600082a38be219320e6c00100923e1c007916b245607349ba8a131f2e20c4698822f26320eec07f8c29237a136c0ca82c900450736000804900260734151851d1ab50a8e67f888e84ef09dc46788c908c2101c07c8be284ef0b241718ff51fba101c2058be301f2371209cc2c905c64c2a086c1fd04161fbc0c940e58cca146c046c7430585013e0ff8211020d01260008247021a012402780e5276a2024375808d02721fe49ef83c5078637fc69b80850ef61dfc3d781f903fa0af402d841f26a6122c13b84bd22c233b209cc0e50002013c024808d021a091c9c9807902721a2c18a80fd01ea4ed415182e51a26437485b822910e10a8e6038229089d04e69da86eb0fca228a046c00100920394404810d0492004c04683771f52171c43b831703521d0c1d9877b0f5a4d4c4398c7a811b000409c808d01ca0c54086804f00924ed417082e3183e03f407a8079048e08a4747408da726043409c804f0106039402482e105c6307c00093b50542023474780fd01ea004c165817f00f2020c15083cb054614a43bd801c8597080c2d484d0854705fc468852921ca007c2e18177095e0afa114c3f31a0e14a48d9817e811b3f8c404808d02e325442a0413981ca0b8c02482e11d4a3a7c2038e8881cb000402782a100920434123824900260b343eb82290272230419783cf054605c41fe80e500b650f439993df032206247d4860308221a14165808f0796198e3c0864c8597000463d8867069a198c1658fbf06c2211405980b51411198e71d8e5d05ea0d8458843cf80920b34114832f0272)))) (q (q (ReplayFast.packedGroup 6 0x20f41a147cb8026078c0f2803d0bcd125627787ca8153080c05484949267179c3864931859a22341fb83f12716510c0d59420925717bc372439b8736048c1a4454780c6151c9c584c712551d463a8942092431cec4904453835e4c42226cafb06f22d1a1f5c79f24e9000e3d6945f07d6000a21dc45308761134740492f822e0552496ce8305a23f5a495c1ab23d524a6425888c924f0fd47f2445d95a21172492cfe905a23daa0b0c1612785248e00b93748dff1bfc30549218aca159c282920a83470b3409c81a3243249349ba491f800239346cd8f2a859b0b3434544099b82247c2068409211d135e11b84d6923f37642038dde833f067c2a0491d8b721714372440392360b02200ce0b080244ac2068e04880310042018e109237028c1a193909207000448149198c620afa18cc31915620eac560486d8c620802434c9bb10d24e42166c2cd10da08dc483c7ad0c424f8c34487190cb61d3a444c005111205fa2dad2bf1faa16d247bc0011806333c1758c4e8f6b1fac9e480c48a030fc41f985b91a850e761df81750e0605fc1ce820089ab0efc0ba87b523410b36259813909aa21b416692930a0203ec994890727c6475c2dc800129120d2c8c488f702e1241e166813910da14048eb85b901f6010c05d84d5120d245e81b8915a0d2244e2058dd4868340941a08dc8920f000448388b31fca4394488cb231159241e00089059f5e405416b90048a031f0c166c0bb10da08dc09c890523ae010c07d80f301360b342dc85bb0586030c932924d0352457c2804905a652241426a93e3096620c400088f706e9241626a883110da08dc48292b7013e034c26b49058272000445988cd9c924054176900490db21b44664903920a40da46dc00116e523360008d6490db22dc35a84d505951ad604d823b01e603ec259915d0d6a0b0400685c307e917e6793901505d2401226bc22b11b6490226ac13901ea03f426a803f018a16ec26b85f910a703e43e1c8cd000235cc8ff45f981460b0c16081ad0cc217e226bc0bb084a486c0bf44d581f222da1c7c4b322ba219a0f7cb4d07562daa09cc1ef027208a60008ff6827308a409c81ef00f2020c6aa80011206206ca47868f0f06010c4294319875e0ea45ab4229827207bc34589030be2193443681ef02061a2c481890a83df12cc0f780f90002241c7f241ef845204e4259838f122207bc7ed82ab046e341c047859c83df00047f28139071e08a448885f10d0608dc000807900fe0a8404781ef0c9a18a431286270632179c0d7859f09a90c6603f831909ae050468a44d780021f0c26b84d580161352488c7ad046e2334344862124ca18b41b28bb5036200ba484c38717a6102c6664755a87618a49bb809b0c9a2a3c196924c8d1b099448442298452244434646b581364ffc3aa86b4922312cc483cfdb0555219e15f82bd0b8636a2346c2cb045304e4259838f265200040418079054203e4346948f1a0e46ac678860512a208a4342859d09fe3c2c48382d510ce3eca483c00118063924483832490cf000416a8faf191a23d446a84591f6d08a609c84b30d1a0a8492680f501fa03e403f8079071e02ec11488cc8d1b04e4150932901f2020c2468001061215042a1895110ce23d434680b5121f395c72683fd1c9d0ece0008e5705da41a21c7c001071e409465b80132032244480d890f07960ecc04a491180020ff4812438f8002244409c9329000212cc80c9025071e409c341868507fa406c4878fdb0be2000465b808300f203e46838cf1064a4014302859d12a2241e39788d511ea33cc652438fa032241c80d838f121f102c6e4438f9fb6406407c80f519e240144a8838e920f0ff480c438f9c964ae422d88f4827304e40008ff702720a9c00084b311ed0d062059018859700047f24139802604e4165834101f235a4311865d14de175c9a142cb916e04e403c8013054a0b2c6b4929b083229bc1c78fc30bde1a9400142cb82720a9445b801b0c5223043d6807f00f2004c07e80f50c26241c95f871904ba1bcc16548f99e6e3cb41fe8f2a90a7167448585e981e203dc63f9443282a17a4946469592161a2a1ecc90f203d04e61ec81390d1603c407b807f00f2004c00082a5049e2f7c16386950cae4a344294695a526093c5ef868b19be23e2163c2c70d29244680f9025121f101c80c4901800232341678c4e87b304e400d83d900020a9412e86eb10a7510c480424b8002214a00dc0010496006c17382d51e25006e000801a921700042ce8d0710350f6609c8cdf07b12036356835487b304e4638801307b24934130890b28864d1440683a3067a11c2485cd0711ff000440d43d9827222dc03c82a512060f62460d40311fd219e07e80f90026163c9cb424b80024de209cc0f9116e1a1434180f501fa01fc03c808300260a941278bdf04964a4ca39826104ba184c09c864d0b7a0d741aa82cb022e0e6436042f98002401472482e71e4d0b2e1ae82f906a904e634286830026190c1268138849703e445b82a5049e2f7c2598fdb0d0a1a0c03c80832652004c12582651212242c3c082010c9a0b2c2a188c10a824c948f542cb854a093c5ef80f501fa020c00982cb10cd242e04187f492131904321824d10e5092e1278bdf000209cc1a285b90c0e1674398872f11aa4bac6798ca511ea092a45bc001116e) (q (ReplayFast.packedGroup 6 0x25942218f0d033a4e44426894505f2067e459819f129622ca4b2c94501161f2407a93910c9633fc0ad896527324e94a2888b3061125963e49391002a016c77d8089194a00f47be419f8a86067c194494b877e12d42a094510f6611e438182e30869213623b942d1a0d1f269c8808b002a251422884391892189c42687c9262e056c52b8a6e8f93005421c8451128a016c044803f0f91223e3d38768909b0054447808b083221349c8843908a231246388c29045e45d44a2894b0be21f22439c3bf10e5252e21c8627109a501c45989610642129c4af8e531b8e41523e4c7c9014e006a3e4c64b087231249d2894b12ca4d1419b8f768887110c9878e5888974d043e491d90b3d110e221844a92cb4cb49be495f82b61dca225c44b1c99255e2ca81e4802b005417cd393011509f64af903520d63b2413e9002802b00044b282f912ae00fc0448bf3002925a61cb8d1b0691258e93d920323150be617c896292cf1be42a6496580020be48d389638612016c044803f0305258657b91c71711257e1438f7b1f023ac413e8f8e92bb4df434842c583520b124adcec309f6416a4acc05b08f9255e17c88b6929300fc45b4939a0523afc27e90188e9f1bac787437995e22cfc1bc8a6c802b015c00a855992722bb217cd16b05f2022c8ba9391129221143d3802d0ab21bd43a7801a8ab3022c2ac830e8e9f18a49ba874f14de514a3e9c7d315b6185c54d42f985f2022c98c894892ab171427349538a360c42018ce4d00623b0217cd16b234e0be24a6c6152149252e9ba801a91b317bc3ae88d8929325143254947843211ba187d3f500b24fcc06a830e892b403c724900b2022125475e494580a6022a222d03920a2111472d494383f6077201acd3f00691476029851c8ce7004c3394651802619420c2c0970309180e00986028277089409d492380023392434c0011c11206600091da8fa300048c24067891a019a2b8c5850ae104d628581348f830004632427d89fa09f230fd3ef0c3d0bc61d782f08b5b1c0c2d644a180261282177c00105dd0a0649182808e6b1cd443440d981b21f023d5c3c10fa11ab63d5881887371ab41cd4219849e086227ac4f52765061600b81849283014c7cd44138956104a178c00105e11536a32854c8c5f141ca06443f8c5e28c221cc439087e411c2228e52927f0dfc51e493d868e0e8a175cf2b206e0bac726437b967e0dec5bb47bb801e1eea49dc82d054924e68db8a68926f2dac2c38ab28faf1e8c3cf8b8c88bf117c62c85ae8877019c8988e9b088a43f2033c43b00cd115627787d7221111462288e592516394a228c451205e116c82c445188aa114481b428f851e428a2e8d4650ba124d6221909a9263114c0bf4927824605fa491cbdf050a09fc5e9428197be32cc1408bd69237004c2a7490b957e0dec55448cfa35e30e245ad0a31f264032447d00d200e1144724444d889a29da434c33f07411fe6461835a8f5f15fc5b5448f8b06123a162c0a305891d5686b87af248e1d022c0cad30b011c2e572859e8b03349c2bf85811599193e2c185851581123e3cf9243091d18863cf88510b5d019e0338bad119d13662c1857d16f10fe632187a909b2093498640bb993a0b3464e87a901764f8c31088af07f2193a35ac0fd01ea05fa346c7a9049e2f7c11c868c8d2b1c2c10045e98f7209ba2ebc0b7017200a2284c5410a8614243fd442d835610b22aac5550b3105ce0b988c48ab34e4410a87310e11151e0a0814f005110b6103842d035222d2280c5011bda0a147cc4501853a0a1c6d9414989fa13d4858413d829204f401444e58242139226bc1ad033112ce3ab864c87b320440528198873b0ef449a438f8ab21662166c5d70dea00b2067c65b0cba033a136c24f04da08665ef8218827318044464053800204e41668053046e48ac8b58f870be2454c006800f008a522c447883109661a1426b838f1fca235c28085211fde1d6c28a8700871f00042ce892683472d441d48ab680cf43f45d68e8480a7068c1c782cd00a6190c32087a900ce004c09c839d0d0603ec07983d925262fe43aa8731001a1fe21ecc00126ee422400083d9059e100e7d9840b1b710f66795840b1b3d0e761c782288347068c1c7c05300ce03e43d48001058f1a3c15dc65f105d0ad601d8fed057600a2029c06700020ad402982c70d6a3f92029c067059a0ad400980010682240416384b30d0a1a0c07d80f30b3a29247f2893100a60fd48728527085a4e2c26387810a8e183439e42c784520ad615a82c71202019c16680f9007600042ce890b1036016c2f442c780ce0ad4000908901f20f6215ac06701f203dc1669377058e4932033c00100ce3f9415a82cd00ce040c34291531182006c009915d071e4dd427f8731002e1bea15ac2cd00ce040c259801b000216747f2915d12460fd20d1c0010681019e0d182cd0c861ea400d8629118204e4434868301ea0ad402c839d0e621fe4033439d92361c2215ac01b059a23040d187a910d203d43148139249a100a0d1c2cd003618a446080130272068c342868301fa03d4326859d0bde1a5448d924d056a0b0c90c8935073a01f42a092bf0b451a564dd840283474ca4638801b10d21eb466f82cd118204e42ce86951476035ca21822b1236480ca3381a290d30b34314813924de21a49ba49358112) (ReplayFast.packedGroup 6 0x189c23d89308233099c0b4813b2429038e1278bdf03b2074c3dc81d903a6038a004c11902c611d422680090502014c00980cf17da0aac13b89ff06823e94591820b042d0466004816317da11d422682810522051408c80010a010466154834b105a18a408c429188ea058c3d68009002648a41488719257e0d7437a83a50be218a4470429182c60ef423a844d0f5a17bc24d42898026033c6b4428184f609d40048475126a25dc3618163001214d413a828100a6004c06787ad0a6e09ec23a8f870022228c49a828912ee1314148873c898b058c14087ad04f611d42f8844d09371c54331447590a2058a207c011003e131406242298c1a159a0b1c163045200240a292230d8611d4321840f1ef911d62e38163801208a40a28162842f00249f6821682c70024114881d242a4fb410b81632445085e029859d21ca0aac24d8fe482c7002411482251aa21b0c1148009044a48a490a80530a1a058c10b82ab23ae16e487284750329103e15591d686f7242c54b424386f62bc2114c0530026002412189a10c8619044c8894d12d61aa411484b705564d344ff8ecf1fca103c23b8ca48d53014c0098009048626843218641132225343d4896b0ec61d6c1148683096e0aac9a689ff1d9e3f941a0840f08ee3434222870f1f460ef427f8c6d0d2a1aa24d0c5c70485267e67d8ab2933b005c384499b843a088c5054921a7c64aba20ec1b526820cf4490424384520aac00493ed00a6107425b8685269a27fc7f282430a0333d41a042438b3a09ec14085f11f0e19340068242883b00249f68987055625ac0008501083926662568a168e53088c394441d80a62a5c50a8afb075e02bc256841c8a0336dc14482ed0a01107654b8a15043a1ca40f8841c929b4fb400446a98d5225324cbc16b0d4d2656a04873b16c9264619092ae8f2f0514361409f813e1e5a0b1c97d03c1032e1be8b34817b058c05e80ca927f24fc50a496d86fa2cfa148c2911b320a1475948518f5a1f86029801d8fc21a22004c00113221eb400486f912a20072226c013059900266ff899105563b3c0298013019e241c3d6868f1fca12dc23b8559011e0d04226859d14920eac0048fd50e0225741fb8ca5001a3e1c4be40098026023c1558907019e1eb436c86db0e2a0824575828100111c6e37a896c8d7b11ec0bf457f87da14ea216d18708b2037c1fb4217889e1af469c40098c6e1acc13a827b126a11341bc8977046a1c5438d857f0012085c216889280131e7c42880088c630e64318447580460b5c23a496f92de2a640578a168e8b40a4813874520452036406843e932714c423093549323261c155854112a237fc459498f9cae102c6c048e5812e23924c6c0b311e9262e3cf8698931339247d782d52009261e0008ece90db31d44368bf8930b02bc4c1caa914a20df455f4163a11e058c6ec4981895a28b2054c37106de0c841058627015125fe1d78698926b09d4915827a8d0f02840bf444789be1a1c1ab44418882111c22b89348883424485384412139123e31f8723091d25f6287850d06b91b7653b83ab14cd1b2e36586dd08dd111e8468447210d25ee5788a6d06fe2dda49fc93f140110fe1aa944106b910ee21d843e92f3198430f4977808a3e1a21bd22d086e480a39ec73d016a02cc507473d958602bc52146318c621cf24bac1db018125ce0a8835c87e33f6c1f848cd800223324b8c053096d1376379922c87e325441f884dd0c0a0dd24b7c0b5016628124b2c66b12c925761fb801712b925b637b83f692d7014c060496581c20c4a4aec05328620fda144c2891afa0a741428e34929b08043008704851339a46c182891c61252e8cc8b668d8b081418946bf8f920d220dbc397036d16ce36285b30d7d251602280c49287000431d867a91931954644483381aa26ea2fcc0010bf1124678d8b0c88b3162424143a387420e8c15b88328893167c4648514887712a42488a3280cf019c21d8459089110b621681dc924f1d743ab887288b3116474842038406250a00ac08b002a3fb402d80f911fd23660d78566909b0efc3e4935e905300a43e4c11f124d1ede029864a8eab2364325474180a6257c32544fb8dc20d7224dcd5b232627fa22ac7550e8213ec22a442f8eae086424d419f8f221e0c38c412fa2de04bc0cf84411cc502260449122863b17bc3c0831c806700cc21747659d8213ac762471d97562c043088b028887110c726871d2065110e221845708b23962221d06508b639520cec443033918ae279878885c71e9c38c40338c560b8a018c031006e00cc70944499d061124878428b85320a2c7b6474f99e2505433382b28beb168c3f7428f851e3cfa2aecc55094111e650184b1150110ce1df86f90f010cd64ae86ea833f45bc73040898c2e25345c4401580020054045819f08860674044803f17e60cd437587c28113067c00a8443033a1f2404485f5086618cc7874433a722213404591a322ea10cc21a85d508f21d3c9fa87650e2e1b6c8dd853b0aba258c3fd93f28e9f514c3a7476580b248241ae419fa2d6067a17cc7a71171067e4a28089033e022c3e480f52722192c0ad87a727324e94397802d14e230120cfc089128a1eda044c7c9002a251417c894b08863c340ce803f0112016c0459391018a16ec21a9359033e15044148764929745ac17cc7c9002a))) (q (ReplayFast.packedGroup 6 0x6dc1688fb68327040402780f9031218b400080f50106014c10d81930b361174831903315e20f7438e41938106253c2bb418784723f6c0d88577061e05f69d591a0809f08ac3e0817d020e013c41586f082fb1ae43e0822b02fa064c11b8043177a475c6fd819f0b720c7c0c38910863f014c920829521ca02743d741938f821ae429a822b00a600044848fe501ba0c7c872888d0d3a064a18fc5b90b8622f4324890311b6102c434417d97d21f0411582ad0556010c1278bdf063e46240be431f8086237a0bec05324820c7c04d809d096a05f493d8b428de3207402088ac8d73000408087c1045635440208187121222b21d8cd630762424a2d3d02120464064450901c8ae708e40328028879b1bc46fd8588874b004c1d24397849e2f7c8c492290b4d0b964a893b70a710ad6009824d111d008e0118194828f028c3e4839705c9008e01182d50fc904fe10b852e82030f34055813f00ee04040a38189002615cc18b85d71512024c15a440f81ba1ae21e6c13f00ee08ac080814700fa180a15ac505025104fe08087c1016e02e40a389cc820308ac09f8101077e05a411888eb00ee01f404180f101f20f3411b8029056a1f242078373137a22c21e6c13f11d603c403e8077020205a411583bf04620f3411c8c2f00510f36041835f045605e4426821b079a0662475c14d21c2040609f8101000203e403e85330bbb206c07c928d0e9d11264e28dd487bf455c1ef91130bc644421efc5db0bba4452080c14d248220ac09f8013029a4e2c617922911d6207429b8533045623f40808043177a03141ef83570b7a026c1a48ca9240e1122080d393020123f602984b5248208ac15688fd0136027493d817d16860aaa23ec47d1fc92736009829491c703e4a0a874f0b92183a0bec0530f5e050c155410180a612340b0810106f62bdc10e80011fca037456e817d15f104fe471820b0026034c068813f025a490406b853319e203d406a939300a63e5c40d48e380a64adc041807d031e238c7c3835d0bde1b849f3801a91c74adc0418189031e004c11588e3077e15dc45b87a106ae06dc3e148e380a614dc95b808300fa004c03b839d0312063c299822b27260c3ca4088b70f4203141ab85b90b7a0d24a0a91010f91230e461835691630dbc1b9860724d920fe15f85c321c9204664d831312ca20fa3e0c22b0ef7014c3e08102863b1e143bd831c836f0efc40887c9014606da24dc64b288e126a3e0c75301fd1eae30b86151711040608087a315f10406769808902022be226bc6550f810c8e0bf87c911c50c3e04193f324320c3c3d585c311d106c60d884d6820316c4080888115d222c419149c9841604a42be49c7a046419416b8fb6938b36e416b8dc89387389c79b49c1818207640154901920232da4dfc25d269913663138ca4889b13642268b608983088c26044eb89ee13ac830492d925a3d6a0d2c1a50a2925a66d88f4487d70ebc1f546ab8d56122a147c96913210a2e4df828b051d26fe82b8f31052640324dec78d2319072e0e58b06936f086413949b5a10241dc203907c92a7093c5ef86850d06254c360496990b623c2222cd0d0e1e11124a9c26510b523de82e84f120cd15ae2b5856d0b062eea175c00105d507ae32081ea81cb08ec072472980021ca2471c0a312d1230600989528a93004c2a445018cce1402316c8c111ed0c1e3168306821f08f408741cd8476073215ac3bd05691bee3be86fa8f6b089447146138472184a196c0b706591aee35d93b68caf0efc32b45b5833e16d2001c0030d150f6611583d88e7311dc3da41eb847207aa072c0e506c90186030873890b708f442d45ff8bfe1a2a047c013011d0e8e19f83a2936722642d949b19f8e0b4473646a98d5216f4907497f92fe260a4d7c001203e394c16a8fb4935b00044c441c3837e070c0e08e1493570c4413b8205241926a64c1800103d1269e2f381e2834b07840d281ab09cd06fe766907f037e397a4d2d12d144d268e3148c6d25d51a1e61e80c1262a0d22073c68701ce4e924d0d46f0dd50c1e18389ba8d0f058c34393a4931f09744a843d787ae407a4adc56d1525085e3be82168f371dcc8c843a58f360e924a6c1690b7f0c842df4345945a02c44c142a7868a0a9a49bd187090a199c1fb426ba2fa462c135493592b64152499c57d0b12461a2bac57517511aa668481ab0d5124c600891488c0b1814995490b8a521502435c60128291a7e614886a87e7263c7264143a84a038693d869e81bb050c06e80e107e50c2e250929f0615228e8a590628d3f1a7c7ed85b92591142e285940c8f5f03cc9cc430b87c20c2a39acb0f0b0e2a72362c14f126513b6818903909da40ca35ed34d28a612e235cd27b1866462a277d09309de4722107c23b04c20c14107435b89c611d41ad46ab81be09ca327c64f126d1aa69078d090b8a210234fd27b1fb612848e6830a873f0e7c22a4663840a07f40ee460d87c24632135c8c704d644f402e848a8afb036c35c456780ba1222013c77f004d156e3e486c083431df40d0450187da1bfa262c55b0d7907460eb81d102fd126e126876888eb1a7c90742678efa099a1cfcca916ca0e841cf86ab25f911362be87ae884f06ac2b0429180261cd41cf851b0d890a06006842684cf1e143c68694842f1e143c687910d29058e31393108277) (q (ReplayFast.packedGroup 6 0x34ac75b4139800a001c25f8009242a059c00283b9000e12fc32f8225077a06a429a8537027220742459189002605941cb8271026649f49fe87ad09ba08220b2c7ad0dea11a49a54139993611fc1a18008800b14dc1d382250d7604e40b285990e76001c29a80050e6e0cd49c241658352165498a81dd250e0c1a09cc3a70a6e14d40d483bd044a05942cc87a70e6204e20b2c6bb0a6a06a411283bd111a199c0038537000a004c39d8737267208d421584c702ca3adc242c04306b90e9e112934a800b06a41de84e327b2001427684e124161cec45d92a70b8a223419a400589c60ef42aa85990aa60e9c2438307111a00142e189bb126d0c1e241830709091aee0d483bd044a1aec1a1888918591aee10581a9077a089400381e103ba270401d881c8d731b14497423d847a50bc05388288d6f20f490345cd814e0aca2b3c697177110de25687a300e24b3a1e7c7630a1a1734524859d0c460a0ca1b42678782190432180130d06159c13380dd0d0a49ec9a6840f079e258c13081b5086d1a8664d937d07611a7e20b87690c99105e312841687d7161c1f5469da33e26cc41c468196fe0dc231fc03d031e380a318c0590bc700ec04345dd8df20b8a2edc05b0a6214dc3a780848b9f02941c045c9897e207a217c0151d9d0be63d3842f05f116fea30811a84f31df413c455d895a290a276c0130022006461e81de89d7462c4b2866b0d02326a261c4ed09d623da250c2a5002905ce009817322e110fe13a801502c10c2e21f8355067a0e6426142918afa17443c68b7f091509de00384be845719ac2438c33231906b62f881ad108609da0d6c1ad008a00fc2f88013001208ac148835727ce1b3428d89aa845706b4123803f00121fa46ad85b7008a17c4115830b03d20794257834d067e12849f38399111e22cc3e9901286170c2c19f855c86170a441ab876327cd08ae40e9229170e23020d6c5f1061618a40d686610c9106b62f8830b0c523e1c30f81ad0456483441645b78be2004c91580430b7e16dca1d862901361cc41d1804d017d0e8e12f8261074611ba2dfc0430be216fc62e864b0b83014c05f45bf8cc251aa2dbc0430be2140c61e88430c1915de32086430b7d159e1e087a9040213fc12682610d41153e0f9936680e70f9c0394501802a040a272c007002a041a26fc00700290e0e4118382893300040ce447380023c3216bc2d70a751176000900c85c3001c170801487f3460c07443dd802e003c043c015000e021a1ecc03d239d00d61818034879f03748c543b992e212d2031c52900c50ec6a12856704e50aee3478f0505750e960088019010d0e7665281ef0b4d0e1e29086fe8683073400d431fa316122c10281fd04164e344424317840a2722187c50107f10c2605983f284b7252c31f825a85cb034c35b42d781aa514c1dc88c083c7244c81b41b1994a267c1a0414f844e078c0a0814f03610a563bb8df284fb46f49f383a482ef2e341d78abe80c7018c0bb425b8c7a2e2a115c01f067a1c22108c99f10c60844253847284232ad41d48b4e841b014c5c941d18a4a0f3a0dbc74910ae41b20ccd0650e8e419a0c9c4df0c620802096c5e30bb641aa03ec5fd04b501de2a18007800e051403b8207000e1e3c0558c7500fa000465b812d01f233141c385b722d6101c041412d80ee0004484407d80ee08340964077800e064c03b8013062d01de0038145032601f403b80070456180a0c9c007033205140c94199800e08ac0cc80b9016e03cc1658145052a48a42e489288363246c0e84199800e014c3a98cee832720749314049916e012400d41878c020fda092c5b923ad040645a8d1120ae0a1c7c2408986c21c92041cfb905ae41a2027c0d7063d001e003804f0106062429a822b0422081434f8001030e206a041c04f030e08ac0828007000214d403e85dc800f013c0c38189020214e4044808300fa08ac11c800701aa153c9b893f314ca22c2003c08327ea08e403b8577000e09c48be85c50c0e0c3c297400781064fd411c8101045646840be87c907b2001a044d393009e020c0c380890f42040417280010a72014c0c781b1215229ea044d39300a6013c041821b0002061c0448cc509562bda044c04f0002061c04480d501ae03c440d84db0b8626ec00d40898026013c1a1818900a6020c0c3822b020a08c408082e50002063c0cc81250362022482f4187809e063c041807d00ee040411580f5032608dc3d080c5073a16e42de81870a6a2fb40cf9415079e09f40008a7b15e206dc184427d810601f40628dfb0b7208dc92592ad0d764a620dbd3b70d7e09f20c3c04f010601f40c980c50b7208dc07a8189020208ac29c83b127ea492c95681870aee46840db927a8763040417293930202013c29c8001010601f40c980c50b7a03d411b87a1031e062402981b114f61484880830f820208ac2bb84e4836300041218af10f56404a0c9c04f032603e40c4862d0d6a0ec411c81b1061e1aec00d43b1809e03e4316819300a6086c1d8823b0b9e170424c43b1831200045f6853501ea063c0418101045615dc578859b08ba0ec218fc0530969061e35a80f50202061a0c9c101009e03e404180530002064c98c864b0b423304221871c8327013c0c480f90c5a1ad400081010a7203d41158193047206c42bb830f0b3611748d08e551e6a) (ReplayFast.packedGroup 6 0x50443af875906ed0bd617a88e682cb059493642e580261ada170c46b12990b5e37e8ae0830b0bd40c242c585ea1272160cd3902df014c0b742b78b1210b2153c7910df5097611388c484570eac2474211970a1072107c58f1a61079e04f82c08387004c11289a68363014c520416f8002001c32581b1002a05bc0e1825d03ce01e403f81c308921084185416f82de08440e141e7800e0054150804c8363070c0d8851d055906c60b7864b041e08ac0e18d3103ce0b140d88c54851b149c06e41b1860a0f047f287eb01ba45f438194230ee606c2115c1c3269a2504107c16f0c96070c16280fb01f20b94a23820f04234d341dc420f8b6e03e4156943b0e6203ec06a8007060a09c440484d50a8105be162816f01360b847fb416f83860b14003863724e6224c0b782b7268a0834108901e82df040c0e1837118e2192c06a83c1089205bc2dc820f0cd64df44df934d0d4208aca0b85270f35083e146881a82df0dc411d810308e21c2403c807f083231c406a83c1000e18a4153832d051a2374107845f068e05bc16b432d8e620c3c49e867285533cc43c4902e8387192c62a85f10b72001c0e1862905824bac00b89a3066e09cc25041c388c2112419692eb0d5a18a416080170dd64ddc62a94470be209cc1548f97194a09ec57641bf838606fc73381bd1da9118631482c10146508c97542a7842e0a9a196c2c525d61bac4d1832d08c2138c3e244618892143c62a85f106b90cb6a01862913761bac9bb8c550be21d040ad8527091612d45c9824a858b001c314823b044e192ca01832d26ee0b1416092eb137634540bf800f002e4f64902850f0e820cdc29586b8865b118406a864b044e1124314823b272a009ca1d832d06211186003864b2806165c602895e88bf035446044498bde3152223d1a7108a1562222c5890565109e2138969080e1052220c4ab07a9109e2138db1059e0b9c2038e42884f456c20389b0882b38ac79082d522b50e9e0f282dc870f249474d4371800e14021a2c3451eda177c7ad43458bc217b487f40eba7ee03aa191c35d027a4d8218ac73305550c3e9a6860926f90bee23b83b885770164043425980b20a8404341a580763e7a0cac0011d9505362ce8a490c9a0734313814324f61aaa02bcb1d17ea015402b84ca8277000402981a5029a165c0478cff0f52190432182bb00261d6c34184b704ce0bec18792eb032a04ec4c4419590e640940ca8cb720320ff434a886b203504ee009875b10e6123467f85970ec615a431b899f1f46266c1a287a31ace096412382ab00f606440c48445082a11dc09d909508bd0c3e3d4801310e6023c1de84ff18da1a54302833d1fca25f42a0824700f606440c4857d06461ada17dc75b10e61d8c7248e571c9a392c6018ab907fa235434a8fa31c9e181463642b580260c3a153c5d50a8105361538683056a1d5c398814d054a1a34406414d856a1cac39887570c86014c009824d0f0a0a9c341864105f60a84305805b0e660e9c0a688c285f70ad40098643049a002430482ca856b1b843d48768854f190432182a70f520aea153c0130baa1b4c04a4259849e2f7c287875b088e251a0d2c1a509ba014c0608597040e07fc0f041a580a603042cb86430c821ea40d2865d0569069618a80530f5203042cb8259108e1e7432186410026078434981a90bce50ec01d804324fa06944938757054d06962cb81e10352004c23782fb034a0e1c13287f8862b014c42380c10b2e30f43d483150da63ad44c9431580a6030411281fd0026190432187a90b2e096442385410d2a1d5c3a887b5091612dc2ff42b580261b2c34f4259908e11820f7d1a110b625420e8cc9b12ca47cc40841b794b2326c1b84083810603020ccc745036e0662041c041017e05440a2808324ce150a041c2f506a20d2c0ed81cf03aa05140a881ef088213e4118809d012e09647d482b5055648ac4a285bd03a2109c26185a715e2020c224829d119d0ad60f782f506a20d2c0ed81cf03aa05140a8844109f23ea4118809d012e096415a85c5288e07443b6842709c10ad60f780170aa60d441a581db039e05140a8844109f23ea404e82590026010418a827323421aa429f82b50c9613822a9c5b9049209ba27cc0170012150c3d688ca8883073c0a281d505ea010444a41ef8026075417a81cf0ba605fc0a08151028a076c1a58351008248042db876d09f21274014861b0c1a02743c68787000219a43328a6f0aca07bc2928d0883df1ac423782490b4e07bc261897b088113e63dc889d1976187a276c7bf0b06256a270c4c30ad6271a23fcc9b1fc90656155814303290bd617a81db0082030c060801f000e143c0aa42f589c231d4055809308fe2f7c3c583bd0f060f043b484ed196633f46738c9119ae1d2417a838b163113b663a8bdf077a0efc2768cd31962323465b836107161d2459c44ed98ea2f7c1df83bb09f20d8427682f5195a324c3a48b4689f333641648c8e89db0efc1e083bb1621138663a8ca119920b2468544dd80a61e543c1868f09ba2f7c12782ab0f3a50fa26ec7950f061a245ef824f245600240c784a088ff0d4463a8001120111a67d18cb6874f11bc1cbc26513210cd60e0820989f200dc09b91ed07c9059e58e80590941059606a84e4827315b42b74005828a08941de81a9000a0ee409c834301b6))))) (q (q (q (ReplayFast.packedGroup 6 0x152c0b292c1202215b45ad410f84c60aaa083c4ef0eca424a069c04f01a2073c24e8227020a03cc0b9815101a50416068804f0b2e02e400980b701e6132c24980d3800e14ea027c2270ef6034c0278597020a1d843b1852a820b001c3bc8bb6809f0414677804f01a104161138007002a01e43e540d3844e001c3bd801500fe01e430140d181a631c468a822701a6041406880d506e2040c03f8c71077610642cd810f27b210944d740d3820e034c1db805309ca0fd430494470249139608380f11859041e11384e5020e01e405b80b900260c3c2c782f5000e2a242cb853a876f089c1db459b844e166410683b781ae1394083807901ae02dc05c822700260bd42c7830f151224dc2ca91c3076e170ca0a4599820a035c106455d894615722c4c2a11e6109163258c05048a150a26ac45b0c9912ce144868309aa17bc11a86250965156e47283b889ab014c144879d0d0616242ad92bf0f5a0ab426a80088b131eb40218053002616dc915871901824afc37c879d017e26dc2f3809705560d0c18a40258a0e00922b7c099017d15ae0038fee8acb03e42adcd2b0133025c04c83808ab301047cf452b831e1c02230c03f04b10286050852a863f1fec18f43f78c8615643c287570e620fdc1338919012a11822acc6430c82197c0098201096e175429c4461a62a190c029875b0eae0fdc230879d187a020c1ab830112a60c52230d41b03c90fde4bb916b23ae1b0c380424589a20b8a115c3f709020ef210fc189046234aa0f9c70f1ade21220c0c03b048902c6009808100f60a12002c001163e33fc597800504562cba002d30315461e7c0028a6300d628940588250823f01bc10f888111061f543e3818103e60c1a002c00518fa2c7a002cb2f023e01ac5128559165a321c5518005162e01ac5128223165e0eac25684608ab34fb458f44618e464aac595422b965a01ac5129201190e2a8a058c0b11655047e58f93df0a850366000882e80670804397803280d709042ad855927a22c7c0358b6d000e29b40298b750442194c4918b6080d7001c0358565044e014c5ba8b790c7600040038a6d044203549a6927b02de2d8422684a70fc608ac832888316a2308c2cc889f098e036423093410a763ab408f854704ba2bc423888d28acb014c5ba8b7900022adc16e91d116c1154600085508ab71c1c03b4559a7262dda2aac219136e11bc28d8634860b26145164195832a1c3c764409381260c122a5c0930d7d14fe049892e8703024c1c042b581260ad202bc09300ad14ae04985ce813f024c04f43cf81260f3a141c093050513ae04984ea82e7024c0b9414f8126053a0c3c093030d0c7e049831e828f024c0a341938126064a28ec0931381140604985e881cf024c0734475812611d21adc09306b513fe049855a898b024c26244f98126265a265c0930995138604987c889bb024c323425d8126097218ec0930639136e049895e8067024c01944d5812617d2268c0930ea912f604986b4896f024c34a44b5812622b224ec09310ed0636049818c8687024c1a144978126235a192c0930649123e04987ee88d7024c44541eb812607aa234c0930c25118604987b88123024c048445f8126180211ac0930469116e0498780887b024c3b9442781261c32212c09309a1103604986c08803024c3534231812608c21dfc0930b490ef6049884a8243024c09043bb81261092187c093092d045e04981168403024c100417f812605fa072c1a926a5026e04d800701820c3c00287170e2a1b64072886c861f024c003809b017e00ec3ce823b0182152c1129189123a113c1568271001248a440e884b097e1c4a183c21f25bd0ba615081ac853b409c725845b20310a66534806d15d906c60d88b92852b331c30884ab05290a5e049828301290a1e36686df08dd0a1604982250cb109fe049801305ea03c407b84710f920d5a104c111041109ee916830f0dd5086e9e58fe4840f086c015c02b269a081c01f8275002a001c1d2897904f500ae0498275040e00540c8803f018a16ec0c4819f1f0e001c01587c284f709d41038015000e12f48b08100848b024c0154207840e091414c88ce848b09141038db504fe233a122c207052e233a103c207119e0a741428f8a840f36bc6e98287119d07fe9be86eb060d079e0008ebe837b1b6c4b9419f8126079a0b2cb7712da29b2092c0f102ca0494000819e824b03c406b84db055604920cfc0f30bb105960cf88330b860354375800101a603c407980d103fa06f40ff8f311e723cbc79b8671087a081c1568164840f03c4029889083ff067c41985c301e2035c07984db08020ba42f541bd84ea30fc13d419f81e203cc12288db081a21a2049cbdf077a0efc1dd80011966067c0498c03196231d41b08c8d196e0e2c59a419f88be02ac0008cb317be07fc10383bf077611840cf834d196207740de83611551067e00080ab1966109c1de81ff040e0eec669819f0e1e07742344461800232cc2138bdf077e0eec1a583511962334c0cf83610e1e2d1222fc0ab0c5906f60de8c2a889301ec0408028885b016ca1e44278002333220ec4fd1025009629094268033009400c814103bd0f0602193bc8293052477241bd837a32da1bbc42708d90d1e2e28a9504e10cb634b8bc88617165c2ca8b64860b0c142d0859b0a861e9c34d43058a1a) (ReplayFast.packedGroup 6 0x2ac21d80ea845b4804459415d8eb21d7c1004155a81e2c9a00fcab304a6007c5068053000e2b24116824b14a5007e129815d045a007c55580010f46055411184ad27a64c04529888303fa01bc1bf87c701da2a64064841b1541057612980010f46088c25693d3052a047c56493ed14a5007e0ae8a53049a05745298253003e2aca0aec25306fa057412987a3194e092c50680531591094e55993b1159509369f68ab2849700041108294845b2b24000815514a608841bf837d198e2a645558655110e2a820aac22d2602007e5648c7d159a1e8c0038a0d27a6220c44f84ad0c22250a00bd3750146007c00786291376003400b824b031a0552125c0170c520afc9ba80a30a1e484a00bc24d0c520afc39893750146005c007816f284613ec4db824b1f0d09360068629057e1cc49ba80a3003e005c00786eb02de4ddc11d942319fe26dc12580011f0e0d747be86d505ee07a43b7837b0929092e3149375014626ec1c082aa848b05bc94c4241880e0ff480f89592035084e1fc8a2883db1eb425987e083c31c6495f86f904d907562f88053105a167431381ef03a705340e48009062a073e02a848a8393014c0e9831483870d8c4d441ad80a600340604181a0621e24799417d80a605020b9cf310c563b0a0a0c03b0add04568089007202a3fe48078ebd200a115c2f281150669043e7fe90311f0219e4815406d864e12c43d1806d06fe153c9c7410589d612e206cc21904dd03461b582a4809f0324075404b9eda43fc83991472286094c89940498a2214f2020c0130999009e17982410a3500360688049004e1b8436a86cd001a013c112814506a6012c06c80410d0e34e401d8d5081b30514112931313d61a4c9a592230462152c01d854d00b20dd2025c145044a0124013804f0ec627ac0c09222809300340688225028a1e3c75b8048801b012c013801324e21e841a88bbd27ae1b54370834d0d860d8c331800d001e14f49ec83cf0ebe1d648d0848f1166000462f82d88097012c068cfef004d02c615282ad00b226da025c02700961d8c1804099a44627ac34980b08097009c37080270daa150c180814500960176101866301621b0a025c04b00764eea025c04f12ea089402080270f3a1d643af80131a7202fc04e804b0be61b342aa80990555012e02780bf01320ab2015c5ad0a79009e01385970056051406887610096009c2cb941b0057043c015835d0492517402780d924e2043c7d480270b2e0d741ab830b14f600ac123805d0ec22d8425f881f1f3e114202ec1050ef2013c0158027021e04141ab8845097e03649388fa90b2e0d741858a7b048e2e0c02e862702810416082802b06ba092408780270b2e05cc3b3872d0b5a0b8429e4173a88e07bc29c4105809e0364938810f1f52009c2cb835d06ae0c2c53d802b048e04145c1805d0c4e12fc0a0c43916c1041602780d924e2043c7d480270b2e0d5c1858a7b020a1d9c2068919073630f43c7816505b1043e01385970f520d742df810f02e61a3a087c02b0b7e02ec3d481c5021d01160be853c804f01141ae876d008a050406c81ad009e009c0f2804306ae01743d48c3d081905060008140835b4c549bb81e482831db4022802b009e004c0d089eb0aee286425f8ff6808b1db401381c9035a00ac02781cf02820114007801725aa0f8c0e1864926c24ff20a0c489090615648b340458026011415282ad00ca50f2022c0450282151c2b981d380b60aaa0e7c04f035a12fa0e4c151035a013c06c92711f5212ec8b0866d005609d4009830117fa068482d9055205e13dc24d80330be207b415441ad8056013c3d480270d1e1a2409d812502e70fdc1dc4125854a513c15640d981b200ac02780130eda009c09282490b6e06b48b38261231a09343b487a918a9049601580d9004e0c04027801306ba174c188825f0a8e34dc15640d9809e0364092802a81b305cc24380d9009e21d48b081c906ba076c12541c9809e00ac43a9161039209240e7889b18aa46320e7c001203e41641768e528393010c61e85b7089e0f84a30918c82e716545ff927b0861049625f83b904ce16fa087c683058d04163988766811f09b43038271133a0c32020d18902d200ec28e402b8056004c0208145044a1e3c0f283570d860d749d081a70b2e0c2c01f916b005209e43bc805b1f4d01060208151083e150a020c02b00260794101835712ae165c5b28041011e03463bc8542811f165c1224041802a1ea404785bf001214f432086430eb6085c09f82010cc2231a015c0410055017616084210d0d00ae02e804f0056020c0ed814102a205141aa9257111e150a015c05d009e49c41ab835d24561db480b9461089e074c2ca81d906164c5406884ff231a152c3d4846b0392172c0158a7b2386172457e40d186ba48ac3b6804f0416147202ec04f0026034410281fd0416010402e851d03c1017604b81db0a8e068402e85d081a30344020c0410909034600980d10bce034c0828175021e076c2cb83570a7a0db4016410f82ea27ac0a8853a820b132c0bf876d03aa084a069c169050903463ce804fa4e2014c11380d1009e03e405c80b701e6041442c80130bae034c3638a8913d606ac000810f0eda0d5c0d0835d0842152c2c5922a821f001c36686d50dc21b440838b6100d60bcc2128125021e4f5c0b08af0824b)) (q (ReplayFast.packedGroup 6 0x14c006816f0c6e22cc7ea86f50286078409c8207094a2bda0a1c0d503a20c4c10a82712716008a09cc00111663f540f08207002a2bdc7f283e71126057a097c76100a6005c98c816f0ec6056c0a18107025e058c09c85b5036220d41ff82c91035058e00b931902b609140a18107087a04bc02986490c4e203c1e594250555057e01788c9110221bc590851f2576057c52f412f801a04ba083c15b087a001c02981070fe9050e2f88761000e1d8c4be8700825f091403ac00700a6032c47a4017802e1d843ad83fb0812117c6838075002e04bc09c85f112fa150c003916108b904e621094470026516c324843d0c4e23cc15b4075802e04bc00987610eb6190c3208f0500ea197c25b83fb0812125c1f7941480eb06c4806401780ea1a0c32180130ec2190421e8217035a0ee409785390b22103c00b89ac80eb12fc0ad843d097e001c09785430a8201d42c88527017a203c0b184bc825f004c3b0876314de0b8c2ee8fd5059a04bc29b8591130e0f2c1fd84bf101e03f4073412f980a09dc1fd83cb08110496228928f103d041e32586f909a21772078c47101e21382075c4e312a25022072d4511165038e09c8aff0b062c22067c25d0969032e0aa898309ae0f52015c12f005501260248b54815724342718356811f2194199408d8a6e14d4905404f8eba0802022c0130b72170c1cb402f895650d2015c1bf003d003e4a8826503dd000e007802b000240a4007800300021c3c812400f80560004001800f008a0034981802f0a92014c36e808d011e013c16a8ab9010606540bd80ab0e1e05046e940ab80a605046eb409da0da1c3c834408f80024bac9ff8ab907660bb4387906c811b014c02fc12506b9000e0178003260600344528001001e01140068003005600bc2a4805300be0a94156826326c22c7469b893106b20af41b58f0f123e270c203846d12a61a0c342820123d64d6438085930a29017e000805f001e000c022801303ce02342a08249048e0034381895102ea1d3450c82650462069c04e8dc903b205ec42084ed204502360f393030006003c02282030a821c0c50c8dc902f629d202fc003008a05441a59482805f0114017900928d100be0d480450056003ca3484af1fb21894132802e809f3ee43878fbc8093032c5334045808a1a2c66f800f001a01243bf86610cb620b40584049a606014c0018a2d11ea02cc0228001001e004c34787990982260402f8e530f3a4b5461e80290b5600ec1564045a606000c0008053145a003c00684c11316011403482ab055a23d40598fe507e6113c0a14045891a00040298a2d0b62220c3e3898d01d100ae001930300a600ac0228a2d00921a2c8048689091a1e64260804f00bf19f4000800d11ea02cc99887c7110616bc2c18698809f000c9818053098212340008a2d001e003447a80b304a216c4027887f1106055440187c724f603a41578069055a08fc07286dd05dd01269818003008a00040298a2d0056003c009800d0bde1674524864d082e23d497981cd0166012493d898100be1a1422d80b103aa1c1202fc0530026116472983e326420ec402f8c3d0b560a92024c00d0b3a014c00985ef082e2924001892b02a24c0c0228a2d0056003c33e83b90d1e1e64000800d093e3b0c02480e5203e1b740bd8c1c809300041568069183901160228151069e000ca414045801e0114156805302ce07940018cbe808b000ca0e8540805700ac01ac0130d9e1b8c266402b806a196c330800f00061e1c3bf8013001a012404694690056011415f84cd12564a9c2f9868b0f9a006a046c0350cc2003c00181c50f0e1dfc981800d016205942f9940d020d0116009800f0006196c006802b099a24ac2f9868b055a2564022404986a2012201ac661001e000c3c3877f006a0d442898049869e520c05840358cba196c33080030026003401a846f0a161b3c3a182bf0c9a1e1c34587c30f9a306201ac0530cb6197c330800f0f0e1dfc2f785f3054a02c4a3482bf1e1e422c071402b8b7a1b3c01540038006004c2de85cb0b8a2382001c00310a200342ce400390a2014c00980030d060a5c38a86f9006a003c006835d0be220b431381d3077100d60a8800d001e214425987ad2606014c0098035012a3f5495f8a6f0dea1bcc23a81250be222e40e693850c4e305c60c8001073900d6007835100a60a941ec82ac801f004c0078907001e1eb40098035019e0124219845b0c4a18a49c2808e8093003c00980cf006a1eb49818049012a3f5495f88b924ba1be42f888712362023c00084c706ba06f41ad81d709860de2024c00f051211a401ac0150011003e11681712606003c00a805313fe231c7f2400f845a09a401a8049015618a47c385f1001e02340e640ab845a4c0c01a80490002014c80494692406469c227819c80930004330930300a6463493d80c70092092c3e14049a6060004029893f002a48ac18491a6806b4c0c00680010cc2014c49f843f006a463493d80c7234e02cc49f843b15f61e7c0754035845a00d48d0835300920d5201ac0350c520c0c981822d000209a41b483370676480c161943b0ca2027c1ae91a703ae329201ac2af087e4c0c006822d00021984029893f0d121a2c80488b70f321234a3484c1015600d42d880eb15f60d4c43e81f115d60cac41387230729092e00687d7127e) (q (ReplayFast.packedGroup 6 0x25bc3708ab8825f000423b890e8257152c1ab4125a82a326c004411d824a04ac39a8b0f153a04bc5858053143a04743948c8103e21c4443f412f82562c3c0928a9d075e00048e88b028257049454e812b0b0a2c0a095c00102562c2c0928a9d025e287405783d315f231f44768a5c825f4c6457c412b9bfe2be2092d20115f1047608e8a1d09522c0a08ec0531616129c58141138f3e4f4a065c01f019615d45cf411194d2044454181091502044c08b9201003d045e1d7821d0b0e18ec2a887750c89044e08484ab15010446534810900024c6423c80aa821337fc534410588a60d0a071cb0501c6161c2b1801e804f009c7074101800200340f4801e81ff00040f481e5003d03c650b8b0501c62bfc11187210c4103be2ce81cc819716342bd8b98815712fc012408788fa3fda014c57d0052021c8c340a5a62e0832043c0a502fd018e246916119c62902028c117058a11c407f404da2b6105416782e71c8500f6000802480730004812403780b6073a012cff7201a00e4761902f004a415c01f803d200200dc82d841d04b23e1201bc0391d8600f48178025007e415c0288015000e064401b84e909e6479c82983a50aae0efa01bd02f20ae00dc0268bb102010146817803704ea0144026403d804a00f41a6905a807b40bc01c8ec320ae009401f803709fa013413a82bb020100e601e818f002a018c043905b00f2004c81780cb0bce00e427b905503b610640a7403981563cc40c78015205e00e482b82750099032e0558f31031e0054043905b205e00e482b82750c7e414c278804c8157021c82d905708c23e14806902f10361c3c1a5900106c21c949709052810f0d440124063831e00f4042805b1035009679880251fee063c00a84a1193a016440d93610c1243940318e5305a23ed40b7885480c7061417a402585160094761404da05e177c0318ec31fee102c40d805b01de416c80680250e1e08dc11f803f010e16247c281050156407c026817909ea414c35781270a425024273802919e210ac108404d80b6021c39981c9272603c4084804d02ee0c6453792bf0bb60cf4377861f0dd5013602d87330e7e013434e82df019504260b282df05b903c62f382271a2a02dc07840ef80c63b0c7fb881b00b64034012823f007e0d34043858901563e12031cff7103610b40c7806320b614441a7835100d6128417988a71035018e0c7801500f200f4817900d193a1c3c40d81091e6216241a58f8520021a041b0872520a604740778e0300c606140d3814e8213403411f887b09421fc418d8899065a414a082c2071b9e009481783fd207600fc02d8951010e10440fb831502da238c20c40259fee0094798902f0e4e1fc444c810520b61fb442f85ed025635dca0b941520a6145c08984f302e613245e28545037215e45e19054820b415c806902f1e6217b438785671aee414ca0b9040804b415c8068f31205e1c9c3f888990fe620ec2f680370bee009482d870f03e6467c27e85b30cde1cfc31c91bd20b10096798902f1aee016c30482a50942021c0bc801110ba009482940aba0ae4004055905b083a40ba055c24f05560a94028901f015617f48008361022209d4286902f006e0ff481d8681020a095c1798109102e0cc41c483d7257a219a084c0370f9e04dc1d48b3f08962cda082c1110ffe1ff43e78815026e0ea419840518be602ac1508f85201a09d4274902f09e6414c35180510e0e142ca1b800d19fe04d4092815e80a3407c817803720ae177c8008cc300a205e4a09881a80a30d8408885fd070a208441288230fee04243e7889700fa095c19881310c320144066865503360e2c0dd87e7100e0bfa055c12b23ce403482b82a11f0a4004082905506c204ac80f81c1015600343708cff155a12bc0d140aba03e0a847c2900d20020d840978143095e0dbc05589eb0631050e806814316962abc18092011155050e80f85f320aa40343a590590286058c1d58aa9154e0f0c6ff81f904f9058e82a901f0e9641641808b95000648042db9377063a0e841eb8b3482872ab4a248301000504be36b86db27622cfa082c12b20b624d4409404f8eae013a055c3c507861df40fd837280ab149c29085150dc217bc3d984dc802f3a0c74e86e907fa0f2c745400f820e005c00680c119fe003c0558f7d048e0414174808500aa016c09783050002243a097cf7d0be21d8c0838cff00261d8405d8c7711723ea4313848b032904160838017001a030467f800f0ec21d8c155814301763f5419740ab820e005c00680c119fe003c00987610eb604bc9fe82ab015626dc0a180bb005a0be462a828d0c4e04146164143860a00041f9412fa6c202ae2878280801f041c3b1812f001e17c40bd93fc801f02ac67f812f020e1d843b181630c4618a4313800f267e3ea42e18013028634dc498941502f6091c1508291032b12e440d417b9a6e004c25082630645058e055812f020e004c0b18b83146d058e1908c4708de099418a415f8002267c80f40ab825e003400987610eb61d8c3218641027621cc26685ad146e0b5c12380aa825f041c3b1812f054a0ab41318139a87a0d72097c5f1027204bc08391610ec212fc2f8800d008a004c1478629018226ba0a1c47f055504e631182e0825f05a40098576820f041c3ad8761002e4c643b18007025e136c373815b088e) (ReplayFast.packedGroup 6 0x484005903f20ca3e24825906720c6395482e85fb025a08cc30e84230d2e1ef2090c23b09be01e403f80f901fa05440ef411f80a6027c4078787008201dc07c870b02963062068c3cd0a81027e25e8041077201dc02784df00f201fc07c80f501fa001c872890b0a5218242bf809f0a1e4afc301870a813f145421386d706961282020c23b009e137c03c807f01ea03f40038053024211c4051809f008214942a08a6f257e203c17b8ad70a5a255203bc07702b600340b780fd000e014c04985910a1e30cc407811f01a21af423084fa823f05bc11d84df000e16a425e87791215034641f842480ef05bc027876c80831414020404f8252013c08f8076809f137c03c807f01ea03f40b787b702b61d74172804f025e0d3406884fe825f03f43db800d09be01fc07a80070dc214fc0b78cff001e17bc0948c9d01f20d4c23080a9038626b2094c1290daa1eda094c0f9116e03f407c84df00fe01e436a86db00021f0c23083511342180c0ce85a101fd047e07c850d0a2203fc07c81198002110a08ac7a50caa19fc43c82d28043408c8028021005d042e15881b32816066c1d487710fb503ae27480eb08a903a618c839f05b9038e41b8618817709849a6406d8c52067a035c05b030d01760a2805c800b00145cd8001095602ac5b0806d022208840028b9b000201ac9e88655198e2e72036c005173612ac0714005800a4fb45b0400580a6290c088806f000212b40028883023e1f1c074805300d900160298a43095a00145148113173a02ec5cf41018b4216046e84005800a4ec45b0406d80061cf2002cafd173a01b40808053148601c430b80010f46088c21b85b1018e032444080051002464c1278b61053e4fb41bf8110820301b4029855c80db04545b08afd1736133c03683c715fa042c5cd84cf023201b4071c007020101b65ce8001022201b411082d301c6290a08cc10b022b12ac5cd410b8f622d82050c0a122c2040625f803c81434e4c57b402f82ca001c51a802f095a01a40008b770202084a017c243055a05940038a350202090c124802f16ea00d41238b77000205943cb8ab7022a2de415585c71c962ae43208757034602840854115806a00041d78e4a82172d8408a810b005e2dd208ac165000e02cc51a410b801250943f2410181662d82017c165000e28d4258822316ee19bc8f1802f0c22220c44f867b0c7a2d82078c339025103be51681cb130500de3758365006d00ae0f2802a81c7195403540d983662d9a069c053164902fe0d0810704f102669a4938e812f014c248408394320052020c007097a149429d403580a60304000804300a602fc04c8053008602fc04b80130f3a179c01a8041044a0ef404185c512ba156a041c04300a6004c3ce80bf012e034c06c90091a724e1461e808306920d5c5de824901b200d434493470a1a0c0206cc00d008207b4021805300261a14915859d149220b43ce80bf08b6179c04b80d9044a0ef4069870481b3014c02180bf000202660018d371d9d010634585f1006a010c34787a900a61a2c7cf8013187a292449981b1007900d632d896b001a00d4151868a806b014c341803512d61984a31800101060d5c02080d923ae0264001890481b31a4c4f58787270a19842de824901b208944d2922281b3000c217404180a6020c01a83570f0e1984a31896b270a010c28e81d90f3a082c02085bd0492154c2a5800902d20052020c053008625ac0ec829b010600d41ab866123ae010419d81570aca0aaa01ac96b001a000432d87870086014c04185f3177a0d3402080350d4603647cf8c190132000c08a40d9801a1932023c543008e1f7a052c48d0149006624685988023004400c404b840a012a050c239074502263c282a680cf0cdc0db4063843a0faa02cc2390231012e0fc8146804f40f47c1904501123ffa00bc01522d6005c0c7835c802f005c32580270201005e013810100a6004c02580270bde1e841e781410c9a167400b82070c4a188c314828300ce04c431780e3070d012e01385ef00b2012c34183b9006e02841c8405980c6137c02c40638bc6004c00a8027040e012c1e38001079e005c6528aec8097137c25f4027802a001c013804b00b31a1425f404b8bde005402c8007004e04dc097804b0c4a11a4826404b847217bc10c80d925e6073427583b8804f000402c85ef002a001c3188137004e1c5c08585331936009452087a103fe006a013c015000e04dc31887a100b217bc0978027031e08e43598637079e167404a80ef255a09c420b92f303de216c274850703a2157c033806300962344078834505260e1c4968f3b1d5615c4104412f847217140978270826f016431884610eae1d742478219002617bc0458341025f172c35288f08203137c3d080010ec617bc0458141031e04bc0508ca5020104be62a801a82170d1c3724095802617bc2ce864d0506042a00bc053040e04c404581890322063c3dd86270142312421a83910b7217bc0d28137012a050c97c896f025e005a0a1c4c528bd04de02981a50c4e1eec21a8c49011606240c8818f026e06ac97c83bb0456318497184c528be14ba09bc11d0002014c4b7813595723922098c4a31331028600982cd0142312432f82b5134204c409d85388143014c0508008826300040298013059a197c15a81ad001a081c08e8539135a)))) (q (q (ReplayFast.packedGroup 6 0x8148c58053287a0024280827327fa142437c804e8023002c01780330d0a197c007804d0916037c1058053002612cc58e85410012100418f852326b2134c10088ef0afa010c1568a5904d5002e017865f001e013424580db01be004c09e80110a6e02541ab800f005e01348c5865f0916036c06f8013027a207400b80810022259c2ce8b7d0be214dc04a92bf04e612cc2248205024e0cf41148c1900ba002c0758048802300bc32f800f009a122c06d801301be04f440e801708920204019868503fa0f241058205231629242ce806d043e01442f88519009e105c1f487050a66148c60c86e500220082028cb7d0e9a0ce407885390a0e0ed2026c6270c9a17bc02980450be2017a025c0810209011600b802a8067003c47f402f801e0ee447f402b8002003c7f24029808a0a3a007c00f1fb60024007802b10c1008607480010041003e019800f08c2182401580530282292401485ef068100a60298033001e118402d8138801f00cc00b865f0056003c34280290c4a24ea007c033002e003c15240298402149c035400f8066003ca0b802b0b39003e0078033007e014c02d80130be250f4015831707224c82007c033007e005c029805b062a062432f8013032200a40fa943d005613842408123024e197c6b4834d19be4b9c19e803503ba0c644da800f005e3e8428a403380960aac025804d0be2326c293865f0056004c02785f10c9a05341f18032809f1a1426a404d855a012e02588c70011012e32f802b00a6004c14680e101ba4d3431485290a420fb48be837326b61a1417d820103de064c1cc85f10bde23a44368001052e05842b0811d026a25bc02c8b6e8067091c2c5402b8026190c015865f006600240328c1b092d00ce015865f0c86004c02d80170276125c1668c1b056a14e2015c7a900a6004c7ed800900b6005c0a082cd287a04ec044832518a60fc46788dff0eb61d5c019852100561154017404980a61cf473b8dff05b9009e51688f50fae1f42011c005020611849a6820c801f05240f3400d8cd6065a002c00f0ad6009c007931900920014003805300a215042a1800d02de041c915897700aa008a006c049001e4c6405f802700a21db400385430a82013c1dc800d000a0004003883124fe1ce40ce804a801b035c024800f001a03ec8eb83c12716010c93d85bd05ca154c4a8854a8097469c466402786ba003c02480512632056c00680070a86054c03b816f0772009c07d84b50186242c472402780a6001c4d68961004e0132024c091010e018c00680530092012c5c48b53157a1e8c06c4049810e00340038063009601842a4898300921e940d988f480c3021c006806300c20d7c03a40618096000404982af001a001c031889304ea123404b943510fa201432a8115198e0bfc17e80cd00fa0e0c3fe404b801e021c049816f02b6001c04f80d50a920c4413082b904760a1c2a1804f00ee012c030409f810e018c00680070a82296403a4093801e0144048800f02b64a64031800d000e014c04980d307aa3eec55e8b5302162d9a049c00f02b64a64031800d000e024c0aa8fbb012f2c543d28a9f03662c6a049c00f02b64a64006800700c6001424680931f7601d2049c6550002224c0498b5505a60ac420140938caa0004663406399fe003a027c76d0a1e0d5a007d393091a003c00680630126045c02980a1009e0ebc00280530c96096c6f74093800e224c000848d00a62a5c55e863b003e1bb4441889f1d59003e9c9800f001a018c9c98afb000e224c00080531ec612342d88883113e096c7564063a7260004006809700c6014c7b1800711261234325864f0b5e220c44f867b000a078a031c0531ec6025c0068007112609d4246800f012619d443f8abd0fba200c42788a9075e161c03193630e3e0ebc2468b67077202d4056846505e2119c231818b0e4d024e003805314e5003600687b724020034029825b000240dc0028914812300144c34087800202440498086812f014c12d4093844e00143bd8227047203cc05c80b70126326c032830e812700147f24087812e0244028809f000e00149c58fe5010e326c29880930b02228a04fc097012201440028d31000e3f9418d8e712796326c0ce8531038e032c04988a2812f01443db409180a2001402982070556000404b864b122d014636a805080ef25f41944051817e00b2027c00700a63632013c6110c2a0472007c05317150016000800f09be014401686f50de63274422804f257e03d40028a6f231a1e9c058824908de03e403b80fd09fe01e446586f70e361c1c13a800700a60ee4407842901ce02444d68819004e043a028c0f9000a014c32587c2804f0ff4013400f8002014c007864b00a1003e00280f90f86003c00684df00fe03e400289ad193a140c98c801b08c217c41a580a900e9003e00384df001e013c07c805306ba03fc26c8b8280ef001426f83ad0b52481a028c00510a501063c488f8800b08ec02784df00f201fc07a80fd000a08f40538051134211841ac400580ee05bc11d804f09be01e403f80f901ea03f4020809f041e06bc051859f00a2115445f85150009027e1dc823b000e014c04f880f01a2014c04f880f097a0ee411d8175079a137c03c83b900a6027c4078667231609cc08f823b00fe01043c388d908ce01dc0b7804f01f2001c2a181c507a2) (q (ReplayFast.packedGroup 5 0xb41e682b325aa183c061827f10b208d4286838e800f0004002802519c2003498c8007002a0004002802502e200c200ac00d0002001411c846109be01fc98c8025003208340188c9b0a4e0e4c07b800502b6162c2e6801a801b001c00a800d0033001447f400d800a01fc017820d01ae327403c80190cae2dfc0068001000e33842a0890b0726020c07b822f00660acc3c3802b0072090480c40338dd60dda00ccc9d00f201fc017820d01ae00040038ce10a82242c018822f019e0062018c00700a6110200cc22f003100be002803c804f002c08d401d801604ca00bc027003a002c490801102fa002c4a4817d001622dc00e818f02fa007400b822500ba3adc33180c50f4216f40954017891a00749f68031002e00749f6802f0016014c45785bf00660b6a00bc01300161e8403d90090b8e005c18c4031806e0004005803127c6406481282410a1a05742d0403182fa009c0178001001619bc1ef8207203240947bf829d006224e481485fd07ca1c3c0714037891a00749f6817d0002002c01f80370082002c0f48199158101060f3834d20324094811829d1ff607a42ef8208807f002c3b54037803a4fb4009800b063200dc3d0807b2012005a01bc01d27da014c16d831902fa00bc0058357067a0cfc019808d0a6e11541d34033800201a40bb821305da0272013c17d08c2002c45b401d804200cc01a800b004e002c02993e31a6e00cc01f84610ba224c44bc80850052007408880370f620d9c4d6403380a6022c008848d00164f8c8048275054a059c6ff8041291e4f2c64d86890a2e1e6401980010212150c18d84e9275206040c1800311ea007c33a835f00ce16b443e808f133e18d441382af071a2d32019c00b00650106029816700160104013c027023101062a184e900a6022c13a81670016000402082ea8067009c45f402f801617e401a88cc80570c644dc897e804f15a4005805327c640240348021003a1ea43d8802f000600ac01389b9063100be029800b00ae11ca015c0530116002c00e87b10f3200849f18069000603bc623808526c200fc65f835c805306c41dc803c8043002c4284017907a4d4a008c00b0d15003ea1c800b801e004c017865f00661a1400586430c820b340088045027600a429c84f9056a05ac25b81eb027e1cbc910899506ad00460058013059a150c09d80150055002e01780330d0a197c007804d2316122c06f800b0b3a00443c2801704e6168c3fa401780a61ccc0044011802e003c017804d0cbe122c10580330b3a004400580df01b6014c009804f052e17c42f7927f0646011a00bc02f00661674005865f001e013424580df03fa) (ReplayFast.packedGroup 4 0x14cc60c844d1145003e002802f16d212b451488830f8e1e8c1118001183a03b45af80c701922c6c00a919304be02ec93e8001001e462c7f286330025003e8c9825f001e005c09280310a66040200ac02f095a28a444187c70446000407680c916361e8c60e8b5f002a2d9a002c02f16d212b451488830f8e220443787a304460004088801d00de006c1838c1d06ce031c0648b5f1636106c4c7866b000a1f6447d401d822200bc1118001007200742568b69234e006a00ec03915da04440178223000212b40128b6b0f3e044c60e888316be1f1c07680c9163600745b3800500e64df200ac41307ce005201bc0af005d009636a8025006d00b6005802c807f002c8044039853200ba01bc00100190056002937c801b003400a4023801a008a009c013009500ce00688468063004c405402f801a28c2016c65f26e500ae00680c0800f001c0a04025801616fa011c0b3016a282a00dc67711061f1c04c401982d2005c5914015a2c202aa002c005097d00360008007000a3fda003c001000a0094006800700a6083405289cb07990036003800500a60f2c3c9800d002a29bc017820d056622dc3e180230dd50056006801300a6001c1e5879300020014012820d0d921b643e1827b0889003600980070796137c03c807f0002001407b8025041a))) (q (ReplayFast.packedGroup 3 0x5c0018d811c9e101472b4003800e000c01d83dd0b81000e0f68003001200cc9148013002a00aa009c003001214cc00080dd1fc9000e0008ecf000625aa004c543000e004c00488c7059500560038019044a11ac0044013835a043493e809b002600d41ae40138cc2317412a4007802a001c0094015802600d415640138026005c1558001001600547ed802d033a001200ac0170595004e00b82ab0002086c008400f800237fc006400580020034010802f095a00045b48005001e2bb403881590426005459d80370032007a007c001001a00bc00084ad000a003c034803d001200a432f8027007e3f9418d93cb1936) (q (ReplayFast.packedGroup 1 0x2c00187c2800f001c00b94190179001e0048691240630cc0da847b283237fc0108007002e000c072818d00260f6ca3a401380460012004c0012832) (ReplayFast.packedGroup 0 0x20034001800f0009000e003800300161262003c011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36752 : (runProg 6 (evenMask 217) (s36752,get4 s36752 0) p36752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h48 h86 h88 h90 h92 h94 h98 h100 h102 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R Z7494 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R Z4740 u32 32),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1824 36),Z6042,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2632 113),Z6849,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z181,Z3760,(R (R (R Z7640 u92 92) u94 94) u116 116),Z181⟩,⟨Z976,(R Z5026 u102 102),Z976,Z976⟩,⟨Z2016,Z6264,Z2016,Z2016⟩,⟨Z2885,(R Z6993 u98 98),Z2885,Z2885⟩⟩,⟨⟨Z401,Z4056,(R Z7752 u98 98),Z401⟩,⟨Z1155,(R Z5282 u102 102),Z1155,Z1155⟩,⟨(R Z2158 u44 44),(R (R Z6496 u94 94) u98 98),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3062 127),Z7169,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4444,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5742 u32 32),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u48 Z2361 48),(R Z6717 u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3251 127),(R (R Z7310 u88 88) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,(R (R Z7516 u88 88) u94 94),(R u65 Z29 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4802 u32 32),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1893,Z6096,Z1893,Z1893⟩,⟨(R u49 Z2719 49),(R Z6906 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z7669 u92 92),(R u65 Z233 65)⟩,⟨Z999,(R Z5093 u102 102),Z999,Z999⟩,⟨Z2040,Z6334,Z2040,Z2040⟩,⟨(R u113 Z2943 113),Z7023,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4116,Z7780,(R u65 Z447 65)⟩,⟨(R u22 Z1194 22),(R Z5458 u32 32),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u108 Z2217 108),(R Z6544 u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3127 63),(R Z7199 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4520 u32 32) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1495 u94 94),(R Z5802 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6752 u92 92),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),(R (R Z7359 u98 98) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R (R Z7536 u88 88) u116 116),(R u65 Z66 65)⟩,⟨(R u22 Z876 22),(R Z4868 u102 102),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1929,Z6148,Z1929,Z1929⟩,⟨Z2781,Z6939,Z2781,Z2781⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3878,(R Z7703 u94 94),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R Z5147 u32 32),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,(R Z6368 u88 88),Z2083,Z2083⟩,⟨(R Z2989 u26 26),(R (R Z7085 u88 88) u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),Z4172,Z7817,(R u90 Z491 90)⟩,⟨(R u90 Z1271 90),(R Z5603 u32 32),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6592 u116 116),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3184,(R (R Z7235 u92 92) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z690,(R Z4552 u32 32),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5868,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6786,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3341,(R (R Z7423 u92 92) u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,(R Z7556 u88 88),(R u65 Z128 65)⟩,⟨Z950,(R Z4955 u32 32),Z950,Z950⟩,⟨Z1946,Z6210,Z1946,Z1946⟩,⟨(R u127 Z2841 127),(R (R Z6972 u92 92) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4002,(R Z7732 u94 94),(R u79 Z346 79)⟩,⟨(R u22 Z1090 22),Z5214,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2131,Z6436,Z2131,Z2131⟩,⟨(R u90 Z3010 90),(R Z7124 u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4326 u32 32),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1343,(R (R Z5718 u32 32) u102 102),Z1343,Z1343⟩,⟨Z2343,Z6670,Z2343,Z2343⟩,⟨Z3217,Z7258,Z3217,Z3217⟩⟩,⟨⟨(R Z720 u94 94),Z4652,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1729,(R Z5992 u98 98),Z1729,Z1729⟩,⟨(R u49 Z2545 49),(R Z6827 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,(R Z7458 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R (R Z7503 u88 88) u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4755,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1831 36),(R Z6062 u98 98),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2636 113),(R Z6866 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3764,(R (R Z7645 u92 92) u98 98),(R Z191 u100 100)⟩,⟨Z980,Z5033,Z980,Z980⟩,⟨Z2028,Z6286,Z2028,Z2028⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6999 u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z405 u88 88),Z4076,(R Z7758 u98 98),(R Z405 u88 88)⟩,⟨Z1174,Z5306,Z1174,Z1174⟩,⟨(R u108 Z2166 108),(R Z6510 u94 94),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3073,(R Z7177 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u108 Z600 108),Z4464,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1447,(R Z5750 u32 32),Z1447,Z1447⟩,⟨Z2365,Z6722,Z2365,Z2365⟩,⟨(R u127 Z3255 127),(R Z7316 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7521 u88 88) u94 94),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),Z4811,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,Z6112,Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6910,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z3847,(R (R Z7685 u92 92) u116 116),Z244⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5116 u32 32),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u48 Z2045 48),Z6342,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2953 113),(R Z7042 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,Z4132,Z7793,Z455⟩,⟨(R Z1207 u32 32),(R Z5463 u32 32),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2224 108),(R (R Z6558 u98 98) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3140 63),(R (R Z7204 u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4531 u32 32),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1508 22),(R Z5810 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z6757,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R u127 Z3292 127),Z7387,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R Z7540 u88 88),Z88⟩,⟨(R u90 Z905 90),Z4877,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1933,Z6166,Z1933,Z1933⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6947 u88 88) u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R (R Z7709 u94 94) u116 116),(R u15 Z308 15)⟩,⟨(R u22 Z1078 22),(R Z5162 u102 102),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2105,(R Z6386 u88 88),Z2105,Z2105⟩,⟨(R u90 Z2995 90),(R (R Z7092 u88 88) u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4188,(R Z7830 u116 116),(R u90 Z499 90)⟩,⟨Z1287,(R Z5623 u102 102),Z1287,Z1287⟩,⟨Z2303,Z6604,Z2303,Z2303⟩,⟨Z3196,(R Z7240 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z695,(R Z4604 u102 102),Z695,Z695⟩,⟨(R (R Z1656 u88 88) u94 94),Z5958,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R Z7435 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R (R Z7564 u88 88) u116 116),Z141⟩,⟨Z961,(R (R Z5003 u32 32) u102 102),Z961,Z961⟩,⟨Z1978,(R Z6224 u116 116),Z1978,Z1978⟩,⟨(R u127 Z2850 127),(R (R Z6979 u92 92) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z376,(R Z4016 u102 102),(R Z7737 u98 98),Z376⟩,⟨(R u22 Z1094 22),Z5241,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2136,(R (R Z6452 u92 92) u94 94),Z2136,Z2136⟩,⟨(R u63 Z3019 63),(R Z7129 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4344,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1381,(R (R Z5723 u32 32) u102 102),Z1381,Z1381⟩,⟨Z2348,Z6698,Z2348,Z2348⟩,⟨(R Z3226 u94 94),Z7270,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4672,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1770 36),Z6004,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2549 49),(R Z6832 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7470,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R (R Z7508 u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4765,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6070,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u36 Z2664 36),(R Z6881 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R (R Z7650 u92 92) u98 98),(R u1 Z201 1)⟩,⟨Z984,Z5042,Z984,Z984⟩,⟨(R u48 Z2032 48),(R Z6302 u92 92),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2911 u88 88) u116 116),Z7009,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4086 u102 102),(R (R Z7766 u98 98) u116 116),(R u1 Z414 1)⟩,⟨(R Z1180 u88 88),(R Z5432 u32 32),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2178 108),(R (R Z6524 u94 94) u116 116),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3094 u44 44),Z7186,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4480 u102 102),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1470,(R Z5790 u102 102),Z1470,Z1470⟩,⟨Z2380,(R Z6737 u94 94),Z2380,Z2380⟩,⟨(R u127 Z3259 127),(R (R Z7332 u92 92) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7525 u88 88) u98 98),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4850 u32 32) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6125 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),(R Z6920 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z262,Z3860,(R (R Z7691 u94 94) u98 98),Z262⟩,⟨(R u22 Z1025 22),(R Z5127 u32 32),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u48 Z2050 48),(R Z6350 u88 88),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2961,(R Z7054 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z480 u26 26),(R Z4146 u32 32),Z7799,(R Z480 u26 26)⟩,⟨(R Z1256 u26 26),Z5506,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2271 108),(R Z6566 u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3154 127),(R Z7208 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4541 u32 32),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1523 u26 26) u32 32),Z5817,(R (R Z1523 u26 26) u32 32),(R (R Z1523 u26 26) u32 32)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R Z6767 u92 92),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u127 Z3299 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R Z7545 u88 88),(R u1 Z102 1)⟩,⟨Z925,(R Z4910 u32 32),Z925,Z925⟩,⟨Z1937,(R Z6190 u94 94),Z1937,Z1937⟩,⟨Z2806,(R Z6951 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3915,(R Z7716 u94 94),(R u79 Z328 79)⟩,⟨(R u22 Z1082 22),Z5173,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2112,(R Z6396 u88 88),Z2112,Z2112⟩,⟨Z3002,(R Z7111 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z504 90),(R Z4211 u32 32),(R Z7849 u116 116),(R u90 Z504 90)⟩,⟨(R u90 Z1334 90),(R Z5656 u32 32),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2319 u47 47),Z6626,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3200,(R (R Z7245 u94 94) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z704,(R Z4620 u102 102),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5970,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6802 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z7442 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3733,(R Z7590 u98 98),(R u36 Z160 36)⟩,⟨Z967,(R Z5007 u32 32),Z967,Z967⟩,⟨(R Z1999 u47 47),Z6232,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2871,(R Z6984 u94 94),Z2871,Z2871⟩⟩,⟨⟨Z380,Z4028,(R Z7741 u98 98),Z380⟩,⟨(R u22 Z1102 22),(R Z5261 u32 32),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2144,(R Z6466 u92 92),Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z7139,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4360,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1389 u92 92),(R Z5730 u32 32),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u48 Z2352 48),(R Z6704 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3232 63),Z7281,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4692,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1812 u100 100),(R Z6018 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2574 113),(R Z6838 u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3493,Z7484,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R (R (R Z7512 u88 88) u94 94) u98 98),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z4776,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1874,Z6086,Z1874,Z1874⟩,⟨Z2669,Z6901,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R Z7660 u92 92),(R u65 Z225 65)⟩,⟨Z988,(R Z5064 u102 102),Z988,Z988⟩,⟨(R u36 Z2036 36),Z6316,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2921 49),Z7015,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4098,Z7774,(R u65 Z437 65)⟩,⟨(R u22 Z1186 22),Z5453,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2203,(R Z6532 u94 94),Z2203,Z2203⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7192 u98 98),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z620 15),Z4504,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1491,(R Z5797 u102 102),Z1491,Z1491⟩,⟨(R (R Z2395 u102 102) u112 112),Z6747,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3264,(R (R Z7350 u94 94) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R (R Z7530 u88 88) u98 98),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4854 u32 32),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1925,Z6136,Z1925,Z1925⟩,⟨Z2767,(R Z6934 u92 92),Z2767,Z2767⟩⟩,⟨⟨Z284,Z3868,(R (R Z7696 u94 94) u98 98),Z284⟩,⟨Z1064,(R Z5142 u32 32),Z1064,Z1064⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6360 u88 88) u94 94),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2977,(R Z7071 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R Z485 u26 26),Z4160,Z7804,(R Z485 u26 26)⟩,⟨(R u90 Z1264 90),Z5597,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6578,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3165 127),(R Z7213 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R Z4546 u32 32),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5845,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6779 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R (R Z7408 u88 88) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7550 u88 88),(R u65 Z117 65)⟩,⟨Z940,Z4922,Z940,Z940⟩,⟨Z1942,Z6198,Z1942,Z1942⟩,⟨(R u63 Z2826 63),(R Z6957 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3980,(R (R Z7727 u94 94) u116 116),(R u79 Z340 79)⟩,⟨(R u22 Z1086 22),Z5186,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2119,(R Z6406 u94 94),Z2119,Z2119⟩,⟨(R u90 Z3006 90),(R (R Z7118 u94 94) u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z513 15),Z4318,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5678 u102 102),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2329,Z6658,Z2329,Z2329⟩,⟨Z3209,(R Z7249 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z712,Z4638,Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5984 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R (R Z6819 u92 92) u98 98),Z2541,Z2541⟩,⟨Z3439,(R Z7449 u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z173,Z3741,(R (R Z7634 u92 92) u94 94),Z173⟩,⟨Z972,(R Z5021 u102 102),Z972,Z972⟩,⟨Z2006,(R Z6248 u92 92),Z2006,Z2006⟩,⟨Z2880,(R (R Z6989 u94 94) u116 116),Z2880,Z2880⟩⟩,⟨⟨Z392,Z4044,(R Z7747 u98 98),Z392⟩,⟨Z1136,(R Z5266 u32 32),Z1136,Z1136⟩,⟨Z2154,(R (R Z6482 u92 92) u116 116),Z2154,Z2154⟩,⟨(R u127 Z3051 127),(R Z7155 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z565,Z4368,Z565,Z565⟩,⟨Z1402,(R Z5737 u32 32),Z1402,Z1402⟩,⟨Z2357,Z6712,Z2357,Z2357⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7296 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4724,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z6030,Z1817,Z1817⟩,⟨(R u49 Z2595 49),(R Z6844 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3500,(R (R Z7489 u88 88) u92 92),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R (R Z7498 u88 88) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4742 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1825 36),(R Z6046 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2633 113),(R Z6853 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z184,Z3761,(R (R Z7641 u92 92) u94 94),Z184⟩,⟨Z977,(R Z5028 u102 102),Z977,Z977⟩,⟨Z2024,Z6272,Z2024,Z2024⟩,⟨Z2888,(R Z6994 u98 98),Z2888,Z2888⟩⟩,⟨⟨(R Z402 u88 88),Z4062,(R Z7753 u98 98),(R Z402 u88 88)⟩,⟨Z1167,(R Z5283 u102 102),Z1167,Z1167⟩,⟨(R Z2162 u44 44),(R Z6498 u94 94),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3063 127),Z7173,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4448,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z5744 u32 32),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u48 Z2362 48),(R Z6719 u92 92),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3252 127),(R Z7311 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R (R Z7518 u88 88) u94 94),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4804 u102 102),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1894,Z6098,Z1894,Z1894⟩,⟨(R u113 Z2727 113),(R Z6907 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R (R Z7670 u92 92) u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5095,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u48 (R u36 Z2041 36) 48),Z6336,(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨(R u113 Z2946 113),Z7032,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4120,Z7781,(R u65 Z449 65)⟩,⟨(R u22 Z1195 22),(R Z5459 u32 32),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u108 Z2218 108),(R Z6548 u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3128 63),Z7200,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4522 u32 32),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1496 u94 94),(R Z5804 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6753 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7361 u98 98),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R Z7537 u88 88),(R u65 Z67 65)⟩,⟨(R u22 Z877 22),(R Z4869 u102 102),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1930,Z6156,Z1930,Z1930⟩,⟨Z2790,(R Z6943 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3879,(R Z7704 u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R Z5158 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,(R Z6373 u88 88),Z2084,Z2084⟩,⟨(R Z2990 u26 26),(R Z7088 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z496,Z4180,(R Z7820 u116 116),Z496⟩,⟨Z1273,(R Z5605 u32 32),Z1273,Z1273⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6594,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3190,(R Z7236 u92 92),Z3190,Z3190⟩⟩,⟨⟨Z691,(R Z4592 u102 102),Z691,Z691⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5872,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2530 113),(R Z6790 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z7427 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R (R Z7561 u88 88) u116 116),(R u65 Z129 65)⟩,⟨Z951,Z4959,Z951,Z951⟩,⟨Z1948,Z6218,Z1948,Z1948⟩,⟨(R u127 Z2846 127),(R Z6974 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z349,Z4004,(R Z7733 u98 98),Z349⟩,⟨(R u22 Z1091 22),Z5219,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2133,(R Z6440 u116 116),Z2133,Z2133⟩,⟨(R u90 Z3011 90),(R (R Z7125 u94 94) u116 116),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4328 u32 32),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1355,(R (R Z5719 u32 32) u102 102),Z1355,Z1355⟩,⟨Z2344,Z6672,Z2344,Z2344⟩,⟨Z3220,(R Z7262 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R Z721 u94 94),Z4656,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1730,Z5994,Z1730,Z1730⟩,⟨(R u49 Z2546 49),(R (R Z6829 u94 94) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,Z7459,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R (R Z7504 u88 88) u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z4757 u32 32),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1834 36),(R Z6064 u98 98),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2645 u116 116),Z6867,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z192 u100 100),Z3765,(R (R Z7646 u92 92) u98 98),(R Z192 u100 100)⟩,⟨Z981,Z5035,Z981,Z981⟩,⟨Z2029,Z6292,Z2029,Z2029⟩,⟨(R (R Z2908 u88 88) u116 116),Z7002,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z406,(R Z4078 u32 32),(R (R Z7763 u98 98) u116 116),Z406⟩,⟨(R Z1176 u88 88),Z5310,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2168,(R Z6518 u94 94),Z2168,Z2168⟩,⟨Z3075,(R Z7178 u98 98),Z3075,Z3075⟩⟩,⟨⟨Z602,Z4468,Z602,Z602⟩,⟨Z1452,(R Z5751 u32 32),Z1452,Z1452⟩,⟨Z2366,Z6724,Z2366,Z2366⟩,⟨(R u127 Z3256 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R Z7522 u88 88) u98 98),Z35⟩,⟨(R u79 Z789 79),Z4812,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1912,(R Z6114 u88 88),Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R Z6914 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3848,(R (R Z7688 u94 94) u98 98),Z247⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z5118 u102 102),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨(R u48 (R u36 Z2047 36) 48),Z6344,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R u113 Z2955 113),Z7046,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,Z4140,(R Z7794 u116 116),Z459⟩,⟨Z1235,(R Z5474 u102 102),Z1235,Z1235⟩,⟨(R u108 Z2225 108),(R (R Z6560 u98 98) u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3151 127),(R (R Z7205 u88 88) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4532 u32 32),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1509 22),(R Z5814 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R Z6761 u116 116),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u127 Z3294 127),Z7394,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R Z7542 u88 88),(R u1 Z89 1)⟩,⟨(R u90 Z910 90),Z4880,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1934,Z6174,Z1934,Z1934⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6948 u88 88) u94 94),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3884,(R Z7710 u94 94),(R u15 Z309 15)⟩,⟨(R u22 Z1079 22),(R Z5163 u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2107,(R Z6388 u88 88),Z2107,Z2107⟩,⟨Z2997,(R Z7094 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z500,Z4194,(R Z7831 u116 116),Z500⟩,⟨(R u90 Z1322 90),Z5652,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2312,Z6608,Z2312,Z2312⟩,⟨Z3197,(R Z7241 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z696,(R Z4610 u102 102),Z696,Z696⟩,⟨(R (R Z1657 u88 88) u92 92),Z5960,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2534 113),(R (R Z6796 u88 88) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z7437 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3716,(R (R Z7565 u88 88) u116 116),(R u36 Z150 36)⟩,⟨Z964,(R Z5004 u32 32),Z964,Z964⟩,⟨Z1983,Z6226,Z1983,Z1983⟩,⟨(R u127 Z2852 127),(R Z6980 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,Z4018,(R (R Z7738 u98 98) u116 116),Z377⟩,⟨(R u22 Z1095 22),(R Z5247 u32 32),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2141,(R (R Z6456 u92 92) u98 98),Z2141,Z2141⟩,⟨(R u63 Z3023 63),(R Z7131 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4348,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1382,(R (R Z5724 u32 32) u102 102),Z1382,Z1382⟩,⟨(R u48 Z2349 48),Z6700,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3227 u94 94),Z7274,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4676,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1771 36),Z6006,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2550 49),(R Z6833 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,(R Z7471 u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R (R (R Z7509 u88 88) u92 92) u116 116),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),Z4769,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6072,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2665,(R Z6887 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z207 1),Z3774,(R (R Z7651 u92 92) u98 98),(R u1 Z207 1)⟩,⟨Z985,Z5050,Z985,Z985⟩,⟨Z2033,(R Z6306 u94 94),Z2033,Z2033⟩,⟨Z2912,Z7010,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),(R Z4088 u102 102),(R (R Z7767 u98 98) u116 116),(R u1 Z415 1)⟩,⟨Z1181,Z5436,Z1181,Z1181⟩,⟨Z2181,(R Z6526 u94 94),Z2181,Z2181⟩,⟨(R Z3096 u44 44),(R Z7188 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z612 u92 92),Z4484,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1471,(R Z5793 u102 102),Z1471,Z1471⟩,⟨Z2381,(R Z6738 u98 98),Z2381,Z2381⟩,⟨(R u127 Z3260 127),(R Z7336 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R (R Z7527 u88 88) u98 98),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4851 u32 32),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6126 u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),(R Z6921 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3861,(R (R Z7693 u94 94) u98 98),(R u22 Z263 22)⟩,⟨(R u22 Z1031 22),(R (R Z5139 u32 32) u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2066,(R (R Z6354 u88 88) u92 92),Z2066,Z2066⟩,⟨Z2965,(R Z7058 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z481,(R Z4148 u32 32),(R Z7800 u116 116),Z481⟩,⟨(R Z1259 u26 26),Z5507,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2272 108),(R Z6568 u98 98),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3162 127),(R Z7209 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4542 u32 32),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,Z5825,Z1553,Z1553⟩,⟨(R u49 Z2511 49),(R Z6768 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u112 112),(R (R Z7401 u88 88) u98 98),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R Z7546 u88 88),(R u1 Z104 1)⟩,⟨Z926,(R Z4912 u102 102),Z926,Z926⟩,⟨Z1939,(R Z6192 u94 94),Z1939,Z1939⟩,⟨(R u63 Z2814 63),(R Z6952 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3922,(R Z7719 u94 94),(R u79 Z331 79)⟩,⟨(R u22 Z1083 22),Z5177,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2113,(R Z6398 u88 88),Z2113,Z2113⟩,⟨Z3003,(R Z7112 u92 92),Z3003,Z3003⟩⟩,⟨⟨(R u90 Z505 90),(R Z4212 u32 32),(R Z7850 u116 116),(R u90 Z505 90)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),(R Z5660 u32 32),(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨Z2326,Z6628,Z2326,Z2326⟩,⟨Z3201,(R Z7246 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z706,Z4624,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5974 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R Z7443 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3735,(R Z7615 u116 116),(R u36 Z161 36)⟩,⟨Z969,(R Z5009 u32 32),Z969,Z969⟩,⟨(R Z2001 u47 47),Z6234,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2872,(R Z6985 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z383,Z4032,(R Z7742 u98 98),Z383⟩,⟨Z1129,(R Z5262 u32 32),Z1129,Z1129⟩,⟨Z2145,(R Z6470 u92 92),Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z7146,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4362,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1390 u92 92),(R Z5731 u32 32),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2353,(R Z6706 u116 116),Z2353,Z2353⟩,⟨(R u63 Z3234 63),Z7288,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4700,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1813 u100 100),(R Z6020 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2576 113),(R Z6839 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3495,Z7485,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R (R Z7513 u88 88) u94 94),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z4781,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1879,Z6088,Z1879,Z1879⟩,⟨Z2700,Z6902,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R Z7663 u92 92),(R u65 Z226 65)⟩,⟨Z989,Z5070,Z989,Z989⟩,⟨(R u36 Z2037 36),Z6322,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2926 49),Z7018,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4100,Z7776,(R u65 Z440 65)⟩,⟨Z1188,(R (R Z5455 u32 32) u102 102),Z1188,Z1188⟩,⟨Z2204,(R Z6534 u98 98),Z2204,Z2204⟩,⟨Z3124,Z7193,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4508,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,(R Z5799 u102 102),Z1492,Z1492⟩,⟨(R (R Z2396 u102 102) u112 112),Z6748,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),(R Z7351 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R Z7532 u88 88),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4856 u32 32),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1926,Z6140,Z1926,Z1926⟩,⟨(R u22 Z2768 22),(R Z6935 u94 94),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3873,(R Z7697 u94 94),(R Z294 u86 86)⟩,⟨Z1069,(R Z5143 u32 32),Z1069,Z1069⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6362 u88 88) u98 98),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2986,Z7078,Z2986,Z2986⟩⟩,⟨⟨Z486,Z4164,Z7807,Z486⟩,⟨(R u90 Z1265 90),(R (R Z5599 u32 32) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6580,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u127 Z3166 127),Z7220,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z683,(R Z4547 u32 32),Z683,Z683⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5846,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6782 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z7409 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7551 u88 88),(R u65 Z118 65)⟩,⟨Z941,(R Z4926 u32 32),Z941,Z941⟩,⟨Z1943,Z6200,Z1943,Z1943⟩,⟨(R u127 Z2834 127),(R Z6958 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3984,(R Z7728 u94 94),(R u79 Z341 79)⟩,⟨(R u22 Z1087 22),Z5190,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2121,(R Z6412 u98 98),Z2121,Z2121⟩,⟨(R u90 Z3007 90),(R Z7119 u94 94),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4320,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5688,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2330,Z6660,Z2330,Z2330⟩,⟨Z3211,(R Z7250 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z715,Z4640,Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5986 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6820 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3451,(R (R Z7450 u98 98) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z175,Z3756,(R (R Z7635 u92 92) u94 94),Z175⟩,⟨Z973,(R Z5022 u102 102),Z973,Z973⟩,⟨Z2007,(R Z6250 u94 94),Z2007,Z2007⟩,⟨Z2882,(R Z6990 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z394,Z4048,(R Z7748 u98 98),Z394⟩,⟨Z1148,(R Z5267 u32 32),Z1148,Z1148⟩,⟨Z2155,(R Z6488 u92 92),Z2155,Z2155⟩,⟨(R u127 Z3056 127),Z7157,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,(R Z4428 u32 32),Z579,Z579⟩,⟨Z1403,(R Z5738 u32 32),Z1403,Z1403⟩,⟨Z2358,Z6714,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R Z7307 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4728,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1819 36),Z6032,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2597 49),(R (R Z6845 u98 98) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3501,(R (R Z7490 u88 88) u94 94),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R (R (R Z7501 u88 88) u92 92) u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4751,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1828 36),(R Z6054 u92 92),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2634 113),Z6854,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3762,(R (R Z7643 u92 92) u98 98),(R Z189 u100 100)⟩,⟨Z978,Z5029,Z978,Z978⟩,⟨Z2025,Z6280,Z2025,Z2025⟩,⟨Z2899,(R Z6997 u98 98),Z2899,Z2899⟩⟩,⟨⟨(R Z403 u88 88),Z4064,(R Z7755 u98 98),(R Z403 u88 88)⟩,⟨Z1168,(R Z5284 u102 102),Z1168,Z1168⟩,⟨(R u108 Z2163 108),(R Z6500 u94 94),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3068,(R Z7174 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z593,Z4452,Z593,Z593⟩,⟨(R Z1418 u26 26),(R Z5745 u32 32),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u48 Z2363 48),(R Z6720 u94 94),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3253 127),(R Z7313 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R (R (R Z7519 u88 88) u94 94) u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z4806,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1896,Z6102,Z1896,Z1896⟩,⟨(R u113 Z2731 113),Z6908,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3832,(R Z7677 u92 92),(R u65 Z238 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z5099,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R u36 Z2042 36),(R Z6338 u116 116),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2947 113),(R Z7034 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4124,Z7783,(R u65 Z450 65)⟩,⟨(R u22 Z1198 22),(R Z5461 u32 32),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u108 Z2219 108),(R Z6553 u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3136 63),Z7201,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4524 u32 32),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1497 u94 94),(R Z5808 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6754 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7380 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R Z7538 u88 88),(R u65 Z69 65)⟩,⟨(R Z888 u26 26),(R Z4870 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1931,(R Z6160 u116 116),Z1931,Z1931⟩,⟨(R Z2800 u102 102),Z6944,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3880,(R Z7706 u94 94),(R (R Z299 u86 86) u102 102)⟩,⟨Z1075,(R Z5159 u102 102),Z1075,Z1075⟩,⟨Z2096,(R Z6374 u88 88),Z2096,Z2096⟩,⟨(R Z2991 u26 26),(R Z7089 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),Z4182,Z7822,(R u90 Z497 90)⟩,⟨Z1274,(R Z5606 u32 32),Z1274,Z1274⟩,⟨Z2295,Z6596,Z2295,Z2295⟩,⟨Z3194,(R (R Z7238 u94 94) u98 98),Z3194,Z3194⟩⟩,⟨⟨Z693,(R Z4596 u102 102),Z693,Z693⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5954,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2531 113),Z6791,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z7432 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R Z7562 u88 88),(R u65 Z130 65)⟩,⟨Z952,(R Z4980 u32 32),Z952,Z952⟩,⟨Z1950,Z6220,Z1950,Z1950⟩,⟨(R u127 Z2847 127),(R Z6975 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,(R Z4006 u32 32),(R Z7734 u98 98),Z353⟩,⟨(R u22 Z1092 22),Z5221,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2134,Z6448,Z2134,Z2134⟩,⟨Z3012,(R Z7127 u94 94),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z539 79),(R Z4336 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1364,(R (R Z5720 u32 32) u102 102),Z1364,Z1364⟩,⟨Z2345,(R Z6692 u116 116),Z2345,Z2345⟩,⟨Z3224,Z7263,Z3224,Z3224⟩⟩,⟨⟨(R Z722 u94 94),Z4664,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1737,Z5996,Z1737,Z1737⟩,⟨(R u49 Z2547 49),(R Z6830 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,Z7461,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R (R Z7505 u88 88) u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R Z4759 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1837 36),Z6066,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2658,Z6870,Z2658,Z2658⟩⟩,⟨⟨(R Z193 u100 100),Z3767,(R (R Z7648 u92 92) u98 98),(R Z193 u100 100)⟩,⟨Z982,Z5037,Z982,Z982⟩,⟨Z2030,(R Z6294 u88 88),Z2030,Z2030⟩,⟨(R Z2909 u88 88),(R Z7006 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4079 u32 32),(R Z7764 u98 98),(R u1 Z408 1)⟩,⟨(R Z1177 u88 88),Z5311,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2174 108),(R Z6520 u94 94),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3080,Z7181,Z3080,Z3080⟩⟩,⟨⟨(R u108 Z604 108),(R Z4470 u32 32),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1468,(R Z5752 u32 32),Z1468,Z1468⟩,⟨Z2367,(R Z6728 u116 116),Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R Z7318 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R (R Z7523 u88 88) u98 98),(R u1 Z37 1)⟩,⟨(R u79 Z790 79),(R Z4827 u32 32),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1913,(R Z6116 u88 88),Z1913,Z1913⟩,⟨(R u113 Z2739 113),Z6915,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z256,Z3849,(R (R Z7689 u94 94) u98 98),Z256⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z5120,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨(R u48 (R u36 Z2048 36) 48),Z6346,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R u113 Z2956 113),Z7047,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z460,Z4142,(R Z7795 u116 116),Z460⟩,⟨Z1247,Z5491,Z1247,Z1247⟩,⟨Z2230,(R Z6562 u98 98),Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R Z7206 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4534 u32 32),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z5815 u102 102),Z1510,Z1510⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6762,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3295 127),(R Z7395 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R (R Z7543 u88 88) u116 116),(R u1 Z91 1)⟩,⟨(R Z913 u86 86),Z4901,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1935,Z6176,Z1935,Z1935⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6949 u88 88) u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3885,(R Z7711 u94 94),(R u15 Z317 15)⟩,⟨(R u22 Z1080 22),(R Z5164 u102 102),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2108,(R (R Z6390 u88 88) u116 116),Z2108,Z2108⟩,⟨(R u90 Z2998 90),(R (R Z7107 u92 92) u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z501 90),Z4202,Z7838,(R u90 Z501 90)⟩,⟨(R u90 Z1323 90),(R (R Z5654 u32 32) u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2315,Z6616,Z2315,Z2315⟩,⟨Z3198,(R Z7242 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z697,(R Z4612 u102 102),Z697,Z697⟩,⟨Z1659,Z5964,Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R Z6797 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z7440 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z158,Z3718,(R Z7566 u88 88),Z158⟩,⟨Z965,(R Z5005 u32 32),Z965,Z965⟩,⟨Z1989,Z6228,Z1989,Z1989⟩,⟨Z2855,(R (R Z6982 u94 94) u98 98),Z2855,Z2855⟩⟩,⟨⟨Z378,Z4020,(R Z7739 u98 98),Z378⟩,⟨(R u22 Z1096 22),(R (R Z5259 u32 32) u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2142,(R Z6460 u92 92),Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R Z7133 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4352,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1383,(R Z5725 u32 32),Z1383,Z1383⟩,⟨(R u48 Z2350 48),(R Z6701 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3228 u94 94),(R Z7275 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4684,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,Z6008,Z1808,Z1808⟩,⟨(R u49 Z2551 49),(R (R Z6836 u94 94) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,Z7472,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R (R Z7510 u88 88) u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R Z4773 u32 32),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨(R u36 Z2666 36),(R Z6889 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,(R Z7653 u92 92),(R u1 Z213 1)⟩,⟨Z986,Z5058,Z986,Z986⟩,⟨Z2034,(R Z6310 u98 98),Z2034,Z2034⟩,⟨(R u49 Z2917 49),Z7012,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4092,(R Z7768 u98 98),(R u1 Z426 1)⟩,⟨(R u22 Z1183 22),(R Z5443 u32 32),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2187 u98 98),(R Z6528 u94 94),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u108 Z3100 108),(R Z7190 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨Z1473,(R Z5795 u102 102),Z1473,Z1473⟩,⟨Z2384,Z6742,Z2384,Z2384⟩,⟨(R u127 Z3261 127),(R (R Z7340 u92 92) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R (R (R Z7528 u88 88) u98 98) u116 116),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4852 u32 32),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R Z6128 u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2750,(R Z6929 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u22 Z267 22),Z3863,(R (R (R Z7694 u94 94) u98 98) u116 116),(R u22 Z267 22)⟩,⟨(R u22 Z1032 22),(R Z5140 u32 32),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z6356 u88 88) u92 92),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2966,Z7062,Z2966,Z2966⟩⟩,⟨⟨(R Z483 u26 26),(R Z4154 u102 102),Z7801,(R Z483 u26 26)⟩,⟨(R Z1260 u26 26),(R Z5587 u32 32),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2278 108),Z6572,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3163 127),(R Z7211 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4543 u32 32),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5835,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6776 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,(R Z7404 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R Z7548 u88 88),(R u65 Z115 65)⟩,⟨Z935,Z4916,Z935,Z935⟩,⟨Z1940,(R Z6194 u98 98),Z1940,Z1940⟩,⟨(R u63 Z2815 63),(R Z6955 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3976,(R (R Z7720 u94 94) u116 116),(R u79 Z334 79)⟩,⟨(R u22 Z1084 22),Z5178,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2115,(R Z6400 u88 88),Z2115,Z2115⟩,⟨(R u90 Z3004 90),(R Z7114 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z507,Z4224,Z7851,Z507⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),(R Z5661 u32 32),(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨Z2327,Z6630,Z2327,Z2327⟩,⟨Z3203,(R Z7247 u94 94),Z3203,Z3203⟩⟩,⟨⟨Z708,Z4628,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5976 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6804 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3434,(R Z7444 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z162,Z3738,Z7629,Z162⟩,⟨Z970,(R Z5010 u32 32),Z970,Z970⟩,⟨(R Z2002 u47 47),(R Z6238 u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2875,(R Z6986 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z386,Z4038,(R Z7744 u98 98),Z386⟩,⟨Z1130,(R Z5263 u32 32),Z1130,Z1130⟩,⟨Z2146,(R Z6472 u92 92),Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z7148,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4364,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1392 u92 92),(R Z5735 u32 32),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2355,(R Z6708 u116 116),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R Z7290 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4704,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1814 u100 100),Z6026,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6841 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3496,(R Z7486 u116 116),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R (R Z7514 u88 88) u94 94),(R u65 Z27 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4782,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1885,(R Z6092 u116 116),Z1885,Z1885⟩,⟨(R u49 Z2706 49),(R Z6903 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3828,(R Z7665 u92 92),(R u65 Z227 65)⟩,⟨Z990,Z5071,Z990,Z990⟩,⟨(R u48 Z2038 48),Z6326,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2932 49),(R Z7019 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4104,Z7778,(R u65 Z441 65)⟩,⟨Z1189,(R Z5456 u32 32),Z1189,Z1189⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6536 u98 98),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3125 63),Z7195,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4512,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,(R Z5800 u102 102),Z1493,Z1493⟩,⟨(R Z2397 u112 112),Z6749,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3266 63),(R Z7355 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7533 u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4857 u32 32),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1927,Z6142,Z1927,Z1927⟩,⟨(R u22 Z2769 22),(R Z6936 u98 98),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R Z295 u102 102),Z3874,(R Z7698 u94 94),(R Z295 u102 102)⟩,⟨(R Z1070 u86 86),(R Z5145 u32 32),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z6364 u88 88) u98 98),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z2987 u26 26),(R (R Z7083 u88 88) u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4168,Z7813,(R u90 Z488 90)⟩,⟨(R u90 Z1267 90),(R Z5600 u32 32),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6588,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3175,(R (R Z7227 u92 92) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z688,(R Z4548 u32 32),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5856,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6783 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z7410 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7553 u88 88),(R u65 Z126 65)⟩,⟨Z948,Z4935,Z948,Z948⟩,⟨Z1944,Z6202,Z1944,Z1944⟩,⟨(R u127 Z2837 127),(R Z6960 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3992,(R (R Z7730 u94 94) u116 116),(R u79 Z343 79)⟩,⟨(R u22 Z1088 22),(R Z5211 u32 32),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2125,Z6416,Z2125,Z2125⟩,⟨Z3008,(R Z7120 u94 94),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z518 15),Z4322,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),Z5707,(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨Z2338,(R Z6662 u116 116),Z2338,Z2338⟩,⟨Z3214,(R (R Z7254 u98 98) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R Z718 u94 94),Z4644,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u36 Z1723 36),(R Z5988 u94 94),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2543 49),(R Z6822 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,(R Z7451 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z178,Z3758,(R (R Z7636 u92 92) u94 94),Z178⟩,⟨Z974,(R Z5023 u102 102),Z974,Z974⟩,⟨Z2009,(R Z6256 u98 98),Z2009,Z2009⟩,⟨Z2883,(R Z6991 u94 94),Z2883,Z2883⟩⟩,⟨⟨Z397,Z4052,(R Z7750 u98 98),Z397⟩,⟨Z1151,(R Z5278 u102 102),Z1151,Z1151⟩,⟨Z2156,(R Z6490 u92 92),Z2156,Z2156⟩,⟨(R u127 Z3057 127),Z7159,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4436 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1404,(R Z5740 u32 32),Z1404,Z1404⟩,⟨(R u48 Z2359 48),Z6715,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3249 127),(R (R Z7308 u88 88) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4732,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1821 36),Z6034,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2598 49),(R Z6846 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3503,(R (R Z7491 u88 88) u98 98),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R (R (R Z7502 u88 88) u92 92) u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),Z4753,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1830 36),(R Z6058 u94 94),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2635 113),Z6861,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3763,(R (R Z7644 u92 92) u98 98),(R Z190 u100 100)⟩,⟨Z979,Z5030,Z979,Z979⟩,⟨Z2027,(R Z6284 u116 116),Z2027,Z2027⟩,⟨(R Z2906 u116 116),(R (R Z6998 u98 98) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z404 u88 88),Z4072,(R Z7757 u98 98),(R Z404 u88 88)⟩,⟨Z1171,Z5289,Z1171,Z1171⟩,⟨(R u108 Z2165 108),(R Z6504 u94 94),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3071,(R Z7176 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z595 108),Z4460,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5746 u32 32),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u48 Z2364 48),(R Z6721 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3254 127),(R Z7314 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7520 u88 88) u94 94),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4810,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,Z6110,Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6909,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R Z7683 u92 92),(R u65 Z239 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5115,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u48 Z2044 48),(R Z6340 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2952 113),Z7036,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4130,Z7792,(R u65 Z452 65)⟩,⟨Z1201,(R Z5462 u32 32),Z1201,Z1201⟩,⟨(R u108 Z2223 108),(R Z6556 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3138 63),(R (R Z7203 u88 88) u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4528 u32 32),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R Z5809 u102 102),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6755,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),Z7382,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3661,(R Z7539 u88 88),(R Z87 u98 98)⟩,⟨(R u90 Z904 90),(R Z4873 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1932,Z6164,Z1932,Z1932⟩,⟨(R Z2801 u86 86),Z6945,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z300,Z3881,(R Z7708 u94 94),Z300⟩,⟨(R u22 Z1077 22),(R Z5160 u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2104,(R Z6378 u88 88),Z2104,Z2104⟩,⟨Z2992,(R Z7091 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z498,Z4184,(R Z7827 u116 116),Z498⟩,⟨Z1280,(R Z5607 u32 32),Z1280,Z1280⟩,⟨Z2300,Z6600,Z2300,Z2300⟩,⟨Z3195,(R Z7239 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z694,(R Z4600 u102 102),Z694,Z694⟩,⟨(R (R Z1655 u92 92) u94 94),Z5956,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z6794 u88 88) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R (R Z7434 u94 94) u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3706,(R Z7563 u88 88),Z139⟩,⟨Z960,(R Z4991 u32 32),Z960,Z960⟩,⟨Z1977,(R Z6222 u116 116),Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z6978 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z375,(R Z4008 u32 32),(R Z7735 u98 98),Z375⟩,⟨(R u22 Z1093 22),(R Z5236 u32 32),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2135,(R (R Z6450 u92 92) u94 94),Z2135,Z2135⟩,⟨Z3018,(R Z7128 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z543 79),Z4340,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1366,(R (R Z5722 u32 32) u102 102),Z1366,Z1366⟩,⟨Z2347,Z6696,Z2347,Z2347⟩,⟨(R Z3225 u94 94),Z7268,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),Z4668,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z6831 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,Z7466,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R (R Z7506 u88 88) u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),Z4761,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u36 Z1839 36) u44 44),Z6068,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u36 Z2661 36),Z6873,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3771,(R (R (R Z7649 u92 92) u98 98) u116 116),(R u1 Z200 1)⟩,⟨Z983,Z5040,Z983,Z983⟩,⟨(R u36 Z2031 36),Z6298,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7007,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4080 u32 32),(R Z7765 u98 98),(R u1 Z411 1)⟩,⟨(R Z1179 u88 88),Z5312,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2175 108),(R (R Z6522 u94 94) u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3086,(R Z7185 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u108 Z606 108),(R Z4472 u32 32),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1469,(R Z5789 u102 102),Z1469,Z1469⟩,⟨Z2368,Z6729,Z2368,Z2368⟩,⟨(R u127 Z3258 127),(R Z7319 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R (R Z7524 u88 88) u98 98),(R u1 Z38 1)⟩,⟨(R u79 Z792 79),(R Z4838 u32 32),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1918 u102 102),(R Z6122 u92 92),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z6916,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3854,(R (R Z7690 u94 94) u98 98),(R u22 Z261 22)⟩,⟨Z1023,Z5126,Z1023,Z1023⟩,⟨(R u36 Z2049 36),Z6348,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2958 113),Z7051,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z472,Z4144,Z7797,Z472⟩,⟨Z1248,Z5493,Z1248,Z1248⟩,⟨Z2241,(R Z6564 u98 98),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z7207 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4536 u32 32),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1520 22),(R Z5816 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6765 u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3297 127),(R (R Z7399 u88 88) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R Z7544 u88 88),(R u1 Z92 1)⟩,⟨Z917,Z4902,Z917,Z917⟩,⟨Z1936,(R Z6178 u88 88),Z1936,Z1936⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6950 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3902,(R (R Z7715 u94 94) u116 116),(R u15 Z320 15)⟩,⟨(R u22 Z1081 22),Z5167,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2110,(R Z6394 u88 88),Z2110,Z2110⟩,⟨(R u90 Z3001 90),(R (R Z7108 u92 92) u98 98),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4210 u32 32),Z7839,(R u90 Z502 90)⟩,⟨(R u90 Z1324 90),(R Z5655 u32 32),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2318 u47 47),(R Z6620 u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3199,(R Z7244 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z702,(R Z4616 u102 102),Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5968,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6799 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R (R Z7441 u94 94) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3719,(R (R Z7567 u92 92) u94 94),(R u36 Z159 36)⟩,⟨Z966,(R Z5006 u32 32),Z966,Z966⟩,⟨Z1990,Z6230,Z1990,Z1990⟩,⟨Z2859,(R Z6983 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z379,Z4024,(R Z7740 u98 98),Z379⟩,⟨(R u22 Z1097 22),(R Z5260 u32 32),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2143,(R Z6464 u92 92),Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z7136 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4358,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1388 u92 92),(R Z5729 u32 32),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u48 Z2351 48),(R Z6702 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3229 u94 94),Z7276,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4688,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1810,Z6016,Z1810,Z1810⟩,⟨(R u113 Z2572 113),(R Z6837 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,Z7473,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R (R Z7511 u88 88) u92 92),(R u65 Z24 65)⟩,⟨Z758,(R Z4775 u102 102),Z758,Z758⟩,⟨Z1873,Z6078,Z1873,Z1873⟩,⟨(R u36 Z2667 36),(R Z6890 u94 94),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,(R (R Z7657 u92 92) u116 116),(R u65 Z221 65)⟩,⟨Z987,(R Z5062 u32 32),Z987,Z987⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z6312 u98 98),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R u49 Z2920 49),Z7014,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4096,Z7769,(R u65 Z434 65)⟩,⟨(R u22 Z1185 22),Z5447,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2189,(R Z6530 u94 94),Z2189,Z2189⟩,⟨(R u108 Z3109 108),(R Z7191 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4496,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1490,(R Z5796 u102 102),Z1490,Z1490⟩,⟨Z2393,Z6744,Z2393,Z2393⟩,⟨(R u127 Z3263 127),(R Z7341 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R (R Z7529 u88 88) u98 98),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4853 u32 32),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,(R Z6132 u98 98),Z1923,Z1923⟩,⟨Z2753,(R Z6932 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z275,Z3866,(R (R Z7695 u94 94) u98 98),Z275⟩,⟨Z1063,(R Z5141 u32 32),Z1063,Z1063⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z6358 u88 88) u94 94),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2976,Z7067,Z2976,Z2976⟩⟩,⟨⟨(R Z484 u26 26),(R Z4156 u102 102),Z7802,(R Z484 u26 26)⟩,⟨(R u90 Z1262 90),Z5591,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2284 108),Z6576,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3164 127),(R (R Z7212 u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R Z4544 u32 32),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5838,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6777,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7407 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R (R Z7549 u88 88) u116 116),(R u65 Z116 65)⟩,⟨Z939,Z4920,Z939,Z939⟩,⟨Z1941,(R Z6196 u98 98),Z1941,Z1941⟩,⟨(R u63 Z2821 63),(R (R Z6956 u88 88) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3978,(R Z7722 u94 94),(R u79 Z335 79)⟩,⟨(R u22 Z1085 22),Z5182,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2116,(R Z6402 u92 92),Z2116,Z2116⟩,⟨Z3005,(R Z7117 u92 92),Z3005,Z3005⟩⟩,⟨⟨Z512,Z4244,(R Z7852 u116 116),Z512⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R Z5662 u32 32),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨Z2328,(R Z6644 u116 116),Z2328,Z2328⟩,⟨Z3208,(R Z7248 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z710,Z4632,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5982 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6805 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R Z7446 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z172,Z3739,(R (R (R Z7633 u92 92) u94 94) u98 98),Z172⟩,⟨Z971,(R Z5011 u32 32),Z971,Z971⟩,⟨Z2004,Z6244,Z2004,Z2004⟩,⟨Z2878,(R Z6988 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z390,Z4040,(R Z7746 u98 98),Z390⟩,⟨Z1135,(R Z5265 u32 32),Z1135,Z1135⟩,⟨Z2153,(R Z6480 u92 92),Z2153,Z2153⟩,⟨(R u127 Z3050 127),Z7151,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z562,Z4366,Z562,Z562⟩,⟨Z1393,(R Z5736 u32 32),Z1393,Z1393⟩,⟨Z2356,Z6710,Z2356,Z2356⟩,⟨(R u63 Z3241 63),Z7292,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4708,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1815 u100 100),Z6028,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,(R Z6842 u98 98),Z2594,Z2594⟩,⟨Z3498,(R Z7487 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z7515 u88 88) u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4783,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1886,Z6094,Z1886,Z1886⟩,⟨(R u49 Z2707 49),(R Z6905 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R Z7667 u92 92),(R u65 Z232 65)⟩,⟨Z995,(R Z5091 u32 32),Z995,Z995⟩,⟨(R u48 Z2039 48),Z6328,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2940 113),Z7020,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4112,(R Z7779 u116 116),(R u65 Z446 65)⟩,⟨Z1192,(R Z5457 u32 32),Z1192,Z1192⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6540 u98 98),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3126 63),Z7198,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4518 u32 32) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1494 u94 94),(R Z5801 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6750 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7356 u98 98),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,(R Z7535 u88 88),(R u65 Z64 65)⟩,⟨Z864,(R Z4858 u32 32),Z864,Z864⟩,⟨Z1928,Z6146,Z1928,Z1928⟩,⟨(R u22 Z2773 22),Z6937,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3875,(R (R Z7702 u94 94) u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),(R Z5146 u32 32),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6366 u88 88),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z2988 u26 26),(R (R Z7084 u88 88) u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z489,Z4169,Z7814,Z489⟩,⟨(R u90 Z1268 90),(R Z5601 u32 32),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6590 u116 116),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3177,(R Z7231 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z689,(R Z4550 u32 32),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5867,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6784,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3335,(R Z7412 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R (R Z7554 u88 88) u116 116),(R u65 Z127 65)⟩,⟨Z949,Z4953,Z949,Z949⟩,⟨Z1945,Z6204,Z1945,Z1945⟩,⟨(R u127 Z2840 127),(R (R Z6971 u92 92) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4000,(R (R Z7731 u94 94) u116 116),(R u79 Z344 79)⟩,⟨(R u22 Z1089 22),(R Z5213 u102 102),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2130,Z6420,Z2130,Z2130⟩,⟨(R u90 Z3009 90),(R Z7122 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4324,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1341,(R (R Z5717 u32 32) u102 102),Z1341,Z1341⟩,⟨Z2342,(R Z6664 u116 116),Z2342,Z2342⟩,⟨Z3215,(R Z7255 u98 98),Z3215,Z3215⟩⟩,⟨⟨Z719,Z4648,Z719,Z719⟩,⟨(R u36 Z1725 36),(R Z5990 u98 98),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u49 Z2544 49),(R (R Z6826 u92 92) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z7454,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z179,Z3759,(R (R Z7639 u92 92) u94 94),Z179⟩,⟨Z975,(R Z5024 u102 102),Z975,Z975⟩,⟨Z2010,Z6260,Z2010,Z2010⟩,⟨Z2884,(R Z6992 u98 98),Z2884,Z2884⟩⟩,⟨⟨(R Z400 u88 88),Z4054,(R (R Z7751 u98 98) u116 116),(R Z400 u88 88)⟩,⟨Z1153,(R Z5280 u102 102),Z1153,Z1153⟩,⟨(R Z2157 u44 44),(R (R Z6494 u94 94) u98 98),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3061 127),Z7162,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4440,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1414,(R Z5741 u32 32),Z1414,Z1414⟩,⟨(R u48 Z2360 48),Z6716,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3250 127),(R (R Z7309 u88 88) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4736,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1822 36),Z6040,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2610 49),(R Z6847 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7492 u88 88),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36752 ok36752)
