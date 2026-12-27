import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s36496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 8707709970787567370278) (lf 57349)) (node (lf 1269903) (lf 13691846680) (lf 1269903) (lf 1269903)) (node (lf 118760746303684) (lf 8855419057754612645974) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255348851) (lf 9002812823478508863496) (lf 8255348851) (lf 8255348851))) (node (node (lf 1188963496839159814) (lf 3408255) (lf 7305757431078695960632) (lf 1188963496839159814)) (node (lf 25841409253391) (lf 9150548916650155622428) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610195) (lf 860278798225293332) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956054201) (lf 7231871351402665394188) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11745222791) (lf 1135014320159031342) (lf 1098986069003403332) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 131955757547606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 1098983323848310826) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 9002758786880050085908) (lf 2023615) (lf 2023615))) (node (node (lf 48932092846101) (lf 138548129792016) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980123837) (lf 963875879145603136) (lf 16980123837) (lf 16980123837)) (node (lf 7449976939) (lf 1098993765584617535) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 891806189405683748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 3293529) (lf 1062940778773151782) (lf 1204359)) (node (lf 1319057) (lf 131948912214040) (lf 1319057) (lf 1319057)) (node (lf 129206509461643) (lf 860288693024784392) (lf 129206509461643) (lf 129206509461643)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 5033385995) (lf 13691543576) (lf 909828286778523704) (lf 5033385995)) (node (lf 8781505959233624260750) (lf 12214501430) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 1062930883168428052) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 6936804511016068513804) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805715085) (lf 13691846851) (lf 972888577166475338) (lf 10805715085)) (node (lf 66524279136281) (lf 9297996782744185028662) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 882810542942093372) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 9002839851673342902292) (lf 2105585) (lf 2105585))) (node (node (lf 12550643867) (lf 963882480107700240) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 963883583377424462) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1941613) (lf 6567671468958578475016) (lf 1941613) (lf 1941613)) (node (lf 3195187) (lf 101162049536036) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 8707746001783609655338) (lf 2483200005)) (node (lf 56628540203047) (lf 119857237147676) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062962225558880396) (lf 1062924286098661384) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 9002956938666584981512) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206973497100812292) (lf 963877533110681628) (lf 8707746011679214305340) (lf 1206973497100812292)) (node (lf 12282388627) (lf 12885590080) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 118760074313764) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599029) (lf 7748515293456293724172) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161207443) (lf 981897981551394894) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 1117004869988712502) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 107764958167108) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 7748524305053594992660) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799962124) (lf 963856087935844376) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459212463387459588) (lf 1080977173957705806) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1135039063399416012) (lf 7453151213295266594824) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3350935) (lf 1062957271447273508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 7969822200036403380274) (lf 4765048839)) (node (lf 1400875) (lf 112163609083932) (lf 1400875) (lf 1400875)) (node (lf 184725470298128) (lf 909832137485139980) (lf 184725470298128) (lf 184725470298128)) (node (lf 66528306077785) (lf 9002677717688710758412) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 1671331) (lf 1098981670956892220) (lf 1171471)) (node (lf 16443220153) (lf 14362968150) (lf 16443220153) (lf 16443220153)) (node (lf 16846119123) (lf 945860936248999974) (lf 16846119123) (lf 16846119123)) (node (lf 1056887) (lf 747678904554389524) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 963849490866044944) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 9150566947541339553850) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 1062958370959122502) (lf 7047274535) (lf 7047274535)) (node (lf 3277083) (lf 1098959680724336660) (lf 3277083) (lf 3277083))) (node (node (lf 12684861581) (lf 864791188308672536) (lf 12684861581) (lf 12684861581)) (node (lf 12027736546106338197510) (lf 963883575726997582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 74773770305544) (lf 16040911023) (lf 16040911023)) (node (lf 3260743) (lf 1098997064119549988) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548869) (lf 3375445) (lf 7969876236634862157862) (lf 548869)) (node (lf 1564815) (lf 131954818023448) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 12818571300) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 7748461248061741924360) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731907717) (lf 3539327) (lf 9002857885863061717048) (lf 9731907717)) (node (lf 11142328850567594852390) (lf 13423198254) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135158293) (lf 860290892853379092) (lf 64327135158293) (lf 64327135158293)) (node (lf 1121531563521802424) (lf 8707610877302113878028) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187857) (lf 963877534855512118) (lf 7969939304621831503942) (lf 1187857)) (node (lf 135802102669463) (lf 136354072559706) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777825) (lf 909832140035276850) (lf 1777825) (lf 1777825)) (node (lf 8658067569) (lf 7969759133148945661972) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107210772) (lf 918836588229115920) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 532543) (lf 9150548936441364922432) (lf 532543) (lf 532543)) (node (lf 8255266891) (lf 1062968272133914712) (lf 8255266891) (lf 8255266891)) (node (lf 3309863) (lf 1098971775351734308) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3490139) (lf 6936804527508742930474) (lf 1597579)) (node (lf 352291) (lf 1117010363385823256) (lf 352291) (lf 352291)) (node (lf 8634058123378647646346) (lf 891817738707189768) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724936103172250681444) (lf 882780300735184904) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403029131) (lf 117658683621400) (lf 945857083797553208) (lf 10403029131)) (node (lf 1581201) (lf 138550679928886) (lf 1581201) (lf 1581201)) (node (lf 135804250415303) (lf 105014769303588) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 7748461250260765179916) (lf 16846119099) (lf 16846119099))) (node (node (lf 1543675923) (lf 131954818441328) (lf 9003074068540780544074) (lf 1543675923)) (node (lf 1405189058262908952) (lf 864791189650931766) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925351) (lf 972882535489667132) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 7969840197942238478356) (lf 3195139) (lf 3195139))) (node (node (lf 12550627467) (lf 1135019265948090384) (lf 12550627467) (lf 12550627467)) (node (lf 17248559293) (lf 131954818023508) (lf 17248559293) (lf 17248559293)) (node (lf 1639378441600868458) (lf 7305541231908302716936) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3326259) (lf 891816085010481188) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 909820590197129258) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 8855220867485170778140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302181903) (lf 666609717040283660) (lf 5302181903) (lf 5302181903)) (node (lf 16712130791) (lf 1062924286098735112) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720907) (lf 1135014318951071772) (lf 891816087292264508) (lf 86321394720907)) (node (lf 16308920467) (lf 136352327729216) (lf 16308920467) (lf 16308920467)) (node (lf 12691900403601495457816) (lf 129749620351012) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16980598973) (lf 7453376395475658784780) (lf 16980598973) (lf 16980598973))) (node (node (lf 7748434236364146507923) (lf 119859854393428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 1116992771199762486) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 1062957271447494724) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 7748542319452104507412) (lf 3326221) (lf 3326221))) (node (node (lf 10537361557) (lf 12482723864) (lf 10537361557) (lf 10537361557)) (node (lf 125907840344261) (lf 131955086458964) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584211023) (lf 8707529810309797806088) (lf 7584211023) (lf 7584211023)) (node (lf 3506497) (lf 108858631045156) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3506553) (lf 882803390479368242) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 1117002669220626460) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618231379) (lf 972882532268441612) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943320) (lf 828739301008506892) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301739535) (lf 1335380) (lf 7748542345840383574084) (lf 5301739535)) (node (lf 134153036562610) (lf 16913105020) (lf 134153036562610) (lf 134153036562610)) (node (lf 1126020317460381850) (lf 1062940778773078054) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007711) (lf 909808493555646484) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 900805697044971536) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 1117002671636545600) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 972888583004946506) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 828753594659684388) (lf 3490077) (lf 3490077))) (node (node (lf 778273) (lf 100061195714584) (lf 778273) (lf 778273)) (node (lf 113812943986823) (lf 8043744299713359953998) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129856946281) (lf 8707610875103090622472) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195211) (lf 7231925408891845099558) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 7453376409769309945894) (lf 155659)) (node (lf 4362346525) (lf 13690896408) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 860264503768612872) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 9002839845076273135624) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 878307490117713936) (lf 7969876246530466807864) (lf 1138699)) (node (lf 11745452175) (lf 119858445107246) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 909832138022010900) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 7305676342096147333132) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140957193) (lf 107214866645050) (lf 972886378143219782) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 138555109113976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 1062954527366152242) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 6936804515414115024916) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 864770298930003984) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 9298276011418640646208) (lf 1581247) (lf 1581247)) (node (lf 15906726091) (lf 129755190755432) (lf 15906726091) (lf 15906726091)) (node (lf 3244331) (lf 1062947375842476068) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3162467) (lf 828755796904312874) (lf 1089541)) (node (lf 1466531) (lf 100066027552796) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 945860934235734024) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114419) (lf 891787499989942280) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624270987) (lf 10469269532) (lf 8707836081472738623544) (lf 13624270987)) (node (lf 1466419) (lf 12482936890) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 107764957872164) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 9002839847275296391180) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3422740499) (lf 117661435084835) (lf 1098993765584797778) (lf 3422740499)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 891820491177246788) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 7305793440084505690132) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 9298122862643030704144) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 1117010368754810966) (lf 614467) (lf 614467)) (node (lf 132507057873101) (lf 9002641686692668473352) (lf 132507057873101) (lf 132507057873101)) (node (lf 3277113) (lf 103361072824356) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 8707809052178392956970) (lf 13221666949)) (node (lf 15503581351) (lf 7896026204447548293148) (lf 15503581351) (lf 15503581351)) (node (lf 130855776895174) (lf 860280996711710732) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577880247) (lf 6124985642184786214924) (lf 16577880247) (lf 16577880247))) (node (node (lf 112709673787525) (lf 12214362166) (lf 7969939299124273365052) (lf 112709673787525)) (node (lf 8929061901273685835922) (lf 1638484) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136903762043081) (lf 134148203995172) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249050861) (lf 945832894541742092) (lf 17249050861) (lf 17249050861))) (node (node (lf 10182728842672787832836) (lf 1135026965952036954) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648923) (lf 864793388674187322) (lf 103916399648923) (lf 103916399648923)) (node (lf 6778560549) (lf 909835982755938374) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 7969939277134040809492) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 13825064984) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878649893058) (lf 1080981572004216918) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 110620845065368920025317422) (lf 801715503818375176) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3195205) (lf 1062960569982205988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 9002902918560800620594) (lf 13355901063)) (node (lf 129204361715851) (lf 1080976071224852508) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222074355730) (lf 76972794044428) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445145505848) (lf 909804095509135372) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301723143) (lf 16107462768) (lf 7969939303522319876164) (lf 5301723143)) (node (lf 134153036562580) (lf 131955220676686) (lf 134153036562580) (lf 134153036562580)) (node (lf 16980336845) (lf 860290894329774122) (lf 16980336845) (lf 16980336845)) (node (lf 2105595) (lf 1062930883167944724) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 13422952464) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1423172670715281436) (lf 963882483328925760) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1108016365720617126) (lf 1062960575552520266) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440927) (lf 909818389160312868) (lf 3440927) (lf 3440927))) (node (node (lf 778267) (lf 109964048203800) (lf 778267) (lf 778267)) (node (lf 7896134315035445444742) (lf 9298140911126400680014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8657969261) (lf 7969759126551875895304) (lf 8657969261) (lf 8657969261)) (node (lf 3342667) (lf 7231952430489609371686) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 9002956955159259398182) (lf 1204357)) (node (lf 10805813393) (lf 113255335444504) (lf 10805813393) (lf 10805813393)) (node (lf 113813212455051) (lf 74773166325768) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315731) (lf 7969840191345168711688) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 1335320) (lf 7969885253729721565240) (lf 5033271307)) (node (lf 16040452239) (lf 102266795671606) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 972882532805312532) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 7305712370893166362636) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956877) (lf 927848738507571264) (lf 9003074066341757288518) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 9150666020136072118318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942147) (lf 105015709335608) (lf 942147) (lf 942147)) (node (lf 17249050817) (lf 7748461254658811691028) (lf 17249050817) (lf 17249050817))) (node (node (lf 6107389979) (lf 981894679593959440) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 119860459274330) (lf 1581121) (lf 1581121)) (node (lf 16846250187) (lf 1099008064269221996) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 891813885987192868) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 846770195413827626) (lf 4630585349)) (node (lf 1315106069256880132) (lf 13691486236) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906480325) (lf 972852292678778888) (lf 15906480325) (lf 15906480325)) (node (lf 16980549861) (lf 8707773004689676255240) (lf 16980549861) (lf 16980549861))) (node (node (lf 7453250302387237781643) (lf 878301993364799516) (lf 9003074058645175894072) (lf 7453250302387237781643)) (node (lf 11289920815357227327522) (lf 138550948364346) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1108004270018969750) (lf 111063492804644) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020102025499227619436) (lf 846753702739410956) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10403094675) (lf 131955087138928) (lf 9003074076237361938520) (lf 10403094675)) (node (lf 16711688377) (lf 981894682144096310) (lf 16711688377) (lf 16711688377)) (node (lf 1990819) (lf 945863686705791044) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 882786897804951572) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 819740897712504856) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 1117024662405972080) (lf 1663171) (lf 1663171)) (node (lf 139104396091597) (lf 6789068426640514777096) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506491) (lf 909834881834975268) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543577607) (lf 3277173) (lf 1098971775352242218) (lf 1543577607)) (node (lf 1515687) (lf 864776895999770652) (lf 1515687) (lf 1515687)) (node (lf 1071970524325265550) (lf 882810539720867852) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9150697582724241866934) (lf 7748299120674179547148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918813498284261508) (lf 12885450816) (lf 972880880585080892) (lf 918813498284261508)) (node (lf 12685041813) (lf 16644636792) (lf 12685041813) (lf 12685041813)) (node (lf 67626072694811) (lf 860290894061338662) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980549821) (lf 9002983962463372509196) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537312389) (lf 819734300642705424) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 1117004870257147962) (lf 102816351084699) (lf 102816351084699)) (node (lf 134156258156740) (lf 972886377539240006) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424537) (lf 972858890352525332) (lf 3424537) (lf 3424537))) (node (node (lf 12684894365) (lf 16107044888) (lf 12684894365) (lf 12684894365)) (node (lf 1026932878448541828) (lf 1135026966556016730) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194287) (lf 891787497707962376) (lf 16175194287) (lf 16175194287)) (node (lf 3342661) (lf 1062964968028782628) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13745036271623) (lf 3506557) (lf 1062947375842918450) (lf 13745036271623)) (node (lf 1053937981793255562) (lf 963856087936303132) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089988771729391762) (lf 1098983321835044876) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775325369) (lf 1062926485121433612) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745239183) (lf 16912769148) (lf 972885278631592004) (lf 11745239183)) (node (lf 65424633258023) (lf 14630469716) (lf 65424633258023) (lf 65424633258023)) (node (lf 1679517) (lf 945860936517435434) (lf 1679517) (lf 1679517)) (node (lf 2056439) (lf 7231871355800711905300) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 117657408552976) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107357) (lf 927847081992372288) (lf 12685107357) (lf 12685107357)) (node (lf 1621361843598311524) (lf 972892974609006674) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178789) (lf 1098969576328445988) (lf 3178789) (lf 3178789))) (node (node (lf 1319063) (lf 981890277923356696) (lf 1319063) (lf 1319063)) (node (lf 119310502125765) (lf 1135026961187029076) (lf 119310502125765) (lf 119310502125765)) (node (lf 17248952557) (lf 7453286321284087955464) (lf 17248952557) (lf 17248952557)) (node (lf 3260753) (lf 7231970444888118886438) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90117) (lf 3277139) (lf 9002857875967457067046) (lf 90117)) (node (lf 1564827) (lf 13422460952) (lf 1564827) (lf 1564827)) (node (lf 110514207752328) (lf 9150566962934502342742) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852679251) (lf 6936804508817045258248) (lf 7852679251) (lf 7852679251))) (node (node (lf 1188963496839159812) (lf 3441023) (lf 7969840217733447778360) (lf 1188963496839159812)) (node (lf 61026049810471) (lf 100067235512366) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369429) (lf 860280997248581652) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284696) (lf 7305658327697637818380) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892706439) (lf 112163273752630) (lf 9003074065242245660740) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 136353804124246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 860290894866645042) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 6789167512429386874900) (lf 1958079) (lf 1958079))) (node (node (lf 31338296188937) (lf 7084369458605781860368) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980091037) (lf 1116998268757901376) (lf 16980091037) (lf 16980091037)) (node (lf 8255283307) (lf 1098993770618060882) (lf 8255283307) (lf 8255283307)) (node (lf 3326245) (lf 945849385739436068) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3342681) (lf 1098969576328986662) (lf 1597575)) (node (lf 1581217) (lf 136347495596056) (lf 1581217) (lf 1581217)) (node (lf 8634058124478226456770) (lf 860290892048072712) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528306159701) (lf 7453367386077380771848) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5033517067) (lf 13691805720) (lf 8707773031077955321912) (lf 5033517067)) (node (lf 1581231) (lf 117659958689846) (lf 1581231) (lf 1581231)) (node (lf 103367511432038389123694614) (lf 1098983322371915796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315707) (lf 7231952416195958210572) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805715081) (lf 13423370324) (lf 9002983996548232970314) (lf 10805715081)) (node (lf 66524816023577) (lf 900825490804703286) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 882808887433527356) (lf 1990885) (lf 1990885)) (node (lf 2105537) (lf 7231970434992514236436) (lf 2105537) (lf 2105537))) (node (node (lf 14698127515) (lf 981896878617214992) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 981897981886939214) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314408036) (lf 6789032397843495747592) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227955) (lf 1062950674377408548) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 9002893906963499352106) (lf 4630683653)) (node (lf 56628540137479) (lf 131951865233436) (lf 56628540137479) (lf 56628540137479)) (node (lf 1695823) (lf 1098983321566609416) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 972852293282758664) (lf 7986798679) (lf 7986798679))) (node (node (lf 1206980094371930122) (lf 981891931620196380) (lf 9002893916859104002108) (lf 1206980094371930122)) (node (lf 16308953267) (lf 117660629778496) (lf 16308953267) (lf 16308953267)) (node (lf 66526426882073) (lf 118753631862820) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067245757) (lf 882782499758440460) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013756563) (lf 1135020368882270286) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487963) (lf 8043708257722201391158) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047258181) (lf 107759119622212) (lf 7047258181) (lf 7047258181)) (node (lf 3457291) (lf 7969885233938512265236) (lf 3457291) (lf 3457291))) (node (node (lf 10478020865789331144716) (lf 1116978477548142616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1459221259480481796) (lf 1117005970976735310) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135037413930598604) (lf 7748299118475156291592) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3375425) (lf 1098986069003108388) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9002839868166017318962) (lf 9597689991)) (node (lf 32438747488267) (lf 927851484870721564) (lf 32438747488267) (lf 32438747488267)) (node (lf 184725470298128) (lf 909804096918732812) (lf 184725470298128) (lf 184725470298128)) (node (lf 66528306077753) (lf 747674506507878412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973579) (lf 1671235) (lf 891820485338775620) (lf 1140973579)) (node (lf 16443187349) (lf 14631403610) (lf 16443187349) (lf 16443187349)) (node (lf 14698569883) (lf 972882534013272102) (lf 14698569883) (lf 14698569883)) (node (lf 1056879) (lf 828743699055018004) (lf 1056879) (lf 1056879))) (node (node (lf 3691175955) (lf 1116971880478343184) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 112163609378880) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798663) (lf 1098987173548294214) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 9003074038853966594068) (lf 3375389) (lf 3375389))) (node (node (lf 6936696433977169445004) (lf 109963377033240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736550504384708614) (lf 981897974504915022) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040714415) (lf 1062924286098178056) (lf 16040714415) (lf 16040714415)) (node (lf 3293511) (lf 129749620686884) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 90119) (lf 3391829) (lf 882796793409601574) (lf 90119)) (node (lf 855771900466610318) (lf 136352864600088) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12175328519692063694914) (lf 105014501302310) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 7969822176946659196936) (lf 7718199347) (lf 7718199347))) (node (node (lf 13490004101) (lf 1335363) (lf 7305793459875714990136) (lf 13490004101)) (node (lf 11142328850567594852366) (lf 13691633710) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610181) (lf 882810540257738772) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315055288) (lf 9002758782482003574796) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1140973581) (lf 981891933365026870) (lf 945864780378947654) (lf 1140973581)) (node (lf 100617327796375) (lf 138553095848026) (lf 100617327796375) (lf 100617327796375)) (node (lf 17181638816) (lf 945860937054306354) (lf 17181638816) (lf 17181638816)) (node (lf 8658067521) (lf 765693307493105684) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210760) (lf 9297996761853464100880) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 9298122889031309770816) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 1062968266563772504) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 846774590507466788) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3539291) (lf 7231952432688632627242) (lf 1335443)) (node (lf 417827) (lf 1135026961187029016) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 891787499385962504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724918087124272316500) (lf 8707745983091911983112) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11476770955) (lf 117660831105048) (lf 8707809059874974351416) (lf 11476770955)) (node (lf 1974465) (lf 105565599039546) (lf 1974465) (lf 1974465)) (node (lf 119311441649815) (lf 105015306240036) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298289549712696230074) (lf 7969822179145682452492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1812111379) (lf 113263389466702) (lf 972892975212986450) (lf 1812111379)) (node (lf 1405189058732695576) (lf 7896071254737473241142) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1990887) (lf 105015977771068) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 846758100785922068) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 963849490866536464) (lf 14698111115) (lf 14698111115)) (node (lf 9445602264933595545760) (lf 136352864600148) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1639378441399517284) (lf 7969624018563054534664) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359031) (lf 909830483788398628) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3211631) (lf 8707773023381373927466) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 6863008536317934354460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131405532717255) (lf 105012755988492) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 1098953083654569992) (lf 16712130775) (lf 16712130775))) (node (node (lf 112709673787531) (lf 11678277678) (lf 8707755018878469062716) (lf 112709673787531)) (node (lf 102816619585683) (lf 138551351017536) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248486510616) (lf 129755190755364) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141304224719085) (lf 891789699013197836) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 138551552344148) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1135007169977679926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 1098986074036666436) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 909808495569223700) (lf 3490065) (lf 3490065))) (node (node (lf 103914386186381) (lf 12885426200) (lf 103914386186381) (lf 103914386186381)) (node (lf 112713432342661) (lf 136353133035604) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584210991) (lf 9002677715489687502856) (lf 7584210991) (lf 7584210991)) (node (lf 3522881) (lf 1062958370958917668) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 8707746006181656166450) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 1135017067730141212) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222141603906) (lf 972854491702034444) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445950943288) (lf 846753699786424332) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154239499) (lf 1597524) (lf 909834883848290372) (lf 3154239499)) (node (lf 1098981675520901268) (lf 13825114190) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1794253) (lf 1098983323579875366) (lf 1794253) (lf 1794253)) (node (lf 974959) (lf 945837291111481364) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 702640712344371216) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 1135017070146060352) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 972888576562495562) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 846767993437601828) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 981884780365135896) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 9150548944137946316878) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211053) (lf 6789167505832317108232) (lf 7584211053) (lf 7584211053)) (node (lf 3244363) (lf 8707664934791293583398) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 7969885243834116915238) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 117661435084824) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 630578720997998600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 7231970428395444469768) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739467) (lf 112163273441296) (lf 882806689014251576) (lf 1006739467)) (node (lf 16040452267) (lf 131953073193006) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486623812) (lf 909808494965243924) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389615675) (lf 765688909446594572) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214731789) (lf 963877535123947578) (lf 9002983994349209714758) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 837765193840148526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 1098983324385181746) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 7231952420594004721684) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 9150449830861283524624) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 113263389507662) (lf 1564859) (lf 1564859)) (node (lf 15906726059) (lf 129749620686943) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 1098976173398310948) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3260771) (lf 8707691958588081111082) (lf 872488965)) (node (lf 160531180961796) (lf 102265050841116) (lf 160531180961796) (lf 160531180961796)) (node (lf 15906480331) (lf 945830694914506760) (lf 15906480331) (lf 15906480331)) (node (lf 16980549875) (lf 9002902895471056437256) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476885643) (lf 10940022812) (lf 9002983986652628320312) (lf 11476885643)) (node (lf 32439284424723) (lf 119859250413626) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108004270019068102) (lf 107758515421220) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 70926889558125) (lf 7231970430594467725324) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3422773267) (lf 117661435977814) (lf 9003074072938827055186) (lf 3422773267)) (node (lf 136902151184567) (lf 9298023804341949300790) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925315) (lf 891820484734795844) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 33537051025429) (lf 9298140877041540218896) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 1080983770759037018) (lf 680003) (lf 680003)) (node (lf 139104127639757) (lf 666607514057605128) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359035) (lf 1062952873400696868) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882786900221427845) (lf 3178869) (lf 9002956957358282653738) (lf 882786900221427845)) (node (lf 12282290311) (lf 9150404801462079504412) (lf 12282290311) (lf 12282290311)) (node (lf 113813011087502) (lf 860285394758287372) (lf 113813011087502) (lf 113813011087502)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479126669) (lf 12483584058) (lf 945859282820808764) (lf 112710479126669)) (node (lf 12685090995) (lf 14362935382) (lf 12685090995) (lf 12685090995)) (node (lf 16711885001) (lf 860280998456541222) (lf 16711885001) (lf 16711885001)) (node (lf 17249050813) (lf 9002956940865608237068) (lf 17249050813) (lf 17249050813))) (node (node (lf 10182981044251920580612) (lf 1135039060579942512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001394393267) (lf 112163609329722) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443613413) (lf 945864786217418822) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 945837292588253204) (lf 3293461) (lf 3293461))) (node (node (lf 10805813397) (lf 688152) (lf 10805813397) (lf 10805813397)) (node (lf 918844288368394372) (lf 1117010369023246422) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175194347) (lf 828737101985251336) (lf 16175194347) (lf 16175194347)) (node (lf 3227973) (lf 1098989367538040868) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 909824988243640370) (lf 13356032135)) (node (lf 129205167022219) (lf 7896134290838605381660) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361377491) (lf 1062926485121654796) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955257345633878072) (lf 945832893064970252) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5301985295) (lf 16644333688) (lf 945863680867319876) (lf 5301985295)) (node (lf 1499191) (lf 136353267253326) (lf 1499191) (lf 1499191)) (node (lf 14698520733) (lf 882810541734133802) (lf 14698520733) (lf 14698520733)) (node (lf 2105591) (lf 1098959680723779604) (lf 2105591) (lf 2105591))) (node (node (lf 13745439023113) (lf 13691387920) (lf 13745439023113) (lf 13745439023113)) (node (lf 1423205656265465914) (lf 1080976073640771648) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 13282196226605860044900) (lf 1062960569982378058) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 972868784883023908) (lf 3473695) (lf 3473695))) (node (node (lf 778263) (lf 112163071459352) (lf 778263) (lf 778263)) (node (lf 8486430125394151096454) (lf 9298276019115222040654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657969257) (lf 765686710423339016) (lf 8657969257) (lf 8657969257)) (node (lf 3178833) (lf 7969822193439333613606) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 972868785957175334) (lf 1335429)) (node (lf 12953329821) (lf 963883575726948376) (lf 12953329821) (lf 12953329821)) (node (lf 120410282221707) (lf 860278797419986952) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315699) (lf 846751503716155400) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885804043) (lf 548888) (lf 891813888269008952) (lf 2885804043)) (node (lf 96218744414351) (lf 105565330604086) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 972858889748545556) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 801717706465624076) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956873) (lf 105558753960000) (lf 945866979402203210) (lf 9731956873)) (node (lf 1515577) (lf 7084387493895012302902) (lf 1515577) (lf 1515577)) (node (lf 942115) (lf 1062950674377728056) (lf 942115) (lf 942115)) (node (lf 17249018097) (lf 7969822183543728963604) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590957988797898440714) (lf 1135017066924834832) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806208975238779568160) (lf 131955087179888) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250155) (lf 1099008059235991647) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 909828284765110308) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 8707709972986590625834) (lf 1409392645)) (node (lf 1315106069256880132) (lf 113260167282716) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758931085) (lf 105012488110088) (lf 13758931085) (lf 13758931085)) (node (lf 1135043461982863588) (lf 9002920909869565952008) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 112163273539612) (lf 7748515319844572790844) (lf 1155085)) (node (lf 11289920813158002606098) (lf 13423345728) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108003719927611542) (lf 111057050353700) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020102025499227619388) (lf 8707709956493916209164) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12013707411) (lf 138552156905596) (lf 1099008059235991656) (lf 12013707411)) (node (lf 2039993) (lf 1117002670965456950) (lf 2039993) (lf 2039993)) (node (lf 8929278100447367282850) (lf 945863680263340100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 8707745989688981749780) (lf 3211529) (lf 3211529))) (node (node (lf 85835946946058649289785356) (lf 864776894657298456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 113263388557390) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167116) (lf 6936642379230459625480) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522875) (lf 945863679390810148) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 9003074050948594499626) (lf 2617319431)) (node (lf 1368201) (lf 7896071240443822080028) (lf 1368201) (lf 1368201)) (node (lf 7583948817) (lf 882782499154460684) (lf 7583948817) (lf 7583948817)) (node (lf 2039929) (lf 7969660049559096819724) (lf 2039929) (lf 2039929))) (node (node (lf 918820095555379338) (lf 13087801408) (lf 8707836083671761879100) (lf 918820095555379338)) (node (lf 16443220147) (lf 16913072252) (lf 16443220147) (lf 16443220147)) (node (lf 12765696389844703002650) (lf 882810541465698342) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980484285) (lf 1062926485121990668) (lf 16980484285) (lf 16980484285))) (node (node (lf 85771907383428) (lf 864770297587499024) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 1135019268766662714) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 108864469794886) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 8707836061681529323540) (lf 3490073) (lf 3490073))) (node (node (lf 103914386137229) (lf 16643981336) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 1117024662674407536) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 909801896485879816) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 1098993765584617508) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271621) (lf 3539325) (lf 1098976173398753330) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 1116978477548601372) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089990970752647314) (lf 1098955282677751820) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283609) (lf 1098955282677268492) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892722831) (lf 16913031292) (lf 8707836088069808390212) (lf 13892722831)) (node (lf 65424633159703) (lf 16107044948) (lf 65424633159703) (lf 65424633159703)) (node (lf 2072733) (lf 972882534281707562) (lf 2072733) (lf 2072733)) (node (lf 2056431) (lf 7748380189865518874644) (lf 2056431) (lf 2056431))) (node (node (lf 31338296188949) (lf 119856431841296) (lf 31338296188949) (lf 31338296188949)) (node (lf 16980091067) (lf 7896134310629814681664) (lf 16980091067) (lf 16980091067)) (node (lf 1621361844068098150) (lf 115461539561554) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3195173) (lf 828755793682972708) (lf 3195173) (lf 3195173))) (node (node (lf 1319055) (lf 1080969471201902616) (lf 1319055) (lf 1319055)) (node (lf 110514274869385) (lf 1117024657037197396) (lf 110514274869385) (lf 110514274869385)) (node (lf 140753663541484) (lf 7748434226463977652232) (lf 140753663541484) (lf 140753663541484)) (node (lf 3293521) (lf 7305757421183091310630) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 7305793449980110340134) (lf 155653)) (node (lf 1237135) (lf 117661166649368) (lf 1237135) (lf 1237135)) (node (lf 118760746303624) (lf 9298140915524447191126) (lf 118760746303624) (lf 118760746303624)) (node (lf 7852679219) (lf 7231952413996934955016) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731907719) (lf 3473791) (lf 846777891995222072) (lf 9731907719)) (node (lf 61026049777679) (lf 102266258800686) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 860285395295158292) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284664) (lf 7969741114352389636108) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892968591) (lf 927848737836482614) (lf 7748542346939895201862) (lf 13892968591)) (node (lf 101717107957911) (lf 138552827412566) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 882810542271004722) (lf 778319) (lf 778319)) (node (lf 1153058960071049406) (lf 6936741465019331723284) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 48932092846089) (lf 9150404794865009737744) (lf 48932092846089) (lf 48932092846089)) (node (lf 1135012671898730652) (lf 1135012667535818816) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315742795) (lf 118760074444888) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 93465468026916) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3359067) (lf 9003074048749571244070) (lf 1204363)) (node (lf 303139) (lf 138546787287064) (lf 303139) (lf 303139)) (node (lf 8043708269824413548682) (lf 882810539452432392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727329415253) (lf 7748515291257270468616) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 80396297311661228071944203) (lf 113262784528408) (lf 9002920936257845018680) (lf 80396297311661228071944203)) (node (lf 1433745) (lf 131953610063926) (lf 1433745) (lf 1433745)) (node (lf 119311441748167) (lf 1098959680724262932) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 7305739392490930634764) (lf 16846250203) (lf 16846250203))) (node (node (lf 720655664502898824) (lf 117661167542358) (lf 1062960569982451786) (lf 720655664502898824)) (node (lf 1405158271937331224) (lf 918839889314185270) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1876163) (lf 909832140706365500) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 7305757411287486660628) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 1080976070419546128) (lf 12550627475) (lf 12550627475)) (node (lf 12953559225) (lf 117661166649428) (lf 12953559225) (lf 12953559225)) (node (lf 13429788193594314408036) (lf 6936606350433440595976) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277107) (lf 1098979471933243428) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 7748524317148222898218) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 136349911810076) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5302214727) (lf 1098953083654496264) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 8707836055084459556872) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206980094170578948) (lf 1080971123422527516) (lf 7748524327043827548220) (lf 1206980094170578948)) (node (lf 12550824083) (lf 119859653066816) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 12818645028) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599021) (lf 8707745985290935238668) (lf 16980599021) (lf 16980599021))) (node (node (lf 14161240211) (lf 117660831105108) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232307) (lf 9150512902146787754038) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258149) (lf 1062957271447273535) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 8707754996888236507156) (lf 3244301) (lf 3244301))) (node (node (lf 10478020867438799912972) (lf 11677319192) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11953940565910645915652) (lf 1135020369486250062) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399366860) (lf 7969660047360073564168) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3408193) (lf 909835981346619428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 7969840214434912895026) (lf 10134560903)) (node (lf 58827831894059) (lf 109961632448540) (lf 58827831894059) (lf 58827831894059)) (node (lf 22549495824) (lf 945860934504169484) (lf 22549495824) (lf 22549495824)) (node (lf 66528305946681) (lf 765688905285795852) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140973575) (lf 1671363) (lf 8707755023276515573828) (lf 1140973575)) (node (lf 16443220117) (lf 16107798640) (lf 16443220117) (lf 16443220117)) (node (lf 16846119115) (lf 105014501376038) (lf 16846119115) (lf 16846119115)) (node (lf 1056863) (lf 846758097832935444) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 85771570872336) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 109964048367680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 1098987168514957382) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 765703198936973348) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 112162400288792) (lf 270363) (lf 270363)) (node (lf 118211393167559) (lf 1117005965339295822) (lf 118211393167559) (lf 118211393167559)) (node (lf 8855513644349823500462) (lf 1098953083654012936) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342663) (lf 134148204068900) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155655) (lf 3424597) (lf 8707745999584586399782) (lf 155655)) (node (lf 2214830105) (lf 138551887888408) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 107764958093380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 828737105206640648) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490069641) (lf 878287698908119056) (lf 7453367412465659838520) (lf 13490069641)) (node (lf 11142328850567594819598) (lf 11677630510) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972254741) (lf 882786897200971796) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410180837560) (lf 6789167508031340363788) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1140973577) (lf 1135014320695902262) (lf 8707809067571555745862) (lf 1140973577)) (node (lf 135801968418983) (lf 136355548954736) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 972882534818578482) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 9002776801278559600660) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269787) (lf 900825488254566416) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 9298140903429819285568) (lf 516151) (lf 516151)) (node (lf 16040960235) (lf 1098997069152944216) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 882803388063301668) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7453313361573549899818) (lf 1597587)) (node (lf 1368227) (lf 1117024657037197336) (lf 1368227) (lf 1368227)) (node (lf 13758980293) (lf 909832137216704520) (lf 13758980293) (lf 13758980293)) (node (lf 13724936101522781798484) (lf 9002893888271801679880) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624254603) (lf 119859854393368) (lf 9002956965054864048184) (lf 13624254603)) (node (lf 1974417) (lf 13423296570) (lf 1974417) (lf 1974417)) (node (lf 135804250415255) (lf 105015708942372) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 828739304229896204) (lf 2072701) (lf 2072701))) (node (node (lf 3422724115) (lf 13691543636) (lf 9002984000946279481426) (lf 3422724115)) (node (lf 12953526455) (lf 8043645207327418089526) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 103361073111100) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 8707709960891962720276) (lf 3252619) (lf 3252619))) (node (node (lf 14698373275) (lf 1116971880478834704) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 138551887888468) (lf 565315) (lf 565315)) (node (lf 1639378441600868452) (lf 630578721601978376) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3424567) (lf 945859281344233508) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 9002920928561263624234) (lf 10000375941)) (node (lf 12282355879) (lf 7084369465202851627036) (lf 12282355879) (lf 12282355879)) (node (lf 113813078204559) (lf 76972189581324) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130743) (lf 9003074032256896827400) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479093899) (lf 11677491246) (lf 7748542341442337062972) (lf 112710479093899)) (node (lf 133603213631667) (lf 1671368) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564384969) (lf 129749620613156) (lf 14564384969) (lf 14564384969)) (node (lf 17249050869) (lf 8707754992490189996044) (lf 17249050869) (lf 17249050869))) (node (node (lf 46730922074131) (lf 981902379597906006) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124558541550600218) (lf 8043744286519220420662) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 1098986069003329604) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 8707773011286746021908) (lf 3178773) (lf 3178773))) (node (node (lf 10537361549) (lf 1638424) (lf 10537361549) (lf 10537361549)) (node (lf 125907571875973) (lf 138552156323924) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960495) (lf 747672307484622856) (lf 7449960495) (lf 7449960495)) (node (lf 3547567) (lf 1098987168514752548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 9002893911361545863218) (lf 13355835527)) (node (lf 102816082649227) (lf 927853683893977116) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 76972793782284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950812216) (lf 882782497342259212) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301723147) (lf 14362632278) (lf 8707773037675025088580) (lf 5301723147)) (node (lf 134152768077972) (lf 117661569302606) (lf 134152768077972) (lf 134152768077972)) (node (lf 2072795) (lf 1098969576328912934) (lf 2072795) (lf 2072795)) (node (lf 974943) (lf 972858889278357524) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 100065222246416) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 927853686309896256) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 111063493050442) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 882796790993436708) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 1080963973643681816) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 9298122896727891165262) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211049) (lf 6936741458422261956616) (lf 7584211049) (lf 7584211049)) (node (lf 3260747) (lf 9002812839971183280166) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 8707755006783841157158) (lf 1106053)) (node (lf 4362346521) (lf 131955086458904) (lf 4362346521) (lf 4362346521)) (node (lf 120410416455883) (lf 860268901815189512) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 7453331357280361742344) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812045835) (lf 1135014318145765392) (lf 8707746009480191049784) (lf 1812045835)) (node (lf 11745419407) (lf 136351119769646) (lf 11745419407) (lf 11745419407)) (node (lf 12544308436063486623764) (lf 945860935041040404) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8255332411) (lf 6789203536828359393292) (lf 8255332411) (lf 8255332411))) (node (node (lf 2214731785) (lf 981891933633462330) (lf 1062958370959196230) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 864786791604420654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 882810542673657912) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 7305739396888977145876) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959644179) (lf 9298023783451228373008) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 13691846740) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 134153237332072) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 846777889042399268) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 7231970447087142141994) (lf 1409359877)) (node (lf 160535408844834) (lf 105563585773596) (lf 160535408844834) (lf 160535408844834)) (node (lf 13758980237) (lf 972852292208812040) (lf 13758980237) (lf 13758980237)) (node (lf 16980582645) (lf 7969903241739952013320) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624369291) (lf 10469531676) (lf 1062950674377801784) (lf 13624369291)) (node (lf 63225878470707) (lf 131953878499386) (lf 63225878470707) (lf 63225878470707)) (node (lf 972895731106496662) (lf 108864469516324) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 70926889492541) (lf 7748479264659274694668) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5570453523) (lf 119860459233370) (lf 1062968266563846232) (lf 5570453523)) (node (lf 16711622839) (lf 112163609296950) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 909834889686761540) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 7748515297854340235284) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 10469212184) (lf 18143888187405) (lf 18143888187405)) (node (lf 1614019) (lf 1117012567778066522) (lf 1614019) (lf 1614019)) (node (lf 139104396091621) (lf 6124985639985762959368) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391803) (lf 1098981670956531748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3195253) (lf 972870984980430890) (lf 1105927)) (node (lf 15503646887) (lf 837755298235498524) (lf 15503646887) (lf 15503646887)) (node (lf 130855776895118) (lf 860288693293219852) (lf 130855776895118) (lf 130855776895118)) (node (lf 16577781943) (lf 6936642381429482881036) (lf 16577781943) (lf 16577781943))) (node (node (lf 702640716170477700) (lf 12482797626) (lf 8707809062073997606972) (lf 702640716170477700)) (node (lf 12416606357) (lf 14631370842) (lf 12416606357) (lf 12416606357)) (node (lf 136354006221000) (lf 860285396503117862) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980549869) (lf 972854492306014220) (lf 16980549869) (lf 16980549869))) (node (node (lf 10182981046450943836164) (lf 702640708586242064) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399583387) (lf 963882482926272570) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676933) (lf 945864779774967878) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 8707809040083765051412) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638221) (lf 14362001432) (lf 103914654638221) (lf 103914654638221)) (node (lf 8412634141899923931268) (lf 1135024767532761174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194343) (lf 846751500763168776) (lf 16175194343) (lf 16175194343)) (node (lf 3260741) (lf 972892974139195428) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 9002920932959310135346) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 8043708243428550230044) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089990970954113218) (lf 1062954524816015372) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554777) (lf 972854491231846412) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956875) (lf 16643981379) (lf 8707809066472044118084) (lf 9731956875)) (node (lf 31339772796967) (lf 138552290541646) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980336797) (lf 891817740988891178) (lf 16980336797) (lf 16980336797)) (node (lf 2105583) (lf 6789149498030877360148) (lf 2105583) (lf 2105583))) (node (node (lf 31337759301653) (lf 113259361976336) (lf 31337759301653) (lf 31337759301653)) (node (lf 1423205656064114716) (lf 1117004870659801152) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13282196226605860044900) (lf 1098989367538212938) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490079) (lf 91266444738596) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614215221262) (lf 927847081589604376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 981902372551442516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323242088) (lf 9002776794681489833992) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211601) (lf 828753597881057318) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 8707836071577133973542) (lf 1597573)) (node (lf 1319069) (lf 981897974504865816) (lf 1319069) (lf 1319069)) (node (lf 129206375243915) (lf 860280996443275272) (lf 129206375243915) (lf 129206375243915)) (node (lf 16309182643) (lf 8707709954294892953608) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033287691) (lf 107214866432024) (lf 8707755016679445807160) (lf 5033287691)) (node (lf 131403384971431) (lf 13423263798) (lf 131403384971431) (lf 131403384971431)) (node (lf 103366625961301253300994070) (lf 105013293416468) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599019) (lf 8707664920497642422284) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520417976457) (lf 1080971125838446656) (lf 8707809069770579001418) (lf 88520417976457)) (node (lf 35737953558553) (lf 837769591886659638) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 1098983324787834936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105593) (lf 828743702276407316) (lf 2105593) (lf 2105593))) (node (node (lf 10537361555) (lf 927853683088670736) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 136353133691000) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772246187) (lf 5460866824533992112136) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 945857082320945188) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 7453367404769078444074) (lf 2483134469)) (node (lf 1368103) (lf 10469670940) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 74773770788872) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 945830695518486536) (lf 2023543) (lf 2023543))) (node (node (lf 9887580933094851559428) (lf 927848736091652124) (lf 7969876248729490063420) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 13691781184) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777753) (lf 115461539381284) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227553852) (lf 9002857861673805905932) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14161191059) (lf 113262784577614) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 963882482657837110) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 972885284470063172) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 9002893894868871446548) (lf 3227913) (lf 3227913))) (node (node (lf 10477894764999764770828) (lf 109961631989784) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613893) (lf 963883583645859918) (lf 1613893) (lf 1613893)) (node (lf 1135039063399416036) (lf 7231790284410349322248) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178813) (lf 972885277557686308) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4764803079) (lf 3342709) (lf 6936804531906789441586) (lf 4764803079)) (node (lf 1515657) (lf 9150449837458353291292) (lf 1515657) (lf 1515657)) (node (lf 22549495886) (lf 891817738975625228) (lf 22549495886) (lf 22549495886)) (node (lf 66528440393833) (lf 666609717644263436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 918820095354028164) (lf 1638563) (lf 9002983988851651575868) (lf 918820095354028164)) (node (lf 16443138197) (lf 13826097230) (lf 16443138197) (lf 16443138197)) (node (lf 12765696389844702937114) (lf 891817740720455718) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445872513900345131196) (lf 1098955282677825548) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237015) (lf 112159849906192) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 1135009369000935482) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449944167) (lf 108858631249990) (lf 7449944167) (lf 7449944167)) (node (lf 3522841) (lf 9002983966861419020308) (lf 3522841) (lf 3522841))) (node (node (lf 10537312397) (lf 16912449560) (lf 10537312397) (lf 10537312397)) (node (lf 12027736550504854511682) (lf 1135039061183922288) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943791) (lf 945830694041714696) (lf 16040943791) (lf 16040943791)) (node (lf 3211591) (lf 118754235842596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188959098322862084) (lf 3359103) (lf 9003074055346641010738) (lf 1188959098322862084)) (node (lf 8633913991695749628042) (lf 1134992876326518812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 105013292859412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 6567788564747913576460) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745222795) (lf 112163273687086) (lf 9002983993249698086980) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 16643981396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980222109) (lf 105014769811498) (lf 16980222109) (lf 16980222109)) (node (lf 2056383) (lf 7969741118750436147220) (lf 2056383) (lf 2056383))) (node (node (lf 31337759285257) (lf 131951059927056) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021021) (lf 8043708263219759530048) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361844068098148) (lf 115455701016658) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3227941) (lf 846770192460890148) (lf 3227941) (lf 3227941))) (node (node (lf 1564833) (lf 1116998268757737496) (lf 1564833) (lf 1564833)) (node (lf 119310502125705) (lf 1135039055815114836) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990771) (lf 801715507442368520) (lf 1990771) (lf 1990771)) (node (lf 3342673) (lf 7969840207837843128358) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3342675) (lf 7748515307749944885286) (lf 286725)) (node (lf 1564823) (lf 119860189937688) (lf 1564823) (lf 1564823)) (node (lf 118760746287240) (lf 9298276023513268551766) (lf 118760746287240) (lf 118760746287240)) (node (lf 7986896947) (lf 7453313342881852227592) (lf 7986896947) (lf 7986896947))) (node (node (lf 13490004103) (lf 3506559) (lf 8707709980683172020280) (lf 13490004103)) (node (lf 11142112669538808283150) (lf 105564793733166) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 46734814781461) (lf 860288693830090772) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812229816) (lf 747674510937079820) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7600842263877932630150) (lf 107214598209590) (lf 9002920943954426413126) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 131956025983066) (lf 101717107859607) (lf 101717107859607)) (node (lf 2105561) (lf 891817741525762098) (lf 2105561) (lf 2105561)) (node (lf 8658067577) (lf 7231889370199221420052) (lf 8658067577) (lf 8658067577))) (node (node (lf 84626873552489231146975240) (lf 9297978747454954586128) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564735) (lf 8043744292016778559552) (lf 1564735) (lf 1564735)) (node (lf 7315742763) (lf 118754235899992) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 1062942977795899428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3391835) (lf 9002812842170206535722) (lf 1335435)) (node (lf 319523) (lf 981902372551442456) (lf 319523) (lf 319523)) (node (lf 8634004080183119200394) (lf 882780300131205128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867093) (lf 7969876220142187741192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722763) (lf 13086916632) (lf 7969939296925250109496) (lf 9597722763)) (node (lf 1974447) (lf 136351656640566) (lf 1974447) (lf 1974447)) (node (lf 135804250415315) (lf 105014500835364) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250171) (lf 7453313345080875483148) (lf 16846250171) (lf 16846250171))) (node (node (lf 1204243) (lf 119860190535770) (lf 1098989367538286666) (lf 1204243)) (node (lf 1405189058732695606) (lf 7600923349557583544374) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1876131) (lf 945860937725395004) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 7453331363877431509012) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 1117004867438575632) (lf 14698111123) (lf 14698111123)) (node (lf 12953559201) (lf 119860189937748) (lf 12953559201) (lf 12953559201)) (node (lf 1639371844329750628) (lf 7231754255613330292744) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309875) (lf 882808885621522468) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 7748542331546732412970) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 138548935098396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 860268902083624972) (lf 7449731147) (lf 7449731147)) (node (lf 16712130803) (lf 9002983960264349253640) (lf 16712130803) (lf 16712130803))) (node (node (lf 1206980094371930116) (lf 1116999920441557020) (lf 7969885255928744820796) (lf 1206980094371930116)) (node (lf 16308986035) (lf 131954281152576) (lf 16308986035) (lf 16308986035)) (node (lf 1549304248486510676) (lf 6980100132) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 139105067180221) (lf 9002893890470824935436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161436819) (lf 119857706909780) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 981884780365381686) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 1062957277017636932) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 9002902902068126203924) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 12214255640) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 117661435084884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 666607518621007880) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 945864778902454308) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 846774593460338738) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 981894680399265820) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 945832893937762316) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 801717702841630732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154255887) (lf 13825761358) (lf 9002902928456405270596) (lf 3154255887)) (node (lf 103366442500244) (lf 16644669560) (lf 103366442500244) (lf 103366442500244)) (node (lf 14698504347) (lf 1062954526560845862) (lf 14698504347) (lf 14698504347)) (node (lf 1007735) (lf 882786895388770324) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 7084252365015470014480) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 981894682815184960) (lf 1548349) (lf 1548349)) (node (lf 16040911047) (lf 945866978798223434) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 801731996492808228) (lf 3440925) (lf 3440925))) (node (node (lf 270359) (lf 927841584031383576) (lf 270359) (lf 270359)) (node (lf 127007486189767) (lf 1135020364117213262) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974385) (lf 6936723444023752441864) (lf 1974385) (lf 1974385)) (node (lf 3162443) (lf 1099008059235991588) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286727) (lf 3539285) (lf 9002893904764476096550) (lf 286727)) (node (lf 2214830097) (lf 113263388508184) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 118760074371160) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 8707691939896383438856) (lf 16846332147) (lf 16846332147))) (node (node (lf 900799099506311300) (lf 10939924496) (lf 7748515317645549535288) (lf 900799099506311300)) (node (lf 11745452199) (lf 117659421818926) (lf 11745452199) (lf 11745452199)) (node (lf 64327403610133) (lf 891794096455729172) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056315) (lf 6936741460621285212172) (lf 2056315) (lf 2056315))) (node (node (lf 18143082815497) (lf 112163273785402) (lf 9002956972751445442630) (lf 18143082815497)) (node (lf 135801968320663) (lf 138554572243056) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 105015306682418) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 9002812830075578630164) (lf 8658034753) (lf 8658034753))) (node (node (lf 1946378251) (lf 918839886764048400) (lf 1946378251) (lf 1946378251)) (node (lf 516143) (lf 9150666030031676768320) (lf 516143) (lf 516143)) (node (lf 16846266603) (lf 1098997064119607384) (lf 16846266603) (lf 16846266603)) (node (lf 3195179) (lf 97863514603556) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7969822195638356869162) (lf 7158066364012550996100)) (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 909801897895477256) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028083) (lf 7748524298456525225992) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 138551552344088) (lf 972878681561825336) (lf 11476787339)) (node (lf 131954281660560) (lf 13691732026) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164807) (lf 105015977410596) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 8707691942095406694412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570207763) (lf 13691805780) (lf 1062964968028962898) (lf 5570207763)) (node (lf 1515703) (lf 8855301946572114755638) (lf 1515703) (lf 1515703)) (node (lf 1892515) (lf 1062954528037240892) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 9002857866071852417044) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 1134986279256752144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 981902379933450326) (lf 581699) (lf 581699)) (node (lf 139104396091627) (lf 8707493781512778776584) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506487) (lf 972880879511109668) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 945849387216158762) (lf 13221601413)) (node (lf 11745419399) (lf 900819991501651996) (lf 11745419399) (lf 11745419399)) (node (lf 131405532684431) (lf 860278797688422412) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 666609713080860684) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720901) (lf 12215148598) (lf 909830485801779260) (lf 86321394720901)) (node (lf 133603213598867) (lf 13826064462) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711885015) (lf 134153237332004) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719037) (lf 909804097522712588) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 46731190542357) (lf 1135024766928781398) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648939) (lf 9150666024534118629430) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 909835989198389318) (lf 7852564517) (lf 7852564517)) (node (lf 3227925) (lf 9002920916466635718676) (lf 3227925) (lf 3227925))) (node (node (lf 12684861595) (lf 1671192) (lf 12684861595) (lf 12684861595)) (node (lf 125907840311429) (lf 981902380201885782) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449731119) (lf 765686706262540296) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 111057654333476) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 8707755013380910923826) (lf 11208417415)) (node (lf 129205167055019) (lf 963882480913006620) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 105012756545548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643491687329514818043960) (lf 891789696731217932) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3154239495) (lf 14631067738) (lf 9002920942854914785348) (lf 3154239495)) (node (lf 134153036513428) (lf 119860592590926) (lf 134153036513428) (lf 134153036513428)) (node (lf 1794205) (lf 860285396771553322) (lf 1794205) (lf 1794205)) (node (lf 115457138689183988937637950) (lf 81370840072212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 105562780467216) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 112163071623232) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 111057654505546) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 891803990382395428) (lf 3408159) (lf 3408159))) (node (node (lf 516123) (lf 864793387331960856) (lf 516123) (lf 516123)) (node (lf 8486466157489772093634) (lf 9150566958536455831630) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194665) (lf 7231889363602151653384) (lf 7584194665) (lf 7584194665)) (node (lf 3293515) (lf 6936804525309719674918) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 9002902911963730853926) (lf 1138821)) (node (lf 4362346513) (lf 136353133035544) (lf 4362346513) (lf 4362346513)) (node (lf 129206509478091) (lf 105012487553032) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880243) (lf 7748479262460251439112) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 107212852920344) (lf 9002893914660080746552) (lf 2885787659)) (node (lf 16040452263) (lf 138550143057966) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486509076) (lf 945837291984273428) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8255266907) (lf 7231925394598193938444) (lf 8255266907) (lf 8255266907))) (node (node (lf 10035172900632860393480) (lf 1135014320964337722) (lf 1098987168515031110) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 9298023799943902789678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 972882535221231672) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 7453313349478921994260) (lf 2105597) (lf 2105597))) (node (node (lf 3959644171) (lf 112163608985616) (lf 3959644171) (lf 3959644171)) (node (lf 1564847) (lf 117661436018774) (lf 1564847) (lf 1564847)) (node (lf 16040943787) (lf 134148204068959) (lf 16040943787) (lf 16040943787)) (node (lf 3408175) (lf 882806686598234148) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 7748479281151949111338) (lf 2483101701)) (node (lf 1315106069256880132) (lf 13423050780) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871693) (lf 972882532000006152) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712114405) (lf 909801898499457032) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624500363) (lf 878297595318222876) (lf 1098979471933636664) (lf 13624500363)) (node (lf 11289668611578869858322) (lf 136351925076026) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108004270019068054) (lf 108858027065380) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329366077) (lf 7969840193544191967244) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10134659219) (lf 131955086876784) (lf 1098997064119681112) (lf 10134659219)) (node (lf 1581241) (lf 963880283634581558) (lf 1581241) (lf 1581241)) (node (lf 1990851) (lf 909834883244310596) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 7969876226739257507860) (lf 3350935) (lf 3350935))) (node (node (lf 33537319477269) (lf 783712100156669976) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630403) (lf 1135026966287581274) (lf 1630403) (lf 1630403)) (node (lf 132507057823949) (lf 6272559592575707807752) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440955) (lf 891820483057057828) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1006706695) (lf 3228021) (lf 1062942977796407338) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 900825489059872796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130855776862350) (lf 860290892316508172) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 7526974222789667537028) (lf 12886237248) (lf 9002956967253887303740) (lf 7526974222789667537028)) (node (lf 16443187379) (lf 16107765872) (lf 16443187379) (lf 16443187379)) (node (lf 1794139) (lf 860288695038050342) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 8707836057283482812428) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537312403) (lf 9663873040) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393259) (lf 981896881435787322) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443547845) (lf 972886383981690950) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 9002956945263654748180) (lf 3375385) (lf 3375385))) (node (node (lf 10805813389) (lf 14630469656) (lf 10805813389) (lf 10805813389)) (node (lf 1026930679425286276) (lf 1117012568046501978) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194319) (lf 882780298319003656) (lf 16175194319) (lf 16175194319)) (node (lf 3293509) (lf 115455700910116) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 3441021) (lf 9002983983354093436978) (lf 1122313)) (node (lf 1053944579064422562) (lf 9150512887853136592924) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 981902380672499858) (lf 1062926485121916940) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554745) (lf 76972793561100) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956871) (lf 16644595832) (lf 9002956971651933814852) (lf 9731956871)) (node (lf 30239992635415) (lf 14362001492) (lf 30239992635415) (lf 30239992635415)) (node (lf 2072781) (lf 909832139498405930) (lf 2072781) (lf 2072781)) (node (lf 2105535) (lf 6936723450620822208532) (lf 2105535) (lf 2105535))) (node (node (lf 31337759301641) (lf 9664364560) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559227) (lf 1135019269169315904) (lf 12953559227) (lf 12953559227)) (node (lf 1621357445551800420) (lf 972892981051457618) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522847) (lf 1062940778772611108) (lf 3522847) (lf 3522847))) (node (node (lf 1319067) (lf 963875879145439256) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 1135024762163740756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194349) (lf 7231925392399170682888) (lf 16175194349) (lf 16175194349)) (node (lf 3244369) (lf 8707691956389057855526) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 9002983976757023670310) (lf 1138823)) (node (lf 12953329809) (lf 1117005965339246616) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 860285394489851912) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 9002857859474782650376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885902347) (lf 13423370264) (lf 7969903268128231079992) (lf 2885902347)) (node (lf 131403384971407) (lf 13691699254) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 81370840555540) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 9002812825677532119052) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731940489) (lf 13691846819) (lf 9002956974950468698186) (lf 9731940489)) (node (lf 66524816023607) (lf 9150422830154240180278) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1098979471933562936) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 8707691946493453205524) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361547) (lf 112159850397712) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 138552156946556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224444023324234301610) (lf 630578717038575624) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 972878680487821348) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 882798992432857130) (lf 4630618117)) (node (lf 30239724199943) (lf 117658213859356) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906480269) (lf 1062954524547579912) (lf 15906480269) (lf 15906480269)) (node (lf 8121147479) (lf 8707809033486695284744) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887580933094851559428) (lf 107212853379100) (lf 882808888037507132) (lf 9887580933094851559428)) (node (lf 12550856883) (lf 113262583201856) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 115455096930340) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067245805) (lf 7305793435686459179020) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013723795) (lf 963883583041880142) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1080976072969682998) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 972885278027612228) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 7453376399873705295892) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799962132) (lf 927827290380009496) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1459221260487139394) (lf 981897982155374670) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1080994218402152652) (lf 7305577260705321746440) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3277117) (lf 107759119400996) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 7231952437086679138354) (lf 2617434119)) (node (lf 12349390984) (lf 9298023790048298139676) (lf 12349390984) (lf 12349390984)) (node (lf 22549217296) (lf 891789698409218060) (lf 22549217296) (lf 22549217296)) (node (lf 70926621122665) (lf 8707529812508821061644) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 918820095555379332) (lf 1638595) (lf 1062952873401057340) (lf 918820095555379332)) (node (lf 12685090965) (lf 1671252) (lf 12685090965) (lf 12685090965)) (node (lf 14698569931) (lf 909832139229970470) (lf 14698569931) (lf 14698569931)) (node (lf 1056891) (lf 9003074034455920082956) (lf 1056891) (lf 1056891))) (node (node (lf 3691192343) (lf 79170474541072) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 8043744288718243676218) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 1062958376529264710) (lf 7047274567) (lf 7047274567)) (node (lf 3162395) (lf 1062930883168501780) (lf 3162395) (lf 3162395))) (node (node (lf 12684861589) (lf 837769590141796376) (lf 12684861589) (lf 12684861589)) (node (lf 12027664488512300269574) (lf 1135043459230433400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911055) (lf 972852292208590856) (lf 16040911055) (lf 16040911055)) (node (lf 3227975) (lf 1062968266563715108) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188963496369373188) (lf 3383707) (lf 7231970454783723536440) (lf 1188963496369373188)) (node (lf 1433647) (lf 8043744272225569259548) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 81370236092436) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641107641) (lf 6936723446222775697420) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13892706443) (lf 107214061338670) (lf 1062957271447568452) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 16912449620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553096503452) (lf 1062954526829281322) (lf 138553096503452) (lf 138553096503452)) (node (lf 2023663) (lf 8707610881700160389140) (lf 2023663) (lf 2023663))) (node (node (lf 48929945329673) (lf 136349106503696) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559197) (lf 9150512907644345892928) (lf 12953559197) (lf 12953559197)) (node (lf 1925227) (lf 1062964968028889170) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 882798990016725028) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 1135012667535654936) (lf 1269911) (lf 1269911)) (node (lf 119310502109321) (lf 1135043453861691476) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986913395) (lf 8707664918298619166728) (lf 7986913395) (lf 7986913395)) (node (lf 3162451) (lf 846767996390572070) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p36496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16921e9c1d51c163e7c395853d0d1a155485882370efa1cb442387450ef21c9c3f3851b213e16141d885270a4245f41478eab04f202641e980c5082216ac1e481b109ae1cce35684fe8d1b07547058f9f044a1cac29e823903aa382c848872b0a36427c1d8853d0f021ccc3eb83c28d131a3437986888e5700dc7cf451b8a361494290872b075a0ecc84890a7085a137c214472b8a360754705853d0a4a14847f990910aaa3e7c858842d084e1e14755804f046e17bc29285210a36109c221877b0e561fd4230810901b11e1622182370ef61cac3fa8784a31f16a4830c7db0ef93fce8c787d70e661e0429e82371f3d20ee0c48803902221fc3ab4785822217bc230451b83aa382c0568eab0066024429e8f9f046e14663be872d0e8a12c601983c7822203020ead1b32166149c29285230a3e345c0ea801f004a02441e385150a2e146c3018605214e418440190911f3e146484f80b7015a40bc755803d235e1de439387850f1a09ac12d833f1fe60b44179824900c242641fd83f5096212bc18b451983aa200c8488555216246cc85983c70c06429c28c85170122009429e85250a4611ec26b85ef0822455c2d34803877a200c41d519fa2e21f3a41dd1b30ab10f1e1e390b1100714f48d990b303aa1554848919f0fae1ccc3c08f9f044a20ec11c43c79f3e16840ea91b30a7a08942ac83c7076216141e983fb213217bc2af85a70e5f1474421886d10610f4e2c291a0878f427c8e881d5015a3aac01e80b7205e161c2d091b30ab2089400f80170a7a149428f8561046e1de439388310a3a0ebc84c83fb07e610641e941d5a36642cc29e85270a4a14840ea8f9f044a0f1c8488555009642c401791d31e3601048ea825b1fe615848df87790efe1c9c397883110060ec42c2851c9007427c2168802a3ab180c30290a7028e4182401c8030851474e0ea85270a4a46cc8598f9f078e4244025802f024e089429e85210276418430282350ef21c9c3cf82bd067e474c817827d23aa0a3c7f951d58a4246cc85981d51f3e149c29283c72122012c017813b20c2049c11286050a7a155485882350ef21c9c3cf82bd067e474c817827d04fe04f485388310f0a0ecc2b0851d048e1614030909f213210b41fd83d2a3a73e7c11291b3216607542938525078e4244025802f02764184302853d0aaa42c411a87790e4e04f485388310766161c28e856123a3096c7f94235844a08d28e7c225007a08ea8e6c5ef239716142d351c9808e047c06c43c79f3e01141d68225236642cc29e83c700923c6c8e4919a878f3e7c022822503aa46cc859853d0a4e149401783c723931f5c399878104710f1e1d6919b078e3c6c242813d214d471e2c385a6907715547cf8045212107560ea80671fe6089c29e8f9f008a42442aa90b1107608d28e2c3550415470e1e185ab236f1f4c3edc85f108d07563ed91b71f3d04760ea811d01a947060ea81cb041546de0338ff3044e46da8dfc2270a7a08e47cf47db8042015403490990fb642442aa90b10ef21c9c418878d0f0a019c7f982270abe0ebc00a91b3216614f4293852304920bcc8df902f0b0e1474302906105a20cfc135809701463aac84f811f086203623edc7810e661f5c3bc87270fb6157c1d791b3216614f4292852307c60f1424c848508f2429a8dfc0692132157c0338ff30ef21c9c3c28055044e091c13f85270a4209e241dc53d107546f635b862c90771dec395883b00d242648ddc55f237317bc2bb51b3a3663e7c2ab9091008a46ba8dbc53d047146d63c08236a3671e0439987d71f3e155c8488045075a463e29e83c29007200c24484df214d200e401918ea3631cbc42c862ca35f14f411b51ad8cae05bc18a51ab8fce1c9c8d4c779046d469e3f3886d0f9d46963968847234717bc2d351a18aaa42c4857853d0a3e02441d885ef2342169c8ab840ea34300a400f8443088a0fcc84c519f875a466c78d8025002e0f0c01f8eab233b07740ad519b8a9a010c24883c6a33314dc291919788760f628cac489025e05528c9c54f0475464632b816f096d463e26b84df214e0ecc301812f08dd46363bf8751909a1d428c5c04f07a921a63ad882f10d1461e05580d48b5b0ee48c345a98b5a143c2d451898b0a16aa8c3c59d016e109a8c2c431085e397a8c1c5150af14606353835ea2ff144c2bb517d81560a3c13c517b827204dc10551798ac2001c2bc916fa2de1e128aec5e308a91e2e1da83d280130024001915c8e6f1cdc3c551778f121f8e41687e2a2eb21b43f35173876a0f628b8c7270fb5001e00380010ac2091a8b7c86d107145561da9154a2db21b43c6516b8fba1fa281ec5870b0a40f28b4c72f1005459e004800122cb157c1f0516388720f628b0c57922bf1cac41d47a58e5e1e923eec72b0fb945762c2840ea2b71fac42f8800a2b30ed41eb51578fce21b4421478790de1e1a8aac55707b11fbe39987eea2a721b43c251518f461e4642f8790a29f15842bc45c582d205b401745c18b8a14842e0514d82d6059c017514b882a11521d0c389074102160428089005d4526116829b04e9451e0cf81a3085145160e481d3041508de1128236859b08b429582cd04ad450e2348932a2831bdc37881a106c144fe035806f041544f689e913f006600dc727513fa27a36cc01e8d9ca27b00d401d80411b3d) (ReplayFast.packedGroup 6 0xae21cfc389073d0e761c4839c87370e241cd47cd875a0f0a1dfc3ad077d11b61d9846c87bf0ebc1ef43e1875e0f82235c3b308d511c61d9847089bb140426e47618f9a1d823e5c7cd0f951eee3e687ba8f3b1f343ce475d8f9a1d720fac82f03e91da641787688f8320bc414474b905e1d2a3adc82f0eb5004e3e080128f071f043c147498f821d223a0c7c10e811ea63e087a88e6320b43984821905a20823fdc82d0ff51d1e4168746900b20b440240a590a202923ccc8510f312036433880c902b219c40a484d90ea21ca413c875104d202e43a880a8f6b21d43da477790fe1dda3a1c87f0e85209643f8824902321fc40847b390fe1eca3d5c87f0f551cd642687349097213442c481f909a207a3dfc84d0f7d1ec642687b08fef217c3fb47eb90be1faa3a2c85f0e89174643785d0903b21bc40e47f590de1fd23bac86d0ee9066e436819a8e4b21b439247ff90da1ffa377c8850ddd20de44486ee906b22043774833910e1bba418c8830ddd1dde43e86ee8ba3212c2e8451d906614723bac8310a391dce41b851c8ee320d428e41f58eea07d23b6c77303e91d863bb81f48ebf1dc40fa47438eda07d20cdc75f03351cd63b0819a814b1d0c05240138e6a004a398c73100251ca639480128e4b1c94009423b844a151c11d526580a245ca1a5c38b06950d361c5834c89b7140426d449f8a06127a251c50309451276281849c8943140c250440d87621032208c3b10821102e1d8840a88df0ecc237524b845e492a8b1c3b522c548f61c9923c87af0ed41eb5197876a465a911c393244548ae1dd922aa403162c90041a38772068a8e9c3b923a5476e30e91da9fe70ee47f9519b875a466a931c54b239d1f9e1c587e6a35f0ee48d74727875e1c9a8ccc04f2331462e1da918aa3030e4c8c042a1872e0a8213ac22f04e909e6117827884ef08bc13b43d5876a0f521e8c3b507a110ae1dc842a884b0ee421244238772108a189c39506250c5e1ca831686330e5418c4475877611d21b2c39306c90d7e1c9835e86bb0e4c1ae4257845a095a13dc22f04f54526057914888fb0eec23e4477877611da1fac3b707e90c461ca8310862b0e5418a42d184620b4213ec22f04f90fde1db83f687e70edc1f943ef876e0fba1f8c3b707e1109e1dc842688530ee4214447b877611ea1d5c391075549862eb914aa28f0ee48a35243876e490a90ac22f242946b61ca91aca4bf01448aa525d8576479c0aa525b8872170a3acc8670eb1138e271820a8edf1dbc0fa4efd9dfa3c0480f848d201d49668fd83c4a4af1ebc40bc82f102d1eb643387aca4ab01ac10552538c5649461e2924f8fae216a926c12d245d40660dc8e889df73bec80c524b852202bc13c52498ea6216a923c56d0d09458e2aa9162a48b16bc2da853aa48701cc2b783f6a1e308c434f869b05a1040608080fd005d0f161d683c49ea33d44240848f09163cd27a8cf510912121479b4f519ea212448784479877611e277ed2432012124477e5243891e122c77c4efba4863bec2489006a48712242428ef8a48306440df523f89221224879476b8f9a1daa0ccc1990d3211a426d523d8d3e0d7a91dc26f06bd0f5e02583d6a4733bf47fe81b91d0948de2ea85d30a7521964338864a46b386c6d681b91b8d48ce1478276a4633cf487e848321ed48be1d6804302a647ec1e244798c3a11e2861c65307d612e280ccf012032121c8074f2f9e5e435c24390c288f3051c23c522d809a461a8cbc04f232d0d861c9836087b310b41ec522b827a11ea914c2d1005e09b40d48362a44f15b42b48704857708ac15d4b03960611a45845225877604f423c52238d3e0d8239dc7150e7548861dd8478a43f01fc90ec83f0e7f20b439f521ba1ce1114877521981ce0a321b1c39306c5485e1c9869f06c548562ce80b704f5484e2a18578a42317842ee853a87830eb41e0520f8452025c135520d8e42142a72dce5b030a05fc7294e5b9d5605f472d520b8a860f12904cdeb1e0605fc81752078df21bc434552058e121aea901c3930c1e184c1af52018452028c13547d7905a1f5a8ffc12f008212248c991fda31a054a3a9c82d0ea547ee3ec87558f821d528fcc5290a561aaa8fbc5210a461aaa8fac0fb08a947ce1c8872304460eaa8f8c70b073d47be1d68549078547b604b84b0a3d7151c35b85aaa3d3152c2c38229012e473c134916d0ef1479e3cf874ca3c31c8c8f051e5830a05fc78951e382fe123c0a9479f90da1e7a8f0c2230a15477e07d8124a3bb47742a7854b220547767e085471f85476e0a3847c86030e3418051d9878e1f428ebc039078547561db806d020a0fda8e9c0ad0849068e0d1819f084946fe2e2802f033a082a3cac87f0f2946ce0fe820902491d9643a876481bf1a7434d853a81b7036c00b80dea35f02b421351a1832613728aec10522b93fce0568428908f01348bd802e8fcf1a640cc834a8f1b0e4c353873b8ba61c12396c3930d521c12395c491025a055211cc54504711c9e2b2806107c51a3611b851b80fa0f4e3bd83c790de1cea0ead0af03aa097c0ea8e0b1f3e1cac29e868d0aaa42c411b877d0e5a211c3a287790e4e1e3428d909f0b0a08948d990b307a640bc051826b067e1f9c35686b721063fcc1e38eaa9fe7013c21d81e101be0e1411087230a151f9e2c287858bde)) (q (ReplayFast.packedGroup 6 0x1e043a993a101d64d2c0aa40eb8cbe33ac6538ce50a8a0a2402082370f020db4075934b890e336c5c7c557232d197e1b38ca719ca15141448041046e1dfc42587810ea6052c1c983910c424e54177939f19c24654244862d0cbb0db45554289994e33942a28c0b07260e1c1cb839119024e4c18d82df05c60b5466c8ceb19aa08d43bf87bf2752198432e865f27560d141a08cd3270a4d2c5438277189e339c2bf8289171d4eae1c9839507222c6c4f78371263a057c10687af0eb606229d4d39306764ea29c9ccd727264ea437b87010d16329c6728545046a1dec8af839104be4d8466d935115754ea61c88ac8a74f0e0c51a53a5994e010411b877d0fb61b54673891ba6f216aa075c7532742329c020822518160e4c1c38395072e0e440a98155041a2e145a88b151652246c31a819102be2e0c98e87af03ea03bc0758730a747184431d53958c0a4e5466a53a1825e04b46708cd5273f0e4c1ca939d828e1874168539b80960f529ccc6ad07094e5e0279172a72b0e4c1ca85fd0c060b440a38ce0a7270e541c88a9b0642272a9c8c39115814de62c3937919a54e3e3ed85a4a71b08cc9c5d37501814e2621e83d4a2a3000c002826b22a20af29a5c39307222aac9c0934aa70f137c27f4b8f994e2cbe931877d0fb6152c2d3479d971e0c8459742898b960a243ce8836a70b0e4c1c88aab26964e0e1c9839726e12a9e564831d154d4e061c98397253d4dfe0a992490c554df695880c4a6f7025c062537987260e5c2bf858504fa02dc66f53778682483e2c3920ea6eb1d143be53738222020a9b8c0ab04e94dbe0a9918d04714db62aa843907a14dae24c84a519ba4da62af805d07c54d9e2ab83d6a6cb01040a99363a31a08da9b0c6f70e021a14345935504bd4d7e2af9212a6bb17ec9adc39707220aba9acc4a524494d5e305813508d94d562ab935387fe0f5a9a8c3fd2426157c66e534f8dee1c04342534d846e18ac425877ea6970d046695349a4ae12829a3c61124554c962619324a68b0e2c3498776a55b1eac3e1461b8c364ab29a1c6930d794d060208232a67f0884906533d83fe13a299dc63f02c2128299cc0b1014e110299bc0370a9e4cd603f933387a608da998c05b007201fc8ec83c0a65f0f6c201532d8e3a1a1a995c0f501ee00ba3a5c74b07450d2e0c8869306954ca6110850aa64f19140b28302a64b058431f849ea6471ed441a532185621884177531fa29a00bc1608314908f02ac1178846a63b0c840af864106054c6e98d90b50cca44ea98dc6610cce42e298cc16f09754c5e31f866ca62b057c0b08aa2833b06740f15313828a05041055311a2f64c3e024815aa61b06841bc81e2a6171a44902530987260684105530783420d8a982c24d05414b3e13c85db259d4c0e2f1810508ad4bbe0b292eea60302ac97f52dda5ba1f3297fc59304f14ace1be92b2a5fb068491152fb8f860e8a97cc04701a94bde02d8248a5eb166c13d527fa4fe0712974d2e9037d4bce024808ea5e3059c18852ef8c8a0c02976c1650c8a470a975c87124094ba63b487b88ebf1d643af477180b615843b852e790f61aea972c04d01a94b8e06092e18e921f6296fc7310f254b762bc92dba2be1f42944d28907454b660279162a5af01248eb802ea5ab012c3c552d38eb24b463e383a2a59f167422a52cd87d2114a965c76503814b262dc85faa58f0ab42e052c5899a11d2961c6fb0bf54b060a781bca57f0e840e092bd8ed21f2295dd28d07894ae603b84028c2f185c32c51bf819e46fa95bc19d033e00ba95ac15f03154ace0d09216a5631d2442452af8c9e1c12956c6170e094aae2e7828aa55315e4953d15f0ef54a9601f80c4a5471a9c1b151a98e4a46a2950c19106d2070293ac36f24e94a7e2c98276a53b155c8ac529b8e164a661d092978d7a4a5642687c4a527457c4225291809e1e2a947c237251b1e0c3ec528b873e4a26919818aa50f453418b52858d5213a2941c14f03114a06322816509410b3e35181a5059e0d9293fc7670eb2062243dc76b10f50b2e1658310a4fb1da43d7527b8bb217ea93cc55507a149de0b0818aa4eb1c2c1d052738ade0fd2938c201024913760c9869109b949be931926da0c216aa935c14f037d49a61f284570dfe12e2933c5c705151d2e3a587c8a4a702b406e523b8e4a1f3a919c75b0f9148c60c98691245311a426d5219a2d21f52905c69109b547fe0b08188a3e30fdc20151e3815e02dc22a51d780c6019410547718e621dc28e1c1f5106546862eb8456a3271534929517d8bae17ea8b2c3e50971222635d85470d790f0e29f83c2910f08c49144885875a470a441c0370d1922067a8923090ff00d48f141998a02066243ec397247521d601c920a8e771a7439d4873845a48ca1ecc3b907b121be1c7921890db0e248f84867844a47fa42fc3ad23ad216628091a090a30ebc8b2482f8082464a416c54f046d08e61128238823b011c08e472b80861caa414c22f22f90ade11582b68467089411943a387120e8a145c38f0515099e114826684d708a41354269845209a2209c3b108250f761d783dc87c70ebc1f14303871a0c0a124c227049109161138244848f089c123424b844e092a146c38f05190a1e1c78286881f0ec420742ff871a0bfa17ec38d05f90a261c78288857b08ac15e42b98456) (q (ReplayFast.packedGroup 6 0x34244ce8d530222267c23489a29a3b1eac97d44d19a3a01dc075936b07261c0c1048395072e45cc1e88015002e00640188051009e095c22b91b30a5214ac213827d05a24de49d784d104b20bb417386d90c754ec618e832116e92676088844513394ebe08889a09a3b03ac9b58d1d1b0a355c2af805d07c61f943c19173198200c411c4d1d8e0203ac9b582070972284c0bf81851a3a2f1c262833b17a5347637b87010d16321c5e9925f1a394eb609693a1249221fa9d0c54127414aa62a292a904714eae8d8877ea74b141407981f492b3256418f895aa6df04b49b753a18c0a4e129ccc54f1b294e563bc917110a1342e24c92211a1534266488d4f19ee30b465c8d09075e08a404b805d025a4dcc9a0537998de311c62e8c5318c230446258c51075e08ac096805d014608e49b9c7310f014dae1ca839726a315bc03982569a3b34749a88d8d0cc636129a8c6670cca365268ecd171a32198468e5183808205f49b74ce78a52007c12b4ce58b223fca66dc55522e5329e1fd83d6990301142a8865e989f1e0c11b40eb994e03ac66c8cda81d703ac640805122c6339c6278ce50bde4de4932853d194e33ae2d38cdf909233763c18234989f03ac6408ca719ba336c0289163085a10ec6738cdf189e152c9bc803d24c60264671c7790f021df48ba87470fb6103c060845b0b4d33766538cd98aa2335e022823719ab1e04669c7d70f99306e95e81be962702643c087470189197e95d82368513157c1ee40eb962603ac675849119b6197c2aa8ce726f20a24672877d0fb6329c2a791a29817137c7f9465f962603ac675849119b60a243c0873f091e338c6538041232e4d4c6278c1b0cbe0f441fc8cdd00ba044403e465f962603ac675849119b6123c67193531836465c62782890f021d1c60540eb8cbe4e84653804101d60a243bc87810f3e1d4c0a88cd72306334c17082d70cfe336466a836906de0af428885fd274a18ea8c1c5570aa6336c67382890f021f5c8c1534b894a338603483f499a7335c144877b22be2c4c0a58ca719a6336c2a8848719c218449cf82e70db218ec672865b26be337425292210042097c9a883f50ab615e2669ccd705121e0439f865f194e01045c7935319a6313a66bd3a10cbe329c02082890f021d4c0a88b130dee1c04671848d0906336c6708b8f0aae184462781b919b20b8436c868b0c75334e9b98c1a981710b466f891b813212c232fcb13194e01040a7865f19c612340bf8cdb18360a245c7855700961e0462783d90e8e337c04c80c48cbf3394605867f194e0b8466c93410ef245c43c087d704ba306c66b877d0fb61e7c16b8cd516264e84075934b19c2182c15e836b1236121c1a08ce719b6197c669491b994e151448d534b8c224dac31d84ed08e9460e653804123dd335e65380410aae154c66d91ef19cd302e589814b19ae05f40c08c1b19c64d5466d848719c2302c9cf82e6981703ac19193a1194e0a243bc877b0f3e457c67293ad0a8a460a589d3a1194e0104075839505121de43c0877f0f3e1d4c425815502a64d2c9ca8ceb1626336436c82e119ae060418e832319c62d2431b939896274ebc9d082890ef21e7c3bf884b194e01043c0875302aa054c9a5939519d64eac67393790efa1f6c0758c0b07260e1c1cb836906de169438893b119ae0b5c66a82b70c12181c0af83030f5a2c4c2e58830a7634e841448ca700821e043a9815301d60e4c1ca831d16394ebe9d082890ef21e7c3bf884b194e01043c0875302aa054c9a5939519d64eac67393790efa1f6c07593ad19b20dbc2d553ad81d60b8416d8cd719aa0c7415d539581d608449ca862d0c560dbc385832319b20e7c66b87c705a61eb466a931d05754eae653804127420a243c0875302a6055407583930aa61b549cc8ce30302335c1708cd927530da41b78b5ca7334e6460d934b194e010414487810fae4d4c1e28cdaa733329c02093a105121e043a9815302aa1de43cf80eb02fa05fc66b8ce305c20b5c33f8cd919aa18ec1b485fd05794e460f083848513329c02082892697329c2a28ce4851308dc65340eba696329c67285450512010411b877f10961de411280eb19d64e549c2939119c6336c027843b22c61e2c67383f926f233741d7855f0ee94e460758ceb051212449c840eb81d633649a5939383c20e4c1c893618db20e129a5d3612696336c21c8555189e329c67285450512010411b87810e7e4e84112865f22c6334c02583d1012e306c9b9817f19c60fe466e83af00ba1cc29b0d36119cd4e16330848f0c554d869bc8ca719ca15141448041234b08dc8d2877ca697313c6538ce50a8a0a2402082370f021d1c3be87db01d633649a58cd307260e445558397150e09949b08ce70fae466c9bd8ceb03621b5c1c2536187260e442d58a5d26f54d2e0758cd9194e33942a28289008208dc3be87db0f021d1c1c9839707224e0413b827519ce15fc04880c50b5629760d8939881d70a240a581fd04060e441b380eb189e078c0dc8a348cbf0e4c1cb859322c6005c13e40eb81d64e1466a40eb87260e449cf8ce10cbe03ac555465f994e339432f8ceb05ae335c9cf8ce106ce15141448041046e1e043a993a1029607f410183950722313c0f181b9149a05440aa8321090e29749b08cda81d7197c6758ca719ca15141448041046e) (ReplayFast.packedGroup 6 0x30446148c3f08620024616528d880a45628d5c44507c1143e075825b0a1d14660c081528a1f13442878519087e364228ccc3b0a1e14648d58d4128061f643c1940722cd46ae8b5850f0a3203ac9b58d5b1876459c01b84d1086235b4222940b19fa028c20791ab22cd14668b384d11ac6152c21e8d908a1f30ec63785191b224a342879410a51b14646c89167187600dc2689409281633f42c58d6d085e350411b928d28055046075936b1ab60174268850d1ac610bc6b68445013250141f054098a3236446379167187600dc11b80eb26d6356c26887790f0245d43eb94031a8210bc6b684450132103aa01d167006e1f3228ccc6f1876500c6b680990a32459c2a59407806e08daa01d16718de152c61d803719ee33f411b93f3812e14629dfc747096145ae2c3858519fa33dc6b6516781d6096c9f993bf182e00cc6254009888a00248b59166a7e74fcc9df800109a203ac9b58cc5196a4fec658940728114d7638186f726b94efe9df940309a203ac9b58ce7198a32d46588ca904b6305c02e9406a81f314467b8c60a81b157c2bb53bfa77e332c66280eb26d632d4a058ca90b0e4a4aa05cce701d54a4e29f855f0bde15dc94985a6a77f03ac9df940999ce32a29dfd40309a203ac9b58cc5196a32c4625842f012e32e4222858b081e1fa43ee885100ba4efaa03c431087a32e46658585088a028c4289405a2d6103aa01ccc50a8603ac9b5825b0f9a1f448af87d90e821f3c8b88cb5182e342e02e855f1a155006020899d18294ffe3089220a7fb0c744b653fb808a00e460b53f983b603729fbcb2306422da29f8c53104f9360e0978393072a4e7c16886131b054fbe04b809919e633dc69a53ed80720f148ec807ca7b3126491053d386424f0e1918a9aa76f14a42e14ce787260e541cb8c2184ee339c13a44d189a230846b1cd630a8a150c6584d639a8215446624c2189a203ac9ec8c2119ae3502610c0eb09a24f646b186f70e02308432d833b0d0a154c31a93b7008a08dc3bd915f27e215f22ddc5290b75308607584d127b24fb49e98045046e1e043eb885f1ac64f6402282370ef6457c1ca83972786308403382570a3e14a49e8c5770bce16fa610c62126d630a49e8825918414f4e07584d127a64fbc11b53d38ef6457c075936b09a234c42af857927a603aa9fad15f0ae94ede075936b09a234c42af93b70ef6457c2bb93f18bce17029dbc395072e08dc01b8c250b86019c9db53ed81d613449ec93ed19bb337442053ed81d613449b593ed1a62157c9f88576a7e7096c07553f181d613446b18d4b0bce1b542a9863b0a6216ea9f7c03727954fb607584d119ae4f629f5c51f0a5216fa9f4c393072a4f9e09d82d0a7cb058498b93e190d206229eccd63196233149ec93e127ca4f7c66753e5a6d632d49f2825919594f96331935ea7c320fc3eb93e0a7c716448d753e18f9a00e49df53df8aa61b5431d93dd8a62170a9edc5530daa18ea9ecc65b26d632d466293bf00724d7c669883ea49b124492653d1808a4f4411b53d780ba01fa610cc430cc630829eac04102fa4cd29e9c66304b234529e8c77b22be4d7a9e7c4850cbd4f3602e817d00fd4a3e16d8d209ac7358c6a08cc504b630ec022928f10bd4f06055827ca76b025c0604d639ac64f049da93cb84b630929dad3b52793096c61f53c7a2be15da9dac04527694f166278772a7874dac1ca83970ab6157c12b806718514f066b193bf84b6305a6b1d36b1ac634c465a93bd808a1f349ddc7d90f0608e29dad3b5046d358e03b936b0e061bdc6b18ccb0bf6100c2f78b9aa76f14a412b53b58f021f5c8f74d638abe017401b8d1184721de43c0877b22e21cfc8af8d0b90a201f422d85769a0f01f42bb81090bce0aba67fc0370ef208e267bc393072e33d62ce80b704f933be40b883289a303ac9b58393072a0e5c268851f0a7a148429185570aaa095c02a801f0042019c13e82d1276a33bc6b18d951a26333c6cc8d01075e157c11580370b0e08dc3bc91710eea0f8c30584992442360a677c393072a0b441cb827d19ea341c6558d0f19de34441d7855f044a00dc2c382370ef245c43ba83e30c06342a67ac393072e09f4381820919ea33dc6628d9119fa00dc2c38457046e109c3bc8d6d22ea1114051840e99ef0ebc302822b07260e5c13e855f277645c43ba93b710a233fc2218585084e33da9ddc779107215dc9dc85ef19954ee601b8238a76f157c1d793b699eb0e4c1cb827d1ab632d46af8cf50bde00dc2c382390efa1f6c2d353b7a2e21dd4428858b0b0e110c2138d70a76b310c61f8c291876305c60e8c1f0b0e0ebc2af82250c0a1dd43bc8234a7634a9c2bb53798b0e1dd2268c0eb09a24de4380936b040e12f425c8395072e45cc00a801900a2012c12b8c15185214ac9108c310936120c5e3537989a203ac9d89378a7671d4c0aa53b187a20ffc61d936b18520824381845707260e541cb9173182e005400b8031009e095c11c8c110a521de4213827d22ea30b460e844501324ebe2c5840ea6f3096c61b52fb942e34269d88b40933b00dc01a8c7c89a303ac9b5870304120e541cb845709a245cc00a801704ae14a421344d181d64dac104870308ae134424c80770dfa0e4c1018395072e45cc00a8017003200c4028804f04ae46cc294852b04fa0b44910937909d2)))) (q (q (ReplayFast.packedGroup 6 0x1f5c3d1c551008a1f323c9c5870b5505d63e5886a814b197c6588c4b014a05d4655879318fa4f3c65682e3199e22142a6804d195e1e8c093919c8f470d0430282bd0f4e1e8c3cf88050f22214c3de4885809a292a3dec62d0d6e332c9008cb919ca135c26f846f19791e4e6578cad1956052c1778b1f0362010c0968793198212340aa874d0ea21e7c3ea938319520d0415e851107891e4e33f87bd0d5a2c844ef8ccb0a92010c09683ad01d6089c1a08587110a18ec2908cc50ac249443058cbd181632e49008cd30f25302e21a8c0aa4a30af43d48772910b010c096888493bf010c0968d110aa632a431d8341110b17f430882bd197a1e9c24393b28f7b04b44428ccb1a22154c36a8ca90c760d042fe8375057a1e7c3de4885910a15fc2c389de910b15240218884963f32bc9288b1ea7231c3c92ec66d10d61f2c1d152598e1e0e8a928c393270632a41a08a33029e272258fccaf270632a41a08393156111261b78ab882eb197c65880a5195a32ac0ba839307220b7c1708c7d199e04b40218605163e216c3a98155036211241c24b1f8a9a010c1c983910c5a1ab492c83848893333c302854d00861ab4125d2510c5905d616f82e118fa124466740a598960294125817507260e449c8424b995603ac17a8393072a32bc9c18ca906822a620bac175195603ac17a831b07260e541c8824b195e0b9c1748635163e2cc41b481dd14a5092e1258cbd070649741728448a4bb0c6c1768d83809a341e09e815a8497121436c8cce82eb32ac07582f5049605d2604c79f057505d632d8449009a32ac07582f502ea333c525c485197a04f48ce417583ba05d41728caf14960d04590cca927822c762908b1b8a6218ea525c393072a0e4458d8b2106de292a0bac393072a1b64657938302ea32a2224c31b18fa124466784490db20b9a4efd3c11951112618d839307224e4417341758682277a052ccab01d60bd462580a50a2215242a68ccb02ea333a125c39507224f0a0bacd1119520e4c1c88175068232bc36b838505ca06c463e812d008649720bac393072a2c72052ccab01d60bd46258393072a0e440528c7d02ea2ca458e83231692092c1728635195e0dac5a5424b995603ac17a804d0636333c17486050c56076c429815b0f3e049c15d417581d60bd41ca89e8814b32ac625812d281648bc021812d01d60bd46258c0902f606040ba817d1982305c023824b28360ff465a80610149092e075805500d232d42b28d06814b03ac2b283ad044e0e1c1e287cf22e2454c3cf872507c2092c15b8197088a112413180a50ed9341e1e282490e6f1cdc3ec48578a2a0aea32fc393072a4e7c32f8d071962312c65e8857199e0b743098c7d05a2360c2438019004a509406a940b81d6042408f940b182d509663e804324b306c492c8154a83705f40478c1696a30db45a853cfa70632a242bc65f1962341c625885727d231f40218393072a0b44093939f197a121430194270c564f3c21f919b19961f648de8755195e054c169941b19594f3e32f939f1a0e312c658885727d231f41c9839505a200640938025197a12149e780430ea205540d880dc90af4e7c65e84850c060eb429893c11952215c665942b087e50b431688530ffe11bc26b8ff31972162ca12515b88de456c208542b90ae332c9cf8cbd090a180c002942b0faa212c316942d8d5a10fc9e4542b997a12141e2542581d6089c3ba85611989215e29893c11952161c9cf8cbd090a180ca128c7d05b232bc35b862d10ae1f6c8f55425a73e32f42428603284a216c31686ad07260e4435b9391195d50a62b08d40a84f216ca12c7d72335500e8a98246a79f1f548cd4d078cbe32c42a18cc48cbf358ca0193cf1a0e32749cf8d7b090e011432f54238032508601280d8a83f007c06c4d83824e360aa0ec019004a0372a0dc3950722506619083231651502e02d93eca807341c6a051bd8912180c8de53cf9a0e4f3c6a053dd848209943ba53cf808a0b749cf93bd18ca4f3c63c53bd82764ef29e4c52327b94f061c9839727814ef6026919ca6d703ac11e825ea577016c03f4d07a77a341a8d5c4850c55459e331862a9abf011495d823899cb10dc6724d07846a31643bd915f1a0e309407585610aee179c1cb8391023e0aba683c77b22be1e0439f80eb0ac20e5c1c8805b006e341a688c393072e164c9e04cff8ef21e043bd91710e7e457c685450f82224ed2268c05d235503ae8b3850f0a8a500c6af82370ef6457c8dd8d1109a2502c218843d01d633fc9e44d5f9a221344a058431087a500c8b3850f0a8a03ac9b58d5f1a9e505e2f78585282b169ca09cc4f1091502ea05940322ce143c2a282370ef6457c8dd91672806143c2a280eb04b608dc3c087470e7e4dac6148c5d282312c4088800b00f9502ea08940322ce143c2a280eb26d631d46af825b281630faa08cd1108721342a05c05d0d1b044434654098abe01742f78d7180fa48742bb4cff8a1e459c075936b1abe33fc6b8855f00ba11148b883e090331d8440c9324a797199c2bc4d11a80603aca0493cb0a1e03ac9b58d310abe459c2a2805d1a215026a0191670a1e151411b91670a1e151466a5407888a103aa01d16701d6011401e8037280e500c9e5540781d6096c608540389a203ac21e825b22ce00dc01e80450a1e1344075936b184a) (ReplayFast.packedGroup 6 0x11b42218445093237641fc83f7241a16ea8adc7552329135e0258ddb01321224301812f09ae456aa13c04b0e66005c01893192842376c04c84890c0604bc0d881b91baa1b6ca0584ff1b9e135c2c5915aa84b198426354218912180c09785910852135c23788070eaa506c9e18dd4a83706e48ca540b8b26170a399c0310e65501e2c985be8e671ccc4164e47851e4bfa399c54f0912180c09787329beb4d8498c83d1009600c46f28e4b0a8a2b7c2418e4707f238cc2af82390ef21dec8ba915f27a215fc2c985911bea38ec04b9406a7871b6c2e153c18372292a9d9c591084d4d86097804b00624d8424493b3278220043ed804b1bc637842f7804b002e2f246f085411bc64f0c9e7c7210bf54f0e2eb85d3084e47346ed53c18096378c6f08603002e0054236846f0932135c2f78bc90e4217ec2eb93c1084a376a9e0c5d70baa0fdc5dd84451bb14ece2448603025e153c9d98e490e66498a9d9c54f0912180c09782390e671de43c0877f0ffe1cca9c9c59d08511cce23787531096135c8ca862d03621cca9b0d31907a2012c0188e4d1c9637949b08e4707f238cc9b1c53f23764a9c11b536189062b7a98cc3cf079a2b3296fc111018d4afe04c80c08d1b1a3400584b0a4c31c5c36e5251a2ea210c8e6519d89ce1134284820aa2a3158402d82469b33026469e4d5f8abe01741f04d3d8b0a103a268c55f09a1216e8de81b910b61d4c8ca4d318ac24bda697c55f0af1349e3c387289a4b180c0978225105e1de43bf87ff10963446236862b1a07126432d84d49a0347f49314cf18c721b72657c0b5016e0d8a64ac657263132461f783f700d2101a643c03d006e369a132c135057a099411b4a5d990e144411a877922da1e7c52e4c87857245443d2877f046527a662989e905ca315a642c7870ef527a617180450aa208dc3bc916d0f3e27a4a07917522a603ac62a82f5190a0aec28b85150bfa182c1248c65001648ac26b8410990b03ac00682490ac231ba4f4c0eb068227a452e4b2189be48aa52ec2b9056e145c008826a93d30b8c17a8c548f0b212c15e872b06da18b2122c70f036f0e7c0ba866c82ab029432f81b7048a341462c8c8b008204b43c28d3d02aa27a43bc8d63046d27a60758209072e0e448a9879f057614542fe860b049234e402a805b00c230946988047023e0ff425282af08ea48841f89261284116962a78605046e0aec132c79f0ef10556052815518b209940f08397145e053c4e242658cbe341407582f51a2a31649c18cf3025a02940208367044e0e4c1c8823f05c2352c2a78605046e1de43be81e10f3e1f6c1c282bd0d5a1b6c1a3826304ca351c39285a5116a32bc46c41558cbe341409680eb16420bd468a81550c0a32123c2cc590cbe3414645812d14ba27a43c2815582aa32161708d4a82ab01042a7815493d3322c1c98391091e27a252ec393072218144f4ca5d1a951e1664580eb072a345417a89e8848b06dc052865f01d60e5402285510f0a314c623812d048a31446428c5505ea08dc3bc91530f3e0aec28a85fd0c160924632805500b601846088c5d190e31a424689e9830227a2643c393072e0ff425283f5244214a4012827c990b32142488c86990b3214643c2e118f1321632f8c53025a1544022860502ab055411b4245848a3202641d2750e861f0a122c12d0aa20114243848d092231946348c790c2209141708c54848b03ac17a82370ef2454c3cf917505760adc28b8515048a0924131805500b601846088c5d07fa12941f884750886135c26f841318c11e161c9839119021e14642849114ba344a3c2cc8119061e1464e8491272636523c2c0eb0ac233c40f08785190e32441708ca29923154402283ad01d6089c3028485046e32543bc87750afe162c6058c908f0b03ac2b08551008a0bd411b877922a61e7c124800d057618143c24cf1892207843c2c551008a08dc3be87db07260e441c286d90f09334e10892be8f0b0e441c983850d5a1b6c6cc85870f0932be1088711257d320e9c183930722320c2488d0114bb07849b0415587260e443c0877f0ea6212c0aa8a5d0c5932262a88d5e96430e545504a4ba6c6055239ac5510787011411b41b7814a197c0db8d2118ae1cd469780450aa208dc3c087d7075a0f0c6954885a74a20ca39acc89008a1544681812d046e1de43c087d70e6a308c12e82e68e6b344467883ad01d6089c02d8725014634942c883c5090e302c69341b7814a06dc66c8c58848303ac1138393072e090411f87730e4a15fc35ac09104f906de052865f19b206da1bac2f5065106de64580411a0a303417382ef1642292c6a3854b046e1de43c0877f0efa45b43cf87530fb60dd43df831b025a03ac1c383410b0e06dc15e82b704ce09ac35a86b10c0e0bdc1418281013e20cc44281f5041a1cd2525c12d008203ac1138393072a0e5c6888cf30682292c46a8a99150a34d411f80a325be4802590cc8b0d5a2c8436a8d4696430104606854b046e1de43bf877d22da1e7c3df87db036e0dd69c18cf286e705fc03f41b7825a03ac1c383410b0e099c13582bd06e60dd415b85a505060a0404f86070c121c440db82f723852c7e00882bc9497154c21b89df8b22170a39ac3410f7e0dc410a870b07461f243e181f50eee04cc04f86910e6922161c9839102a20dbc4f747bd8f02)) (q (ReplayFast.packedGroup 6 0x4ed641387c483cb00f428e93b4818700f428e80c2838b0d3c17641c3838607940e254bd85624bba678c6fb0dea33c2a5dc1eb037d52e6096887ea96f0d3c1c24085834a0212a5ac70f2517085494554a38152528aa59c04b011d52c60d68364a95f05d41cf54ad80b64762a55c56122a252a68b78576a93b1c3c10a949ca94f01c425583f48e731ce403e54a58c82057c8e140f1802a03c2a51c1cb01a952862619276a907005ca41549f95b20c8c55d549da63a4ab41cf549b95fa0c8c5605499863e271aa4bc6f50dfe18dc3425495806a375aa49c1e101b5524690e807ca91f198c89c548d804a035293fc20d24fd031e12683168187031c00180c2a3b300e403e91d910bd522e0d08360a9131f5ca35548781560362a42cae9155e0dac55e54738f5651caa41c01f011d520610c81e2a8ff01a41f9547d8c0a51ee09682bca8f321643e647378e6e1f32a3bc12d289d51d63bb947390c219b2a38c0b304f149262449248a5bb150c96e4ceb8a9633aa132c60b04c94f9626193e4a2cf15048b349e98cbe27a2a37c03d26c54f0601e93c090b7151c42d52df80664b7a8d1c53f23454dbe020936ea8db047c97c54478aa6511a429c56110a5506e01d941aa37714fc8dd53a78a9246228e6c53f23994e961c093a684a70e3c9d2416b82d6094a643c045190d0d2e1b6834aa4eb084493a487d8d4e21f243ac3ad10e920be112882ea8d7150c42f5469809e10c492954678a9a0f12a32c4df0851518e20c80ff08a50f0e2a183c286031904180546180e20fc2a2fc59508555176036820a84a7094c18b42478ac2091a52ec0eb1a3233f4687834105ea29724f4c9e918b1516e07d820aa8b308540c448ab845a0edc2b780de915322a4455853a92ab084410b821512a9515e2ed853aa8ab184c31d44e7816a139c2145453815609ea10dc21b07554a8610892a0a8a311145e0544f8c0a0aeaa26c557272d292e0208a4aa897076c91647e38fc61e029e6c0352799460e2a29183001a4f52a24d3b1046d511e36b85bca88b010411b4519825e120c28c5443891218aa946c04d0aae4a32a20c043078a1f3c3cf812d05764c74917543f815609e2a1ec7410fc950ee01b805b26694e262aa804f271150e60279158a86f20e42b95379845214fc9bc5435804a005c0ad543380b6220aa18c2af04b20a82a17c135057950b622293b6a7eb4fd43e8542b888a210c8ba8d98a37314fc8dc54278ac215daa10c59304f54b8697087cca2c333bc9924855a2c221529e8c5930b794f162a291cea76f01842b283e0a493180c9249194a36346c43ea53858a3e4eda9b0c4392667155493243a5874a0e12955c0b70b3a10aa078c01f01a903b607680f10e494926924862ca5330c5418b82c324e7095429d527181e64aaa40ec81d0fa149463a2873ca3cf1c441ce51dba52a1aea8dad3330105469609e84768f0b181409683c50f9e1f643ea879f0eaa1e128adc3bb23b537d617982ba9b9f16442114dbf80d20fc26dac6a9035a0d8a692c70b0d224a62304c6090d260af2680c07324e5338e1bd9222986b1c6c3454153825a18140a991e70579216696d857690a7150c9e54805a6264882400c1f724e11e9e2a093848e671d4c4028153098611b22ddc061048d160e11b84d781321614671446f88de160c26b804b1c7602646f28031087239342a5858519c6498a2c1c42d09ad14763a391b488df135c21c85bb0912180c09784d700960ecc399855b08de378c2a3858308da20048b487eb085a376c2c28d990a3a11141138dd90ade37322c1c4890c0604bc1e5804b002a12642c187a710a5160e24c85470796012c01880150b061d343d3c42d22ea376c6cc8443088a0fc46ec4583893218ac0a9865b09861e9a237c55b0912180c09783cb009600c41d982250a9e36d469292631a021de43c0877f0ffe1dd43a9884b08da11bc2c085850b064654316862b0a06216435984c30c7e1f0461a88329b6b0f2c02580311b691cce2dd84d70796012c01887331bc636d62a78db50efe08da6dac4890c0604bc425875122d218ac0a9846d0cb6130c24c84d51c891cce2dd84890c0604bc26b83cb009600c42a387331a4a498c68087790efe1df43ff884b0fb611b431584c31c8610b48e68e348e67012c6f084d70796005421687328f4f13546ef47338a8e376c39992511b311cce221844507e637622ddc04b00a2371c025805109ae16ec21c8dc88e5f20143d345bb809601446e584d7009601446d986030a9e089401883b30b761cbc2c2842d1b8116ee2a785132349135e98c804b00a20f4426b8dcb0b7637246e387331b7e0fe46e285ef0cc212045e58bc9100f1c6c341874f8dfe17ea399c04b00a236cc2dd80311b8e4d8c6e4472f8e5e468a2ddc04b00a236cc98c83d100622b7c2408dc507f236fc6e3855f0b7636dc2a782370ef6457c2c993d08b77014402584811b8a0fe46df8dc70abe180c6d9854f044a00c41d993c5009601440188db3090237146e383f91b7e157c00b857f0b1637042138443105a1de43bd917122be0f840308db50a9e15e433182591b71135e98c804b0062005c9b08df50e6650846ed8099284e135c6ea941b0e9e1d1406244d7a84e012c399801700624c641e894211bb602642448603025e005436d940b1b9e162c26b84ff03b2456c3f88807081e) (q (ReplayFast.packedGroup 6 0xab42df8639054a55dc110875b23be1b6c43d41bd8b1a0ab42df82a52aee06f4180875b82460a94156957701f618e436d95268603097caba8015003e03740f3c22123bd06f60de82ad054a0aa42c6833b065e09740f3830109fa16fa0f3c4f7063616342df957701f618e429186f504424ca48ef84bd0db613b405d943f1fe6558422982ef07b60ac4ac39217031a49f426681e713fa2cc45c4815f0c8a1d6a0f3c1e713c227dc32081650eb74d2497741e78eb6079c1068a4d14b619049a494e48eb71d6c5268b2916564b0431f8161094220543b3475b8c82057ca7287af102e1d6c25081891702053c52d527d96d227c45918a5724fa2d92959c20d258149f6a72820d24fa4b02180c3830c720a94156957701f6148c10c832f04ba477ca1f81dd25660c0299dc43f02494a6631a8684a4e71584954522386d22ad2529c0cb01a24532528c32f2a7a4a624e1c32f2a7a05bca65950d24e5270691e9547244526e60fc8205024921ee19794eb04be0ba4026830b2ae60372180d58705dd06f615682a50b1a1bec37a822109ee16fc2919577292e18e407d932909f612f436d84ed2a4e477c05d943f1fe6558443d845305de0bc4a7584cd07b60ac4ac3831b06c6063418089c3161a1c441d187c70f921eb43b489b9037a276c0a78afc9373294c9778a80860329440f38215042226e44e0864126920c02528c70f07461f1c3e487ad0ed229440de933b13aa4bbc4e3533b829e53945504a518f5a29444dc89c102ca0c02528c7ad102a539499d8a50aa4f0974044952705e121ee15282ad0b1a16fcabb80fb292e147c38180bb1fe6558422982ef05e253aca5382b10636516c0c68ad910f61c3c1d187c90ed21f1c3d69591037a564e4e6814f15a156464de94e5149d21ee10a821113791af6349819110f61af2ac3d58705a1270e10a82111385563e16882eeab1b018412450c3a18614ea66bc54319ad4c5e0ba931692cf08541068966aacb213435c531fab0e00ba92ac703263e495412b54c3828e11ea4c9c2bf2aca0d824c2d4c30a15260e023808e92b326144ac83230642260a4c2c99312c60c744c2558b843a142aa17c605285d56263a380c0ab0f1c0ca69c13f29a502160d48084ab0b1c441cf5583808a010479b55818a5e14d42f2557f8e1e0e7aaa2c3b72a890bf60af82fcaafb159c1fb5545877255145a7c0fb08a527ee07b807493db27b418f89fa8f3b2d3c3ce451b806e146c119531f80de55d20b5c16b263d55ee26284c3174955e65018a05097e282aabbc51f2aed2cde0b0815f166d19cea8b8672a027158480955778a4217925b0c19303222d82aa2c52d2a8955d638186fb0dea559aab9c7032ae302a4053820aaadf013c06a556d8e0653fca8391c480db01b41f9556b8b2e09e2ab4c0b30415559e9138256aacb07fc18a5563802a007c06e5561809a557e06e802502b5557616394b0aab30c84aac555b8646556aaa8d5510ead556e262954ca9ff165c13b4b3f8646053ca7f8b3ea7c3205c3e44671a7c219c2aacc707041a13140a786272a95522e1bc82c72915555e319861eaaab3244200555391be237429d486d84220dbc43681752a5155460c98742aa9f14ac29885e490170834405839ea9ff085438786fb0dea057caa594590c4253faaa6c14f042a0dbc436880b8f8e1f243ac87691015552e0af864129f555260fc84b6a8e30d7ca388360aa8f06a413c5541aa820c62aa2c5330bc9550e2699328aa8307fc1b2553f8b1a16f2a9ec22d04620c4aa5dc597287d202ea5d8188892b131499284951016204aa9dd3450d260db4a9cc8710d7554de28192310d2254d64138834aa671c0c0e481592656082a974c34b06da064497455318b1a16faa97c0370a364ee2a2bc5df28ad54b61638360aa57290c1b78b0eaa531c1c313866caa4f1c0ca92d17b02b5548e19d8631265953fea7f86dcaa432b644e684c515a15476197824d2a39547e026815aaa3b0b0c189551b8dea1bfc19d86310d0905b625b84b302da0fcaa8ccabb063a2a72a8bc3bb076e12ca304c6090c592a9e9e98aa6aa2b08c41dd861d0a75544e0a78aeaaa23015c03e550f839a0372a86c2c3062919ce2e284b88cdf19cc370866eaa17005412b550986d61a4c31386ba82d312e40b484b2aa0f02bc13c5505a44213a2a81c6bb10f721ec0df550180ee4cba525c12f149553fe3ac83670f8e0e7aa7ec14f0385525e19d9496a9eb0cbca7a54fba7c219b2a7cc34f04ed53de266920ca9eb0afc8d654f382ca127aa77c6f50dfe53baa78c6f50dfe0ce4342433386661a12a1ec05d26d250f403e4bb988d2127a5d4cbb9098a2ea25a7c323063a2d3aa77c4d30d0553b6401818aa9d70cbc178416982d211eaa74c2bf19c5539e15f8ce303fe0c62a72c15f06011ca603e83c70e51538e31f84a0a9c3057c0c454dfa486100a181c7ad060553762af92a8a9230174a48940ca9b70bb41628384a9b345ec0b854d786b2082aa6ac641064219c2551c641154546d601b91b48ebf1d7c0c454d38286082aa68c0fb015202b4a2d94a708a5533e54383231389533601b93b900ba146a434c18b10d219b2642cc85046d532e0b78316a993133c3455403a8061de2a63c021011d531601b803d1b5d4e3e9c7877c8b7715942dd54c383f212e2a60c1f90a1552fe108836f10d9) (ReplayFast.packedGroup 6 0x35d4652817d2c4e3534b1587fd0e821e0c040811118f64b646cd8cd10a7e5112b1bc0a7015a1152676cced2c6d58ee28285010b0a102ab1bcd9704ba3114b15d6271a9a141422e845f0bde0444b154cedac6e096467656379b2e1fcc8b882891aca1fec41f87fd0e8235d4652825d188a00d4b138d4d00b6158403e807f237204440bf8d9b18f6363c1fc9388ac671d043fe42898a0a140c1444ba5894a2e92b11c099081935d66cb96271a9a588c6ba96330fe61414b1b8d9b2c7317bc22e5637ac4e3534b118d752c661fcc28285010a06155496c8c7b08be0264088840d188a1fa465387dd05123592b1ac43d01b558ce282850122ea102c2068585013258ae6cd92d918f5588eb138d4d00a24d846cd962b19a21dec931962318f558c609e802ea1870ed41e490c2ac5f2e6c5c9962d8e4245f2b15c5050fea11742f78d96ac531fdc41e562799b23342b12c04d2c451f4e28287d2ac4707749294195a2da027c13581950e49588630582baac3f199c2be44118b0a1042b0ec03300f9478e2eb91e325fd586ea7f8cf508a958661ca864d0e094e4e05b9392ac2701ccb0956178c961a12b0ad13f04ad4eae9d58236ac2715bc1f956118ca612e297ac35725e91eee3dd834ca69b153c9a646158c321854382560f8c9e1c1430c84ba8fa71e8c3e9845cac1b044442f960b88ca1f4e3fb87d2ac13183c3068704a62f085c38793170745581e34886b8ac0b055c0ac81009a2f345c1054803829e13040c48803093d580e0df87650f8a0e6ab00c6490c8e14eaa29d2d3031142ce2c994528c5f1c6c92286470c5e1a12853d0a72166121484855ff8c9657f61f291652bf7081422b55f982c218fc38783a30f8e1d6440a886528b24c94244866ca9c7058426194e2abef13341f28404abd30abc08285e32bd157d61bf821aa46748cc4f244d98b9e0e3c28087c70f921f0c40a82530eee136424f55f38db65202013c0270851020e32584b88103020c0008080abe30de4983416d8a3e148c0b6816908f600841f955ef8ad61c12af6c55522b157ae11682a0abd3457490a82a0abcf085c1d0518d808208dc8c681509637154c58d85bcabcb184423a55e38b961ddaadcc6271595237eadc910091bb237446f802eabc3184c16855df8a3e14a42de55dd80a21e2aaedc599084557661c095d7866e47caaeac71d0a15573e112805b26e74dcc119559f876e573a8dec5472379216e01d885aaabb1544acf4d8383ba360aa4cc5a1293153ae34f94ea92cf084c4b3550d8ca25432a8ec6512a39539619094e4aa871a8caae54cb8e3a550aa45c6a329154bf632b94ca86fb0df497e4733825e1ccaae6d5cd08c9574e17386d705d9574636d86d505e1573e2b3853aab9b1fd4422538d807a4e32ae5c1dd2ac157260239253886a494aae3c59508454bbe55e92ef147142f685e8cd91f5d57164408f51091a11fc7ab55c38096458aae0c55507ad56fe0c59233073556f62b3844b28fd56ee2448ec0ab7344c42438f609fb756e47ed8ef2ab7312142488eeaab6f0afc91e502d8b0a161c81655b5829e202aad9c15b05d956c607c8124a75f028c9d755af8a9e50caad6cac1147a0da455855ab8aaa54c2ad4c3d30465569e2a68fe49e333c4c79084851e3156960978487245d568e17887af05d156862a2913aab3f15242a18fe2ab3b15142a5855121fd566e68382ecab33566424884872159566684b8489211d37ee30186051bf5370eacc8dbd1b8612146e55599ab3212442438e40ab3338b42448e249fb7121c7ed55978c0618b2acacfbb1dce12247e155918c725642678c6fb0dea1b7467895918c6648da526c3691499561e2ed8ff3169d279e18f89e6ab03016cabd429d853a55aa998c48d266155ee2a58882aaf33bb40be8f9e9e6f3cdc0be9090a63f08c498f55758b0a49baab9c05d00b640528c9c0430922464aa61c61d29854e3604b938c837b13dc0de5557808236f2aa3c54b046d551687293b7201954ce17386d905d9549e2228fcea93315248ee53bb9c3a437c7d990c100724eeca354a7194e22aea3adcaa7139506f63ad81bc94e328dc1b48aac949b064466941bd855a0a94aa282ad054a293410081fb040a03ec08c9581037a0e0c0f181572a6506f65268201040a03d407b80fb02362b3437d82a52ad653ac15680e1055206f437a9329099a13b45388abc964f0c845934a71897a29c2991caa72932276a538c6ff14e2097caba831505620e242e38a3925de2b745578ae315c22b9457385050fce1a6431f871126452cfe0a793e494e30e242e3832f14e21c4451c821115ba2abc5718a9f139e2b9c28281910d325292538cbc914e2285459f8bdaa9d70dec1b14a4d949a527e0468acca6930c84aa552ef86d22aba271c70302de138c64a4a4d959a0ab415281bd0dea088499484cd09f60494ab184ed25824d2497786d9149a55dcabe9197080529362ed8ff308a60fe42ac9457149a0b4c161957504bd4d263819313a62611da977d2c12ac61bec37a86dd19e218cc5c794572afa100a911d22314854b0600d802701b949f61108124976355e4abd8bab09822ec2598d49f13992cae2a894ac94b715140f24a4d8df61bfcaab49e58e220e8a43dc31f0646279217fc64105fd1ebe09d815a8eb71bd437f833b25310c06116825e837b13dc27d81bd0b1a))))) (q (q (q (ReplayFast.packedGroup 6 0xf760208238817f2c8429087e107ba02fc40d85ef14ee2f046ac846319763fcc2778d5928d232ea6c9c1e128d1118e05f881b17824ee440d85ef1ab202fc027853d0a0a1de43c0877b22e21fec8af828908c615f408486611a3e35446c98d6aa84b17bc282845d0ffa4cfe3c193b89ab31414b1d845d17e71fd43f44bc18bde1414218845d0fe61ff48ba87832c764ee465d4a7787ba1f8459080bf08762c842aa87e107ba35645e08661097a02fc40d80bb0a0a07c4372872123c24cfc2fd958b0dfe1bec2eb94930d061b745f98a7716fe1adc66953cf8e3617ea9c3c64b0d052f061ee87e1164202fc21d83dd0fc2198425e8b21103617bc2aa85050a0631c45e88bc117b653bcaff4d5d8a2a15ca6acc555017e206c2f78d5d18724e1c282845d18e21fcc1fd9171051235629c3c505086211746b587f322ea58ea6aec81b017e10ec0278d5d233b0ffc3c54d5d8bde013c6ae82891856364e1fc878a9abb1414696c7df0fee1172691c7fb107e15f2674c43b252132fe010815a9037155466680bf1036362c027843b0f160ffc1fc8c411ac231feb1c93b8903731fc40d882322e21e0c1448d6108764a441fd93b9188131fe1e78481091e35fc6c18ca08827140c1ff83f91882358401b943c879f140ca1240bf879e02fc28084f909de2e6205fc4130bde155463b8ccd017e35841448c3d8fca1e0c9e240bf8aaa104c2f78c77199a00f41e781b107f63104088850508be1ff43a087492c3a002c05f4413879e155429e8505082611743f987fb22e220fc1448c3d1ac20fe46c586610af930f6282845d0fe645c414487fd0e9206c461e83df196e0fec96f8c18987b30f4626441388261554638441389f20f3e2aa85050826333462685ef08ba1fcc3fc917122ea207c1448d65196e32ec1e78c7f085a31c263fc50307f60fe460c8cc30cc2132c263817f090231fc6838cbe98e31414b1743cf8aaa147c00a83cd079e0fcc5cd844b279d104e2aa853d0a3e104c98c8c770bde14142808c3d0f1611743f987fd22e245d43c182892c764ee462f8c63182651fcade8415279e2eca61ecc3d182600dcaa387790ef645c48af82890afa317c33083f918d530f61fd83ff18be31ac2af82890cc245c4a1b44138aaa14f41ef8505278a1e043bd87fb22be117c0888c4104ba096c68d8ce90cc6453a1efc5050bde117469687fc87bb2c843f0841318e2348c2aa8cc7233a364c9318cc7007a15546c9853d0a0a1de43c0877d09ae45c43ff87fb0fb635bc22f8111187a012c3c585551b2614f428285010a060fec6ae83dd07be144c28a800d0b5611c435693871af9467601e8d930a0a140c0d8919d0ef21e048b88747018a4b7c0058c3d07be012c6ae963d87f61e2a8cec03d0475348e66385550a7a348a696c78324c5348e638803d1b2610b42c18d6e88272c8421d8b210aaa364c3f084130a02078427d8d2d0d6e13bc5ec44139642013c2aa8d930a0a140406e8091015a35bc2c284130fd21fd4b1e845e98170ff49794b2198161f842ac8b211a46316a590ccb31a863034291851f0a0a14049e287790f0245c48ba87fb10420a246b2845f1a6634dc08884331642309c69f83fd17262e64a53919c9a4710fc56ec5050a062b845668d2315b959062f78d42ac7f0ff45cd95bd0a0e17ea590c5030cc2131c2478481191a2c8469d563d8212036ab1cc7e3051158ae66884cd1729589e1448d32ab9310dc68fc0ad01b133b6282963899a3140c5e34c0b99da1f84291853d19b2302c01f8d9719a21f343e7917122ea0a246b28cbf196e32ec66184df094a11d2605c7e10a7a302c242846b22d21f541df4c0b8fc233b466c8c4d0a46148429e85050a02347c21f8cbf181632ec6cb8cc32b9232dc14496238fbe45c43f587cf081a000c3e655c98a064d642528c7f09222f1a68fc7e119da336462685230a7a141428195c90512365c68f849123361f443fa845d0bde35fc6c58d61094a11d42758bc69b2f140c2458661077e20742634d1f8a4614f42828d1f077e1f443fa8d96ab93148429e85050a021f7c8b887f70fd61f3c22e87cd0bde000c2068ca49a3f148c2828d1f1b2f11742f78d7f1942362c9ac8d609a3f148c290853d0a0a14043f987f522ea1f44a3587cd000610346cb8d1f2b92359c9ac8d50ab9307742908c0b2b9230ca90ccd83192546f626691e09b3701246834d658a0a1404b114ced8fc233b46b24d979926302c64b4d8f98ce312462f935918d5359661e853d007233446be85231aca48ac64f8d75892235326b2c5050a02137c6b7885f0f9e1f448ba87f52c76103422f845d1b26026408485e718e210fc06d84f50b8133b667687e09a9b14142808503174e2f8c5fa8d2387ca13342004d1f891635e45908d6a99db331c3d187cf22e21f643c185050a0620bc64f8ced00aa01a41ef8d5c99db14f40228cd11afa1e8c3e791750a4e149429185050a02012409e922b005e137c048840d1add334624283c5243211aa652cc771ae6302c6bf446b8a02140c301846a991f07740f08c8d237a348a63dc4911b06323a622c1112c391f866cb8c7b188a33b468f96271a9a35d4652850319a20ffc1fd8d8f1aca060433382890996207c3f04cd1ac4e353463d8c45009635d465285052bda366c2f7853f08ba1ff43c1944519a131ee6cb8ced1a3e) (ReplayFast.packedGroup 6 0x2f8a338c3cf17461bcc28581f9096a0edcac586530c96193c27880bf0ce21f82013c0270a7519c62808c4909fe251c61944f1879e47845d180030fc2140427d87170a1613dc0fc84f12322020c25b864b0ce20f945cc46718a0a14045be8be314ea28745a18bef029e0c742628670974714042818ba318b6301462fc4f7179d316e1e785030a022e8c627c7e1189a1c74601862717e931368f085030a022e1cac58a7f06de31343b287c524e931362808503144e07c40f4926b17e92e8e1e78ba323c2000c3f085050a0207c40f4808307ca12bc5be8be3189a31245f895d5265a087450e831b14ea053c1b79602989b14042828ba30fc2000c1e7808307ca2e9627b8bbe810747842828501189a07e40fd821d0972020c37f845717c62df45f78a1d14ea053c2628ba4989b575428586f30dea1c5c25c95fb18912e8e2808b9918be0f3c6278c4d017e142c0fe83bb0a0a14042818baf1746249c3258c5b2a46515a62fc4f70fc214042064c5b8776185422b845508ea11ec1f68417005614ea627c4f70fc2140438e840c989b0f3c3f0850103f65754285871708193126282850102822f8a620c501173130e62458d429867105c29d47f99afa121424487f8985f114422986ff184f081425d4be9835a4a121e7c3cf09a6309c2758be9172f140c5cb4c2b8f06551a613c3cf09a62fa423543cf97d212f400187e10a02140c6138c03079e289c3138c0509f61c5c53f814f0ce20c6c1918b8704460e041d54c2797d2304e3f0850309da13ac5e98bd50c4e2f1a5f4c7e1099a133c5f484f70a0213ac20641418a0a14040a04be9899a2fa428084ed17312fa62668be9099e1f845ce8627173d2fa626686a58a022e9c2758b948d431a84352853a9783175c22a4ba5864619c637681e903e61b94338482381f6115a3fccd43193e1fc602891588fdb185423a44f18a02140c5e74471a2f6547a235c5010a062eba206cba7176e189c5da440b803600ac0ad43df8222220a144cbc50c4e2f0a0a0cbef0c4e2fc2001c4f1051210343f080030282140428183df18b61f7469b8ced0fe61fe43ff884b081634ec301846b08e2323c24481272a3e32323eec5ef1ab10f7e27887e1000605041ef8cb289e30a242068003017e0fe4653919707a210b427885ef1ab20f7c65d44f19826509462644c78e2e17ea144c7e1000605042f78505051213c46994289800617bc20680bf0a0a4d4c22e87f322e20a246159425196d10363f08003028217bc05f8505081a356426384f19a5a0a22263cd331aa210b41ec83d108c7012c202440d8fc2000c2f785410a0a10343308d2308b9104e3fa845c881b1f8400181411a7e02fc6538c39284a330a0a0c5ef0b42150467687d31ab2365c3f987f522e21f44144919b077e47bc42f8485007e48646df8cc3077e121442f8141081630cc21a963e881712942808503086a137c5e74141890a31ec6aa40038fc215042098823000635246cb8d8b081612442428ca11afe10342528d61051245c40a087cf1ae61f3401f8ca4881b04f423b84df1b061102205c5411a92365c6c583bf0f9e45c43ff828908d635846bf84a509d60f3e280850317e9000e209843f0005050628285012c45000e1e7882308261f842a085050a0230bc0a0840b08c6310414487df22e21fac3e787cd000600fc2068c6288c71f842a0848508c6124425e850507b6129426385e708ba1fd43e887cd10be00fc90c44c78fc215042428463092202fc26391a71892363c09e853108ee13c42de44c78fc2124405f8bc1192616f409e84f108ed118e63391a71acd102e62d8d371aca118c3f84141904630bc1e787e10816316c69b8d650fda1fa48b487dd0fea11ac2638d3b184e0504b13440b904630bc1e787e10a8202fc2828501077e1f3c3e8917122ea1ffc3fa828908d611742f38c41174a318c205857f1a9a13b42de4ba5877e1f443fa87cf22ea140c8d38be91ace0ff45d24c4198be469c6a84c2f8866104a231c78308c632ca60ccc4f0fc905061fe8140879f208c20987e1087e10cc2a08c191b2e316c69b8d650fda1fa440f87f5079e131c2478481184e323469d804909f2341a60ccd3f18d6469c6b54be9898e359461744c78a0a131a56ecbe9099a2e8a411c413017e141421c843b085a31dc6b98d650fd21f743fa828908be35840888ca71881104e56e8413017e012c8b9441395ba104c4118c1924f21f84374850103d2140c63f8bcf23c22dc427784ed14de2f541b7929a98ff141428083e517762efc2768bc50c4e2f0c38e9386987b164429d4c19904602fc20283d0904702fc93c92d926a60fe44118c1318be31fc6264823a4f20fe405f93530a0a208c60c8cb702220a2422f87f70fbd208e05f93530a0a30f41448823277204443c087fb08bd208e1e883f91855131e088845e88272b7405f87e10a06499465084131b16198424784c710461e0c8b9803104723332209c3d1232e4d4c666841318ee04446204ca5881235fc65284df0a6248ac6ba8ca0a34f00fc6b291a70f992f062458491090a2f029a5c5f70e0948666338d8f18be304c2958c6b07fa4d2a6dfcc632432359a5e0c5310b22359c6a88d6b26b2324a590c5c114ef1c5c994481b89f60ab406d414180d230349a584a50a5636fc23a9221034e00640a0808f0442516a231c541239d)) (q (ReplayFast.packedGroup 6 0x6dc37986f50c221a941f285010c9e2d9a0dbc6ed0a0207a43728503180a2e1c60187e1051206da20ac0270e461c741f684150fa51f86280850306ce0dbc1b58a7f22822d7a3eec6bb252a55fa3e9c5030a02300c5c38a270512140c28087d3098a2fd23e9c0030c9f188437681e90dca497220ac0270e2e1c8438e83ed0006184437a86f30d4a0f948c880030c421bb437485010dca2e9c5da8bb3176e2ce45038321098a19b46c388630bde5592206c64f14dd0fb6275802700061b3439183ed09de33442818c5b17a90fb601380030d9a184437a86f10de61a941f2840d08aa105428391910e3a13bc1f68b948d4b309c22b466ba682010409691fc804f19ac3e9850b03f207ec93480270d491f4e26680270a022e9c275962a8cd7009c280850317ea009c62442898a02140c5c38323144d009e14480270a02140c2768c5e89c70c7c4364289804e1404281828909f213bc5e74289804e138c33584eb0512009c2818bd50a06193c00186210dda1ba40f881e903e61b9428191e1097a284c350c14f09e253ec1b3831b23e519ae0018289004e1884374850103e207a43728503180a19ac5c38a272ab213c45a683670ce30cb48f9466baab6289a327cb7117aa556c50944e38a02140c53f84eb14dd11ce0d686a906c10a2601380030c421ba428081f103d21b94281828908e64784ac584e30c9e313431a8c048c9f009c28184eb09da2fbc509802700061ba40f881e90dca140c537862109e20dbc56144e3980628a45c48a8109da11ac60344738a02140c2698c6318050a26013828909d62e5a235c36f09e10a26013846a810710cc4ef40278a02009c0fd82890106142c26684cf1769118e9ed85fa889f118c2004083804e07ec28584bd099a0a2400186210dda14040f481f30dca281c04194fb029e299c27c8c408513009c0fd80030c421ba40f881e90dca0a24275850b09de133426784ed089e1144254872d0c9d113e22684df192a0fb65cf8b3514022984aac8b9c82eb0e8c0ba866a8513009c10286ff089e12e426784eb0dfe009c102844f000612e425e81fb0c421bb437481f103d207cc37284ef099a13b45008b9d14c22e7c0a7955b09e253ec5b1836706360eaa05fc5270a7218ea013c027000611cc26680bf09de13ac31086e903e207a4372828908a612945f4864e8513009c001847307da02fc27584cd09de12f431086e903e207a437284e308ae0a24327cb9f14c228045a9836d09e34b9c93544e3800613ac31086ed03d207cc372844b173e2984500814f2ab653ec5b183210446138c59a447389da02fa1f6c027017e13ac26684cf17390a26254844b0e5905a62ab83d0817f009c2668003004e12f428084cf176a281c05f80838636020c1918b6704460b6c1d540bf8a022ed400186210dda07a40f986e529f6053c53384f91731020e18d8321235a2ce2013c0030106009c37f80bf0c22530425b40bf8dfe545c2ed800302d20f9422580bf0aae456400d959e817f175c001850109e2515c2a983cf051259045d940278106000c280845508ae02fc1f283ed08e6009c2d085fb2b162e6427b91e10a02281c5b38a6717662edc0a785ef2ab6327c5da922b0ce113c6280892688e70ee42ab915907a2006c61940278772000c1e785530b2210cc01343cf9a92362c246847f194248ac6bf41418772154c61e40bfac1218440a040838106115420a845707ca02fc22b83ed07ca115420f84150772000c26f891f0a76193c0a0c60d040e12da05fc0030aae154c2fd80bf028234fc6a185ef09be28243388ba88283000c2ab8553017e31c42f78d8709be11fc6be40bf9a92362c23f84df1afd020e05f808309be0502041c003017e184437f95170bb6177c041853a8283000c2ab8141051234dc3ee8d4285130a24b1d8d6f197617bc3e94289a2ea1f3c3f487f519da1e8c66341418006154c2ab853d1ae635246c5848d234e32846c18c76817f1bfc27881408107530437f916509d6247a001c7e1017e000c1e7808309d60a2461c8b4285130a241e78ba30a1607f40fd81f9010613ac60980bf125e24b43fc864f0dfe515c23984b68c9f1a8438284550c9e107c29d4289810613ac2828bbb079e2e8c04184ed09d6304c3f08505270e0a225d1c083174614142758bbb010613ac5d187170e3a1f84282828897470f3c6098ba3189f1bd437995fc8ff314ac29783ed0ff12e8e05f808309d61f8400183cf18261bd45ca8ba308a20f941e88b429827020c2818c13189e1c74631c4eb17a5313e04184eb0a062f1c1e7808309d6562c8f08c4f18b707c40f4850316e229bc509836f24ea4af49354c39a4ca30e2627c08309da13ac5f7c50317a92e8e5f78ba2989313ac6684c138cb6304c0414c399b0e123c64f4bef882a45cc02884df17de123c2448d7897df326c2408c9688c7118c8b941a7834e00ba5d1cba30916120426f8d3a974734fc24284df1af12d0e61c8d868ff3515c2288457083e0814b08853a89e31bec225933d096d1036100844d09d1050625a84b3040a1bfc22b4083879e140428184f10106313c602408389e22e8c1e78003017e1f8420680830ce205041f287f88ce357543259548881b13c41e78ba30fc219c425b84b303f257542064947a52e0e7a206c50118920f942064671879e141428086f30dfe142c0fd867108aa) (q (ReplayFast.packedGroup 6 0x88405691f50dea1c0c2ef94d1265128263ce8a2c940f0124b1849eb871a057c3b049e983fe0d82496c70b124f064c669491f89a6478247ac6a32a59236602d854327d9234613a80af815e55a2466c6350d11228e326868a91433c7c24390948577152c15d489bab323c62436d4c3192920261ff92d48ff3228c450802e8fc3096c97e47d38cae13523e5c1352c411d6e2a282348ddb164421446e593d2312a34ad4d9041518a6a61934705d1181e372875a8aeb085469243758aa2151484943498a86569a1a3c08d036902f601e823726ea02f215dc03d0b050ad615a82bb17a6130450b42bb897e131450942b594222f1c2618bca84832af457381bb8646273a0dac4f9159905ee11795ea82c70e5c39085d90e0904c6326831481df0b04188405f82c632c460680eb070e0e541cb83910c5234141208a831536017c62c81552706052c6798341068e0a0469082e503b6352c518854f0c0a084411a81bb0ef21d8c3cf874302620aea02fccb1007a08cc3bc915300be003412086ed01d5017e3bc879f196200f49f78391072a090454d88d1072e2a0c3148d0502c603ac1138c0d070e0aecae78725289e144428a86950c0e3094077805f1a96097468a8d41036a33cc1a0817b1a420b9464541b5996200f41c99215270234d426b8d4682f71dec8af877f0f620d1c14181b506ea15d40bd8711238506d638793d3106e46340da8760848318a46828163196230340758387072e0acc17a8d150482348416f82e1191605546a5804127de20bc3bc82b50f960ec44668d3519ee33cc19d834706920a0c140889b11ea085438794a48f9732c407595cf04ba309215ac0eb044e0e5c1c888d9150e08fc392424182c60ad41598cb107260e5c1c8834119e648549c0938304ee34d46a38c590afe0ec42a59263007a49bc3bc878306d60904543462982c632c4075822707260e541cb8391273a197c69c803d07661f2c64582d505b24fa416e8d151a4217f42988d4b04ee153c1198cf30ef21dfc42587d30c524f74543462986d60c7c31447d3872a0e4454d836b0c524f4c4e347cb872a0e4c9ce8d39076632c432f803d27de03ac1c8812f2b9e309412e8d631a2a1f2c553918d10ce06e49478d4a8f970e541c9939d1a720ecc65880eb0cbe00f49f7812f2b9e30943e5825d07222a6c0b186f70e021a1416d86351a420dac55447cb872a0e4c9ce8d39076632c4075865f007a4fbc09795cf184a089c1cb839104661de4392823f150e097468a831d1389058e65880eb044e0e4c1ca83970f96058c645815500824fbc54288d5047e08cc3bc8725025a04bc682939d1a71058e3e5839307222aac0b1831d1391058e3e580eb072e0e4c542823f0fa64fbc1138cb1007a235411987790e4a058c1c88aab0296345419d82e31a82272455b8d4b042a1c3c33094528fa71f2c0758cb118b2197c68282f51a2a09746b18c25006e09946c18d388f970e4c1ca8a988ddb50a412446e9807606e406246e587324c8a36fc11f13051a861df924f22cd193e2b082f50af220e48a9879f0492003415d446ba5624dea114c229012e1c9220ac11103c91036971885e87db10c402780d6879f500c11b4289843a48320f9c825101107c637086df08d2127c26d81e9904e204a0d5d5510311009e1bf95d680070a242818501004e141456e84eb0512009c00186210dda1ba428281f103d207cc372850309de13b41e781ab099e2e820d5c0030a061b940f981e903e2141437486ed0c42009c14484ef09da0f3c53184ed03560a2400186e503e607a40f885050dd21bb43108027097a283c5dd8bc50d422f0a1e7c4bd099a134c5f68a7317c2286c5f586a108d62dea144d1e1004e000c31086e90a0a14040f881e90dca0a245be83cf17e22f8c1f684f914ea11ac50e43ed804e14142808bbe879f009c2828501174906ae01380030c421ba428281f103d21b9427581aa8513000c27691e1004e1884374850503e207a437284ef09d629b40d5cb6d178a283c2358bba834f06ac0d341b78dae170a0bac5570c75009e0ba8507004d05d60ba84eb004e1c8c38b8503036e0a24277840d178d0a260db817509d6009c38e850317a506de013871702ea13ac62787230006188437481f103d21b942778a6116c62e7c500846b172905d6013872302ea105428083cf051213340db43cf804e1c8c0ba84150a020a243918c4f036f281c1918b6682eb140428183cf175e105428180270e4214041e78c010e462e1c0ba87170cb60fb400186210c9e12f40db863b05ae154c68d464f882a140c01387210a020f3c6008723170e05d4001864f0aae154c68d86a584ba101a1e7c0270e4214041e78bb3099a313a1e7c0270e46105400186210dda140437283cf097a1334336886b0f962d9c0f486e507450f3e0138723082a0fb40018501189e2d9c32785570aa605d41e78ba682eb000c31086ed03d21b942f781748c9f009c38b84150cb60fb431d8002882b009c20a85010a061c746014415804e140438e8415189e2ed220ac0270e3a14042668bb487db009c37a86f30006188428086130c220fb438e87170e46105425e81b70d4a0f945da841500061884013861307da1c7438b8723097a06dc280864f063646b43e98323063e27aa3e9c9f906422cb2327c0270e2e1c7400184150c42184c1f68723097a) (ReplayFast.packedGroup 6 0x240c32085010e0e1a4c1c58c6b064254a443088630eee2134606950917e224e245bc4f90d7723dc63f870711ca227c45d88bf123a1aec46d836b112e0c8c10a94af2a511aee016801d02b6239445f85370a4a31a431d88f7076a0eec44b86bb11720c8419b889a8d77239445f8399112231fc47b86270e0e1a4c1db83bb192a0cb446091f30a060d9c27582ab0d7622dc4384c7f91ca31a4464895389f224ea47dc94317d6254a472cc6911ca23ea475c3b707720eec2758c2f08a224342e391c291cb23ac1b688f711ca06c429b852518d218ec19f802d076a00741dd862702b63cbc1c28525005214cc1da801d07720aac2de82a901aa110263dc63f2a6a066263bc21513c931c638783232b6931a627b88e4920f23dc1db83bb120d2fb638683b707763034419863f0c822fb44994b5388d253ca483c63f0c82241a4a6c445076a0edc7a384851e6124fe1db83b907763d242228f40911b0834109888c921b140c280894c913b0ee41dd889c85d70ddc19682bf05d5242e1bb831b06422464485490586da4902463c3b70776241464a893e918b0edc1dd816102be243245bc8c7116e230c462891d071e1a44af1491d876e0eec31f8641123922162e78884925b227c1db83bb27ca552c4a68c95121524961b7892c903b2d4c245847f21590f0640e83c0913f2494634889f0982248a634c4bd1865249663484bd1866249260dcc1b2bcd31ae01680230052007444b84f90ff131a625e95170de60edc1dd84b5a98212d2633c211032606fa631c6910e161aea42ec4b50de653023d4c54d0c0a1f2c3d4885d2355317e326831298b30bd462c87ca98b7454c6034c598f421e1c6034c4d83420d72624c38d07120c92620c225007a02648d44c3d97d213fa61cc45108a61bd461bc1fb0a1530ce1da83b70801309e01b8c258a965052609d16d240127a615f831306221be44f44c0f86ee47ca606c5cb0b9223f422c892a980f1594ac64c059eba121c8964c038d0a300637c86dc921b243464a894e97e30aac46d4bef897a57125f5c3b707722faa456c08d080522461528890913b22b45f4889c97db325448148918546224248ec8b9192a230248cc2bf05d12246153889108b2246422d891c88b3178c1db83b9020a11625f5c5d708a12f8e1db83bb02be05844834945857e04c2483c907192a25125f0c2a704f12f3e34892310e0e189c41295389797189c262954a838b07141784bc78da21b143824bc5886611525dacf1d2126121c8544bb38c6e1a225d7c56b0c9633825d4c2212ba92e962c6858f0e092e8e18594d6974318dc2ac4147828e46425ccc71d2b152e5e7de8fd5090e3bb25c3c61108f52df637f86f50d15108607f842096f75674aae8fc10a7e3efa5b6c77b0a264f1a5b3cfdd0cc63f825afd48f22692d4e8478481212d2d362cd8360968715ac32583f6967300fc3e64b2d801609a258fc03f25c52b761fb852908552aae79c848f220110de21b93e2955351541734a8780861f32541c0fb01ea109a53fc605057929d601f8a738a861584a3c4a6f9f4219847d2473389061cca536c341163e09aa210c42108a9299e261816129da538a531c5d72af928a63c5931907a1286e38e84cf2651193e302864e91c715849e548d5830a4f5a42dc56f04b246b412b47518b3213942144697816e167413c43878c2a11ea141c4e52bb50a0626f847a848709d407f961a847f0c7495a41b3971e078a0cac1951a1a4e7c6bb8207041207f4101823f1b1a180c0d98d2905b20b4c6608c991a2e153c0208489046e1dfc42591671b0906ce11f8d8d032a34349cf8d771452017c12182811b121adc1418c9903663302141d3e90a46066a0d9c603091206ca140c24314524b6402f4243847e36340ca8d0d273e35dc514805f18d2090c6c49361193200eca0d87510efe20b46604243847e36340ca8d0d273e35dc514805f0d6e151c42d8c9900a24fa4660852307b255d46b4423f832a3434514805f07260e545c785570c2631a41688cc10032458c1ec8d89057635a20d9c54f00824eaa0cac1951981066e21d9264832b0e4c1cb819519f64e0467a9383143636220cac2431a5203ac1138c0f040e0e4c104838703fa080c1ca839707220d0446a8aab150a2a64140828305ee0be417a823f1a2e097419d8c371392361455b8037042a08e4387877907461f1c3e487c30eb207d43bb8189013e06540d9812b0d2e066a121c1fd0406081c104824305be345c17287010dee1a1c1eac3950722181a121ca2900be29b46c48243076235a421788e28487298c6348cc114da36249c08cfb012e28a402f8555193204b402080eb044e573c61b804b14ce0b846c6882f0a9e1de4392824300c2162c6ab8d6907f610bc1ea4a6d94c631a46608c99008203ac1c9839724c6152c3bc8a6d19f633d413b82751ad215fc04883b114ce090c1708d8c94db33045318c6914da30dc12e8a6694db4fcc9314a639452017c64c8cc10082299c1708d8d105e153c3bc8a63270633ec514805f009e03ac2c381e10876494c06e8d6901220ec41214a67840e082437b81fd04060e5438083911a2e1a2c3034a63a5b23622514ccd91981289e2438c80943b4ddc8b6877924c5286e6b482bb18d1090e3cf82270c0a04b43ba87250486513a50bc61b05a1284e301812f26fd28461a882d08bbf)))) (q (q (ReplayFast.packedGroup 6 0x2f1242dc07310b52256149889491770cc44a248b9828628421a4c55106910fb605683ec81df059c07748b7887e524a457c37b2b6d10862ed84208203007413f817b020122a61c694a48d7b0db435e48a7ab0e208a44fc20d24d522562cb956c91171c2ca8445698ad24952297c6472a450c0e18e949c85f70c0c3e340bf817e0ace27b88e084c705ec13f82ae84a70ab449b41878f861e543e4838f01ce085c43782fb03e902feaeb823111ae23e43858895017e22cc10892750f8a21340c382e705d2052c3108c6311de00a446986930322540a0c3d2750f861f243e382110e16097418d817b0a7208c429385350a5e08bc197833b119e2264479815f0c8219b426188ed2aa657dc47385050b9e094c9a2818d06ba234a05fd5d711f2225446b870b017e0c6c1ce87c7065e0cec467889911e6085433684c511d102fe44f88d32bae23e444a88d70e16222c0bd8231045a08bc17382e90296226405f821518be0e8446787c7063a057c3ac905d1f2a3fbc81481870566098c452c0372b9d227e118822f1899225646b8231045e22541b7835d034222ca19ac231045a0cd462f47eb8fd64eba44ac89511ad2276118822d02ba0bdc467832f0621225e38a92c8912b0dac469417b91960a940bd4893842e2792448c891111d05ee46582a702f6223c473845b11e1224622d88e6911b13ac215417b820a178c0bd41e983d20662442c17f26dd06b615685be805306b40144881865a57d2336c64102be1d643d6886503125394336814b264120962528d0090330d841ae87f98b3650fa35dc6750cf61c1229bc5610a8a15e2299c6490ae114b67a8888117de3012175c70b23b60e72016cdfb1c02182c7204029846208bc3548364804725541cd401d85d600b40118029003a2372292c80103c5136e10a923328b112d638d8682877319145a942eb87720baa24fc6d50b85116632683b6888f1c4c94c43bb8e3e1c6c15743b989a630ca1dbc71d09a61a2a1dac3890326320a0d5c50103550bae1db83bb076a0bac38b83b9099a12d20d5c14f03550ee617584f712410ed617584f709f6111c1da892b117624bc0168023005200743fc815b029e24fa1dac2eb09ee0ed427d88bb0326111c49984ed121a23dc0168023005200741db83b908b22d3c22988fd112603841c7820f0ff2058440c4447925e450c1dac6bb07720eec4878be9126907ae234849f03d6482a175c2eb129624bc00184f9117e248c1dd83b90d7624445f4894903261a4447b8707120e24bc44f83b5076e229c5f1820d088e24f426d88ff11220dbc19192b92969136e1c78884888f08345f183b70772116422988ff01c20e3c47542eb8a6e149431d88f7116e22e422388af104a136c24384eb112a111445282eb0e1a1c1c47d42eb8a6e149431d86bb11ee0edc1dc82eb128224544618951113a2d3caad888d125a242c46d42eb805a00740ad85370a4a18ec35d88f70a6614b4234894f12262304454955b2ab2236c1758908912b121c016801d076e056c7a344db91ee225445c83b7115e14dc292863b0776443c45b8445088e209445284da904b1aec1dc83bb11c9136e1dd802d003a056c7ab804311ee1c1c1db910f088a360435d8533076a0ee427588bd0d22225c26d882510e2581c2d091ef08821f3c8b89175276e4ebc77d882920a522f6461814f1139225e3838003076e0ee40c98691117a225c48e88c108a24c942e38cee912b0edc45785370a4a18ec1dd910f116e111422386bb11ee0ee448b88c917d225440c98894915f111c47b862711920eec1dc86bb122e2fa44a8819311721244242802d003a22540ad893e912b232400183b7077222944a1894f08b22d3c2298901112a03841c7820f115e231440c44478362231c27c88b7000614dc292863b11ee227c1db83b9077624ec49a87070c4e1a4449c8469126632546178903125631ac1c686410642111ca3a4939800623dc1db83b90776443c6c0844512562fac6178939126631ac5f688172649231e35d83b90776254a45cc6bb07720eec4638953118e23dc45c88c70a6e149431d83b5076e0ee41dd921b21ee25342348bf1125630bc4994bf189f2231a4a6c4f91269231e35d83b90776231c472cc3d121d231e29b85250c7623dc01683b5003a0eec46390f70c4e23240ad88af029e3cd2463c3b50a6e149431d88e507720edc90d86bb11ee00b400e84eb114a253423488c302b6231c44e494d876a14dc01685250a6614b400e88c102b622a4463c14f1e7922961db83b90776126461788c7128622f4aac88a491cb22dc29b85250c761aec47b802d003a0edc1dc83bb0c4e122448b8be912a211a44a78c2f1286056c4a648b78a6e149431d88f7005a0ed400e83b9077622dc87490ef0c4e122449d8f3309f2056a45bc6bb07720eec45b88e512a713cc5f4890e91cb14dc292863b07760ee4472911f113e448c45b84f9126a248423484cd1265239645b88f71173189c4a948b7805a00741dc83bb116e1214248815b1e9122de29b85250c7600b400e83b90776447c243815b1e9d218e320831f0cd91aee47b8c7f0e0e1a4c29b852518d218ec1c5889f076e0eec35d84ef116e24bc49a86270a02218c64a89330c7e11a40cc912d104a1f04283887117da20cc35c89390b8e16842fd4863916e24bc63f86bb11ca23dc44f84ef126a) (q (ReplayFast.packedGroup 6 0x57b26bec4eb255535ae6b583848aa315342a894991fcd35e61b286a31a4535de15f83849a6f0b4c16f8148828f051c8d6478d87261c143c68d369aeb417c84b942f0e5e4d5a6b2c6f91ac935ce8e288d09ae341649d791269adf24243414d6b85a60d926b4cba50b79359e92386850c9a095a486c0c912190d5e2cd83569acb167c32a45358d5252c20d2d57101b904fe0d2820b027e0d92293c5350a4e16f26b0d18701560de413a4ccd803e33326acc91507ed0d5e1ab82769aaf18549104d5586ca0e1220cc41908a9354676a86631db10cce38f83329a9b147c32c4d4ba44e5852271c64109c51b4e36486d299cf339c0fd95070a5258526a4c5af0e2a16d43638d478caa1c126a1c91507e135063268331088d34fe7cc84451f35236e8bd88da9a770b141b24d398b1e34de351853a9a6b4abc329853a9a670fac2b84d2da1660de48c34d2993e2295c5b28b2316d255645b54d238d4e14ea690c2cf06ca1aa423a4ced8a5233b264dcc9b1b9206047224b5fa6362d7a68dce5b1b3a06046d54d179d8e198c7614d15890e12447694d0d9cae39842428e588da71b4c3824d059cb6368a592ceab0cc23ab24a8c95106422c9232ac6550ca214ea67dc4a9248533de13d853105a116662cc870499e71314a944cf19096459a677c27f02f60d3c137868705d933b6298865899c319dc33e870499a719643824cd18b2614ea666c02502e11a0633c86810e0932660c28c98998f06f4a9f4cc19982331c870866521b1331e331866721b91a6e2e1869b0a750f1e1e39086998724243424cc1a112421433090828c9f198c2a0864e99772e945e385c2996f129c32c4cb38cb22f1a658cc9b21613296783817d20553286055881904e9327e05480d490ab18143308854993706140be8f5a993305f47944c979be205f47844c93847a03ac30d830d174a14ea647c0a92a1d0f1e1e390de991b08f4075820b118e5852645c6f90de21a12641c1d7039a082a63fc4ad061e05c2495d17122ea24ac3ba4c6b82e2082a24fc553093d31a62b08ffa98c7157c6024c5b8d965822626c545187b5034619d33f108130367d584451f5130162a1947890b3150c42c8b3897e3016c2b08d7097df55c406c4bed986a1a242a9890897d739dc3318e7a97c704ec0174b7f824204641054a09941239e429f8e76941315142a58eda93db52dc176479d8f3a27b45044b4596fe0c745a2451d807a14745a94bc58b2653e25a9c03d257d2d062c28b2e94a716642154a518132248a508c1a9140f069401749c3a2be14324a9c0b50851254618e83231681253e4728124929b23744a5c1010541176e1478696834708040d191470bb6115a1e3cf2d1c3a432c9e683c70ef60f747d949498a82453a091c1230415251697e84788e57124439591fb28cd250e0e3820a9283131494143338c9a0cca0b5c32f02d524fe49f8941030a05fc77149419ba606046d9493faaf2377a49ec54b046924ee0a784c5269124e68ae92ce926f24541f940118022001406048558a82215431549358e3a133c9c34933807a00ec771492f8a26103a496d19f285924ae28b8515081e002c1f04929a7164f1205ec1b90179248e931803d271524862b287748497180c125491d8c160af248bc037255123e62a6924c91e3180c9bc48ef812209e2470c0372575234e012827a919f0604917489d98b61de224dc49b0e4d2246316851723d5205e02d83728947205c251488f80824aa2444c5310a4616fa43cc015283d07ae43c87c110ee20540f547e78c8a53ca3bbc5f926951d0e2d885b70a751a1e31b86310a7511b6097848708d9092e2a88045090a092a159c2d105b636d2131c2d105a636d20c3c435292500a60c380bf070205ec014827f055e175c44b88e0830f23e444780bf030e0dfc15588e1017e0ddc19b826309d623ba131c17b01ce02fc1b3838f0a021a4447888b311a6172c107819305661f9c13187950e8622744374263817e0d9c118876304c50ace05f836704621ee43d9876904c721c40df920502960aca0c3c18704c50ace31082ec830f179c4708029088602fc1b384f909d6235c45988ef042e1c2c1d089250d221f243e2929b0f82213426e88891b32455c8e5415d8c961a1a015c71d08aa11440fd850b09a6133c1fa4029856600a427c88e08053223c0148891066e4784155892909a600aa014c0bf070a00a40bd80e7071e149c29a88ef116623e447388d70a021a440c9820f24ea173c38583b50f8605743bb863d030e23dc467491580e25172489c6f125852446081802e921f1bfc37a86848afb08949b9457b81960492286c57d0a1a15ea1b9c03506e5159e2b395ee8d6b454c123872504fe1ad21dcd1770b7507a60f483b8803b007450341a7803a069a486c01d237d242e00e92b68c5f00743174909803a5802483c01d2c09240e00e92869203007498f48ff803a564247ec01d19e123ee00e8a5291ef007452848eb803a270a042c01d010905ae00e816a91d30074a2b48e5803a4caa423c01d108d237600e921091b7007496b48cb803a4912464c01d246d221e00e888681bf007406f48c7803a45322e2c01d0b8900be00e802e8a77007429d48c58c0a4d32461c3ad167200fc91d48c1891e054a29cc2152b7d00ae05f837f070214e4118802b0a4e006c31d95b2917f085c1d148bd81f6) (ReplayFast.packedGroup 6 0x4d2e2628adea68f12e45d85341844256c253cc4c314f149ee390927aa67f077406d43efac260fba99ec43f01b54cb62ab93a2a657161c597532387520d5c382427184e20a82990c5ef0a194c7e0ed80daa633195418b43efa5fa0fbca30856b062d1e268a894890f1145be8a8916f12914c2631d95a2a5f7178c08282a0a5db15149dc856127614b9e38285670cb14b8e00f81af227d32fe00a8cbea5af195418943c187821322964c5430a9242d24a2c94527394b0e0ef9434826f547ca1a8139026e2dfc97252bf87520e9c1ab8c2129fe4524382830f1ae5037605580dc964b2c9475852bd852655aa95dc8e923e903e607c950684371c7c10d52b991d2114295ace7903723bc2503c35f06c209b4503523ba2f249ca529c44109ca294a5a8c531247519f695a867d16a22e1281ad0351f4d4ade5b28bad06de29926becd7d0881362e7be8d8b1ed54ad69d4867c935726ac4af84c313593f6e7ed9594a557151494dc56128912e265c4913109063d825c4c481091e3d4a4fecb8913fa12fc26189d293fb27f42608b8297132e244fb84c517014a662a7913aa52f320481a4a0f97862ef42618a0e94c7298c2fd52958bde3efa947d4d3110d2f2657f8bbb95820dbc51e499f9776267c22d8bc8a06b40d49c68eb2a5134e4c8ae505da0ba1102943c3e7082e14ea7dcc1ff1f714a168ae9242839f07640e7820a834f069c2745283817e076c205480388d2200a6b2c6ff1ac948be91785c0a49b0ab492685c081bf34cc06f526f8e8615c62ea857088cf119c40148a38e3a228a935c553174a1afc2de4281a8ca14c41404a15942a2f442618bdaa4d31c4c342525daa9e58222ccc5950b3149562169154963f2c7c59c4ce18b36165c6705253872a19345d25245a48a1a5a13ec04504f9330e3898cc2a25b44b455d4d47872a351a926c1bd178d1d463a88704a48f0d649f882d0877f14541df5245a60616b26bbc2f11aee0bb2920d0f91eb2124489b4ed3807e3b4a13ec03d0082395a0d0c1a104f9463e4ec8b0109822bea341c6f90de21a0a676c6b7231d29f637f86fb0c3e23a252cccf508812956676870481871514061467d94aa29f41b58a588cef19f433b523b8a4616f291bc8e908ad48ce31f9536a45f154c3658ba50b7d47e6275850723f242b2913c6551205194618986510c7525764ae89a70986268290cd43528413ee60fc81e298ff01bc63f493b841a24ea1dac21107692f2e3838bca99cf08547dc4803841a200a14dc29b19cd331e1568cc68e57010c39552118a961e4a431c70f10c50ace30982b28af703d42bd48eb8cae23aa8edc6a323b50b2e0b382ca8e871d0c1568028a40b137c216852108520094291847aa3fb022c043808d005200ba8fdc5b50b5e0ab4014853aa15b08f485651e38a064bb260dc20f183506ae10681aa89e3083427846a18a9a1a82206c039081931061d88c40876b14041da4bcb86422f2a509c48914253ee625f95f8900705844014c71898a31c25d1c395174523f605f88fc911f15844474fb7919215c25b7cb7516ee189c5b7444988922b22582cb051585075e9b881d72611223644684409eff3ee47b68fb71b0a3dfa45cc2ed11720bc23eec7070fb9240ea9e8902a3b70b1c1af51c5a57e4ac48e548e5817e23928dfc61306c1251e108870b128d46be86c8faf1c32533486351ab810a09f28d4c1551675469e2e284b684fb02cc13e48cb8b6a1c5446580df255d467eaac8a9aa30f0ac41a54d359a6a1c128b4c04d27f1459606480cf005d45068a089caa1ef43dc57e515784220e8a224ca4506de2c421b4c3690891136610a870f07460584afc863f09b22be28a7d315031125061068940960b28fc1b78b04a29b055c0ac802ea28f1c3c3858b10a2870584944514193ba0dbc4da512d95b60dbc51b51239baa447e66c8e12a177124424490ba873b1c3c1ce50f793b6053c5224e259c4a1f2c6fb4929807a24a2874c70715d128464858a10a167174c2ea8687121d42b60759226a1532c0c57e5089aa9a2b4282fcadb157628dc4928ad4a0bb17ec8be945e93bf10bc4ef50538a822fc2814c1ff0172231a05ac025016a31aa34ac90b0d293f5615f835c9e6b11e429646778cee3cd2701d0811c063e54a6690849d7b154c31d46e58dca0552125ceb31d7a3ad41258e6a9f4b154c7844f4985de4c34168453982be14e279acba50d0d356640091b323be3562635d1d718d523ee47d89b89e33478c97f801f07ed3c26b04863a9e0f3aa43e58e949db3011473443bf8a864fd41df4ed38086393a329c6530ae134ce3298d329cb715549cd4d5583b63552720c561295234c26fdc54517e11d3e379874e9be356047fe4dbf8a520fda6dbc385057e0d926ccc431235d365eb058b389b1f0114539468b8d0a4d5434543518a8a363a0e5c1cb06a20e126c7c0372921355616c8d54942328441c24d8d8a3e14ac31d442b816a069c2154bf3888a11845f993ae9b173eac6c28fa89b133fdc84e90a31b0b162c6c24d87870a0b4c29a4d8581461114a02942c82a705fc0a9431982de195c15f83189a1314a413c4a0ba2de301a4a8c9511416278c18f89f09677582430d82ee8d8f1b1c2c785c292a34fdc18e8323167521ee97d895110f627ca4a8c9511a1136060c081851b6d346e2c884549a0b346c6824d7f80a2))) (q (ReplayFast.packedGroup 6 0x151420a51e38e7e003403f512386da2d5266ec54519ba15e2510c25b080d286650c8a2108b6257a6b4d43526de056a5a2c0512b452c9e5938b449a4302cc923414588f20512673c32319cd165e08192cc84e31c749fb40fd81fa09c214dc20105350a7e2cb829e97c708c45f14cd1845e3342129c2530051136619184d88d6b089c35a466d864219b2646c22d1919324e1188c92919f12344674be7871a478a29cc31d0a712d7e18d8b5e828b051469043e987d210623c4c65529dd07260e4878923c107263c486ed08721a941578be70116072427e95a283930ba417886ed086645741cb843f08721e2401495df16a255540e495a297cf1e243768439080d236608891228f131e2427b86ec8f13575c26686ed055e577c5a884f90f124f4414783c911b219645f3494795fe28f45608bbb128d2f9e1498397099a10cc283915d250a234caa494c905dd23661978d7713d248623c4c6ed099a575c15784f9072e09fc5a895df0866141c2758439087e457423a94df27e619646b4853d250a552412e83f7197e23643c4896b9df63f6ca198dc28f1325ac3c448d99a1a2f9c5dd88d8a50b4a1417853f3865e531c6bb4b2786462c9a1f4c3e9295d2536163894c8f131e2481a490793a60c8455041c983a6055ca85890705a20724136949c9a1b4fcc686555184a20a82063c0c7040a4c12aa5c24d1295543e12c92fb055d267e95e87048b6716cc4e046ed933e1bb4999954b133e543c37693330d4a568aaa5c049080d1bb6aeb86ecaa732af451c92ef2a6f2b9c4e78c7115bd1bb626693eb2a6e1704276899f09f650d43768cbf26664a14a9c83f72a9309742015539a2ba0aba942d5a300924a12a9bc5c1133e13ec19794c7ab460124a965029a0520c52942d4b7250a097a3c4cc811baa3dac3c48fb09e93164c4e0929e93630974ad1419d833a3d224cfc5c10e2e267c178832f111254dc2aa940722e626c4a6394ea97f72fec4bb5537933e1a94178499f85e20cbc9f588890b821c5c2668659133e15548b985bf13620e4c5d248d391a61c124cfc88905e24fac26685c109da11d419b82af04ba0964759840309f6036c94483f700aa267ca9acfdb1b860f7c6865289a5124bea5fdcaeb08b62bea5f2cbfb135a116c5f2552d84be548e12682ae853f0a7ca83551985320aba9d5c95327561bb2a8bc5290cb1543e27d85c0aa17093497e54df84b6537aa84d0e329e7198c4a4489d913a08d2a77d02911ed50de3799436a9db155420354d99a720d8aa6bc65511ed534600a9162a14b429484f54c9997e0fdaa63c1f70a1552de20190d7a6a2097a4f0c4d3173126ce8ea9243054126c600c80512b1d067e4b3895513c102e60cf80b8931745cc856950a91d323a422a49878906123c86b485d9f5e43747fe95af1c3112ce42e84b283d3262c4d8898703d226caa5ac45b178552c600c94c69d673acc1a48fc30a823efaa57c0ff08ad21a6320815f10d1295e52b8b64a95350d468391a6883300bc07f84188c2f15ac30b545b843a078a6a1d45b1a850fc648a83f0a94b0204b19845e92c312fc4b0549d82b217148a2469582b21a5269ac0df1a69526e4aa957ea9330b542394d6f8e3a35ba3a8c5070ea14a169428402a91f00e40218db2a91b164c117856f26a234e46a35489a28a32faa3cc20103f6078aa3acfb1247f3ebc3308fb492230e8c33687c681ff03fc488461f85aa187a5fec1b91ddd07260e48159247e082a46cd12317fa27e47b58fb111b23e9a4b5c991135e0dbc4b5523f81721712175c36b05d52e7e5008b9d173e265c91f8b34a8cb025c08480bca8c31984939545f8222305aa2ec561079d4a5e25287ec9d670d242a785452201295e4f88a5716d255645914bfd99023acc94b4be797fa2f9c22d89ae81bf1bec06f43f189a6133c1f849f9822239aa4fbc615244927be9f094e293c327844f789f903d227da759c1111d652536162894ca8af11d4aa787ec94f7198473b4a7994f229eaa29d54f16753df67d593af1ef950f67bc93b71f9945de8bb8c06a86f1be437f87011a69254e2c88952a85f159c29d523f84262f2a8dbd1b70b4d237e46f923f1ea6121479c48d38b360d6c4698a16a05b40b46754d15953e2b8455781e915c534366868d152b763b1aa14c71511fa17ea90fc05b0ac2487a6f3ce1b1bce29d470954258cca199c76e4937922a082c49b80ff005d5086153943ea83f0e1416c8534a7db4fb461f541b80be505666c80a4a80b16a4830d0611279500e00c948ca7fb541c6b953f98a6a1a5c5f453f78c9653229fac4d3080d4fce0888dc2a7e32af44e78a3915d22b7caad8ae69aaf00646ab53ef89524b9a9f6cbab18392d265a4831d17054fa6910889aa7cf42cc2fd53e5936a0c7451853e3a7c6255a634c55f18d14f8e9fe896ea7bb54644e64bab8b0e30921dcc3b9276d280e5d58a0306462d926bacd75211d4f4e0588428a36f46dc3e65029840a40a29e3c96f12fe0c8c4ab53ab8162082a9d4c3eb1a7234d29c7c2a70d2d4e2ea4d89d290c300e4539466990c219a2450c8a121554e1e7cc8f7b1ed236147cd521fa43e15da853d57101ad207640e90a6a6ff0ba49f382f0a6ef161c61352498d6e49229bad38f046d4dce8488cd91f3d4dbe083917aa5c7008497150a5a142198485242fb85f631da9a6c45b13a1) (q (ReplayFast.packedGroup 6 0xbbc19b833b065e2b34354838306f654e25fbc04f191e2dfa52ad1991a9a465a354c4bd05de0884266850714aa26e435484ef261a345456f46a9870a13fc29a93f90d524ff444a86152a2e1c1252ac11903c22954a174bf5855a2bec5638aa513b22c3c32082150c4e4e42038c07102e12fbe2f78bf094a344d45288ed48dbb1c5c87886dc97773a146d594331ce929561ab8d73199a4af452a82788b8b24342e280ab1ad50c0e56c8a9d15760c0c4e64b8baa562b1a4fdc0c9121a17144fd4a8381ee03ec6df8a828cbb19745654b378132025c8254729875e01743944a058abe159480d49e39d12158476d4165966e28140b289e291cb077c4729144970722249f58cb297033cd41764a9b95363eca5a6d507169a23425a5cfdd0bde3f7a5a3cfdd1ee63f7c2f7905294a329447ee4b2d8ace0fd2528ca5122412ca64aa8b292276152c7f24b299dba41640f28fe48f530bd43d44b17a2363f5c76882bb225d2c562c38b2c954311e4176486d90da46b254dce1d21be53348654a7b80e6097a53acaff15822be44928a3c89c72b4454e8abb15b228dc2718ada8aa315448ee4a5f845a01cc0174a258aae1fc24e0c0bf29b1193e835910321fe40343279094935f3a043278e96932b0b6c6bc43598166534c1ac8cf692eb50dc25d49558cde17bc726957311063f9a30cd1810c31244690e808090ef15348d8483b900246cc6a1480d83723d2a03ac0751421201637c86f124d51ae63378fe30a8e3f92337c5450a8214fc7f3461f9c323ebc6f890da8c33476c29d45cf846e551c94c44679fbe19847f343e7a19e437c7d88a511d71092e3ac881524ee5404a7141e9840a052407f40df84ba037a0c4c1112949037e06f8029066e0cbc19d818903d2154c36586bf0c660abc3529549072e23749f7897483d3062406f833b0db607220cfca7b1cf5062606f833b16a23af435280df0676072416f8337099a0abcaa48eb32bbe47541cb85c116a210fc219850922ba20141fb80552a6a2fea06fc1890b6a100c20385f704b2179c014819f07d6232c25284a901be47ec02f93fb14ea18cc30f89f4833f06242d785b90d5a0a9c12c82ab0bce13ec06d819f07ce3acc0f482df05aa13b44e08f49234a4bbc12543e78b5e16e424f41e9965211e436d82ee833f06242dc8ade83134fd455084f9080e133420183db097a0a9c12c82ab0bce0c6c197819f03d2052c17182df286a4bfc97283e7031213ac8d2418988ce3acc27581890497092c6f381111b2e40d20c4c189262a2fba1f3c955097a1c2c1d187c70eb22d2c48841e9865e13e42db83db0bf217dc15382590556179c18d83e708ce173c2958f190c320b847d292032352017c66c84eb182e04440f445cf8c762ca4275847488cf26bc5ff8a2506ce4f84a4d43e789f225541ed85f90bee0a9c12c82ab0bce16841f3852b1e322e0418d870b07461f1c40a832f14ea2eec59d8d871a4a2fd49408b4687cf0cbc2db85e70b421d0c31d856b162a0c6c53a92e70d1e251a0cfc32f154213e420384cd08060f6c25e85f90bee0a9c155831b08ce052c16f943510764bfc0cf83e717162ccc4ca89ff162e297c2758161071a039c0d58b8c833f0f6c0a5883b23b613ac0cf8a9a87cf13e420384cd080612f42f385a10e86156c1f385090b9e017c9fd8cd9180a33122e7ccbf07b6052c41d92e70d1e35a40188ac90c4e1ae443b880d10ca125c602866e88cf2a8427c8407099a16dc20182a704b20aac2f3831b170618ec2e78b8517222e2c4ff8a5f165218fc2334b838bf217dc2f3852b1e322b045c0c61905c23e948d4805f1ac63364b068c168c332ca430e86150c320bbc1018d6a8b9f16dc20183db0bf217dc15382590556179c3a1863b07ce15ac2e78b15965211e423a82ef0e5a0e922e7c5e717062e045bc8b1513a629d438385030c7e538c2e7838f0eee2054347883096533f6c6e1803713e92a869fa8aa0944b2ffc51294e317ed2a86203840305560c6c1978b2905be13345504b4ba29e2fba550c14b097a2d2c550914717de0854969914e97df27744ed895713aa189c98b4b4b82960f6c25e883b139625bc1098a9b9536272c5648bcb159520ee5c08b831322274c0b094e3042620ea594d3c91d7a0cbc2038403054e096415584cd270a3c641ed84bd0bf217dc2f3831b0a124b3405d80db284621e40f08155252e05c41778bef056200c44fa8b2915432a8448849af95422ffc4d78a2516961c3c33687c7117d2a8610a821712bd24468a38afd154224444e952578cda1f1a4faceb313e92ca65c18b811652274c92b94e2a59b14247599385279219642f392cd285e13bc986847527ee017c53a81551a1a365aa17cd8709fd4b362849385279219642fc85f7033a13fc3969538a4af495ca724a7581d6017c6408cc514ea02924bacba5285d03ce07380f312e94a5e30a92cd252d1276053810683134504582896703121d5c40894e3215212729fbc5f90bee1ddc8fb8cbaa537500ca8f496d92ee25944b6898112fe55644ab49f59fb6237c94d8efa937725544dd49e793ce27d29f9d0ad04ad4dbe33392dc9dd711fc775507f8d261a445ab46b98e0e1ae23a5d08520fe3a8453a8fee822f085c3a58116a59b138497350d1a1ba43442448f2895532aa41785285816248da923cf2b24333b947828dbb1caa) (ReplayFast.packedGroup 6 0x115a0b7c16f146219042828a35064631dc3e388650d2313dc5238cf3147905be51b84cd0cae05bc8c88a3909d6530c19783148a0b46f451b44b5946e1bd44da84b5147a14144b29329099a23cc51f41ef8c7e1a44234932510262054413883103de482a282c505130a290a282ca3d147213ac52084f7136a12d426285d9145e0e3c4738a3b0a0a171c52387070c4e1a443ee8a35044653dc51f863f08d245823eeca47055a259410985d90ba61bec19193910fba19041b3836b146228cc15f9470896b1bfc4598a45132e134c2e985d50d0e12d24cbca43148a532c4b2898591ce116c51d48e792d626d42eb8a43147e239c4c28a4491e7339c47949858b8e28f4673895491cf175c2f188e692d70f9447649558c7e140c3868a35147a575c1b393a506ee291c51986270d264d1497548f3855228d2476c6f50dfe13344c248e7a996247c15748e5a366067a46bd2f5133d230601f92e12549226613e8ed2912b4e7cacd485d88a2115c10293aa895700dc99a4071895601c241dc2df2931194e5cd899708b62e4a30fc063020d16ce252865287cf2814809911083d308040f44389871a0e24591419f86760516036889905be02fc0a2821902ae05644a7414580da0a9412c82a91132051441d8cbf033e4d843528403055a13dc0f395df0181067e16a82df021235fc0cf861e81a7034c09b419fa25a16cc5384145855201b444c89b9110a22540368cbf286a226441d82df100226e416a832f054a096418d822103ce49f45a68145111a1a9420185290181051627b80bf055a04241e5819f265210b437994a9028a21741f3918f0cde17bc81d8fb303ca3aea0cfc109097a0fe4266819e912b20ec19784f71129226641d80d3026e01b241dc83b00da26e4442883b100201b419b82d527e2338ca9c4895aa42138a442c15702b2239241dd5cb00d91b764de836f13e1187e75985270c3e33647b5805b1ba9187e29391d919b23752293c8851f4d119e05592ce80db119c27d846714ee119c27b806d08ce187c12c81bd06760cbc156810909da2e0ca6184cd26da3acc293461f89ee0b4c19b833b065e1b7416295388a4f25ac5ca446780da0b4c233852701a61492293c46700da0b4c19b833b065e149c1188221265213ac37994c3112a0a944dc927d03ce096425b80f501ee05141568109107610142038d5915ba10e4294861f07ce09e490c90f7231e226491f85ef166e24a241dc9b9021220ec5d891ae912b032c068843b234e101c5d884e2910b3fe4a198e128a4f0a9412c846700da0b4c19b833b065e0c6c15682210b8a133444285272bbe356421c84028a4f49f407b81e7044215ec26684bd0a4e0fe406085291119149e4dc82310212100c1e5894f058a23440cfc527028a2a6c59485ef0a8e067a442c06d065e0cec19b84670b8a046406882210af608c4a69802f00aa02ec2668479021222141fc8eb3112a13ac53a48959fb6220c6e148858876100a354d5271f91171625e84e28a4b08642924467865e01b4169846704424ca437985c509de530c56684050a4a08c408c80cf0192320ca6991a700e1171619d833727e115d622484c52281119e036833706760cbc152825905a608849f8852505a64fc4110823106360464a69916508ce073448a446784620884a69916500aa033c27782ad114e27ec8e9915b0a0e514c26a82d108060cfc8b98a550a7a55dc46982ad0b8212f40848adf08ce149c4aa8ae90c4e2b9a293c2ad17ea2c32233c4671fae3f942448eee88cf08d444187791be6304c71b419f9ffe386ca198fb0828b2f248a08449160a339c51a919f159503061f984cd07ed01b62ba84f70aea096415283370676051429384f905de04241c280c11d66101c0cf880113724ca40f3927d0de61bc407a806d1a120d920cfc19f19b24024a198e26833f3ef47b994ad1bbd030606082ee82a737840bf8eee81830e1419f8801137244f40848221265210e421686f106ca4ff42bf85c502a60424060819f0d52119c87b8ef08d53468c2f795cc833f08cc494877d001602643ed952f234638e2060c0c11bc23bbc7f28f8f02fe2302060c2330f021d1c0608b530016146c71b4153a27a054c0cf85ef1cbe3a7473c8daf112a22120cfc4650ffa1fec3c1883f0472067c28641539cba3a6c6d68edd0d52054a44cca750d5222542f78ac7161e290c4928b06912b397c2478ede8d5339742478edc80db01b49a345c5a27a0424528866f177617147f08b471bbd1716494800b013254bc71a45278176034c21d840709d6417a0a2c575054a0bbc19b833b065e1aa444a805309f249f407b80f503ce088440089b9097a0ab41c285070b8a0d945298527005e34dc44c8144912b13e427584bd055a079c283889528ae226626684e2912b0bbc40089b91a6e079c11084bd09c60f2c266894f02f623b446b88f31132136447346a98aea13ac19b82590aea10ec75980d30242046405d81090d521334989896b14e91aa606980bb20bd15d62ba86a9080e2b322e2c801137208bc1ab93fd112a253c29485310e0a32dc69b4575866e0cec19786a914ee0bbc2e282ef06ce0c6c0f3927d01ea4fc4277842515ce2fdc15685c1021229445fa8ae9139e2af457185ef0ae92fde56f84c5139d171608c8121009e323c0f092c12ac650745fb81710b8a1bc499446a9854a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83410889ca922f00f4939426d8e8209b415f86ff0df65502280c38b0a0102be66680ae9007180ca2146998c7e200a280c6990a0231ea473c635067649a22c6c1dd026d127e21f86d5093e4f249c2858d11ce4f6a479c54b007a03143be823691e30bc49de82e891cf154c34d86ba91b70cec34448bfab1613fa45ac42f24f120c66ab91728d37163c34d4079801a01e48c64741804a005c136894a8c3f216c680433187ba05f4198450fa2ca50d21e9c1b900f50cc61e9808080db0444a9740079f2641ec1988fed0ac2001c700854500da179c619857680db41ec0038e011f260cc47f6803700b61514036827f28b901b6003833100da0abc19b825e8347016c2a293d50ac24ee4a1d89170ef21dec0bf915322be4bdc2bb94e50c8217cca39414580961d02003cf93028a011401e906d1d3e143c7c98145007a3a7c0208f0f008a41b4000803100da00a41988fed20f615842a28d130bde15dc41c917122a6001c13f874120e250b41f09075088602b421883ed0c3e068c0e888da8e8301a41fd808e828b0cc47f6907b0ac23e4c2a2814520fa17bca244145828a3a7c7c992d919b241b20a2cf9320f60cc47f685610a8a512483d85ef028a41f2230c555085e16fa0a2c25d20c60cc47f6907b0ac23e4c2a2823925521e0433387d720ee2ce4836855526a501b61988fed20f615847c98545021201b48388061028a118411c87790f021dec08f91710fae457c74f83e1285a2ce48dd844320ea41b483e842f271a16b48134461828a3e4c01e811f1d3d051683d83311fda04247c985450e8101b6230906d028a012c028806c8e8350cc700446199b23e4a036cf931e1e0cc47f6907b0a8a344c700805b27aa01b4831414582123e4c83d854506623fb42308e01028a00dc83b8bf107f217bcaf6907c88c30cc47f6907b0ac23e4c2a28069194e0fec28f855507e641f422185ef0aee58a4230414582120cc47f6907b0ac23e4c2a28d131c0200dc02d807d0e8221042bc88e30cb60514831478f82222caa375c27f0d2d143e96c907c866341ec287828f204e09fc7c9854504b6380412c906305460a9412683311d3e20c48e787790ef645b48af82690a2615e432d878e8663143c147825b1c02096483182a50dd63c3c19882e88dd73e4c01b817d07ba22d43c081b10fae51ac836963507da41f437585ef184922c6088808091170964176450f911622c474f907b1f264ee43c0873f0fae096483182e911ce143c08494cd20e222fc83b81850101143e28782ae917f3e4c83d8545117d239e83d8f9327721dec8af87810fae22c474f85450bce587c83b8111299a41c445fcb3910b634041fc906c8a1f41ec7c993b90f021d1c4588e9f1a260ddc95f90271f2600f428748b19162096417448b78c9a49a245acf93008215149dc918d1167478c3c048b184b20cc4176488b84b63802198c1db1a2604da098c331026120c604c809720ea176c8134827822247b4928961c902700cc29f811117dd1f762b0915122a620e48dc47ab916e10fc36d92c68f271b6c3c8c4390b811e3e08889588f0f15248db41238236048a3abc4312315031604b87910e8a1f6c90780c506da1e4a375c5870b0a4132370c5870b0a411a348c6f3180119162a593748c870abc31ec29504bd0fbe1f78c948c3300f458991ce8bb32b3c4b8845b15ad14160f6810b0381140e1bb81ae896b29bc33386651fc912866528dee88e3056402944638daa3e9222cc459091a3baa22ccfbb09063b9a227c5ef236d0ece1d988f08747113c1e8438792d614121b5c4d3076e2ecc484418b832648a20b7ca71242e44b2095c5d92a7d027e0ee847080f726d451b807b07320dac0c58a2f02de28fc25a891f013e1864522409f8e460e44b04846280f728dc51a869102de28fc1b586210c7a291422c89650e3a12d403d8893117e290c38585fb0daa291a03dc16f147e0dac3108a350c7a291426983a300f61a4410a81610f8e1d6440a9277094201dc1ed840480f71a440c58a2f02de28fc1b586210c7a291422c896501ce08541c781610a0622d445886e10dd6190c32288bf0f8e1f243e1875903ea1e54437828b013e0e1c10a816128b249dc095807900f6349c97b469182de28fc1b586210c7a291418d93e50c9a0edc51b463d842a130c31f832327210dae0b78a3f06d6291451e818b145e339c51a82ab0c33290c2e5895488b3532c51b436b867628dc17dc4d30d11099e34285fb0c8e19243a1418b82de28fc1518a350316339c51e418b948a0cec51b8a4509a611641528965054628d410a816f147e058445983b70d12228c31e864914622ecc31a868704ce28f4523807709821c2c0c5836b25161d5c13783670f5652f430c4267948a28d413f8161116618d43438a3d0afe13048578e0b00f20dac19f826f205e099c3c7878722be091c17d850c86d7291c51a8a33070a0dac8414459946e0a8c51a831b06464f9422c8a44874705bc51f8387898228f20b7c16f148a12d4267864b0e3a57540fe87050676481a0b7c16f14861c8451b84cd2652259410984b50a0a22cc8f0850b146a07e40fe870f06460e8c3e387c510ca213451c84f709d61a4451e8a47148218f44458627096e1c1451996070c2a0e1c35385a1004a500c861888c8d23478451a83230d2105be0b78a388a0b13341f28c4f186e) (ReplayFast.packedGroup 6 0x1df43ed91eb0b56365435686e5290a02ec0628a5919f91b9637289bd02a920d609681508f6f18449ac47ad94f213042628a808f0b154c5f688c90d751dc625293fe8eab11848d093b28e571c448ab46b38cc634ba320c0ff08a5174602d83730cc248744a44581a03240022aec4910a9a1e12142c17902e6470a04dc5470c0a00d443b919b23261acc35787cf0fb21f443aa809a84570ec4051877081db0f143e8915f0faa212c31585152425026e39588f9041a1e7ca3e819128ee1814096822b0922010c1d6887f01da0d342c38775013621ac2ae88a88137015c04d872481db19041c6815f025a08ac02183ad0f6e1ee43da87ad10ca07d441a944129aa03b42ae85e90b020a142e84ba78bde04448e249eba1763cba435c9eb10d653525cbc21124b1224635b8547112121de43b9466972739547958a2f1ded2e0e156897096e74e4c2399214924345b43cf860514d921d61d789208c5b18b4927887494c313ec5304b6d84c236d256ed4ff15b92d9606481c7118e2dfa146c5cb05192d1e0c992b28b4b169400682488133017404c4b378cc22f6a595c43b29250a069029173002e00641404427816203fc21348b3808220bc459936496531204acb48bd89de4b12399c77f10961e0402086030e66200a19ac335117929d636b8a748b1b26f42c6413f872604fa591c0f91a59211e4de884691330ef444c4b21828634822bdc08d0af517762c9924a81fb177407e40f9855a03e206ac04d01aa250e0e889bd12852c4e1c993a895d70e5c947494d84622532571d53d2051102e20594a895bb0e44991490d84322432117c22f235504de4de8136940f02fc5034acf89ee47e254dd177276d25ae7348cd91d45256e38e9618917b19340b544fd867642ca1a3c429250a108a0d0c09f1fb505b6106820f0422256a07cc593044205b407c933b12d505b604681a112d613dc5d491e109fa4f4499483472b861bcc37a84eb117a05b45d8912d217925ae0d08b2089fb164c07c93810442068454d84f723c20d1c12e931113d9068615281a086fb558c06041a18b26541c98081a1153649f42c98279286a4a7c12e81c48343164c1178219159e4e041529301034209e494f95072be6082c00b801f09fa0df492682bf095a25aa567c4f90b812a6e2a986d527a129d69c08c5b0c260a4c7a44a718db647ca537c717099a334a522ca450b81140e1bf850294cb012c1ff808e93bf15544ef44d995d6274c5608a8d15fa136457b4a638bde309a520c31d09b50ed65d38bad16ca0ed45324a3f947e1c443858bdc947f2dcc3848b7694774bcc1784a378e42298a516c5530b79232e9038b7d0b3d22ae023811f2b9110de17681c5273910362a1840c80db3bcc51d84371cc201b45208dca8e7317bc22291cd0826211221bc06d1b9610dc7b180bb147d10de7b085ef1de615149318b6d165d01b64558f63086e01b42308f4e80db3d8477993b90f021d1c0368a371196398204cc09900660444497873891573d8451688ab1e4128b67b0853f146e39840198437063604442f79491145a3d1c1fc8a50946f29bc51b8f60915709644554a2d9eba3d8421b8f210d12199c0c28a2c94df10dc56b8f6114de3d1c1fc8f5d1de64ee403685450ef6457cb0f82591e4129be7b08c4d1de510368ec800b081915e695891c6886f10dc51d8ef2886f29bc73085791e1a10dc7b185e7054e1a5c7a78585165e3bca537c5791e1a0ab4495c04f0156521c27c80d48af310dc7b185870af2372c2f38c271de510de2bc8dcb1ec210dc455c06d1de510de1538f610af2372c2fc85f704b23bcc2a284371e8e15bc9a893b90f021f5c2bc8dcb05da324c2aa885f1e7910de7b085791b9622ac73085e7281a20e48b88d5f0886111421b48ab9de63d842bc8dcb0bce01b408883511e8e15bc4554579855a24ac2bc8f3c9257179c779892b1ec129560c284aa94a317bc56b4a47814624ba522c4fb01b522ae7b085451946473c3c087470fae2ce479e8a45085e22aa522cf4f1197096c5a981111b9522ae2aa822d0b2211842e185f7119622aa521c5450bde45fc5974a3f9de6398451f825d1de63d8408482a514b63c340e2929e947b151451e4a41823e15e251fc5791477336479e492b9b1e096c78045798af23d847798545044a28ec0a28f47075e157c51f8e61271210c47b18f4f0b0a46ec222892b107128fe7b08f4700963bcca3795ed1ec528ee025878b0af328ec79e83ff07f63d747a38579107245c48a9825d04b63c8478087270936301c24c8a391ead15e67b08a3b1e7a0fec7a3855f1de60ffc7ae85450af2199c12e8f20947b3064a164a3b99b23bca51cc47905ea001a51bc5ef25b23d8a036cf0100b628dc0368e60946f3c042b08a371ec630cc8dc4a3799b24b6479e4437886e3d3a51ac111295928ce834910128fa3ce2518c1fd0a1528be088905291571c541568029248601cc45585d71a8e0a9cab34a13a35a324c97e492fa2ea45c402e8445125e0f82502c5b71f6e1d0a189d243062527ee6c4903293e31c6c6b349bd8176506c0ee843b2ac126d68b58d908a23145428893ca88b311645cb499fa39602649be429f88a20a7c2294997851e097a38cd0f52206122479d421f8e32087a1d5c17f1425087e10f83aa930b06f459d496b8d2a5492230c59108c125962f78fa092ab)) (q (ReplayFast.packedGroup 6 0x3cb42f782b91e46012c772854b1e4a157c1ca8573072f19848aa806c872b02cc79685ef1dca152c41e87db072a471c782439585723c8c0258ee5045602cc796946f290e39521c9c66100d908ae0598f2d1dca04241158f230f461f443fa8f2b0bde1192115c22b011a36ec7728037021202cc7968f2b0bde37ec1a88ef71e4a0fe40598f2d0a9604248da8c9904b23c42115c2ad01663cb45288f2a81673b9411580b31b760e4c1cb8ee5072a395401e8f2b07f610bc7928f2704b628f477b4393816636ecae08392872f0e5c0598dbb1dca022c66d822a872f02cc6dd8ee51cb608aa059c0b31caa0e5696c83939e460ae666c8ee481673b9405d8077248e02cc036822b0aaa0ae479380991e4a0e4ca0384f727a10e4e2ee80330176179c2fc85f717822e4c921828f0ade09641c8ca1326a10ae69c7846081670444795822b0aaa151401980bb00ee491c0598f25292202642f384611e4d02ce0038f2b01663bdc5f885e7100a4f4453a86cb0ace3342059c593017e391c2b78873016614ec69c91be8503001c0cf4255817e19344f489191326095431b86311a4508ae66c8f228413001c89f825b04b2082c0929371108e20a43fc94bb015614a42908531191a5854067830b061e206438282090e2e27b2104c6cf0e3a18ea103d3430d7a21c40a587b3230e0bb20fec603091204bc6884155896a2d9c7cf414795320c8455b40eb81d650644e940eb9692288a02fc14714bd001e075823d000e097c0aa805f07ae147c104870325aa10b422a947f26ce001c38086f70d16012c0fe82071462135444a84ba83fb001c0aa805f01d608f427c92d504bd05b6331806c800f001c02f81550aae4d9ca1c816900be10e40b641e38ac246e2003c1e303fa001c115825d187600dc11b815500be1e2c3c0874700be10ec2168c6f123635b2115c25d03c6001c11582811822055402f82b92bda30fa15cc03d07260e5c2d085ef05764fb467a8c2c8503078c01b80eb00b607f411b88830ef604248af94270bce4d6a0f1c25d03c608ae0aa8ce900bd078e6258ccf198a03ac0038c1703c6332c019828083c70554af6805e800f017c0758031009e012c11585e7000e312c60b8ccf145e3312003c22b00be055438186f70bf622d4018805f009e012c02885e703c61bdc38185fb270208245e0800683c703ac6238c9d182a28bc036400783fa017c025804f006203ac0f18007025a08dc3bd915f284e017c025804f01d631bc61d8d6d00b631020fec5452731001e0758c53183e343c517800683c7017c0258019002a05540758393072a4e7c16881e30a5607f41f9805b057235b46268d4e857303ac620812f19f236146a942818bde28ba115c05f0096013c8d9935a83c7017c028804b009e00c40758227182231e46378c4718c23144632854103c6162c301822a8407153c45941fd80be11bc61841e3825a04bc629939f18c9065659389e7143d05b68d9935c82ab017c07582090dee07f428583f907fe05549c0843922c6005c3aa816d185230746c28c2c82db1bdc0fe850b00be0ffc0aa92d923664d6c2f3843904120fe48b180170eaa4d8489e938102da06542a28cb5189632a465c945f17e506566ad8c6f1ada33f40888bf282db03ac02d816d198a0f7c637416d81d615842bb8bf1107204448b88c5d285a31820aac05f0dee07f428583ff07f20e4c3818209072e17ec0b6935b26d6042493e831b137a4dc48cb8b8f05de14f49cf815482db1bdc02f81fd0a160ffc9b586f700be07f428587030bf613341ff83f90dfa0824101831b05be0b849ad810924fa4e0c6c981e1232e10ec8cc941d0a7a541423e815582aa33146658c17196a17bc4ce949082ab03aca009433046e0ae461f8c43183a30c43bc8561076503160b6896713750296216828080bf029402f8155137a31ba02fc0a500be331439a87810fae358c59c40a5814a09740f1805f19b2305a052c0a5195a335c02f40a580be029401f80eb047a097c2b08391018a333c33192dc818b017c052803f01d615849b781950a86031417282db18fa32ac17a840d07aa32d439b8c0687ab017c1fe83d509a91036075856100be196c96e43d58932129465e87cb0c161cbc236439199b2017a052c0eb0ac2017c32f86e5014a05540228239137a1de463c8c5322a60bd42d240c5818a078e02f941500be03ac3c78111081a3312062c0c52702078c02f82b9072232b402282390f021f5c2d58155137a31521c8c0c52702078c15c805f04ba4fec60b82390f021f5c1c889bd0b5630421c8cc17184603149c08c1d03c60ae46b1805f02aa3054a328858857330ec12e8d1883c70c6c6b180c500be0e4c0fe82030722113c6958cc5008a08dc3bc879f05724e7c6bd865f01760f549a782dd0daa32740f184870cf90ae667e831b01d6343c52e82f50682145c15c444f889e0c6c084805f07aa4d3c372885981d615849ad85e710b1113e227839507224f8a227c31b01d608f41ca839104be02349ee40c581d603142b0805f075a113c32f86e5014a05540228239137a1de43be8c7918ae314c63a87db0d6e18149d39379281d113e02f803f018a113c66582390f021f5c2d5c5431671113e02f8393072e113c2bf858704ee3364654444f80be00fc0628543089d031602f8393072e0e446958d91136a15246628045046e) (q (ReplayFast.packedGroup 6 0x3c5420a89331e060a9c2fb85f9291a4a7a53ac5e712673b8c2a28a6f1e261fac78f8555082a3c0c21c94068fd70e54771443d9dc61fac7718f1d0a8a155402595c114ea45cc771843d1ca624cc11b4a7587f63c547718f1d0a8a1de43bd917122be50342f384611e2e096ca168ef4872f3c7c1cb8db91e3a17bc77183951ca6313478a825f0eda0f5478b439780960ffc78d8f1d1e3e17bc572874f186a0e5c5734a6f99b23b8a3f5ccd91e251f7e26884450fd61f7a531c58b14c5242e01f8039008a367a3b6c431009e02b4039856f045a51a406c876d1216048454182a519192976088854b239e220c3c0800b277d288e24381a911ea14ec13992a293e32bcc4e88323157d085e10b821313950c4e8d683f70ad60c4a348c2ad005249a4081869091fb47f44cb48eb82c22ee246ec5f711f9033e0e680cf0192231c39b48bf8d821b341aa462f84ba0a02296d34b15cd127e965852c820718bc2d785b50a56127c661402b88aa040c0154671870219c2459d42b239922a6151869690e31a24511482f8a8222ca3d3c661008220bc954877f0a2a212c3d3485d80c6019447441d9ac321a049f9825e81ab520c0ec92f300c6035241bceed09223f8220cc2ad00521062335c17f0cd520ce01b9556823b520c02389832946047433e426b8322063c135482391d613523c2c0ab25f1179615285e4895312a443f476f84be0a9c9f94299853254642eb81068edb04644384761855a00a44644293904628c20bdc27f02f62372142c29329fd000e00182848137000c04d41ef800607ba3afc00323851bbe001875e8d9f000c45446c3800654ea296c0030edd139e001876c83eb000c0fa44e580061d8226fc0030ddd11360018836884f000c41943098d9e1b0c1aa428387fe57720ecc06525e506de1848591055a00a42738283036e0ff492281d90556022c1c28db70a120d9416291fd084e133405a41d98bee0c240db83fd03b213bc3c241b7836e076490641b78b2206dc4ef84ff09be47841538697283e14b456f4283861216442fb86f109ca0a0c9e9845707fa22fa184c2ad13be037c2c885c3270a4f240db8403080e097c039885d09ce0c2439784e523ee0de427f430984be12a467d8659089a0c24284820a90bb0a9c4f8478590ba373a0dbc553036d127e35f878484cf0cec156802904ce2fb42d88b9901b5099e15682670052127a33cc60f0e5d099e2fb8679054e1c6c15682591ace099c43c46798cf20cec6454679855a1cbc32386490e86036c33c868904be472426994828cf319e45cc4a5987f24a72528d53f0d762c6a521c6d50d763af24a1c6d50b8123e62a183c48c2b0194031894283b7076c09b454d8fc64ee2270c61511f248ac25384e106a903b62a680ec8e67153c399415d899e1c740ae4309861e0c2412f49878166261c8684a418caa1cba518d303055d287e13f8a17854a2a32509c4cd265127de2a5926d046d0c566b2831493e70a5c15745cf8472173a2f0c2af0bc25542063c2af065e031a36bc6d71235279e77780431f7d26f673b8bfd1f61001e0038a6e9377001c5b241a1800e06823c2c0070f0926d60039524815f001c05740b5800e02d24c2c0071309027e003809e9063001c41843f1800e0fc2091c0070245127e003849e88c7001c231499d800e4afa069c00701a5235e00388d6910b001c442485d800e21724cac0071659259e0038b4c86b3001c1ac4937800e515a48dc0071f4924660038d48922b001c6b448d3800e234a486c007214d23e600389f68d2b001c34a48e9800e52223a8c0070ea1234600391449177001c69a47ed800e1fb245ac00719052256003893690ff001c9734877800e4b8a439c00729a5073e00381ce90e3001c4864805800e2012435c00719c1216600391c08b33001c2cc4847800e497240cc007245d1fe60038d728f97001c7844677800e19da3d9c00718d51e3e0038b3a8da7001c36941a5800e06923bbc0071a951a0600386808eab001c89f473b800e32ea39bc00716fd159e00385668e5f001c3bb46bb800e1aea382c00717491c0e0038bc68e03001c46846fd800e285a37bc007255d1b96003960e8c2b001c30a46cb800e582235ec0072c29186e003861a8cfb001c8eb465f800e1cea1ddc00722f50d5600387048417001c105425582ca2e6c5b18b3514822802104c007038e45340e8891483af02ac32f899704be09d4104825503ae50fc29481370cfa2c8417341d78cbe265c0558275287e14a412f820904aa095c037829b03ad0826a1f8529015609d43fc92bd06aa0ddc1bc867d2c3222ec1dd81f9040a082233ec00704ae585409080f08cbf02ac58e899704f11976003954f0c2908fe10a823e8b4b36d427684ef090f01ec1b4c3690cb911f610694e088df08444f9419f800e02340cf446d8c6618e429d444fa50e23a2217c48b091a01b2206c90b0365054609681b902a10fce19f947a87af4d448c89242876726541c2429fa6061a5c14f40b381663caa15cc4311a3d02ce77280b31e5a0ae472a839594864a9c93142b981663cb42f783b3072a3c9c15c8f230456013c68f439581663cb42f783951b763b941eac585184d0ece77282b91e4602cc1d98f2c872b3b9415c8f2301663cb41ca85ef076710b421d8f27168239521cac2b91e46012c8ce82b91e46012cb1e8f290166) (ReplayFast.packedGroup 6 0x50dc32a86d502060bc417493610c2e04ec9878402863316e45664307a6da1b6c8f986d509da057427b80bf0e261a2448788b7020612f43f68b952b32095213ac5c10c9a206445b41d5a6e60c647058f9f23a20c1c18c8e0b028a42640ea85e7215e1514a138839108245c43c1942d239e3aac13a909e83ab075418c8e0b0096456418c8e0b07f60c1c8f08a31215e04ac85885ef0632382c1fd909915ca2bc4222842d213d0c1e85783191c16042408f8f9f1d560c1c2a280f9205e025c1ea8b1f21210f5618383191c160754046843927350c1e18c8e0b1f3e047c755803d021242bc858853f0bde471484f82a503ca0c1a1d5c45b14b50d3e8af87db22fe169a18cd0af063242c42f78f9f072a3aac1a783d5213d0d3e13a9372863304ac18c8eab02223e7c2a2834f205e03e44b8434f882a3aaa18cc07706324e249b94319a5b2101a13ac1d5057209d43ab43078d2e40ba13ad0af011a382c202840704be3e7c152807326a20c1c85883951d56048408c876d213e298c81780ab08ce09d45d18312860f3e7c0468407215e042407c902f25b2296c75542d1808a523a101c043008252520d2d4cf1529068e23095ab08a105c606488c710b1035e40480a782e20c1c28484ff009e557c8cb85210a3e466496c91550282029ca4988a7034a507415680d70bca1b4a06bcc7f0345029e02792610d3e0b4406b890d014e080a183c1e103ba05c48cb85211fe614f48cc92d9009e45549488141099a134c45e84fb06320c1c02080351bb2378c6f080091bb50c6603680b3069e1adc18c8f53179a2f642348bd486331adc2f783191dd237046268f3e863316145e68bd917aa2f742d18469055a210ca438318869f3d347788f5f1b920eac7a243079fe6013c183834f22523f9c726913b22320eae2a684d0869f0d3c8938fe5222e111411b877922e245d4a168d711052408a1a7c5ef069e0eac2318fd3189a441a231c585088a30947e643ab9c761114719434f8bde11743f987f522e221141a78d5f239a38ea1a7d1cd220d0c1e0d88ff3060e12241d5834f249212248ca874d22ea292c6068f7c8757521c50f943e869f46543a69171069e3f447f18de309a23f2a1a7c48914950c1e1d59487060e118c7ec834f0fc620b2231c463179a1adc8668e171f5a298c81b4463a1a61adc5e643ab82120ab445383ab08c617bc86986b715d1118e23190cd28a24312231c6b717b90eae7ec910d225e533471f4307a90e0c1c88e910d225e38fc3ef9050860f1b8418c883910860c1c8f590d2860f1b842f783070abe15cc31385a2869f4474886912f09a238fa18cc3192236442c71e8a47209d0c663708307075e157c18c93790eea08947c143198c4a188c5ef43079c5e3f1c8828a6320890c16272882a85a30a04178417189de05c2101c2f105de21cc18282d082e3036c0278c8f009e4554aaf941d02424a4439b82030eaa13340b8830706160bb2101c04f22aa068a04ec057013a15f20d1c28104bd05061fc8a2882570d3c51082030256483412e821d0346022c0a086d52b4505060958203241a283c045825d043a17dc39081a3005205042db85b117da1f2cad141418256080c9068223141e021c045834f0802097410e81fb03ee17dc39081a32b464f249c2933d0bce00a42a981410e76502c4e08bc11686121c1fb874b25fa21ea101c12b141e068c10191f3010e0abc1a78401063213dc36a868912850c662e095df086645741fb827106310d3eae1812a86332c6c0e4420384ba04aa0d1c12b04ba04acae186db23c2068c2e0920d043a0e140db81fb178217dc39093850802555427f8be9095e1cb20d1c6db141e478401485a109f210e421984eb070a10040d185b7241a1c842fb85b103f207ec5f68b131782118c92187ed19224c642b3868f0c0e20744a341a38db6283c8f084f9070a0cfc21c840109d610cc09582af2bbe2d448ae808b04b6324418c849904e24f6c0d1850b03f207ec10186ff095e0a841a78607103a2f940aa8cd91ae9080e20584b729b611ea0d1c08b070a1bcc37a840b0e82536c8fe412ba9da1014203812b0e4217dc21c93610e7615ac0d191fb0db61e3a0d1c40529da101c0958439241a07ec2fb87210e760a9c4ef8bc112ba097c2028a0f23c253b4203812b087248340fd85f70e421cec15389df17822574a05856b0df2087406d81f726c2179c6b5913d1382121c059879316860fdc9ef84af130e1a0c17782b103460eac33082028347400c70f8fb5034643823c9d4d1080d0eae1d582039c36080c7d843ab8f4e15046ea83ab1f591a0e86e8ffd21b23adc5178e188257478450782af0d0604ac27b95aa8d07283c8f082af13661e4c34149b3941e11848f082af22ba1b542e093d12bbe2c6c499827113651a0e507846122ba00a40e4871d1ade24d434185670b2626ca507c08d14ee101c21c92c692bb490c25783d6928717044a186db0dd924ce21c80de90af2854507845b12b9080e0bf82028573013c15c47eb819602ac05385e088d7454c3cf885725ed0d360c881f50f720d3221ec46b238d0d6e2a5861884f70d6c13d4397887a394c5378f1325b210f47298a6f1e2610ec5378f13087a394c027878b14de0e5c789443d9dc61fac6dc843d1e3e0e5478e47eb9e3a044403b8a6f1e261fac78f85551dc6097c2a28a7506a2)))) (q (q (ReplayFast.packedGroup 6 0x234043825b05be01240ed81df286a056c23080ef0db6041c2e081b705560a9c97f887b0cb9041e0ad813905be03bca1a8d0705b20b942198509136a177432e82990546041c2218eb30dae1b8466c803d046e1de43c0877b22e218b48af86ed276e5422376d00b08ce4012370ceb31efe2ce43e787d122e245d48af943d0dc23dc49d78f648dc34edca798fc88daf1b4c66c8e731cf6399c5f587a91cc51b4e76389af1d85029e21d80a68baf130447544198bae1062359c54b238d15062a086b28da3089c43a46c5851e26722b5c8990ad51afe022883288df083423742cf84020b3a125c4c30495001e26980068d2332fc48a420b92ce082a347c033145d02d605880b48d0700e43c34505841e141233cc88529010d660348a7a859f07dc1ac42998bba00a41c2829906ca0b3c22886f9140a06564ac819508b61e7232ed38719b240ac8458ff11b0a4232320c2bf062118b63eb87ef0f9a43bc90d93af208518a658d8ebd0b87183433c43dda7620f72072c9651f45038e07280e30e4916be1b395d688c3134c09543d182fe0e5a00ac2ab08aa118400a8253899a189200ac2a708c2202412f82ab04a611543c595dd07a205a426a80150a3e095c43684ed09d313bc6bb44618e420aac129845502061d3c28581f909721892129c1030e9e0a9c230935100e60aac0a085e704a658b43908a372c260f5c18985fb2b1618742cd94c3119213b41e6840b1aed118612f804b2c79115656684d329960edc38e82712baa2784344920716fa2ecc46683a309fe00a4484883103ee45542748015083e2d0a0ecc2a304ad040e0ec84610bf215542f3825308aa040c2e192530b1e45cc00a804b0edd115619d81d988c249e42fc855503b216bc2e193c9270a1c1419784548b5f155412c82ab0bce094c2fc85f70b5e22ec312455da55639fa0ecc46103b217e42fb855d0d96497c2aa91731552012c8fd86bf215a097a2aec1d926660bc20ecc46124f21b6c9c293c90aaa179c12981d90d8e1cbc8b9804b04be0cbc19d84558cb21086266812a83b31554363872f0bf217dc15582a703b224644c541d984b615b42aa86c728161084999840522e6005412b81d9061a1b5c4454421a79215542e1855d0d8e05049a8895d00e65864186842108aa08046db914d27b6222a312cabd15ce2b8456f8ce7139d11862aa83d10256170499995d10c4a00a42aa93eb0d3611840a08889257254c434089430ca518962aa8625111254c42df858f0c52087c5218280843f087c963462994ee4b1a312c08d1cb5188e055956e861306f41844615823e036a2a1c1d5091a0e5a023c0470f0a512c30a81c6860f150c18346178b9648ca2f2c6490ae116d65a780290c81168e4858c871bae00cc736459b8aae184c3b0456b84fa39b401d8ee68abb16449e1454d8156512c069916889671934481405fa5fa017c339447b8cba11ea13dc59b04f50a46387870d158d074e27c917282771144320813b14f90016002856b07fe04aa0b1c74f1226058c906827903a650d20e8c9c31089071e05f922d0156071c0e88be3005e328414883ba87cf359457141e9a572114c308861303d100162b583fb07fe0234025825d04b600148aa82f119821a2404680bf05d2568c09d83e7043a13bcac5920d0c521bd425994af10ad0f9e1f390d919ba3eba002c0050a66153427b8d8c8a9b13e4ad1453396fa14ca002c55d0b4600147d8908521be3ffc86490670a960bd444e4005800a15347d98f951ed63ea47c5853f11c60bd4505454d800a16d47fd854d1fdd16d600285610eb633743bd866722be421c8dd9080800b07547fe90c721b2436c7d790650b6a46ec9b182f50a2e20e40028c088b4713e43d7455d879202fc05982f105ce184c29d857f0b6a105c2ae84f7155115761e4865b16fa4f3c2d181811432120c8cb842d09d6530c2ae8eb4882f105c95c45b5a18e436494990da8b473e54842888f1fdd15ae02593671362012c27c878a8abb435486990c5116643322a6c6670abe3372273c66729b913860c09364895f05fc247882e890b06c430c44678cc65372231c66301d90f56273879905150c1e47192db11f109d613a8933060d0df612e8404860f09d499980de84eb0ab42e080d3011a0b8c4724255860e09d427b86db0da21b54ae8814b06fa1a44b0b8689097a47cc12a437da3e6254213ac6db017e1b1413a85b50b5e290213ac21f14e254b410f86db0daa09d40e48a3b10ba0bc213ac6d5116d087e27b86d50da206b453b83070db6087c13a89512c2e0ab425e8a61172a28040a7825484eb06f438181ad14ee0ab413a87d2835b04ac04686db0da21b545098221035a147c2aa840311e235620d6c6d1142613dc04684fb0db602fc36a81ad0a5214c42c892bb06fa100c9b082f086fb08841be8d58860f13dc566812b09f6118c36a8307095e3ac47568acd07aa1b6c3568ea308ce3aa4301848509c2134c37644e18a8202343168da288cf12bc1838ea3159a0f5436d86d10daa138437684cd08cd13867508eb1121e585c2708479072e3a54272c0430ab912be06d8acd011a558c96c83d527d613b46728403037a47d40604307959a133425784d3060d12be05d83d50db61b5423386ed1599119e1ea93eb09aa02342848d590806118e9b095d087ab13ec18c85af0b6a1b6c05f86c50e5e) (ReplayFast.packedGroup 6 0x98c175803105c209743d585a305be1b6c06f82a704b217dc2f382d3033a0d5c0d083790a6a1a8c27f87430b6612720d0c58f00621b6c1d284f909de4f24355419d84c6037c17585f90bee096412e8031065e0b843d585a305be179c39786f7095a12a4253837d13ea2e52018c2eb0bf209d4ac582eb0bee17e434d878f065e0cec18c827504ba098c06f82a704b20ab401485e709f208742778629270a06740e682ef28463394a6181a108a219dc018849d93ea2b420d0c879172a12746e18efb03424bb446f469b865e0cec18c827505d6098c06f82ad029613e45cf8b948cef01c444a431989f609d6175826301be0c6413a455da86a4bfa13ac2eb0556098c06f912d04ea0ab494d826304ba168c06f825905d6179c2ae88d917050df617585b70b620ab4014943704b217dc2fc86e524dd09d613a82eb04c6037c155912c84eb098c06f869a84c7098c2c9873b0ced098e131801922c5098e39d876305d60df49b682750d8e17dc2fc832f0f1e0bbc131874c8ec70bac2fb85f90676246a3abc75712fd1b1e39d86c68eaf255c67389788d8f4db41be855505d60aac19d832f0872502c363938527921cbc6b5865903ee53da3a6c43909fd1cee17585b902051a6e0598681ab2601ea2aece6b0aba3ae21bed36d09f60bac21c93850aaa0ab4014869b0bf217dc39d93c90e9a0df42668681065e19623a6c2eb07f20a22389ced51cea4aac742470b81e2260a371c66112910bae371870b09ee0974140855305d51c2e3718439066e1c2c06f85d88e171b8c157843322b91b8e37185550ddd1c0e09584d303911b8e37186ef81be2b32371c6e3017e4fac34d95311112170493c812b065e001a371c6db0b811ad655d8adb1a4a2b5233bc55524b519c603489948cbb1c4c601464b8e061012226c5eb0d5e1132316c11f0f0916462438004892b00e48f7447d82be1bba227c1dd24590f7610a89ef24b103ae501808d01d60c6c22783dd0bce286422d8be506462de2227c25b0116023401480ef23fa0fa4a3186ff0dea0ff4a60831687bb26b44af832313210f0e5b4836f14d10e8642e92f2867314842988591257108be4f682f0827f1f8443d40df835a037a091d3ff1541023e2b0855f202d0216042813f0f6501167f3844f065a44ec19c83a10786012c76f803d008a44641d7855f04ba096c8128061147a306489493b7011e00a4979948300da00bc1ee9445024e0eac3bc905b0b3a071435a408f855a0a9434b905b07560572022c32d1dbe0ce41d083c3008a4d4c28f8521294e023c979810903ca416c1528122811f0ce41e18045065a4d4c28f947f0886529c29081410742012c036842d22524574a22877922ea4ebc82d808f024708bc091444f87420ce436f43a1874201b40208067204a01a488c80450672159489d832d18324aa4681872687430e841e1ccd922050e860228cbf09f20a0a022cfe7008a3b7c01e913b04ba1b8412d927320490116022825d0672047c12d90251fce0cb489d913921721b8434488e3173a20e42189171225250b40a29118808b44ec89c91031fce01142a887cd0fa2457c12d902510a60e8219cc3391fcd0e8612e90b8867344ec19c9103008a154466a83390786440a19cc25d217202341ff814522721b8488c913b065a34bc41c917122a6096c81287270936301c24c8a3922650cb62a595a086433f5424341ad835a0ab4aef8321011a10e421f8403011a10841108d5886430ab42e081ad835a023414086d50aa60ab4175c2e1017e577c5a886770c7505760ae8ae483171a4c175415d95ae13dc587815d161a13e448f807b17162b1c275818b160d057627b8b0f13b2057458084f909d62bec03d8b07029e11a4313849483171c2c4ec820d07421f243e087c7102a0574580818b15f50bd6227923682bb05744ec429d864221a20aec15d09f22b920aec07b053a2c3c0ae8ac7171649d43e4876915f601ec0a78c67160e13ac572415d853a2c3c03d832d23e60d9c1bb8ab503220574552847d0f721da444f8afa82bb01ec19691f306ee2ad40c8829d161e1a4c1b3820d06722c340ae8afb05521884172814f113e4ba44be9503072e1d8c17a86e305461e544378a9286730a74587862d00f50cb614e8b0f00f60cb419c8aa5161a18b6aac8afa88fb18b48d6429d853a18d449a429d95f62c3403d814f098a0a74552832108fa1d643e38b972bb22b1a14ec717161a192c03d829d0ce22b1c9118c70853b1a7ca7494e7115e0d540d4829c88fb0c8423e464b80f6195c3258aa5161a057c19095d9158e2e5c3e3875912822bea316c2b1057e0d2c55a4205820e10cc2e041a3874e0aba083c1a301be11443a687570b821004201843f020e13ac2b58451121e100c37f8453040a0a7c17694c304b60c5c32e862d15fa237c7ed92731df518b62b58eb3120e237c7ed8663046e18b43c0475788a21b6c3a641a38872068a3a6c74d087256aa3a6c0df121e072239bc7370cc639240be8f5e8e6f01b40be8e4c8e5b43cc62c90e28e4b157c387c54507b91b9e0c8849e89bb49d49da84dc8317062c37385d68ae30fe41e485710a751c160278623193e0d92381c0d708051bb62b0917925b91b8698d8b5f03a91b5e9e6921d2819177634b8ece85330444a48426789f2121a0dbc2ad00521c6c13393e682730ab4abb8cc6820f)) (q (ReplayFast.packedGroup 6 0x8dc3be87db219e472c3c0873f0ef245d47ff805b08564364a19837308b602cc9d7844f20710e0e2058e1b0a1e013c21583830876521a1c1cfb10a96386c01b82370efa1f6c3c0873f0ef2143c205903922ea386c12c90850b82433c05193af239624bc22d8383219202041fc818521b1170621582b88a1f3ec452e8eb88a0b059c86f8e1b054e14142c28587219e1a5c81c450582ce437c7d885e7184d13f60bf80b28857102c2158eb909fa06b49c444fd9f6210ac75c90df0242046427e80b30776152c20580051c3610ac75c804f021202fc44180550a1e00ba27ecfb10a96102c0028e1b006e551c3c0873f0816001470d8109010250cc0be8fff04b24212215c40b000a386c7d8855d14ba437a205d0bf19b23ec21c1c443088a584c86441c7809a071a1abc167098d0c5e0b3838284eb1c6c156802902ce13f42fd426184ee197c1c2420182ce244a0b1c367090e45044c98aa68047058c011872102ce0ab4b1685fb0ba6080427c870b02ce0ab4a41888c84032b340b1c20102c60aac0b3874f076e04fc312420182c617e401182ab0e420ab4014816709f20a9c043808b04b6244c3a785fb076e08042e385d3099a09848fe815b267213ac13a8d7d088213dc21585090f6636dc1908caf016601ec9c590f7029e27544e589d71392451c280427589f2056c26683fd055a059c2f3943f193e02b427b85090f6636dc19080b31b16010466c90c1207a30920b1c163011613e401185f90e42059c2fd85d304c2056c1cb91fd040213341fe891304b6021c15382ab055a00a42f3850909ee09d46be8441085602d46db83210e9509d60b385e7287e10d44fd9387008233645d5902a84c313e40b382ad004a500c44642018e42059c2fd85d50e9e13e4156920d09d655540fc840b096e530c1768b87004a500c82e41638bf2008c155872102ce022c3a785fb076e17541298adf139e562caaa807b081609d2011c2ab002a13e418b83fb0bf2059c39085fb0e9e0edc1ff920d085a0f243b0825b055a00a42e981f92632181c47685e700464e1c81689fa8047059c3a783b7055607544fe87210bf6174c90681f724f60ab413094ff02c623d41cb836700461f243e187690f2a0d5c28289ab029e0802282c50524ce43dc4e284c3151d0c5e00a84f709f20aac0b382ad2966051403380650e9e0c5c2e089510b8a179625c85e48bf31c842fbc16722f917965d881d48137124404d45c18e361a2a0e7c1cf070916fe1478c208b73059c2e045b782ce16f22d8c167288d0f561c783d487070e0ca14455d800e059e2ae816708c20aac21086248abb2b3427c8acd09d616e415585a1055a44b42d8855d20bd16c64b4898d133626641088d248abb44b408986b488e3157c2b0900488371cd4119875b007a3b0a20cc56f00e603021c8c11112d50d968758e2323063cca14fc681072d059e0188167053e15bc2df429f89f216e421c81670a56100c12d85e5053e0d942db808b00622aa416e95a286cb00c475e82e8853f059c29584390806096c93786f90116021c15585f70b720ab40148a1109f20e141b294af053e34ea1b2c5b9055613e41c284390806021c04582ad005228442d881670a56096c93786f907220b64a1a8be106c90e462dc843908020ab42db85b1054e0aac0b3852b0806021c045825b0bca17dc699926f0df200a432a84f90c52284425e803129b600bc30393e90722106c26c4391897a541426c416785560a9c2fc85f70b6216e42db82ad005200c429d861b0d960bb4174816704be021c0458a1109f20e1469c855d06c9059e21c80310bf217dc2d885b7055a00a429d86cb0c360ba415582a70b72096c201843f296e0d641c883f70caa23dc3c68167070a11c420c45bf84be0ff409543918ade00c42fb85f9054e0e422c7c4610c5115563b7873c826b38c42228e36800f1e442aa803109ee1c5c3c5812b2a6222242df93eb07fe4ccc2c78007026a324c12f478b89ee49e23c2c85b248504d601882ed26da1e1423081348f0f0c7499347858062574a3bac2e9144a0b9a3b7c7f708c90cb62a7832c85ff4ab417f4763832207d23a1c7430e9a3d04247910e8e9b120c240806c8e873d0c889848922111cee4f580b2885f49042178aaa8e5f3f34a168fd28d371a6c41b8fbc8def4bf423c92f124411bc6313930a8ddf21dc12b4645939e053c03d42918e220a4456445c3899a28da0d3ca77267d066e29f917f0c8904d62aa863b0b862c6a08fc1351239027e028843b0336077429084ff267e4ca404f8d83197e1bc46cc81a6808f047c02346e58b0e24822cdd3cf0b36201a363cb1d10d6075a1cec39d0f8e219443146abac26457430f41c9835a0722351c43f043d1a6e2178ee7091e3f0a33bc8050aa62942328c2f105da0ddc9ce45b3854a4d422d1c1e103ba0b9a100c96112c501d60ff820100e912b6298860f0c2651c2253cd81192d12766d98d9d1b820aec6e44451806e56a4470437d9ba237fc6d082bb1bf10d5e3d689b724e226fa18cc07b12aa54844e68ad9153a1a0414893488407080c77342eba8aa194213ac14f072d098e36c91f28343247c568419d85c20a0204fc0fb0442027c4da804903cd037ea4b817a80630bac131819d00621b6c1b380df0bf20aac15685a12b1603140d084eb0d69068613186ee833b0cec13180df09aa) (q (ReplayFast.packedGroup 6 0x457c3bf81bf1fce15047e541bfa98a08da0b4c08502120df483794cd1f2105960cc8085055a05744b285ef1d5a29747064131817e069c042927d00d60a9409886f30df2135432b93f28263141c0d3808503ce49f403581cb017e063427b80f5100226e411082a5055a135427584bb10da11ec35e87770032147caef915914a502fe0c684f7034e021493e806b01c220040f382a904420a9438e94cb1752286c1f88d6709d613e425e8085137202fc16d813102ca05a41da418d831a532c566418d810a069c93e80f500d6079c15482a5037e29dc99486f3031a07cc2028b3083e708b4921961326a20f5c189805f1442530c1e68051274613a20c6c1bf26521bcc04281a724fa03d403581e7054a08b40f992432c264d441eb831300be2884a61805109de06320f9c085137210142f241f1855218920e5d2432c260fac06041bf8552094c56641ab855a0572017c0d109ee069c116822105da0bc4439802f0eaa05c40e54199810a042485a8e0f1f46533484e411b835a0ab408d815c831b0e5c3228ade83170464941822a82d3059456a807b07124f740d589cc81d30e2c3b1401b939e155c28281bf02d2497c00d8aa906fe094a00dc5570a0a18ec0df948b163a4e8c56f91550036005c06b9353028212f492f83bd0c420c6c170852528f23ee44ba84ef043a141c21481b30f96114c0c685c7043e084c0cc8bd317aa2d545de8707031641fc0748b710d9e220459e4199842605840cc8b5716b22d6c0f881ee83330e2c0cc8bbf17ae03a431f8bd920fe1c1c3af419988d206640f98492843f26a44d389a11312268c3838500837f155c282945515be455400b8169097a497c1de862100f613fc2668507139e053c1068497101e1dac3ae81bf06360b8410f84730166448c5ea41bf841a2b7c0a785570c76183492f8aa906ce235c0df954303222aba282c67f08a912360888330887302140248690860f1234021830682df05bc6ea43bb836a05720b7c5051b4a00f421c911f0aba05bc70e80070a8a0eec26b82a70d2e3852282c439223e24ac156816f800e447c2ae816f1c3911f68f78c2b0fb110e688f84390aba387221cc0071bda161c2f78cea88570e542ae803d0176001470e8111077654bc3c0800b2b11102e01b868c877715149dc91cf1b490e363338d2e86bb13dc40d42458c4e18fc25f82448613151429f8fb2836b0c24190827515b227340da807b2ab62b42190cadb063313dc566430985562aea160cfa119b2424a14dc1670e9d087e26091fe81ef03dc09281a7810a097a09cce0f0bde3832092c0851372200433c832f05520a94140833b0c420b5c09c82ad02ba00c4042880113720424110820b06ba049415684870b4a1c5c27b95ad0632284c68a4139855a05740188085100226e408484bd044229dc105835d090e049600385ef20763ecc9c68eba81f30e3423e40f7817e16cc19780bf010a03e40928085137202fc2d9950d100219e407b831507f2155c53b863a824b021405f94cb01f3079cb0940bf84b203e40428801137202fc110927d26821d5407a81252a1a535c0d38139299603dc10f82e705d2497c27b863a843f02fc160830d005e01441788aa9037a22fa0d3c20b057e1c0209cc08523e626e44008679055a042409c8b3123e604c438e8d410c9a494c342832105ba001c1e3816f8bde0572092c085044209648f988010eaa4d0493e80f9137219e40848257053614ac2b68125027247cc9ee413982de380a092c08523e64d044dc88010cf20edca5b8405099a189427b83cb261103e612c83090a3e04942a980f9010a26e44008679021208848f981e7043e4d0435e813909ee069c1908b311c0504961dd85210a3e0214400822103ce49f49a086bd01ea223409243bb810a26e440086790aae0c542ab862e861302144dc88010cf222b42ab819f06110c565a282f08613100c1e683c922aa568a180c4cd080d08c675785ef1d5908ae02683bb1376056a0ffc00b1251049656680f7810a088409280f723be26e41808403080e030428f85290ade4c620d3cc8b12b5046e45085ef1769021612e8084811b17bc5394089a6ce1102042c221293e13e404481a7011a0c24a4f84f9055208ac12d808505b6317c9ee81fe810b0c24a4f822109f213dc154811b04560e141388c8b1aee08bc1768231010908ae046949f09f213dc154912d0d0208aa184c309293d0c3e66c8fa2861302341548b310112088427c811b136a0a7a0ffc08d053d069e08d89b482e313ac281412199be47aa069c2f326a1032609b80d30192082432541038d3a1a9c1c240dd845a04640b8812105b6040c0ff830f11f60c2406e83b282071fe418a409f813e15747d9409f813e001c29f81031f5e00146ea89f90bde069c7ca81851222587a0d3c007013e39ac0028dd51026102a04fc103017e2e3c21d842b034e027a215cfb5000e040c7d780051baa02cc17885d1081709647b54103820639ac1f6c43b01ad040e08183ed08723eca1f6c007000a375429f8103006610b45d38faa820705040028103017637544fc80071f5200cc7d9853f2811001e003800508150e0e12e8022800f14141c190df000e102a1c1ce1b0a1e0e0c70d8fff00b6102c7d8854b006e10ac11b87810e7e170421883ed01ae077486c83730165170620580a71f62152c1c18e1b006e) (ReplayFast.packedGroup 6 0x438241c78002071a237c0010bc1113e000844e805300a43c44075805201d219cc029067111b60008c0a874300041d0446980021d5a229c0010e05111e00094b2882f0004522419580020652083c001020d1036014846c834700040d14205800208121f8c0290ae1017e014805e87d7000498f413b805204ea0f4c02903d10fa6014841687cf000431142b980020ae21e6c00114310f1e000894281ab000406a411d800204721dac0011ac10ece0148a22871300044f940c78002031a1bec02907650dae014840c85eb00a417a40c5800203121afc029229908260148208868f00a41a343198002194a189c00116550abe0009522855b000453242a980024bca152c0012add0a2e0008642828b00040a2428180520daa116c0010bb108ae000943084430004a87421f800225b2079c00101e508660008690842300a41f4420b80524b5a0f9c02929ad07c60008be483db00045fd41e7800252c207fc02901fd075e0148694839b0004a0141cb80524a1a0dec001278d06ce0148d78835b000443c41ab80524ae2078c00101e1069e0149226834b00a4508419f8002327a0cec0290d0d06660009486830f00040c3401d805200720c6c0292185062e000942282d70004af44169805223fa0b2c001292505260009482826b000497241318052231a06cc00101b1036e00080da824b00041574123800225da08dc001130104660008956821300044b740fb800225fa07bc0290a7503d6000897081c300044d340dd80022682067c00112f502fe0008978810b00044d2406f8002263a017c00112e500a60148001805e13e403780cf005e02fc10c8001010a03dc0ee81cd050206cc35240cf819e133403740cf83e2532c03740cba8264842035c62709e100be042806b005e0002035c06b000202141408a7705c213dc06b82e30d8219fc38b806f099a100c0de832f130a21fa035c2a900d501be156806f02b901ae05f806a8193141c266893680d70ab40ae806f00d6032403d836f019501ae03580cf01ee10ec0008031010a034600385ef2775033e042816f000200c408480f708762dec23287f504b21f44067406b8356032c000831b00de032403d94bf06de1f243b480f7017601ac4e740cb819601bc03d94cb27e2021407b84eb08760c04a6580e101ba0342070c001063645042248bc9160a1a6456240dd80aa02140b7800100622dec08494df23b2149a068c0012996067c0428d8d23e1032e037807b01921c2400094cb010a03dc11080310212110c07d838708be1fd43e880cb0af6034421a843b23ea165c49c8b7b0df6240412c835f06d205bc067c85f0a4d032e000831b16ea11bc4e78b6f15be2cfc5b840c980f6532c0648b910e1a2ddc4ff820d29962e4400080f7017613ac5c28b8d098a064c95987670cda0cbc59940c981ee02ec38880c9019613ac5159141124d032e4e780c98002021407b80c9019613fc977847305ae0a02065c00101ee02ec108831b2b0a1f243e187690f2a4a84a7e81c103da13fc50b8b5d0b962db414540c981760844000831b09d61cac3e48769019253f40e0819317f103265e48b47161501be000831b05520c6456684f900de2dac5068a6b0e561f243b484eb175a2edc0a7819318ce4acc1b380bb01ed02fe00082e10c5e0002037c0bf00de01ea05fc221097a5754a90406f80020aa418d89cd21122aea035d4fd15bd00be0ce8124801f42842f790a2800308840d3822d054a0aa405f800126a20464007876d009e00bc1fc8a77019e26d45c78d76805f046403982212c26187c2ef890123e9003e0d380bf04420a9408c8001001e584c30f85df10e6038452f400f834e0884152800126a201cc05f8a210396062c007802f2a6606f418691f52c6e1d42017c1a71442133411082a500024d4405f818b045a033c007941d02460aa46bb84ff00d60b6c017406b85ce4fe41c2402f810a0b9c15f8487016605bc56f89cf02fa046a007c0bf0232069c000856f00e60aa411082a5045a13dc2bd80d114be32344398a1105cd000601783bb005e0aa403580bf0d4602140848b31033201bc2f7800f001600040068e0d0e52426a017c0bf0232069c03582a9010a0884152822d035a192c20180c909ee15ec068802f08620f245548d8d01ba095c02a81ab0c0e01be0428109033217bc4b2957b1c1901ae0658221054a069c38e80f50df21934323867527e61ddc037806b11d222e207ac0bf0442532c38e82a9034e04642c68685077603d405d8085088e0b9c2d181d7070a14d482f40f58d4608b4439844705b603d4896916500de22d207ac085000e17bc1e340e181a22b32065c0bf26521bcc11095d50552069c1168085080a2b34042840501a2032c3398130817f0aa404282a5034e079c93e89b900d603d40c684f7017e038499486f303e612e4202813197622cc40ea40e181c202140d3818d0262079c93e806b0396100c1e581ad017e0aa407a822d02d6181c0b240e1844202140d3822d031a04c40f3927d00d6072c20183cb129e049c1e484cd035a02fc27b80e1100226e415482a5047a0ab408486f30df21bfc27c87cb27e613ac21682f3061a24dc1f3820b029245241b3814b067e05940ae807b052206944f881690b960a3435481350f361e5428d8769109e002c0e189230be905a604285ef0cde05a415b87a10f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6c6d68e77184e161c2c285dd1d25035606d80d70511005601181b5002a059c203840306b2170a05bc5c30c9502266f08e770bce04442aa807c81070fe451a8fbe80cf059c2f3806701064aac7e68dd90d1e39ba041d011202a3dbc15d8e8280cf503441c884122e21e0c9b48727046e3732023c03f1db100f601d80230076003c84980471f2e0dd401e805500d2422c033877922e22144221822c80cf473ca228ea301aa0e5a01ec00f212600ec02383bb0bde42542f9825b1fe23e5c1ba86df05523a8c1cb8917239e1de48b8917500ce12f44e6822d01ea110c10993b7007a299c56984a525fa423c54e8ad109120a72033cea30bde42540ea87a7212e1b542a984a920560eac04193af2119011e023812b08c20ff426f81c904b6022c8458ff1007a22ac8468d85164640aa01ed08b00c2059c7cb837521263a8c01e8067205607949e2815d08b64e52033d08b04721de48b89153285a16ec375908c808f424c84a8f9706ea17bc0238397288a1df41a7877a808f0e5475185ef008e40ac3598587108a4a4c8af908b284e0db45108ff0801f00ec03381af001e022415c80b725aa10b404440b7811207541fd80b71f423e6415691ba816f07447568ea50bde02dc8dd41d1a4c60e543bc909b093645c42f3825b1fea4edc3938443098612fc1e6408980960744209915503a2104cae1808907f610f47cd90a1072a3a9a21ec43d05763e844598f988827075425a847b057642920e8c1d508762fda007c03b00ce074420980232b86003c0ae44138076019c15c841289074954344441389ea104c24d9321072a02de41e87db0d663a3405b859d0905126e7568b2f0afe161c24d903089eb104c2f78ead04b6498c7fa877922e210b422a80e108b64edc5ce83fb2135104e0e88f9b1f424c84156c83922a6570c07283bb07f63e6415685871ef615fc209449b816e120e5f0815c882702dc13c85db04fe16ec7b442ada5263e820e8d5c30b0a07440728fa10a7e0ab42048d3f1f32157c20985730fd220e420791710016214221ecead0e723a92214c01517b652d407042ad87f60eea0e8c1d503a20aec75682ad216e10ec56f8615091e07741cb42ad83a20aec5c78eac83a317bc0e891cc835f012c1ff91590a4620242149355055a079c0a484eb09f2142433e81af05da0afc45c40678076570c21e90a30906126c03382ac8937570c0a2909d2b8642d47d1880908623abc01e849b0cb6537224dd5c31fee0ffc85a8fa30a8a202426a843109323abc393803d1831120e01d95c3087a428c7d1849b028a00ecae1825b1fee427401d804b253a120a24dc03b04b600ecae183fb213a10f48518fa300963fdc92a84838076570c85a81d50a8a1b84697883922e2126c05290aa887b00ec12d81452b863fdc85a84091f464274a1687e50f0608e4ae18041007a0e5c757804713f510a61ff83a0827314fca0b403b8a3638142ae8e0f02722e3c2ab8da31c1a14fc2f78527072e00ec241816f037210f44cf8deb1c0e02dc2ce842d0852115403d84f51551120e29383970a36381409c86d90a4a381c21680a500362b7c704848303a9149628d8e050a4a04e2293c51b1c0a04e42ab805107b2381c292cb8f1b46157470782bb1ba504e628d8e050aba383c70881390876035c00a845503aa38342f78b368273374c6d1803d0a3638142ae8e0f1c22151c15d82370272381c3be842d0fb6005422a8adf0b52189c5ed451b99b2374a287c1b11181141e3888c1a83d71c1c31f85d703de07acb0388110bd219a2165c5e3020a0934982915d02d602dc16588fc89cb39dc73d8e4f1b3e17447314255867618d432e846104a911be145846e8137139404d44a7894e4822148c5e705210f7619183dc840b059c10241c982ce07221f4c52107d10f1e0b383c68953059c9e8446d82ce17ea022c0451c990db6034846c840f0db4103409d806e02721c5c3670b490d361c5834c86ab12a41aa43b386ce0eca282c54d1aa914060b38a3683df1c1c0f7444b80ba4f5202fc65700bd0fa629883e88423112c10844f186660aba274c90f00550956018825489bf1b541e944c782da397225dc167111112e60b38b508957265c0924497997e0aa223dcb25284a354220bc167082d0f4e0b38676840b081419c8a2c873b059c2de953f1a350c7e04f8fa685a30c7c1ce424b87fa4c0a0dfc69309bd01ae383806a8337183c35380f682db05b41cb40dd9bbe390c1ca8e4480df038406e806f04964b4205ec55d0aae497c06b814126a602f4504819b1cee3b2c6d68e5d00ba0b4456f807b029e12aa0cdd25f0aba035c0a0855726a602f40b4913d0036066c6d493631b3d066e356819b1cde17bc8dd883d0fb616a20cdc5ef0d5a4ee4953819a82d3282489e81bf1cf102f6249855726a6157492f8169017a05bc6e482d107a502f624b8169092605042ae925f022211ec21585451106533400580bd1e89125e0b4855726a605042ae8e491fc64454088805d0a3505a6249855726a6035c92f816905a201ec4de8a5d246905a600d855d0bde125c088808502d2131a24bc5ef0926006c356855726a6497c0b782d10b5201ec42481b90f064f146d941bf9d9a3b6c6d78cff037d11ee249944d08f5124e36c801a88f7157492f809f256a01ec168c4fb0035080e16886bf040511ce02080ca8003) (ReplayFast.packedGroup 6 0x59c2f382d305be0b84337805f00da00d403a80b71ef215dc66c809880eb509c43092ab10723f0c8b883f905721cba02fc165036a0b840b380010cde0b7c169806704ba00a412c804d04020a9c2f3805f284e218441c88410f3e1e0c9dc808907f2013c03a83b5010502267738f8d28fa0cfc0f083a480bf05941708167000219bc16f82d304ba09642fc85e700be02dc2bb940d0ab601f49dc8cd90ef21ffc0538403013602241fb40b78cde20e441f884122e21f5c3c1885f27723db403e82b909a23dc204cd00f07f2023a033c1b509a609740da85f90e4211b42ea8067014e100c04c80c080cf0804026872108da174c1b382a700ce0b5ca3880d480cf01340da825d01ae1c8423685d306ce080415380dd04ee019c16a947080cf0a9c390846d0ba601340da825d01ae037413b8697065e0fe405b836704b20a6c17782cf00ce516c163844922822f241f88ce715790376390846d0ba606d41b38259009a080414d838b01aa476c98383f109fd035e390846d0baa0d9c2fc8167080615640608761003e4af48ed80d5890e13e4a424067800244f403340b786ce01340b382a7000214f43378b7b0cfe02f431d84ad04cd026e24c83f9094a27d47f49357200d01f67bc8f771ed63d9c7b782df07f23b8404d8f6c80bf00d401b80331cc63b840ed8f6a805309d406a807d085a059c153804d036a17e4390846d00fa02dc06a83c900be133406e83f9097a13e403d83cb0ba60ef410084eb005213642848607043200f424e825901ae053c03a914102dd037625e84f900f617540b38697257a13aca1a83b309b212740a790f713ae27545e789dc80bf1c8406a84f900f60134236807d036a0f243b080b70ba608040b382a700021014285842d03ee07e40f9935104be035ca7f92bd11ea50d4170913d093a017c87b866101ba36aa06bcd6b06c60da40b740d5809a4fc40da872104a6562a05bc7210876036c06b958a80fb06d42fc8167080e100c13a8721099a170c236801f0ba601f404cc1ad011313e4078407d911a189202fc0451c7604e46f2404d89ee0d5c46e8367062e0a6c473807b2a6e2af200ac3cb079210b4014400180fa008c0da85f900fa097c0008407099a537a000c015036a0aac27b84f9009a01f47d0829b04020edc0b18007070a1c842368de104be0a9c2fc83c90ec20b1c3c280011f9239dc02e80991f9e013400a938f08623e144138e76809b03540b38089009a3b6c02f80b720ae04449c640d580fa008a02fc07d0046059c044804d1db6035403e801504be0a9c72481c9035e017c0d4809909e617e488a878507f2530c1eb41af802a1c542fb81c90112059c724807d054e097c0268edb01aa0a6c10088970352026432f90ad257a53fc1e4911501ee007c166878480bf072404481671c9201f415582a704be013476d80d5002a0a6c04c91150ade4d440d485f907960f241fc878524860f5c02f9515076609cc1308006835301f412f82a702ce0224724804d1db6035404c911526a21024b0986ab057e090a026c07d06ba06a40d7804d0a9a18b412f82ab10521b1c4f6404d855606a40e68167011206bc1ae8015070a01347af81b705b614d421d8b8721fe289c89741b78112059c7af8041002a44ec2e787810fae466c21d90fe809b080402641af83520d7403e81670112035400382ab035e415c24381b7067e476c900916d0ef208d429e863b065906be0b3808903520f9c14e41a989f20052044c08901a9067e2c28cea81ab179c0cf8007055206bc06a81e51d9e2cbc47982a7280a15fc824827704f21adc0d4912705ba08041b041e5855200542f381e481ab0aa42a582350efa1f6c06a41af833e0aa42a585e704723d2c11a804119d61e043be8bab0afe1d1c3ed904901aa001c76781af0dd10aa60b3912502ce0054216829c833f00540b3819f224a4e3c82b82a908623b6c9c6807d02ce04440118e488553059c0cf829d99b243fa0cfc0150bce067c0f2c29d086a0794359858710922cbc3c187351d8507969c781e4853b10b400a4239802a10b49c7854b002a179c21a856b046e1df43ed91c703cb336481f419f8a96179c0cf8f4b008251146758bab0ef2145c2bf90490f3e0a9ca7c827707e641ca0cfc5e703be0804155804d1d9e2cbc2bf8587209250d45f0404d86ba01340cf8504835f02445f040898b0a179c675408389f235aa03ec07d0106005421d8e7704ba378412c8f7500b600cc044407d80fa020c00a825d085a10ec0d78dad03a30aec71b41af80fa152c0418015054e10b421d85e7035e309c15d8111082a15fc49188ef209101f60b38083002a10b4892825d1c9210ec76d82592042016c7f18111298a01f439e874516a5020e0b3808303923f8a06ac0150bce471c8e585a70afe10d4a1090488107035466c808301aa00542f384351f9e161412e86831bc1072666c80d59f7e059c87f906102ce43fc5bd85e7238e472c81f938f21d5020e00a81670106110205bc1670bce39249958df28107059c12c825d054e2dec34b81af016e06d466c8407080637840418f74816f059c2f390ff207e4cac7df4015836a00540e480d504ba06b40b380b681ab035400a86a50369035606a81c8835f097415381ae8393005412e8167054e17e42f3802f035e04447248de1165e0aec2c38e370b5a37ca0d7c1670bce)) (q (ReplayFast.packedGroup 6 0x57404b802907fa0ffc2f7803f00c22dec22080471f963f442c6825b1de23ddc4968a8680c300fc12e83fd0842137c0cf80611f3234fc12d8f69270e0ee454d859304fe0bcc0cb80af04f1018601f83fd0052137c083819f012e0ffc12d8061054613e41118377087e13ac0648439253e15ac7ed8f7f08c63f347bc8fd31b0a3e22030c3ff07fa00a412e803f08c2137c083825b033e108405b80eb032a03bca8e91fd24424b0c7ed403f84ba00a401f843301c900fe04b85ef005202d401f84351cf100fe1fe80970bde02d47e5825b1eee01841ff8029022e0eb4056803f0b561f3c04c822905461a5c7c340b5886600a2056c25b012e17bc01483fd07fe003409391fd015a02dc13f80b5022f10cc02340b58b561f3c3e8915322be091c7b78f7726be198c26f8f78815b17bc21980471eee3f2c2af85ab0f9e45c48a983e3180e126417982230169025e1fe83ff1f7e3f240568e77022e2ce43e787d922e21d2412d8f75276e116c354801107fa0ffc7df8117015a39dc12e8fa11f92096c04b8f74822f557426f8348812f01841138b3911861f3c04b809911523e12056c02907fa045c05680cd28c61aa409b807b13a2544c7774117805213e4a3640e3a8c60fa40d34099a2e2454c0308565276e092422182f309a60652042c8df0bde1c62037d5450bde438c9db900a808f4a547e0402984ba05742698adf099a011c39191f32bea0a8c1bb838100f62b9c5458ae1155e00a4574863f0b96189c361404789a6011c4e78abd0646038422d8bc3049602da023c077007a1334269806f07fe273c66c805f01ca021404d80990426299c0238c63058101be12e806f02ca47ca037c0db2b96273c55e821507fe105c12e8adf099a134c05d84bd00ee13ec0b181f1007a0e5c8a1806f075a4b245438043029a24c408b80e30f9d07c6269824083db33b411d41b3a2ce198c6ae418d851a21bca88417b88b62bca055c15d019e116c5774083816e02ac066818d070a06cc1a982c702f6020a0f2c0e90f35072619792fc836f09fc05b410f872a38a2046cfc120d6099487a40259bc217bc6f1401f89ee13b436086cd0c7218cc00f840d0ace0d1a00fc633011a098c27b84ed0d821b3436c86350a5216542cc810f272602dc00f81b70849007e00b801f004a552c44341b7a6064a2418681b6821f1b342cc85950a5218cc046826309ee13b49c984fb0d821b6431a923d2a6650d421280b7260606dc09e810e836f1964303835507ca06d6a9081d4821f02dc06a80fd0849023627b84ed27261b6404684252bae043a000c001095506be000846e8353000427841a380020b2a064c0010191067e0008452832b00040ca41078002041a0cbc00103450576000815c831b00043f5417580020a4a0b5c0010711031e00080c682cf000418c4163800228fa09ec001055d04e6000828a826300041164125800208aa087c0010441042600081f081bb00040f640d78002211a06ac00102d502de00081248163000458c408580020212053c0011491026e0008bda813300045e8408d81620cdc00093930442571c1154089821e4ba2041c59f01ed01d6098831080cf16d409e813a80bf11841e3404d8082199c954403389aa4782014d0e915cd008e2a1803c80271b2c0ba4001855600042f382a7040201340da85f900260e0c0148407080a1c84144850b08da07dc2e98035004600cc95e94f9286a1e1489e825f05c2017c38984e5255639442578e8a80bf059c000866f0bce04445f884650ffa1fec3c1883f277214347bc86611ee500ce6b58db721ad008e00981b50706101c14480350e42142c0fb8029009a0804000802306c6121c04f842b006500d621d80da8067027c0b385e71d764ddc74740238e4211b42e980130a1607e40fb81b505120e0c2028407009a080414d8167050a4af41b0801f0b36140425b861d031a4fc2009c0130046004c0da85f904be00cc20c84028067029c0098033004600a2019c0010bce00cc2a28c3d00be00cc03b803502ce0a9c2f38ecd00ce1a5c0cf8ec880cf059c76685e726ee3a4202fc0010066151403b80350026059c2f3811114ba0d4484e93b9236a04243bd8323138500ce03b80350026059c15380010bce017c01980671f9614fc03a8f810d2e2e9c7e2407d83be14244da40758af247b2033c2a7002601dc01a805f0222179c02e85552c39017e00081670bce28247348e791cde0ebca06855f00ba1b5c41c8e4f22e213441f18e7109321a5c73293790bfa489473986030c1639ec16e8e66806b004c12f85f90831004e0da800102ce179c12c825d0052019c01a805f05a60b7c170913d0cde01d4113856129563904a13805b243e2fc495588391082057c08a810d022239e47338e7b0f3e393c046812d0c0a51f473683f91cde0ebc368801326f217340cb83d480eb059c000866f0bce01d4731829900f901d600081670bce4ee43c0877b0fae457c2bb940d00ea278c80a85ab07f2403203ac39523de3a0c1fc8e8080bf00d4033825d005209640da800102ce0c242f3805f284e21043c193b91f66204c735403580ce09740148259036a00040b385e7006a0c2402f9427107e21043eb878327723ecc24a831e80bf00040b383090bce40047b5803727721e043bd87d722be47bc2bb8ff907f231a201ac06704ba00a412c81b50002) (q (ReplayFast.packedGroup 6 0x133425e930322ba13ac1ed84090546067c1488043017e085c0d084f900f60cbc0d381a3834618fc55141a796222b2426e8b08834701ec0d191411396277412289d4834705740a7931529f6136cadc41a1808e134c0608187260613ac151819f013212f426683db008602fc1fc839080872b040218afc817f057408d80bf023103c60888024819f04f430340c189a60a8c2668625008e033c2698d8d07da002420184f901e20684060419f8636068c30340cf819e13e40c3c4d30546094a067c0db09a602ac15183ed01761334023813700f6033c5608aff124a13ac57c40cf808e0bbc23c815d0e7610d48a0848708922c148ae82bf19ce2afc22d821e817f02fc07d814d019d02ae15181e1018a067c1b383ed0176134c26684bd01b6073409b815d00f60a440d3818709d6457423b80ab032607043b287c50366007c44d41b386360e7c4e5832f029e4c5493f41a783c2036c078804707da134c26680091b1a100c1fb81a1886a45720cfc3ed09a613340048afd15ee2b044e9932f07b90596af082e682c347a481f414d8c4e07aa097c0b704fe32148a84129841e083408c40dfaa36037a08bc4f9139d042617382f104f61aea083c1a506f904168f980b681d702dc1bb86c481c7490c180961281c3011c2dc408f8e3e53c404740c986ee575a05ac6671db502be31f84bf2a51026e7ef8cd921f5026600e803a812f371c71484911c9501be03784f909d6068448f833d054609c40238adb00f62b4c54480f515aa27340b0838f01ce084c0c983052461023e19986fc80df247c56640619d9a3abc73c8daf0896397a02fc6070369013694480b6808f13dc02680470daa00c453880b7097613b48ae81050bc64e4c4a9930529d61b6c9bf404d808e017c0b3404789ee13b402686350db2188427d95d7008e01ec0ae829115be273c3128ae729ea24ec54f40478c6a011a026c4f709da0134930837b070213ec023833b05f62b32023cadf008e273a026c6c904aa1a7c27b84fb09da2b7c4e795d7008f01ec0a78abd25de31c404d80e116c2141a021caf707ba274a020c195070e254201fc03f001210041ed80290256055400e8041008e0572020c0410d36010c0368ef10bde0efc350404380821a6c35c804300463f9a021c043078a1f448af87d5103e212c401862b036617fc3008b4b0bde17b42f988cf03023324213812909461322020c69b0d723f747df8eef1fca279c4679193030256941e081270bfa4f647eb403f807e002401481550d12013477780411fc90136004812b00ee008c77880450083123c047403f801200a40958fdf00463f72014c01d001204ac02686e1005201bc02583fb007e018402083c9087611ec15d83d92241010600e800902560134370802900de00fc1fd8061065a012c0208ade80c3198c2f787252225010603091370576189c76a84730876066482a403f803a0024026812b0dc201bc0148181008200fc15d94250876273a020c01d009a199c004812b00de0fec33291170052010419684e10b9e04bc3bc913122a6096c81185bb180e09fc1798651016d01be03786650cce10bc640910080df02643318cd921f9013600e8009025601340378097013310bc64090f8812f560c95492730b9e145412d877f1dfa33c480f406f80121a241fd8009012e00248f0801d085201bc27b84f91aed025e9818091a3c202da037d1e10c0d013600e80090d120bb4178812b009a01bc1fd809104b6025c30e89450dee0ddc30340978e9a1d0c5c48f5528de0c4c72c408f801247841fd808e812301bc1fd80090d124784047c0b726060422037c04d00da01bc0478c811e71023e644825b1df2158466e406f801204ac2ac82ed1ea22e04045825b039225143288437129a02da026c01d00120bc4020806f009a10bc939825b1df90136004812b00ee123c0228041065a0fec0268b890626029476e8583224d01be00e8181001221c2026c04d0f4e096c0474061a26e448424480a5225500fe33286671712029489340238bde057200ec00902560574072801d00ee320401e401d80ee00f400481d508fe008c0958087061e01dc01e801d19b2360c7ce401d80ee00f42a48cd9009201dc01e8f9d1cd2007468380910a1d00a61cb806d02da19947ac401f93e2116c0de40098116097401483fd07fe00fc004801f088213dc23080990b1e081427c85091d66336403b803d04b6018413e809708e24aa433190ef21ce28f4807406184b64b0c3d7843900ea0a8c0ca401f807e007c04c8cd904ba01dc01e83ff001200fc1fe825b02ba106c3bc917100de116c26991f30379007e004803f04ba0ff41ff8077003e018401e80b503be0b9416c8d9b04b6193c369839520161cb4834406199b200fa00fc03f19b200fc00483ff04fa09741fe80b516f6057411b877904b645c4030806f0886116c2e4811905da00a400f84d3099a13ac06e80ab017e046c0f780fa80c30b6c1ff825b0052097403b803d01160ff42ac815d09a6133423c808515fa03740718906801301842c680088133137c0cf40098132002401f40ad99b200f2004c029087e096c1fe83ff19b211c405685ef0e1e3ccc77c8f31001228f2056d0ed1e764394806804114790266014843f007e0ff41ff8b7b00c2096c2c68cd9012f43ac871844520163ce49db87e32889018621a8028807f) (ReplayFast.packedGroup 6 0x21341a58ab10de22aca044c00504be0cb411a877f0f620bcc09e8399064a0c9c39b81a909aa0224a6184eb1599022600f815d192a0fbc0a08443085a001400f83ed227a0cb411a877f10961de43ff9175056217bc6b88b1703fa371c78580891cb90156007800504be08d43be87db0f021cfc295825700aa220c62281591d1a471c75740218042359a02fc5cb0319007e00f805f054602ec197833b06360ac435280e382ba0a4407a8a9d15762b644e682171a3a539200fc4bd003e017c15180bb01930cbc19d831b0086031e0ae829101ea2a7455d8ad9139a085c92b88928177017c158800504be093411e82a3010a010c510408582ba03d454e8abb139a4f7444992ad05f9017e02f8337016d017e00f81048053575c05b401f85b20b6c169805f003e00140428cd90051021609d808502324d340ae4085944202ea02fc01f00bd00a6014803b1c4e06046de401f85a6007c3d58cd9010902ee0b980b6810b15440028203046e1e0439f877922da007c05d83670562156412f823d02ba021406380c905460dfc1c086c5004e01ec2e5818d0f361e5c3b487b501c652dc058830b03e61284106857f04d60702071caad06962b6a063c01f000a097c09c816b016e0944060809981762b3409884572296011ca53885920bd02160028e2b00a717bc714401f85a6336400f800500a6011c21085b90256010c05b8479178a02c421984a1000a080c11987810ff61de48ba825f29be110c22f93af015e34341b24053803e014c002840680a7001412f8203003e154411b87810ff6014c56f8403099a106423c8443010a1172029c01f000a156402984030882038c10882c90395018e6d3810f1c55007e00f805f800a478412f813d0d12017a014d1e51e6d007e002801f01ea038427594c31a1a2b4200fccd9000a106c3c0873f1d66007c8808e2921263ce49ea817d279a016c43390e320162094879401f877600142f790951e763b142468e2a800b007c002802905064784015c28304ba497c3448077001e051405b930300c610a2014c0290012478405b802b04ba01dc01480990012021c023825b003e0014024804b06be562c37a81df0e8204fc15a94852179012e0ad80ef10f500ae014800904ba007c0154029959a007e002804900ee097412d8029001202648f084f9016e007c0a280ff02b61ebc0778195008e0bec14082e510fa164201ec4f9026d007e014825d003d00a600284f9092d001612e8005007a012c0149155000a00248f080c681af0e041d480d70c75031e01e800504b600a42ab83fb00ee026405b9303018e04261fd804b001204ac31a8b7d240e14cc0ce84f92baa120c0fc81fb0b3e09bc0e78590818f059c0ca40ada1f6199c87f403d800a031c00491e104b6273c004812b00ee026405b827f19b22dec01e80ad0cce060491d8ef8818f001400fc00900ee026404391e1016e01940ae819f003d0196200812b17420edc2978065168502b6ac190fb201217bc955406583964572015c28104e22df4294804713c2555427f841f0055018e0dd8abc807b43e40c08f38800b00f496a803d04b60014223806304b605240f38077001e012c0328951044647cc0b8867c80cb011c03784f9253a02dc487822f0541001622380650292012c97e84b30c82011c27c8033090e0e14002403d807a2b32020c71d00de193408488d7018d00f602095d7015a01dc66c8b3100790106056804704b601048f0837f00d313540e4807b15b604a45688ad9139a1a045e58a9c8083096c08e80ad0292011c05b81751b1a2c742d8888d260601a402083f482eb02dc098817381aa071497d410980de228c3268109018d02b6138871d00de052412d80b701be04c406a817525f602b44f48baf11a60b9a056c0b702ea4bec97a8670808301dc0e480410159023e1bb808e82cf011c1754161a1fe058476141638ed207d40b9890482770a8c09d41598076044411841579a0a273a0a6c2a3004d04ee05b80b1804e029e4e7806f008e478427584f9099a274c1c7815d13ba275c4ed807b13aa1c3430b4027816e0324013406b863a1e1c9568892804f27140138047152d009e542813b00de02c42d78693004e029c546819100d504ee0378a95151604ec8de8a8882772a342628a8f029a13ac54840ff885a30e2065c18507a102262a782370f021d1c3bc916d01964e34907808926f50316981813080e3575c0c3804d02f6097c03884f902cd01c60ac815701fe2344aeb813d016e01c4981404d818a068c27c8167018a13e42778259066e0132062c047066e0c6c25e814b018a13fc41d807b25de2af44e78163101503160bd814b027610b40d18adb06760cbc19b8031018a0eec52b80d106de4adc36e83c31796293a0d1c337030d04ee2c680310882014468383370a120cec19782e3097a138c021844100a20fe41e4813b043106868208cd91f0d019e2168066830f010c05b4165899e05920bdc009074105961b684d31a020cec12f40dd82ca0bc2057c3910131010e02180dd0086057426984cd001212f405782a3003d02be0ae80470546061c0bd80af13962b2c561814d09de2b12057c17b02ba11a444987c708b6219457a80af15d905ee0ae817b01f5061e151807b030e276c588954d1591061e1518187027a0cbc12f4187818a057414881a28087061c023815d09a6)))) (q (q (ReplayFast.packedGroup 6 0xe008801f000e0964007804d05de152c01b823300061e043a380bd09ae4b7c216880c8007152c01b82330efa1f6c3c087530ef20cdc0078e9b1d0e31b472e812d017a11ac21682f905ee3b3c1d891cb2312027445287090bd61ac405080030ebe255441a403582fe054200fd3b90ef6457c3c0874704b200c4014801f00be0b8c038803480bf007c01493b90f021cfc12c803100be02269dc87810e8e01c62a2840a80bf3b5c74488171cbd007e014801104b200c4026805f003e3bfc08885810185007e19b801f2771017e007801105de188419b84bd27721dec8af877922a60964197833b00620c6c0028e9d1d12397c05e81691a6214dc22883f905f205e49c8804709f234a201aced71dbe1b8c7444029a7721dec8af804e80230c4c01882e105be001489e85cf0efe212c0088029006a003c00280451c9237246ff93a11c8900d6014801105c200c416f8005227a173c01a8dc71b5a390c72587331c7a02940e8403585be0b840188005227a173c3bf884b002200a41ca800f000a36c46ce8da1274236aa014c01105c200c416f8005227a173c3bc879f065a0d9c19b800f097a00d46e38dfd1c9236b4725947709ae00a42168e36806b0cdc25e801105c200c416f8005227a173c3bc879f0f060cb41b38259001e089401180451bd236bc6e48dff0ac251dca3e860505ee00a42168e390762147430c87730226042c2c58589069900a655e8539139d007e3bc915300690046170803105be001489e85cf0f021d4c00780110052007c89a90791ebe52e489d401f80520044170803105be001489e85cf0ef6457c3c0873f0ef2454c12c8337003e409403688172271007e00f84af006a4072014c01105c200c416f8005227a173c3bd915f0f021d1c196804f0052102c76a8e5d1dba123c3354029801e102c74d401180520044170803105be001489e85cf0f021cfc3bc879f22a60cb402f8f5f1db644ec088841528fa147482b833f242a449202fc05f022207fc622405f84b20cdc01880351d11004619b82e100620b7c1b382590636004455e89cf042a0e6c3e38815028212f4002913d0b9e1dec8af877922a645c452e804f15be006c7658e871dba122439387e7180d004601484bd00be0b8401882df000a44f42e787810e8e0cb41b3831b072a135c088841509624b7c0088119012a024c0948071085a449a038c77f10961de43cf860514fe513c0af80f9069a053c304405f80520b8401882df000a44f42e7877b22be1df43ed87790f3e0cb41b38259000a44f40278e871cba3b74636805b28ee51f409682f9085a3b3c1d891cb231215f438486af089a028c05087ba809f17bc8dc851319d500a619b82e100620b7c002913d0b9e1de48a98259001e00a483c8feb006b06dc8a8402985c200c416f8005227a173c3bd915f0f021cfc3bc9171065a0964014814114ba003c74d8d0b1d3100a6170803105be001489e85cf0ef6457c1968029085a003c1ca84d720e500a60078e9b03c639f200fceff0dc63d6a00dce5d14ba3d7a007c00f003e006c02780292bae02dc01a8259065e087427c8199031606b49cb894b0202148c37d8aea806b007c007801b0052575c05b800504be265c12881dd05720fb496c82f109f6184c2ab80f711962c72014c01f006a006e007801b05aa0cbc19b80b7005251e402f945b059e049437a958a80bf0cdc197833b06360ac402180e28053003c00d803104b20cdc05b827f05ae001416a913d0b9e1de48a9833b005201ec0238071010a05bc00380b300be12bc80140858aea2f22038c27f2472017c5e49141029e3d648a88dc480bf05bc8a88006805312f419b80c88037003c00f800504be017c16e86130aae00a427d8aa9043602dc09e816b132e094407b801b240e57c406e801922c649542cf401b89f2006a014c01f000a097c02f8557001e01c401482a3132e094414b824d0112184c00f855701ee001412f823d0562095490380850256167c92a842d00320acc27f4071803e017c002825f001e00a41288297049a155c16e807103361aec044c04728a901c606e801900864a72014c00f0051017e00f800504be003c178805100be01c446d80290546265c31e824f049a033c5f181d50172548427c84ef043a49940eb8521070e108a038c00f00be01c4178405f801e0c5400f401589fa05ba007c01f0aba007c169800504be0b6c16c836705620054344805f001e0e5c0ea817f13b647840ae823d027a272c4e382ff23cd017e002868904be00868f080ce802b0b4c002825f05b60b6400a808907520ddc1bf838105460084002801f04be057401385cb071e01ec1cb800f07da44f419682350f021cfc11e90f70e1a0a7c05891bd00be053c57b879915622bfc31f81be81130b4c002825f016e04f4044401585a6001412f815d047a005405d83a707520ddc1bf8381054601ec01381290b9603cc0588021237a087c98a80e710de1e6c074814680430b6c1698021011d03ce002825f159a2b3c27586ee8177005405b808980860014169825f047a0ac4042401585b2001400f83ed227a0b4c12f82db065a08d43bf87b1047a0d9c17982bf049a0c3409e802715ba0e641bf8327064a01ec39b808907f2005456f814f02da131c52e8dc6802b0afc161815d003e0ac41e484eb002a10b40d5857f01e627dc14687970f6a) (q (ReplayFast.packedGroup 6 0xa8c5539337162a3a4a014c77f0f621e0439f8ead1daa11ec46a81851d96034c194401b8322058a008c02907da000c000800f00221dd400383f902ba000c00280372a8e1de43cf917122da003c52e8e9b1d960174abd845b07c2144c28a8a6d1d26006c029c997004d006e1c78003000a097c11e80372a8e1dfc3df87810e7e1de43cf800f044a29740268e9b1d960ebc02e93d72af6060c0bb810d050e1e6c0fa813306861cc415b818f063a0dc2008c3ed006e551c3bc917102960d9c1728a5d1dba31b400883f91d960174abd815d0be2116c1f085130ac627dc226876b0386077c03d401185ca0fb452e8edd000657743f8851f02622b440238adb0c4e2b6421684e88003006c000829d006e000c00782330f021cfc008801b00aa000403f800d0a8a04643bd915f0efe1ec43eb87790f3e51ac04d8f3b212a41ac03c86670a22587c19582bd0e22116c0c48a4c8003000c008801b00aa00dc002800f05da097c119877f0f621e0439f87530aae014c85a8f5f226a146446a912f222a18442b780f72a66029458e865b11960cac1cc800080a7000c008801b00a601560658cb080a704640298111006e000c00782ed04661e0439f8011003601fc08c854500f2083c02c8057001a1dec8af87790f3e0b9c1b38055171e3a746398eaf093e14440c882bc80ab2e3c76b4053806e000c11987810e7e004400d807f0016273c08c85450ef6457c3a3877922ea0e5c7ad86672c3e102c954845b230a144c2078f4c8037004400d80290006014c00782ed05ce01540018053000a101c4e6405582320d9c4e78b8f0a9600dc11987810e7e01fc03c820f00b2015c005877f0f621de48ba804d0222312424f842d032610447674053819605f40ea40459196067200dc54b006e08cc3c087d710be00a479c8003072e152c008803704661e0439f877922ea3d6400d80cb14aa0ae4040800b02ba3d2c22d8d3c802300dc11987810fae1e8c008403586fe02ac05b4011806e000c00782ed04661e043a98011006a41ac79d909502fa20d40d8873f21fe4f348728d4516f61de43cf82e706ce022419893d51d8a043408a8059039a1dc487a86e7023d00d601a83ed0022000c01b82330f021cfc02290b51db605f4458404580060014007825f0022007c1f6854501123abc03083f90c3e0a8c0228b30806b0fb40088e5f01123d7a008c0350021007e001800f05da124c17340118022152c001800f006e08cc3bd915f0f021d4c3bc917514ba013c16090691e723b0c0be93d5236a20d4005815d08b606c469e80db086a43aa008c01100de000c002800f05da097c00882e706fe0ddc36282a307020fb42ab932d0c76006c34080b102fa007a008c003001e0bb4008867508aa0edc022404d806e08cc3bd915f000629740278eac808b000c00782ed0cea19ec002825f05ce4a7400b88d702d606bc35d819d09f2040a008c1870021007e1f6854b006e08cc3bc879f0006003c00f82f314ba3c1a00fc3ed0006015200dc03704661dec8af804f003500460018005001e0bb425e825f0c420b9c1b3813d153a2aec1688ad88007336419b8031000600140088e2b04b2403487f803716f604ba008c0110f7a24f2008c01105be001400f816f127a1de41718003001e37dc71686e51bde113c0028003003e004416f816f05c638b4643805303d9007e00f8035806e11f200fc01f000600dcaa3877b22be004417182df0a9600c40029625009a101c1dd804f01a2113c880903d0241007e00180372a8e1dec8af87810e8e152c027840b1d85004600f8011000a000c0118e288023004400280030406551c3c087d70a96217a008c0350006152c008817f004650ec12c900a8023000c01a82590046402c87c805b0006003c834812d04b2402c00880050406551c3bc879f0a960cdc05b827f079e145415e833f01aa0304098403580063ce400282032a8e1dec8af825903c63be2008c011003f0014001820308f900460088003000a38a400283951b4d004601a8003000a080caa387810fae007c0088747072a017c003403580060014101954704b21dec8af8ec303c63a02008c0111e71007e1708003000a008c00f8e29012e320200fc0050006080caa387810fae152c42f82e1003e0cdc12c80050006080caa387790f3e152c018800f1d86402c519906900b60cfc0968c4121d602dc90a827f02c1007e00280030406551c3c087d70a96217c79c4011800a080c8f783951cad000e007801100062e3c21d95cb05dd000e0088031000a000c0b7801f1c9236b42a5893d0efe212c01a82e300a2392c35b804d1c862ca471e80a51a0e121471b4035800a000c00f80311c9200440b78dad001e37f450e8df3246a0d6c0388e36803f001401880110006096401194c51bd2007c1718045009a5184722401f801e00140018031004637fc6d782591bd25314008875b0ef6457c3c087530a8a05bc1778dc9037204b49e08835003e14dc26280bd1c89007e002842d0c3238e2001c01104b200c40078037003e001c11987810ea61d1c00190791db6408402d808f226a00d47af82e3065a0f7a047c0311db6001c0268f5f00bf06e496f400384b2007c00880070006297402f4071885a2dca02fc03704661df43ed877f10961e0439f8ed51d0e016c1b98e5d05c63b748f588910902161476880a51d9d) (ReplayFast.packedGroup 6 0x2dc12c827f000a000c17182df00160cec023800d001f011c4e784f92281002e0008007063e05bca3a8fb50072122c0764003800202dc12c827f000600167b98fdd1fbe1f746ef4003800602dc13f8259000a000c005833b008e003629684f901090016000815305a60b840028db31b9a37446f28561091e2152002c00102a605fc0028ee122de01b2001c259000627340008047139e101c27c83bd054a0f2415c9141063e02a40414003822e057408c80472282003416982e100060004078400d80023dac000831f1f5e05bc99880b28017000400a8fae800700040018d9e800b00040a9817f0725000e0008e4f1cf6399c73b93ad1ce9000600080470b72000421f800a8003004400b80010006001412f8a210006002c007800d0b1a0b9a006c0110016036c01a80018006001412f80010076003c006861f054609349ee400d8022005c00980030022002c007800d2b960b9a006c0110006001412f800b01b60dfc09c800d035e05ac04c4017802e513400540178016000c00782e907d60bb2008c0050002004466c8e2b0a9633640008005046a1dec714915f0bde45fc675401380060014000803b16f608d466c877b1c52389c710915f071900460058003001e0044009802305cd004e009800b0862000c002825f002215bc1f680010076003402280208027000c005800f05d2076c1764011800a002c1f6801080170004001800f000a097c00580470aba106c3bc87810f3e1f5c009812b0b1e108402184b905da100c91293510f460bcc71240138006001412f80010076003c00b8005001615746438003000a15740238001007633640988e211c520ce423385b70aa638b2005c0050016106c3c087d700021e8c031400b8032014400580130006001412f856f000200ec8f080b7051e033c46d819d0906232a00cc00b0026000c00280010076003c1738019001a273c0ab8c9b094e47a413f80908033000c00782ed0aae0014005801305ce097c2b78073001a00641e5804723c213e408340198016000c002825f000200ec00780178c3e34041518271019d004e001800504be003c1fc861f1a020a8c1268003000a000401d84cf12a1002e002800b0026321c20d87810fae1e8c0028003000200ec7138e2109ce38a2009c00b000a005c00984052bb9005e001800f00260bb42ab800b0745004e002800b0023101407f8130801b000c002825f132e03aa005c00b0002001466c80628017002c006925f003d00360058003000a097c000803b001a0b9451284d32bae033a006c00b0aae000c002825f000200ec00782e7001a0f2c2698043019e035c21681e8801b000c002825f001e0b9c005929d0032005c2ab8131008e4c0c27583e9032e02dc1d4806f0a06004c41185688017000c002825f0002003c17482ed065a014411a87790f3e002caee92650a3e148c0068043099a02dc912837f005a32fc0ad81d9024e37d2006c001001e00146fe8da1072a37fa005c003001e0bb402882e900160f24021806700a9002e007800305da1fc429180c5026202dc275806f245610b4617803280030004023800b087e16e2005c003000a097c0008047001e002c09580110aa60034b09861f052a0e72008c001001604ac8f08003000a097c11e800f05d21a241b3813d0605002e000804707a6002a006c0010aba00dc119877b22be1e043a3873f0ef245c466c803728223b0c75f85451a15002e0018037000208cc3c087d70e8e1cfc023800f05da157475985b90972002c0b2935909d6217c00694111d2e3b1c68b8ec1118a2b642108b02801b5044751400b8002000c2ae803704661dec8af87810e8e1cfc66c941100510006026804f0022000401b8003001e001412f8b7b046e1de43bf877b22da1e7c3d8915f00ae016466c809b212a41ac87f8a55015a0614288800b001a4aa419482bd0a260bcc19f93510b7e09fc13481a080b3000c002825f00e62dec00781db05d24eec3db81c719b2068483583410119015e01b804d009e2dec11b877b22be1e0439f877922e2004466c90ff1a164392027c0010022013c02b925f0047008c066943480af000c00781db05d1013e1f68005251a000c00283ed0dc21a242028ad8809b0134008803716f608dc66c878100b23b12026c03704661e0439f8747009a013ca08800302ba0004172803704661dec8af877f0f621e04410873f0ef21e7c008800f1db63b5c74e8eaf1d7628242f985ed030a295405a851101020ca40068057022a0af4265834506862f9a027c04d0006001412f80110dc21a240ae80fb00420562026c03704661dec8af87810e8e1cfc3bc917100020144008804f14b20132027c03704661dec8af87810e8e1cfc3bc91710022013c1fc804da8220132027c04f006e08cc3c080598e8e1cfca08404f801e000c1748001006e001412f82330ef6457c02880111dbe3b6c75785411d9a187c14a807c809b3b6c7668a091a15008e1048134802300042c6801114ba008a014cec71d463b0c2a08ebe8047336401b95470ef6457c0278ec28023000400880230052003c00182e900a22e3c0ae80372a8e1e0439f877922ea152c52e804d1daa061452a80810016116c69e92551d9d00a601180110052000202ac0b7032e0dfc10c402985ca076c52e80030d12001412f80372a8e1de48b680291dba013413f824d132e))) (q (ReplayFast.packedGroup 5 0xd4003c12902ba172c0238177000e046c55c80e703ca21ba003c00302ee04a40378047000e13ac017815d0b96039c43781e5155d001e0948007001b02fc091400782ba172c1c780e710de1e6c00d81f503262aca000c009000100160028003008e12e42d0815d06421c248f9837f00f604a4607806f27b6081c556400582ba00d4001800504be08f40a691f306fe01ec60780f5000204a40ae85cb01ce21bc3cd89cd155a05dc074400180020572002c00323e6096c1bf800300de011c03440038006057400681b7000a00940958034800b001c0088007001a06dc02981af08c2001417d84d3080e18dc0228037001e007c2169264801b0034003801302ba097c11e813d1576273454e8ad9042a2794956931c802700340038011819e097a006c007036e09c40ae8053007200cc12f802b047a2aec07a89cd153a01ac5694007806200740038607036e096c0188027001a001c00880ef003a022c0ad84f9048100464f4802d008e0074004808b010e00fc1738015090e0874277836b22b600849c540078062009c006801d0012022c043825b036e196c3449207119a0a0401191fd007a0b741af80110052121c5bd800700321bb4009403d85ce00541628143090e516c27c80d88063096c03b815d157603d44e6821500622cc456c88930f8e1d64a508ad325fa2a74a90823e8063273455d821502ba1c440a48077036e00e41388ad315a213048a193dd066a012402040038062000a00ac0150166001c00983070031009e004812a80230044013403981be009a012c043004d00060008024806f000404f403580020392019c63d004d00b6a85802680574c140134029940e009a011c0fd004d00860008458803f000449f401980023daa00bc0011bb900560008fae8027000418f400d8006001400680b704b6022c00488db0022021c46681a500020b945d988cd016e0edc13880650c922b7c22c95e509de0e14677837c8023002446d810922a90036002825b016e000c00680010116002400e801105b20b940aa85590c0e2b9c03a820b007a10742204011808e022c00e803f05b6181ca85807504da0e1427c8624801b001400180b7028a4c0c045825b003a004401f82d9005613e40064011808e0b6c2ab81d3070a06541368074801b051400e825b00920024a1a804b00ea03fc0ca4005800a134c000800500061a245d982e50c6224fc08c815d0272273c17a934c801700046f086631bc90016000800304be04f40ae860701c9000e19b800500160cec001400b8676002c12c8379000a03540984003865e000c25e831b018d002e002832f0006011c2e24005830e000e19b825d0002) (q (ReplayFast.packedGroup 1 0x303c0378047000a1334053800904be08f400080e10b1e157421f84b909d611d40058007015e0032005c03b001642a400b4001899a01ec0ae84bd0002) (ReplayFast.packedGroup 0 0x3066e000c8f0800323e60dfc03d84bd029a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36496 : (runProg 6 (evenMask 217) (s36496,get4 s36496 0) p36496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h38 h40 h76 h82 h84 h86 h88 h90 h104 h106 h110 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,Z7351,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5854,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2917 49),Z6817,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3882,Z7634,(R (R Z166 u20 20) u36 36)⟩,⟨Z1141,Z5181,Z1141,Z1141⟩,⟨Z2139,Z6106,Z2139,Z2139⟩,⟨Z3116,Z6922,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z343 79),Z4368,(R Z7767 u116 116),(R u79 Z343 79)⟩,⟨Z1364,(R (R Z5405 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6346,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7067,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z581,(R (R Z4798 u22 22) u86 86),Z581,Z581⟩,⟨(R u90 Z1539 90),(R Z5732 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2701 49),Z6669,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3495,(R Z7193 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3730,(R Z7395 u116 116),(R u65 Z25 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R Z5039 u76 76) u106 106),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1913,Z5982,Z1913,Z1913⟩,⟨Z2965,Z6839,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4086 u38 38) u76 76),(R Z7664 u116 116),(R u1 Z212 1)⟩,⟨Z1181,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1181,Z1181⟩,⟨Z2214,Z6163,Z2214,Z2214⟩,⟨(R u127 Z3162 127),Z6971,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4556 u36 36) u38 38),(R Z7809 u116 116),(R u88 Z393 88)⟩,⟨Z1404,Z5597,Z1404,Z1404⟩,⟨(R u113 Z2526 113),Z6494,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7117,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4870 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),(R Z5762 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2753,Z6718,Z2753,Z2753⟩,⟨Z3555,(R (R Z7235 u82 82) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,Z7451,(R u1 Z43 1)⟩,⟨Z935,(R (R Z5083 u22 22) u86 86),Z935,Z935⟩,⟨(R Z1973 u104 104),Z6023,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z3025 63),Z6873,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4168,Z7695,(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1264 90),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2246,(R Z6214 u82 82),Z2246,Z2246⟩,⟨(R u110 Z3209 110),Z6995,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u65 Z447 65),Z4632,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R Z5623 u38 38),Z1452,Z1452⟩,⟨(R u49 Z2543 49),(R Z6558 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩,⟨⟨(R Z695 u46 46),(R Z4915 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5793 u38 38),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2803 u86 86),Z6740,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3613,(R Z7255 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,Z7573,(R u1 Z104 1)⟩,⟨Z1023,(R (R Z5148 u36 36) u38 38),Z1023,Z1023⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6070,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3085,Z6900,Z3085,Z3085⟩⟩,⟨⟨Z300,(R (R (R Z4278 u22 22) u38 38) u86 86),(R Z7731 u116 116),Z300⟩,⟨(R u90 Z1327 90),(R (R (R Z5384 u22 22) u38 38) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u110 Z2327 110),Z6270,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3233 63),(R Z7037 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4745 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1496,Z5700,Z1496,Z1496⟩,⟨(R u49 Z2598 49),Z6595,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3446,(R Z7171 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u110 Z717 110),(R Z4980 u76 76),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1788 u36 36),(R Z5817 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2850 127),(R (R Z6761 u82 82) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3647,(R Z7286 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3707,Z7357,(R u1 Z7 1)⟩,⟨(R u79 Z754 79),(R (R Z5018 u36 36) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R Z5887 u82 82),Z1871,Z1871⟩,⟨(R u49 Z2930 49),Z6823,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3886,Z7642,(R u84 Z179 84)⟩,⟨(R Z1151 u24 24),(R (R (R Z5317 u22 22) u36 36) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2146,Z6126,Z2146,Z2146⟩,⟨(R Z3121 u116 116),Z6930,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z353,Z4448,Z7782,Z353⟩,⟨Z1377,(R (R Z5410 u22 22) u86 86),Z1377,Z1377⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6418,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R u63 Z3266 63),Z7077,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z588,(R Z4840 u38 38),Z588,Z588⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5741,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2717 49),Z6682,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3505,(R Z7201 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,Z7423,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5045 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1922,Z5994,Z1922,Z1922⟩,⟨(R Z2987 u26 26),(R Z6845 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4098 u76 76),(R Z7675 u116 116),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5351 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2223,(R Z6174 u82 82),Z2223,Z2223⟩,⟨(R u127 Z3166 127),Z6976,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4578 u36 36),Z7817,(R u1 Z408 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5601 u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),Z6514,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z7123,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z658 79),(R Z4875 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1647 88),(R (R Z5771 u36 36) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6722,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3561,(R Z7239 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R Z7465 u116 116),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),Z5099,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1984 40),Z6031,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z3049 127),(R Z6881 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z275,Z4188,(R Z7702 u116 116),Z275⟩,⟨(R u90 Z1271 90),(R (R Z5371 u22 22) u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2266 u36 36),(R Z6225 u82 82),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u110 Z3213 110),Z7001,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z455,(R Z4656 u106 106),Z455,Z455⟩,⟨Z1465,(R Z5636 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2547 49),Z6563,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,Z7146,Z3380,Z3380⟩⟩,⟨⟨(R u110 Z704 110),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1750,(R (R Z5799 u38 38) u106 106),Z1750,Z1750⟩,⟨(R u63 Z2814 63),Z6746,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3618,(R (R Z7262 u82 82) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R Z7594 u116 116),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),(R Z5155 u36 36),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2084,Z6082,Z2084,Z2084⟩,⟨Z3092,(R Z6905 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4286 u22 22) u86 86) u106 106),Z7742,(R u15 Z309 15)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R (R Z5389 u22 22) u38 38) u86 86),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2347 u111 111),Z6287,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3239 63),(R Z7045 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4758 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R Z5715 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2633 113),Z6610,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R Z7176 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4984 u76 76) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1798,Z5823,Z1798,Z1798⟩,⟨Z2860,Z6777,Z2860,Z2860⟩,⟨Z3663,Z7322,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,Z7362,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),Z5954,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),Z6828,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,Z4008,Z7647,Z194⟩,⟨(R u88 Z1158 88),(R (R Z5322 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,Z6138,Z2156,Z2156⟩,⟨(R u63 Z3127 63),Z6937,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4488 u106 106),(R Z7788 u116 116),(R u40 Z366 40)⟩,⟨Z1388,(R (R Z5417 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u49 Z2511 49),Z6442,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z7107,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4852 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5752,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2732 113),(R Z6702 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3521,(R Z7225 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7431 u116 116),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5075 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨(R u90 Z2995 90),(R Z6853 u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4125 u22 22) u86 86),Z7680,(R u65 Z233 65)⟩,⟨Z1235,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1235,Z1235⟩,⟨Z2230,(R Z6194 u82 82),Z2230,Z2230⟩,⟨Z3186,Z6981,Z3186,Z3186⟩⟩,⟨⟨(R u1 Z420 1),(R Z4597 u38 38),(R Z7841 u116 116),(R u1 Z420 1)⟩,⟨(R u90 Z1424 90),Z5606,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2534 113),Z6534,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7128,Z3325,Z3325⟩⟩,⟨⟨Z671,Z4893,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5777 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2782,Z6730,Z2782,Z2782⟩,⟨Z3585,(R (R Z7245 u82 82) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,Z7477,(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z5121,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6042,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3057 127),Z6885,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z286,(R (R Z4263 u22 22) u86 86),Z7718,Z286⟩,⟨Z1287,(R (R (R (R Z5375 u22 22) u36 36) u86 86) u106 106),Z1287,Z1287⟩,⟨Z2276,(R Z6231 u82 82),Z2276,Z2276⟩,⟨(R u110 Z3217 110),(R Z7024 u116 116),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R Z480 u26 26),Z4708,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1479,(R Z5656 u106 106),Z1479,Z1479⟩,⟨(R u49 Z2551 49),Z6571,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,Z7158,Z3417,Z3417⟩⟩,⟨⟨Z708,(R (R (R Z4944 u22 22) u76 76) u86 86),Z708,Z708⟩,⟨(R Z1759 u106 106),(R Z5804 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2829,(R Z6751 u82 82),Z2829,Z2829⟩,⟨Z3633,(R Z7270 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,Z7604,(R u65 Z129 65)⟩,⟨Z1065,(R Z5162 u38 38),Z1065,Z1065⟩,⟨Z2109,(R Z6091 u116 116),Z2109,Z2109⟩,⟨Z3096,(R Z6909 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4302 u22 22) u86 86),Z7754,(R u15 Z318 15)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5394 u22 22) u86 86),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u110 Z2382 110),Z6306,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3248 127),(R Z7051 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4789 u22 22) u36 36) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5719 u38 38),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2645 u116 116),Z6622,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3463,(R Z7180 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5002 u36 36) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1813,Z5831,Z1813,Z1813⟩,⟨(R u40 Z2873 40),Z6788,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3670,Z7333,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,Z7387,(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R (R Z5029 u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1901,(R Z5963 u82 82),Z1901,Z1901⟩,⟨(R u113 Z2955 113),Z6834,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7655,(R u1 Z201 1)⟩,⟨(R u88 Z1165 88),(R (R Z5340 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z6962,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4524,Z7796,(R u88 Z382 88)⟩,⟨Z1393,Z5506,Z1393,Z1393⟩,⟨(R u49 Z2521 49),(R Z6482 u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3294 127),Z7112,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4863 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,(R (R Z5756 u36 36) u38 38),Z1606,Z1606⟩,⟨(R u113 Z2743 113),Z6710,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,(R Z7229 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R Z7441 u116 116),(R u1 Z39 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5079 u22 22) u38 38) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u110 Z1967 110),Z6011,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u90 Z3009 90),Z6861,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z244,Z4140,Z7687,Z244⟩,⟨(R Z1257 u26 26),(R (R Z5362 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2240 u111 111),(R Z6202 u82 82),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3198 u46 46),(R Z6989 u116 116),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4612 u38 38),Z7848,(R u65 Z437 65)⟩,⟨(R u90 Z1433 90),(R Z5612 u36 36),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2538 113),Z6546,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,(R Z7134 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z688,(R Z4908 u76 76),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5786 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2793,Z6736,Z2793,Z2793⟩,⟨Z3595,(R Z7249 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3847,(R Z7487 u116 116),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5141 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2029 u111 111),Z6062,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3068,Z6895,Z3068,Z3068⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4271 u22 22) u86 86),(R Z7724 u116 116),(R Z296 u86 86)⟩,⟨(R u90 Z1320 90),(R (R (R Z5380 u22 22) u36 36) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2314,Z6250,Z2314,Z2314⟩,⟨(R u110 Z3222 110),Z7030,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4738 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1490,(R Z5678 u38 38),Z1490,Z1490⟩,⟨(R (R Z2593 u82 82) u116 116),Z6583,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3434,(R Z7164 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u110 Z713 110),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1763 u106 106),(R Z5810 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2841 127),(R Z6755 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3641,(R Z7281 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z146,Z3878,(R Z7630 u116 116),Z146⟩,⟨(R Z1072 u86 86),(R Z5172 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2133 u106 106),Z6098,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3107,(R Z6915 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4310 u22 22) u86 86),(R Z7760 u116 116),(R u79 Z334 79)⟩,⟨Z1356,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1356,Z1356⟩,⟨(R u112 (R u110 Z2389 110) 112),Z6326,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨(R u127 Z3253 127),Z7058,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z576,(R (R Z4793 u22 22) u86 86),Z576,Z576⟩,⟨(R u90 Z1532 90),(R Z5725 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6655,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3488,(R Z7187 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z743 79),(R Z5007 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1846,(R Z5846 u106 106),Z1846,Z1846⟩,⟨(R u88 Z2900 88),Z6810,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3692,Z7343,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,Z7352,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5855,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2920 49),Z6818,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3883,Z7638,(R (R Z167 u20 20) u36 36)⟩,⟨Z1142,(R (R Z5314 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2140,Z6110,Z2140,Z2140⟩,⟨(R Z3118 u116 116),Z6923,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4436 u38 38),Z7768,(R u79 Z344 79)⟩,⟨Z1366,(R (R Z5406 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6406,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z7070,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z582,Z4827,Z582,Z582⟩,⟨(R u90 Z1545 90),(R Z5736 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2705 49),Z6670,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3496,(R Z7196 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R Z7396 u116 116),(R u65 Z27 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z5040 u76 76) u106 106),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1918,Z5986,Z1918,Z1918⟩,⟨Z2968,Z6840,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4088 u38 38) u76 76),Z7665,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5346 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2215,Z6166,Z2215,Z2215⟩,⟨(R u127 Z3163 127),Z6972,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4564 u36 36) u106 106),Z7811,(R u88 Z396 88)⟩,⟨Z1413,(R Z5598 u36 36),Z1413,Z1413⟩,⟨(R u113 Z2527 113),Z6495,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7118,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4871 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),(R Z5763 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2774 u38 38),Z6719,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3557,(R Z7236 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,Z7452,(R u1 Z44 1)⟩,⟨Z937,(R (R Z5085 u22 22) u86 86),Z937,Z937⟩,⟨Z1977,Z6026,Z1977,Z1977⟩,⟨(R u63 Z3035 63),(R Z6875 u116 116),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4172,Z7696,(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1265 90),(R (R Z5367 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2252,(R Z6215 u82 82),Z2252,Z2252⟩,⟨Z3210,(R Z6998 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z449 65),Z4648,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1453,Z5627,Z1453,Z1453⟩,⟨(R u49 Z2544 49),(R Z6559 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3366,Z7140,Z3366,Z3366⟩⟩,⟨⟨(R Z696 u46 46),(R Z4919 u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5794 u38 38),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2804 u86 86),Z6742,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3614,(R Z7256 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,Z7577,(R u65 Z115 65)⟩,⟨Z1037,(R Z5149 u36 36),Z1037,Z1037⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6071,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨Z3086,(R Z6901 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4279 u22 22) u38 38) u86 86),(R Z7738 u116 116),(R u15 Z302 15)⟩,⟨(R u90 Z1330 90),(R (R (R Z5385 u22 22) u38 38) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u110 Z2328 110),Z6274,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3234 63),(R Z7041 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4749 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1497,(R (R Z5708 u36 36) u38 38),Z1497,Z1497⟩,⟨(R u49 Z2608 49),Z6598,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3451,Z7172,Z3451,Z3451⟩⟩,⟨⟨Z718,(R (R Z4981 u36 36) u76 76),Z718,Z718⟩,⟨(R Z1789 u36 36),(R Z5818 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2852 127),(R Z6762 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3649,(R (R Z7290 u82 82) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R Z7359 u116 116),(R u1 Z8 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R Z5019 u36 36) u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1892 u38 38),Z5891,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z6824,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z3911 u22 22) u86 86),Z7643,(R u84 Z183 84)⟩,⟨(R Z1153 u24 24),(R (R (R Z5318 u22 22) u38 38) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2150,Z6130,Z2150,Z2150⟩,⟨(R Z3122 u116 116),Z6931,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u40 Z357 40),Z4452,(R Z7784 u116 116),(R u40 Z357 40)⟩,⟨Z1381,(R (R Z5411 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6426,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3268 63),(R Z7079 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z590,Z4848,Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5742,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),Z6683,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,(R Z7216 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,Z7424,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5995,Z1923,Z1923⟩,⟨(R Z2989 u26 26),Z6846,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4100 u76 76),Z7676,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5352 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2224,(R Z6182 u82 82),Z2224,Z2224⟩,⟨Z3175,Z6977,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z411 1),(R Z4592 u38 38),(R Z7834 u116 116),(R u1 Z411 1)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5602,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2531 113),(R Z6522 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7125 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R Z4883 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1655,(R (R Z5772 u36 36) u106 106),Z1655,Z1655⟩,⟨(R (R Z2778 u22 22) u38 38),Z6726,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3572,(R Z7240 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,Z7466,(R u65 Z65 65)⟩,⟨Z943,Z5115,Z943,Z943⟩,⟨Z2015,(R Z6034 u82 82),Z2015,Z2015⟩,⟨(R u127 Z3050 127),(R Z6882 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z277,(R (R Z4254 u22 22) u86 86),Z7703,Z277⟩,⟨Z1273,(R (R Z5372 u22 22) u86 86),Z1273,Z1273⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z6226 u82 82),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3214,(R Z7006 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z459,(R Z4672 u106 106),Z459,Z459⟩,⟨Z1470,(R Z5637 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2548 49),Z6566,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,(R Z7149 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z705,(R (R (R Z4941 u22 22) u76 76) u86 86),Z705,Z705⟩,⟨Z1751,(R (R Z5800 u38 38) u106 106),Z1751,Z1751⟩,⟨(R u63 Z2815 63),Z6747,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3619,(R Z7263 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,Z7595,(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R Z5156 u36 36),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2104,Z6083,Z2104,Z2104⟩,⟨Z3093,(R Z6906 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7745 u116 116),(R u15 Z314 15)⟩,⟨(R u90 Z1337 90),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u112 (R u110 Z2376 110) 112),Z6290,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨(R u63 Z3241 63),(R Z7047 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4761 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,(R Z5716 u36 36),Z1504,Z1504⟩,⟨(R u113 Z2634 113),Z6611,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R Z7177 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),(R Z4986 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1799,Z5826,Z1799,Z1799⟩,⟨(R u40 Z2862 40),Z6781,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3665,Z7330,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,Z7365,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R (R Z5023 u38 38) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,Z5955,Z1897,Z1897⟩,⟨(R u113 Z2947 113),Z6829,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4016 u38 38),(R Z7649 u116 116),(R u1 Z195 1)⟩,⟨(R u88 Z1159 88),(R (R Z5324 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2157 u46 46),Z6139,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3128 63),(R Z6943 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u40 Z368 40),Z4492,Z7790,(R u40 Z368 40)⟩,⟨Z1389,(R Z5447 u106 106),Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z6446,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),Z7108,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4857,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5753 u36 36) u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2733 113),(R Z6703 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,(R Z7226 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,Z7432,(R u1 Z36 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5076 u22 22) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u110 Z1958 110),Z6007,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u90 Z2998 90),Z6855,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4126 u22 22) u86 86),Z7681,(R u65 Z237 65)⟩,⟨Z1247,(R (R Z5358 u22 22) u86 86),Z1247,Z1247⟩,⟨(R Z2236 u111 111),(R Z6195 u82 82),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3188,Z6982,Z3188,Z3188⟩⟩,⟨⟨(R u1 Z423 1),(R Z4600 u38 38),Z7842,(R u1 Z423 1)⟩,⟨Z1427,Z5607,Z1427,Z1427⟩,⟨(R u113 Z2535 113),Z6535,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z7129,Z3326,Z3326⟩⟩,⟨⟨Z677,Z4897,Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5780 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2787,(R Z6731 u82 82),Z2787,Z2787⟩,⟨Z3589,(R Z7246 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3842,Z7478,(R Z87 u82 82)⟩,⟨(R u84 Z951 84),Z5125,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6050,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3061 127),Z6889,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z288,(R (R Z4266 u22 22) u86 86),(R Z7720 u116 116),Z288⟩,⟨(R u90 Z1315 90),(R (R (R Z5376 u22 22) u36 36) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 Z2285 112),Z6234,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u110 Z3219 110),Z7026,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z483 u26 26),Z4728,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1480,(R (R Z5663 u36 36) u38 38),Z1480,Z1480⟩,⟨(R u113 Z2572 113),Z6578,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R Z7160 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u110 Z710 110),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1760 u106 106),(R Z5805 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 Z2834 127),(R Z6752 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3635,(R Z7271 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R Z7609 u116 116),(R u65 Z130 65)⟩,⟨Z1069,Z5166,Z1069,Z1069⟩,⟨Z2121,Z6093,Z2121,Z2121⟩,⟨Z3097,(R Z6911 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4306 u22 22) u86 86),(R Z7756 u116 116),(R u15 Z320 15)⟩,⟨Z1341,(R (R Z5395 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u110 Z2383 110),Z6310,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3249 127),(R Z7052 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z567,(R (R (R Z4790 u22 22) u38 38) u86 86),Z567,Z567⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5722 u38 38),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2668 u36 36),Z6623,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3464,(R Z7183 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5003 u38 38) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1814,Z5837,Z1814,Z1814⟩,⟨(R u40 Z2876 40),(R Z6790 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3689,Z7338,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R Z7389 u116 116),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R Z5030 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1906,Z5966,Z1906,Z1906⟩,⟨(R u113 Z2956 113),(R Z6836 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z7657 u116 116),(R u1 Z206 1)⟩,⟨Z1167,(R (R Z5341 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2191,Z6151,Z2191,Z2191⟩,⟨(R u127 Z3151 127),(R Z6968 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4527 u106 106),(R Z7805 u116 116),(R u88 Z385 88)⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨(R u49 Z2522 49),Z6487,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3295 127),Z7113,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z643,(R Z4867 u36 36),Z643,Z643⟩,⟨(R Z1627 u24 24),(R (R Z5758 u36 36) u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2744 113),Z6711,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R Z7230 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7442,(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5080 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u110 Z1968 110),(R Z6018 u116 116),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z3012 u106 106),Z6862,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z247,(R Z4156 u38 38),Z7691,Z247⟩,⟨(R Z1259 u26 26),(R (R (R Z5363 u22 22) u36 36) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2241 u111 111),(R Z6203 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3200 u46 46),Z6990,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4620 u38 38),(R Z7852 u116 116),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5615 u36 36),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2540 113),Z6547,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z7135,Z3352,Z3352⟩⟩,⟨⟨Z692,(R Z4910 u76 76),Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5789 u38 38) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2800,Z6737,Z2800,Z2800⟩,⟨Z3596,(R Z7251 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,Z7488,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5142,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u40 Z2040 40),Z6063,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3071,Z6896,Z3071,Z3071⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4272 u22 22) u86 86),Z7725,(R Z297 u86 86)⟩,⟨(R u90 Z1321 90),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2318 u46 46),Z6254,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3223 110),(R Z7034 u116 116),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4740 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1491,(R Z5679 u38 38),Z1491,Z1491⟩,⟨Z2594,(R Z6590 u116 116),Z2594,Z2594⟩,⟨Z3437,Z7165,Z3437,Z3437⟩⟩,⟨⟨Z714,(R (R (R Z4950 u22 22) u76 76) u86 86),Z714,Z714⟩,⟨Z1765,(R Z5814 u38 38),Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R Z6756 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,(R Z7282 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z152,Z3879,(R Z7631 u116 116),Z152⟩,⟨(R Z1074 u86 86),(R Z5176 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2134 u106 106),Z6099,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3109,(R Z6916 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4312 u22 22) u86 86),Z7761,(R u79 Z335 79)⟩,⟨Z1361,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1361,Z1361⟩,⟨(R u112 (R u110 Z2390 110) 112),Z6330,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨(R u127 Z3254 127),Z7062,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z577,(R (R Z4794 u22 22) u86 86),Z577,Z577⟩,⟨(R u90 Z1533 90),Z5726,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6662 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3489,(R Z7190 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z744 79),(R Z5009 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1848,(R Z5850 u106 106),Z1848,Z1848⟩,⟨(R (R Z2906 u104 104) u116 116),Z6812,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3694,Z7344,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,Z7353,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R (R Z5015 u36 36) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5856,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2921 49),Z6819,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3884,(R Z7640 u116 116),(R u84 Z173 84)⟩,⟨Z1148,(R (R Z5315 u22 22) u86 86),Z1148,Z1148⟩,⟨Z2144,Z6118,Z2144,Z2144⟩,⟨(R Z3119 u116 116),Z6927,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4440,Z7770,(R u79 Z346 79)⟩,⟨Z1370,(R (R Z5407 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6410,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7071,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z585,Z4836,Z585,Z585⟩,⟨(R Z1550 u86 86),(R Z5737 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2706 49),(R Z6678 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,(R (R Z7199 u82 82) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7397,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5041 u76 76) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1919,Z5990,Z1919,Z1919⟩,⟨Z2971,Z6842,Z2971,Z2971⟩⟩,⟨⟨Z218,(R Z4092 u76 76),Z7666,Z218⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5349 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2217,Z6167,Z2217,Z2217⟩,⟨(R u127 Z3164 127),Z6973,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4568 u36 36),(R Z7815 u116 116),(R Z401 u104 104)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5599 u38 38),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2528 113),Z6502,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7119,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z656 79),(R Z4873 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1643 88),(R (R Z5768 u36 36) u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2775 u22 22),Z6720,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3559,(R Z7237 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,Z7455,(R u1 Z45 1)⟩,⟨(R Z939 u20 20),(R (R Z5086 u22 22) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u40 Z1978 40),Z6027,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3037 63),Z6876,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4180,Z7699,(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1267 90),(R (R Z5368 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2258,(R (R Z6222 u82 82) u116 116),Z2258,Z2258⟩,⟨(R u110 Z3211 110),Z6999,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4652 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1454,Z5630,Z1454,Z1454⟩,⟨(R u49 Z2545 49),Z6561,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,Z7143,Z3375,Z3375⟩⟩,⟨⟨(R Z697 u46 46),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1736 u36 36),(R Z5795 u38 38),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2805 u86 86),Z6743,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3615,(R Z7257 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,Z7583,(R u65 Z116 65)⟩,⟨Z1038,(R (R Z5150 u36 36) u106 106),Z1038,Z1038⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),Z6078,(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3087,(R Z6902 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4280 u22 22) u38 38) u86 86),Z7739,(R u15 Z305 15)⟩,⟨(R u90 Z1333 90),(R (R (R Z5387 u22 22) u38 38) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 Z2329 110),(R Z6282 u116 116),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3235 63),(R Z7042 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4752 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R (R Z5710 u36 36) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6599,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z7173 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4982 u38 38) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1796,(R Z5821 u106 106),Z1796,Z1796⟩,⟨Z2855,(R Z6763 u82 82),Z2855,Z2855⟩,⟨Z3651,(R (R Z7291 u82 82) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3710,Z7360,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z5020 u36 36) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),Z5915,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),(R Z6826 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3980,Z7644,(R u84 Z186 84)⟩,⟨(R Z1154 u24 24),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2151,Z6131,Z2151,Z2151⟩,⟨(R Z3123 u116 116),Z6934,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u40 Z360 40),Z4468,Z7785,(R u40 Z360 40)⟩,⟨Z1382,(R (R Z5415 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u49 Z2509 49),Z6430,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z7081,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z618,(R Z4849 u36 36),Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5746,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2727 113),Z6686,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,(R Z7217 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7426,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5054 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 Z1955 110),Z5998,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2990 u26 26),Z6847,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4104 u76 76),Z7677,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5353 u22 22) u36 36) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2225,(R Z6186 u82 82),Z2225,Z2225⟩,⟨Z3177,(R Z6979 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4594 u38 38) u106 106),Z7836,(R u1 Z414 1)⟩,⟨(R u90 Z1421 90),Z5603,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2532 113),(R Z6523 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,Z7126,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z660 79),(R Z4887 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5773 u36 36) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6728 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3575,(R Z7242 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7467,(R u65 Z66 65)⟩,⟨(R u84 Z948 84),Z5116,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2016,(R Z6035 u82 82),Z2016,Z2016⟩,⟨(R u127 Z3051 127),Z6883,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z282,(R (R Z4255 u22 22) u86 86),Z7706,Z282⟩,⟨Z1274,(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),Z1274,Z1274⟩,⟨(R u112 Z2273 112),(R Z6227 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u110 Z3215 110),Z7007,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z463,Z4676,Z463,Z463⟩,⟨Z1471,Z5638,Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z6567,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,Z7150,Z3412,Z3412⟩⟩,⟨⟨(R u110 Z706 110),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1754,(R (R Z5801 u38 38) u106 106),Z1754,Z1754⟩,⟨(R u63 Z2821 63),(R Z6748 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3620,(R Z7264 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,Z7596,(R u65 Z127 65)⟩,⟨Z1063,(R Z5157 u38 38),Z1063,Z1063⟩,⟨Z2107,(R Z6089 u116 116),Z2107,Z2107⟩,⟨Z3094,(R Z6907 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4290 u22 22) u86 86),Z7746,(R u15 Z315 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5391 u22 22) u86 86),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u112 (R u110 Z2377 110) 112),Z6291,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R u63 Z3242 63),(R Z7048 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4786 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R Z5717 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R Z6618 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R Z7178 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),(R Z4988 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z5827,Z1808,Z1808⟩,⟨(R u40 Z2865 40),Z6782,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3666,Z7331,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7368,(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R (R Z5026 u38 38) u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1899,Z5958,Z1899,Z1899⟩,⟨(R u113 Z2952 113),Z6831,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4048,Z7650,(R u1 Z199 1)⟩,⟨(R u88 Z1161 88),(R (R Z5325 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2159 u46 46),Z6146,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3137 63),Z6959,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u40 Z371 40),Z4496,(R Z7794 u116 116),(R u40 Z371 40)⟩,⟨Z1390,(R Z5457 u106 106),Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6454,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z7109,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4858,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5754 u36 36) u38 38) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),(R Z6706 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R Z7227 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7434,(R u1 Z37 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5077 u22 22) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u110 Z1959 110),Z6009,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u90 Z3004 90),Z6858,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4127 u22 22) u86 86),(R Z7685 u116 116),(R u65 Z238 65)⟩,⟨Z1248,(R (R Z5360 u22 22) u86 86),Z1248,Z1248⟩,⟨(R Z2237 u111 111),(R Z6198 u82 82),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3192,Z6986,Z3192,Z3192⟩⟩,⟨⟨(R u1 Z426 1),(R Z4604 u38 38),(R Z7846 u116 116),(R u1 Z426 1)⟩,⟨(R u84 Z1429 84),(R (R Z5608 u36 36) u38 38),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2536 113),Z6538,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩,⟨⟨Z682,(R (R (R Z4905 u22 22) u76 76) u86 86),Z682,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5781 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2790,Z6732,Z2790,Z2790⟩,⟨Z3591,(R Z7247 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3843,(R Z7480 u116 116),Z88⟩,⟨(R u84 Z952 84),(R Z5131 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6054,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3062 127),Z6890,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4267 u22 22) u86 86),Z7721,(R Z294 u86 86)⟩,⟨(R u90 Z1317 90),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6242,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u110 Z3220 110),(R Z7028 u116 116),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4733 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1481,(R Z5674 u38 38),Z1481,Z1481⟩,⟨(R u113 Z2573 113),Z6579,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,Z7161,Z3420,Z3420⟩⟩,⟨⟨Z711,(R (R (R Z4946 u22 22) u76 76) u86 86),Z711,Z711⟩,⟨Z1761,(R Z5806 u38 38),Z1761,Z1761⟩,⟨(R u127 Z2837 127),(R Z6753 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3637,(R Z7278 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z7611,Z139⟩,⟨(R Z1070 u86 86),Z5167,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2130 u106 106),Z6094,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3100,(R Z6912 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4307 u22 22) u86 86),Z7757,(R u79 Z328 79)⟩,⟨Z1343,(R (R Z5396 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u110 Z2384 110),Z6314,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3250 127),Z7056,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z568,(R (R Z4791 u22 22) u86 86),Z568,Z568⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5723 u38 38),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2669 u20 20),Z6627,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3465,(R (R Z7185 u82 82) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z741 15),(R Z5004 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1815,(R Z5838 u106 106),Z1815,Z1815⟩,⟨(R Z2881 u24 24),Z6792,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3690,(R Z7340 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,Z7390,(R u65 Z23 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z5031 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1907,Z5970,Z1907,Z1907⟩,⟨(R u113 Z2958 113),Z6837,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4076 u76 76),Z7658,(R u1 Z207 1)⟩,⟨Z1168,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1168,Z1168⟩,⟨Z2211,(R Z6158 u116 116),Z2211,Z2211⟩,⟨(R u127 Z3152 127),Z6969,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z390,Z4544,Z7806,Z390⟩,⟨Z1400,(R Z5591 u106 106),Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z6490,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7115 u116 116),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4868 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),(R (R Z5759 u36 36) u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2745 113),Z6713,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R Z7232 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,Z7445,(R u1 Z41 1)⟩,⟨Z917,(R (R (R Z5081 u22 22) u86 86) u106 106),Z917,Z917⟩,⟨Z1969,(R Z6019 u116 116),Z1969,Z1969⟩,⟨Z3018,(R Z6871 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z268 u22 22),Z4160,Z7692,(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),(R (R (R Z5364 u22 22) u38 38) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2242,(R Z6210 u82 82),Z2242,Z2242⟩,⟨(R Z3201 u46 46),Z6991,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4624 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1438 84),(R Z5619 u38 38),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2541,Z6550,Z2541,Z2541⟩,⟨Z3353,Z7136,Z3353,Z3353⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4911 u36 36) u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1712,(R Z5790 u38 38),Z1712,Z1712⟩,⟨(R Z2801 u86 86),Z6738,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3598,(R Z7252 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3849,Z7567,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5146,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),Z6066,(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3073,(R Z6898 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R Z298 u86 86),(R (R (R Z4274 u22 22) u36 36) u86 86),Z7726,(R Z298 u86 86)⟩,⟨(R u90 Z1324 90),(R (R (R Z5382 u22 22) u38 38) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2319 u46 46),Z6258,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3225,(R Z7035 u116 116),Z3225,Z3225⟩⟩,⟨⟨Z512,(R (R Z4742 u38 38) u76 76),Z512,Z512⟩,⟨Z1494,(R Z5692 u106 106),Z1494,Z1494⟩,⟨(R u49 Z2595 49),(R Z6591 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3439,Z7166,Z3439,Z3439⟩⟩,⟨⟨(R u110 Z715 110),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1786 u36 36),(R Z5815 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6758 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3644,(R (R Z7284 u82 82) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3880,Z7632,(R (R Z164 u20 20) u36 36)⟩,⟨Z1075,(R Z5177 u106 106),Z1075,Z1075⟩,⟨Z2135,(R Z6102 u82 82),Z2135,Z2135⟩,⟨Z3110,Z6919,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z340 79),(R Z4336 u38 38),Z7762,(R u79 Z340 79)⟩,⟨Z1362,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1362,Z1362⟩,⟨(R u110 Z2394 110),(R Z6338 u116 116),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3256 127),Z7063,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z579,(R (R Z4796 u22 22) u86 86),Z579,Z579⟩,⟨Z1536,Z5727,Z1536,Z1536⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6663 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3491,(R Z7191 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z745 79),(R Z5010 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1853,(R Z5851 u106 106),Z1853,Z1853⟩,⟨Z2912,(R Z6815 u116 116),Z2912,Z2912⟩,⟨Z3696,Z7348,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3706,Z7356,(R u1 Z6 1)⟩,⟨(R u79 Z752 79),(R (R Z5016 u36 36) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5862,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2927 49),Z6821,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3885,Z7641,(R u84 Z177 84)⟩,⟨(R Z1150 u24 24),(R (R Z5316 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2145,Z6122,Z2145,Z2145⟩,⟨Z3120,(R Z6929 u116 116),Z3120,Z3120⟩⟩,⟨⟨Z349,(R Z4444 u106 106),Z7775,Z349⟩,⟨Z1375,(R (R Z5409 u22 22) u86 86),Z1375,Z1375⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6414,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨(R u63 Z3265 63),Z7072,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z586,Z4837,Z586,Z586⟩,⟨Z1553,Z5738,Z1553,Z1553⟩,⟨(R u49 Z2707 49),(R Z6679 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,(R Z7200 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z7422,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1920,Z5991,Z1920,Z1920⟩,⟨Z2977,Z6843,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4096 u76 76) u106 106),Z7673,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5350 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2218,(R Z6170 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3165 127),Z6974,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z406,(R Z4570 u36 36),(R Z7816 u116 116),Z406⟩,⟨(R (R Z1416 u20 20) u26 26),Z5600,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),Z6510,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z7120,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z657 79),(R Z4874 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1646 88),(R (R Z5769 u36 36) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6721,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3560,(R Z7238 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,Z7462,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R (R Z5087 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1980 40),Z6030,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z3045 127),Z6877,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4184,Z7700,(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1268 90),(R (R Z5370 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z6223 u82 82) u116 116),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3212,Z7000,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z452 65),(R Z4654 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,(R Z5633 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2546 49),Z6562,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,Z7144,Z3378,Z3378⟩⟩,⟨⟨Z702,(R (R (R Z4939 u22 22) u76 76) u86 86),Z702,Z702⟩,⟨(R Z1737 u38 38),(R (R Z5796 u38 38) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2806,(R Z6745 u116 116),Z2806,Z2806⟩,⟨Z3616,(R Z7259 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R Z7585 u116 116),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),(R Z5152 u36 36),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,Z6079,Z2083,Z2083⟩,⟨Z3091,(R Z6904 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4282 u22 22) u86 86),Z7740,(R u15 Z308 15)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R (R Z5388 u22 22) u38 38) u86 86),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u110 Z2330 110),Z6286,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3237 63),(R Z7043 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4757,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R Z5712 u36 36),Z1500,Z1500⟩,⟨(R u113 Z2632 113),Z6607,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3454,(R Z7175 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z727 15),(R Z4983 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1797,(R Z5822 u106 106),Z1797,Z1797⟩,⟨Z2859,Z6768,Z2859,Z2859⟩,⟨Z3661,(R Z7292 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3715,Z7361,(R u1 Z10 1)⟩,⟨(R u15 Z760 15),(R (R Z5021 u38 38) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),Z5935,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),Z6827,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z3986 u22 22) u86 86),Z7646,(R Z189 u76 76)⟩,⟨(R u88 Z1156 88),(R (R Z5321 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2152,Z6135,Z2152,Z2152⟩,⟨Z3124,Z6935,Z3124,Z3124⟩⟩,⟨⟨Z364,(R Z4480 u38 38),Z7786,Z364⟩,⟨Z1387,(R (R Z5416 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u49 Z2510 49),(R Z6438 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),Z7106,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4850 u38 38),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5750,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2731 113),Z6687,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3519,(R (R Z7224 u82 82) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7429,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5073 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1956,Z5999,Z1956,Z1956⟩,⟨Z2992,Z6850,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),(R Z4120 u76 76),(R Z7679 u116 116),(R u65 Z232 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5354 u22 22) u38 38) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2229,(R Z6190 u82 82),Z2229,Z2229⟩,⟨Z3182,Z6980,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4596 u38 38) u106 106),(R Z7840 u116 116),(R u1 Z415 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5605,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2533 113),Z6526,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z7127,Z3324,Z3324⟩⟩,⟨⟨Z669,(R Z4888 u106 106),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5774 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2781,Z6729,Z2781,Z2781⟩,⟨Z3578,(R Z7243 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R Z7476 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z949 84),(R Z5117 u36 36),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2022,Z6038,Z2022,Z2022⟩,⟨(R u127 Z3056 127),(R Z6884 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z284,(R (R Z4262 u22 22) u86 86),(R Z7709 u116 116),Z284⟩,⟨Z1280,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1280,Z1280⟩,⟨(R u112 Z2274 112),(R Z6230 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3216,(R Z7013 u116 116),Z3216,Z3216⟩⟩,⟨⟨Z472,Z4692,Z472,Z472⟩,⟨Z1478,Z5650,Z1478,Z1478⟩,⟨(R u49 Z2550 49),Z6570,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3415,Z7151,Z3415,Z3415⟩⟩,⟨⟨(R u110 Z707 110),(R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1757,(R Z5802 u38 38),Z1757,Z1757⟩,⟨(R u63 Z2826 63),(R Z6749 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,(R (R Z7269 u82 82) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,Z7603,(R u65 Z128 65)⟩,⟨Z1064,(R Z5159 u38 38),Z1064,Z1064⟩,⟨Z2108,(R Z6090 u116 116),Z2108,Z2108⟩,⟨Z3095,(R Z6908 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4294 u22 22) u86 86),Z7747,(R u15 Z317 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5392 u22 22) u86 86),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u112 (R u110 Z2378 110) 112),Z6298,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨(R u63 Z3247 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4788 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,(R (R Z5718 u38 38) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R Z6619 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,(R Z7179 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z733 15),(R Z4991 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1812,Z5830,Z1812,Z1812⟩,⟨(R u40 Z2871 40),Z6783,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3668,Z7332,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7369,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R (R Z5027 u38 38) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1900,(R Z5962 u82 82),Z1900,Z1900⟩,⟨(R u113 Z2953 113),Z6833,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4052 u76 76),Z7651,(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R (R Z5326 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2162 u46 46),Z6147,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u63 Z3138 63),Z6961,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4512,(R Z7795 u116 116),(R Z374 u24 24)⟩,⟨Z1392,Z5463,Z1392,Z1392⟩,⟨(R u49 Z2518 49),Z6474,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7110,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4859 u36 36) u38 38),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5755 u36 36) u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6707 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3538,(R Z7228 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7438,(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5078 u22 22) u36 36) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1960,Z6010,Z1960,Z1960⟩,⟨(R u90 Z3006 90),(R Z6860 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4132,(R Z7686 u116 116),(R u65 Z239 65)⟩,⟨(R Z1256 u26 26),(R (R Z5361 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2238 u111 111),(R Z6199 u82 82),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3195,Z6987,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z434 65),(R Z4610 u38 38),(R Z7847 u116 116),(R u65 Z434 65)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5611 u36 36),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2537 113),Z6539,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,Z7132,Z3328,Z3328⟩⟩,⟨⟨Z683,(R Z4906 u76 76),Z683,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5782 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2791,Z6733,Z2791,Z2791⟩,⟨Z3593,(R Z7248 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3845,(R Z7486 u116 116),(R u1 Z89 1)⟩,⟨Z969,(R Z5138 u36 36),Z969,Z969⟩,⟨(R (R Z2028 u104 104) u111 111),Z6058,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3063 127),Z6891,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z295,(R (R Z4270 u22 22) u86 86),Z7722,Z295⟩,⟨(R u90 Z1318 90),(R (R (R Z5379 u22 22) u36 36) u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2295,Z6246,Z2295,Z2295⟩,⟨Z3221,Z7029,Z3221,Z3221⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1482,(R Z5675 u38 38),Z1482,Z1482⟩,⟨(R u113 Z2575 113),Z6582,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,Z7162,Z3432,Z3432⟩⟩,⟨⟨(R u110 Z712 110),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1762 u106 106),(R Z5809 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2840 127),(R Z6754 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3639,(R (R Z7280 u82 82) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z7626,Z141⟩,⟨(R Z1071 u86 86),Z5170,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2131 u106 106),Z6095,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3101,(R (R Z6914 u82 82) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4308 u22 22) u86 86),Z7758,(R u79 Z331 79)⟩,⟨Z1355,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1355,Z1355⟩,⟨(R u112 (R u110 Z2388 110) 112),Z6318,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨(R u127 Z3252 127),Z7057,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z573,(R (R (R Z4792 u22 22) u86 86) u106 106),Z573,Z573⟩,⟨(R u90 Z1527 90),(R Z5724 u38 38),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6654,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3467,(R Z7186 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z742 79),(R Z5006 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R Z5842 u106 106),Z1817,Z1817⟩,⟨(R u88 Z2889 88),Z6808,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3691,Z7341,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,Z7391,(R u65 Z24 65)⟩,⟨(R u79 Z792 79),(R Z5034 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,Z5978,Z1911,Z1911⟩,⟨Z2961,Z6838,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4084 u36 36) u76 76),Z7662,(R u1 Z211 1)⟩,⟨Z1171,(R (R (R Z5343 u22 22) u38 38) u86 86),Z1171,Z1171⟩,⟨Z2212,(R Z6159 u116 116),Z2212,Z2212⟩,⟨(R u127 Z3154 127),Z6970,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4554 u36 36) u38 38),Z7807,(R u88 Z391 88)⟩,⟨Z1401,Z5596,Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6491,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7116,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4869 u38 38) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,(R (R Z5760 u36 36) u38 38),Z1629,Z1629⟩,⟨Z2750,(R Z6714 u82 82),Z2750,Z2750⟩,⟨Z3553,(R Z7233 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R Z7450 u116 116),(R u1 Z42 1)⟩,⟨Z934,(R (R Z5082 u22 22) u86 86),Z934,Z934⟩,⟨(R u110 Z1970 110),Z6022,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u63 Z3024 63),Z6872,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4164 u106 106),(R Z7694 u116 116),(R Z269 u38 38)⟩,⟨(R u90 Z1262 90),(R (R Z5365 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2245,(R Z6211 u82 82),Z2245,Z2245⟩,⟨Z3208,Z6992,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z446 65),Z4628,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z5622 u38 38),Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z6551,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z7137,Z3357,Z3357⟩⟩,⟨⟨(R Z694 u46 46),(R Z4913 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5791 u38 38),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2802 u86 86),Z6739,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3602,(R (R Z7254 u82 82) u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,Z7568,(R u1 Z102 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z5147,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),Z6067,(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3082,Z6899,Z3082,Z3082⟩⟩,⟨⟨(R Z299 u86 86),(R (R (R Z4276 u22 22) u36 36) u86 86),(R Z7730 u116 116),(R Z299 u86 86)⟩,⟨(R u90 Z1326 90),(R (R (R (R Z5383 u22 22) u38 38) u86 86) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u110 Z2326 110),Z6262,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3232 63),Z7036,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4744 u76 76) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1495,Z5693,Z1495,Z1495⟩,⟨(R u49 Z2597 49),Z6594,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3441,(R Z7170 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u110 Z716 110),(R Z4979 u76 76),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1787 u36 36),(R Z5816 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2849 127),(R Z6759 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3645,(R Z7285 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3881,Z7633,(R (R Z165 u20 20) u36 36)⟩,⟨Z1129,Z5178,Z1129,Z1129⟩,⟨Z2138,(R Z6103 u82 82),Z2138,Z2138⟩,⟨Z3113,Z6921,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z341 79),(R Z4344 u106 106),(R Z7766 u116 116),(R u79 Z341 79)⟩,⟨Z1363,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1363,Z1363⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6342,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨(R u127 Z3257 127),Z7066,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z580,(R (R Z4797 u22 22) u86 86),Z580,Z580⟩,⟨(R u90 Z1538 90),Z5730,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2700,Z6667,Z2700,Z2700⟩,⟨Z3493,(R Z7192 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),(R Z5011 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1859,(R Z5852 u106 106),Z1859,Z1859⟩,⟨(R u49 Z2914 49),Z6816,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3697,(R Z7350 u116 116),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36496 ok36496)
