import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 909830483788398648) (lf 57349)) (node (lf 10847144907794593103878) (lf 8321875984) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839151123) (lf 12080513088) (lf 5839151123) (lf 5839151123)) (node (lf 13577380161132323242088) (lf 972880879511109640) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1006739467) (lf 107212585173016) (lf 990895279899902012) (lf 1006739467)) (node (lf 65424633159703) (lf 963869286505037848) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509721) (lf 1008908579434659898) (lf 123709622509721) (lf 123709622509721)) (node (lf 68727329235005) (lf 7453331359479384997900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944596496403) (lf 119859855130714) (lf 120960372670546) (lf 15944596496403)) (node (lf 1630403) (lf 117659824472092) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 136354072592474) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 118757188632596) (lf 3490073) (lf 3490073))) (node (node (lf 14698111123) (lf 109959484866627) (lf 14698111123) (lf 14698111123)) (node (lf 50033081278475) (lf 102258876825646) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257831) (lf 13289119814) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 118755041148964) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 3473791) (lf 945864778902454328) (lf 1204359)) (node (lf 15772115115) (lf 102262098051088) (lf 15772115115) (lf 15772115115)) (node (lf 5570600981) (lf 963883582035247182) (lf 5570600981) (lf 5570600981)) (node (lf 1126035163082014898) (lf 108859436351496) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1155085) (lf 112155286855708) (lf 115461874925636) (lf 1155085)) (node (lf 171528109367320) (lf 918817891968090136) (lf 171528109367320) (lf 171528109367320)) (node (lf 67626206978123) (lf 136353266909248) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 8707773006888699510796) (lf 2023663) (lf 2023663))) (node (node (lf 1677910023) (lf 963877534855512118) (lf 972892976018292818) (lf 1677910023)) (node (lf 1026932878448541828) (lf 113254932676636) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214564909216) (lf 120959097602056) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309861) (lf 882796790993436708) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663780156267462668) (lf 136353804738646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8043708269824413548682) (lf 8322023470) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016101) (lf 15839256684) (lf 16712016101) (lf 16712016101)) (node (lf 3457359) (lf 108862791794726) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630618117) (lf 13087703056) (lf 120954064437304) (lf 4630618117)) (node (lf 1466419) (lf 136354072313872) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 136351656181814) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 120954064437256) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973575) (lf 4496818222) (lf 8707854102468317904964) (lf 1140973575)) (node (lf 7010609527555859234970) (lf 918817894384107544) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 1117004871196311624) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 1062926485658894348) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 102265521143866) (lf 1253401) (lf 1253401)) (node (lf 118211393151111) (lf 112157702848540) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 990896931314827284) (lf 1892547) (lf 1892547)) (node (lf 3440943) (lf 129749620293668) (lf 3440943) (lf 3440943))) (node (node (lf 1564823) (lf 16644595836) (lf 1564823) (lf 1564823)) (node (lf 12249052438445024641036) (lf 1008923970718318638) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846250187) (lf 765693303332175880) (lf 16846250187) (lf 16846250187)) (node (lf 3539291) (lf 8560172049193664806954) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208417415) (lf 10939662352) (lf 8117477222917199183932) (lf 11208417415)) (node (lf 8929061900174174208146) (lf 837753097467314200) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061472918) (lf 900822184887844922) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255332411) (lf 972854491231846412) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570207763) (lf 102266661527610) (lf 8707836089169320017990) (lf 5570207763)) (node (lf 516155) (lf 4295344156) (lf 516155) (lf 516155)) (node (lf 53332555702301) (lf 981896877275037772) (lf 53332555702301) (lf 53332555702301)) (node (lf 3244301) (lf 9932570644) (lf 3244301) (lf 3244301))) (node (node (lf 972865490711134356) (lf 16643522595) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 57730333745161) (lf 109963242962990) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 105015306780722) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 990900775847247908) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 12079824912) (lf 1335331) (lf 1335331)) (node (lf 1062970472097415308) (lf 963870387895713846) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676941) (lf 882796790993436680) (lf 15906676941) (lf 15906676941)) (node (lf 3309929) (lf 7453376416366379712562) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548869) (lf 3449251) (lf 990895278289027128) (lf 548869)) (node (lf 15503515783) (lf 112162266251280) (lf 15503515783) (lf 15503515783)) (node (lf 981902380672499858) (lf 927851486481334344) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200706664) (lf 891820483057057800) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 2885902347) (lf 12079882268) (lf 108864805060676) (lf 2885902347)) (node (lf 100617327796375) (lf 136351522684952) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 918844280247222336) (lf 136904298930377) (lf 136904298930377)) (node (lf 1056887) (lf 7453367388276404027404) (lf 1056887) (lf 1056887))) (node (node (lf 1677893637) (lf 16644472867) (lf 120960775323736) (lf 1677893637)) (node (lf 5167980613) (lf 16644472860) (lf 5167980613) (lf 5167980613)) (node (lf 1843297) (lf 12818571272) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 9933062164) (lf 3490077) (lf 3490077))) (node (node (lf 981886983751221386) (lf 136353133649996) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 99740291233316286277107722) (lf 1008908577555300398) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 990902981514461258) (lf 16577781927) (lf 16577781927)) (node (lf 3424585) (lf 127551134302244) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1335435) (lf 13087703075) (lf 945866977925742648) (lf 1335435)) (node (lf 1400973) (lf 112155286831120) (lf 1400973) (lf 1400973)) (node (lf 6241853461) (lf 119858847940698) (lf 6241853461) (lf 6241853461)) (node (lf 2023543) (lf 14764703752) (lf 2023543) (lf 2023543))) (node (node (lf 42332338626565) (lf 119857706909724) (lf 129755526299716) (lf 42332338626565)) (node (lf 67624059232299) (lf 83570400428056) (lf 67624059232299) (lf 67624059232299)) (node (lf 104575551798932480008470554) (lf 117656066375744) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105473) (lf 120955675049996) (lf 2105473) (lf 2105473))) (node (node (lf 3691175943) (lf 107214598438966) (lf 1044950570056351826) (lf 3691175943)) (node (lf 47833655336967) (lf 8322023452) (lf 47833655336967) (lf 47833655336967)) (node (lf 876647) (lf 860285394758287372) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 11408850980) (lf 3227943) (lf 3227943))) (node (node (lf 270351) (lf 119859854573658) (lf 270351) (lf 270351)) (node (lf 1679437) (lf 109958679560238) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1062968266563715135) (lf 1925227) (lf 1925227)) (node (lf 3391829) (lf 891803993469665318) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 107214866432016) (lf 7305793462074738245692) (lf 13221601413)) (node (lf 11289920813158002606098) (lf 83565970948120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038939215052822) (lf 8043681236124437119030) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185305) (lf 6272559594774731063308) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5301985295) (lf 117660831105070) (lf 1062957271984472132) (lf 5301985295)) (node (lf 9224227823600260169882) (lf 1117010365533306904) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321755) (lf 1117010368754532424) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 945837291111481364) (lf 3293443) (lf 3293443))) (node (node (lf 31337759285257) (lf 112161125400640) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466154191170060422) (lf 136353803845660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 778276) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 990895278289027108) (lf 3162419) (lf 3162419))) (node (node (lf 2214830105) (lf 837753097467133968) (lf 2214830105) (lf 2214830105)) (node (lf 112713566560397) (lf 136354072313902) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 972858889278226440) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 8560181056392919564330) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13745036271623) (lf 13087244304) (lf 118759872987196) (lf 13745036271623)) (node (lf 12617949362) (lf 927825091356901400) (lf 12617949362) (lf 12617949362)) (node (lf 5973401673) (lf 102262098100282) (lf 5973401673) (lf 5973401673)) (node (lf 16846250203) (lf 747674511742386188) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 109963242962979) (lf 8707908146763358076998) (lf 5570453523)) (node (lf 1564855) (lf 117653515911196) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 136353132970060) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 7969840197942238478356) (lf 3408145) (lf 3408145))) (node (node (lf 118757994471572) (lf 10939760704) (lf 118757994471572) (lf 118757994471572)) (node (lf 128106595147973) (lf 119858847760430) (lf 128106595147973) (lf 128106595147973)) (node (lf 129757943210180) (lf 1564728) (lf 129757943210180) (lf 129757943210180)) (node (lf 3375425) (lf 990902974870536228) (lf 3375425) (lf 3375425))) (node (node (lf 417827) (lf 112155286536208) (lf 417827) (lf 417827)) (node (lf 100949364644899552838074382) (lf 136351657132086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211047) (lf 882798990016725000) (lf 7584211047) (lf 7584211047)) (node (lf 3244397) (lf 7969903264829696196658) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 13153894456) (lf 548883)) (node (lf 1400875) (lf 16644472848) (lf 1400875) (lf 1400875)) (node (lf 6241853523) (lf 109963243290696) (lf 6241853523) (lf 6241853523)) (node (lf 7852679219) (lf 972885277557686280) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 100066497314844) (lf 8707755023276515573828) (lf 10403029131)) (node (lf 1107989974220161174) (lf 7527091320773662916632) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117015867454570696) (lf 136352864206912) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 974959) (lf 8117450174931155845132) (lf 974959) (lf 974959))) (node (node (lf 810731505810817156) (lf 12080611395) (lf 127558113624156) (lf 810731505810817156)) (node (lf 125907840344261) (lf 136351656099868) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976450695200) (lf 105012755791880) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440927) (lf 945837293393559572) (lf 3440927) (lf 3440927))) (node (node (lf 33537050976269) (lf 1008919577168183374) (lf 33537050976269) (lf 33537050976269)) (node (lf 113813212455051) (lf 109955995140142) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129454227529) (lf 14497079384) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244363) (lf 11140530214) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 123156241842243) (lf 15570108472) (lf 7158066364012550996100)) (node (lf 1941645) (lf 918844280247222288) (lf 1941645) (lf 1941645)) (node (lf 7852499013) (lf 136354475704416) (lf 7852499013) (lf 7852499013)) (node (lf 7986667575) (lf 972892974139195400) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797112474236461066) (lf 16644595740) (lf 8560235113882099269700) (lf 9887797112474236461066)) (node (lf 94905178124558541550665754) (lf 7896107267041817853976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 16643915840) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969249) (lf 7969939272735994298380) (lf 8657969249) (lf 8657969249))) (node (node (lf 12282175639) (lf 900827140340645946) (lf 8707908156658962727000) (lf 12282175639)) (node (lf 98531217785703672605851654) (lf 1008916274136809500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 12818939916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 103358120001572) (lf 3162411) (lf 3162411))) (node (node (lf 86441664369572614215221262) (lf 123156241973344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625469003) (lf 981896874993221678) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255266859) (lf 76968229961736) (lf 8255266859) (lf 8255266859)) (node (lf 3424599) (lf 945847188998209574) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1006706695) (lf 112161125400592) (lf 7969876248729490063420) (lf 1006706695)) (node (lf 133602945179827) (lf 900803493189877784) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748119) (lf 8265060179407863906358) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708339416) (lf 7748299120674179547148) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 9346855575561) (lf 16643375139) (lf 118760544075846) (lf 9346855575561)) (node (lf 68723570860061) (lf 1117015863091527704) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869901) (lf 1008916275210747976) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 7231871355800711905300) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846089) (lf 117658683621440) (lf 48932092846089) (lf 48932092846089)) (node (lf 57729259987013) (lf 123152819290140) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 860285396771553322) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 13153894436) (lf 3424567) (lf 3424567))) (node (node (lf 2214797329) (lf 927825091356721168) (lf 2214797329) (lf 2214797329)) (node (lf 121509793800333) (lf 123153624596526) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722662989) (lf 3758391304) (lf 62129722662989) (lf 62129722662989)) (node (lf 3539297) (lf 118758665027626) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40133852209157) (lf 107212584779800) (lf 12617416764) (lf 40133852209157)) (node (lf 1499191) (lf 83570400280600) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 900822187572265018) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727732084845) (lf 97865930522636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 112162266964044) (lf 120959835799626) (lf 12013707411)) (node (lf 11806492703664705601568) (lf 16643375132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15034196186) (lf 1117015866715406414) (lf 15034196186) (lf 15034196186)) (node (lf 3522833) (lf 7748515297854340235284) (lf 3522833) (lf 3522833))) (node (node (lf 3959660571) (lf 1008916280780783688) (lf 3959660571) (lf 3959660571)) (node (lf 127556839325892) (lf 12080611374) (lf 127556839325892) (lf 127556839325892)) (node (lf 7047274567) (lf 12616982588) (lf 7047274567) (lf 7047274567)) (node (lf 3506497) (lf 15570108452) (lf 3506497) (lf 3506497))) (node (node (lf 160531180961796) (lf 12079972368) (lf 160531180961796) (lf 160531180961796)) (node (lf 131405532684431) (lf 102266661896250) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927727) (lf 11945787400) (lf 7449927727) (lf 7449927727)) (node (lf 3285391) (lf 120958225186866) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1044942872669356088) (lf 1204357)) (node (lf 10994736881380318601250) (lf 100063880069136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241804357) (lf 1008918478797406284) (lf 6241804357) (lf 6241804357)) (node (lf 16577880243) (lf 13288128520) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 13086752796) (lf 7969903274725300846660) (lf 11476885643)) (node (lf 1405158271937331224) (lf 7527109335172172431384) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9150593986187843141784) (lf 1008918473160097856) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2105583) (lf 108861046964236) (lf 2105583) (lf 2105583))) (node (node (lf 98966046916740) (lf 900827140072210486) (lf 15570206824) (lf 98966046916740)) (node (lf 1026932878649893058) (lf 102262098051100) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153045214564942040) (lf 107764957872136) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178789) (lf 8560280123490093989908) (lf 3178789) (lf 3178789))) (node (node (lf 85835946946058649289785356) (lf 113262784905294) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129207314800843) (lf 119852807749678) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621357445551800392) (lf 14967079004) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3490125) (lf 107763280150566) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 10938974224) (lf 115456506216504) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 112157702848528) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544200349672228290580) (lf 16644472956) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16712130743) (lf 1044953867785797640) (lf 16712130743) (lf 16712130743))) (node (node (lf 13758472325) (lf 107214597963822) (lf 8560262135479863541828) (lf 13758472325)) (node (lf 138001394393259) (lf 900803496679899160) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855819) (lf 7896125307828606435400) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249009888) (lf 972854493111320588) (lf 17249009888) (lf 17249009888))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 1062970466124005468) (lf 12282159239)) (node (lf 113812943986823) (lf 927853678659469340) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876163) (lf 882810540257738772) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 458788) (lf 3309867) (lf 3309867))) (node (node (lf 1564833) (lf 123158389555296) (lf 1564833) (lf 1564833)) (node (lf 51132458639373) (lf 112158508154926) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726091) (lf 972854491231649800) (lf 15906726091) (lf 15906726091)) (node (lf 3359067) (lf 11408965674) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617434119) (lf 119857706909712) (lf 882808888842813500) (lf 2617434119)) (node (lf 133603213598867) (lf 136349642620952) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 1117015865104793654) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 76969572335628) (lf 8389615731) (lf 8389615731))) (node (node (lf 1224996691971768328) (lf 10939760686) (lf 13288505414) (lf 1224996691971768328)) (node (lf 12685107381) (lf 136349643407384) (lf 12685107381) (lf 12685107381)) (node (lf 6510321741) (lf 109959485194312) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 7748398204264028389396) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252200188107210760) (lf 123156241842240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 57729259986953) (lf 8322416668) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 11409285162) (lf 7315693637) (lf 7315693637)) (node (lf 3309881) (lf 1044942872669356068) (lf 3309881) (lf 3309881))) (node (node (lf 6509830161) (lf 83570400100368) (lf 6509830161) (lf 6509830161)) (node (lf 990904631520952460) (lf 837769598329110582) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429788193594314408012) (lf 118753161674760) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309923) (lf 1044928579823796266) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740205143286557491204) (lf 927848735823216664) (lf 8117540273311982485564) (lf 9740205143286557491204)) (node (lf 65424767508503) (lf 98966247571480) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287234073) (lf 918836586081779770) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926889558077) (lf 972854491232010252) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12013756563) (lf 117659825102934) (lf 8707836091368343273546) (lf 12013756563)) (node (lf 581699) (lf 12080119836) (lf 581699) (lf 581699)) (node (lf 794719) (lf 1008923972597448790) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 108861583835156) (lf 3375385) (lf 3375385))) (node (node (lf 3959644171) (lf 136352864206883) (lf 3959644171) (lf 3959644171)) (node (lf 1663051) (lf 1008906378532012078) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 105015977869372) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 990907372917112868) (lf 3227973) (lf 3227973))) (node (node (lf 1315106069256880132) (lf 109955994992656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998018190) (lf 113261777895488) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 131407344877774) (lf 7785086984) (lf 131407344877774) (lf 131407344877774)) (node (lf 3457393) (lf 8117540267814424346674) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 12616958008) (lf 90117)) (node (lf 10847144912192639614982) (lf 102266661453840) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63227757748243) (lf 16644472896) (lf 63227757748243) (lf 63227757748243)) (node (lf 1657386792662171752) (lf 990895278289027080) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1812045835) (lf 136352529317912) (lf 8707908141265799938108) (lf 1812045835)) (node (lf 93696104730989123407855638) (lf 981883685014552600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 136351925010490) (lf 136903762043081) (lf 136903762043081)) (node (lf 68726792364093) (lf 103363488743436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677893651) (lf 123158390014048) (lf 127557442535506) (lf 1677893651)) (node (lf 1663171) (lf 119858847760412) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 136354475147360) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 120956211920916) (lf 3375389) (lf 3375389))) (node (node (lf 12550627467) (lf 109964250021960) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385855918146) (lf 900822184887795758) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911047) (lf 13288333382) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 1062970465587003428) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 3506559) (lf 1062958370958917688) (lf 1335431)) (node (lf 15771984011) (lf 136351924568080) (lf 15771984011) (lf 15771984011)) (node (lf 7852417045) (lf 113261778272334) (lf 7852417045) (lf 7852417045)) (node (lf 8389566579) (lf 13556596744) (lf 8389566579) (lf 8389566579))) (node (node (lf 15944059559947) (lf 113260637044764) (lf 118760409858116) (lf 15944059559947)) (node (lf 1531963) (lf 963853888912883736) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 113258019799104) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023615) (lf 909804098328018956) (lf 2023615) (lf 2023615))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 8560280157574954451026) (lf 3691192343)) (node (lf 1630279) (lf 123151745286172) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 129755190755336) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 11140382756) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736230924) (lf 117660831416406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8634004080183119200394) (lf 918844280247222318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241481) (lf 15838576735) (lf 15638241481) (lf 15638241481)) (node (lf 3490127) (lf 7748524314949199642662) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483200005) (lf 100066497314832) (lf 1062977062656868408) (lf 2483200005)) (node (lf 32439284424723) (lf 136354475016208) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426780905495) (lf 100063880151094) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 1062977062656868360) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 13086752814) (lf 990899677946413124) (lf 3154255887)) (node (lf 9224227824150620029098) (lf 1117004867975086104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 918844283468480584) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 81367618846740) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 109955995164736) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466157489772093634) (lf 136353132675100) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 1062954525352886292) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 7785087012) (lf 3457327) (lf 3457327))) (node (node (lf 1564815) (lf 83564762955792) (lf 1564815) (lf 1564815)) (node (lf 12249124504285601103884) (lf 117656066375726) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846250155) (lf 882786895388639240) (lf 16846250155) (lf 16846250155)) (node (lf 3318163) (lf 882798993238163498) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 13087146000) (lf 8707773033276978577468) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 83567179055128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 918836583665762362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 990868890009763852) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422740499) (lf 12080119843) (lf 972886378948526150) (lf 3422740499)) (node (lf 516151) (lf 109955994992668) (lf 516151) (lf 516151)) (node (lf 68725987057693) (lf 1008918474234003532) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293453) (lf 990873288056438804) (lf 3293453) (lf 3293453))) (node (node (lf 972865490711134356) (lf 16644333632) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12101460469257547055112) (lf 112162266251310) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906709733) (lf 105015977410616) (lf 15906709733) (lf 15906709733)) (node (lf 3277117) (lf 1062958370958917668) (lf 3277117) (lf 3277117))) (node (node (lf 303139) (lf 102258473926672) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 981884786405228598) (lf 1695823) (lf 1695823)) (node (lf 130307833233612) (lf 11140382728) (lf 130307833233612) (lf 130307833233612)) (node (lf 3342697) (lf 108863597101106) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 90119) (lf 3187075) (lf 1062952873400696888) (lf 90119)) (node (lf 1035927981061849222) (lf 119858847760400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089988771729391762) (lf 963880283500363848) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 909834881834975240) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 12080930844) (lf 7748524331441874059332) (lf 5033385995)) (node (lf 135801968418983) (lf 98966248063000) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622395033) (lf 963880277192015936) (lf 123709622395033) (lf 123709622395033)) (node (lf 1056879) (lf 107761535320076) (lf 1056879) (lf 1056879))) (node (node (lf 10182728842672787832836) (lf 16644472899) (lf 127557845188696) (lf 10182728842672787832836)) (node (lf 6778593349) (lf 12080611356) (lf 6778593349) (lf 6778593349)) (node (lf 12987084341976450695256) (lf 105013293342740) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522845) (lf 7969939277134040809492) (lf 3522845) (lf 3522845))) (node (node (lf 33537051025429) (lf 112161125793868) (lf 33537051025429) (lf 33537051025429)) (node (lf 99740291233317385788735498) (lf 102262098051118) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 14094426194) (lf 15503777959) (lf 15503777959)) (node (lf 3457353) (lf 129750157590564) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597579) (lf 10939293760) (lf 14093533240) (lf 1597579)) (node (lf 1941675) (lf 123151745286160) (lf 1941675) (lf 1941675)) (node (lf 7852466245) (lf 136354073051226) (lf 7852466245) (lf 7852466245)) (node (lf 7986896983) (lf 15570108424) (lf 7986896983) (lf 7986896983))) (node (node (lf 42333143965709) (lf 123156241842204) (lf 13154287684) (lf 42333143965709)) (node (lf 32439015923739) (lf 136349642915864) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 136354072313920) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067569) (lf 127552744914956) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838921751) (lf 100066497888310) (lf 1062964968565866578) (lf 5838921751)) (node (lf 56630687948871) (lf 918844280247222300) (lf 56630687948871) (lf 56630687948871)) (node (lf 942183) (lf 105012756152332) (lf 942183) (lf 942183)) (node (lf 3260711) (lf 909824986230177828) (lf 3260711) (lf 3260711))) (node (node (lf 221207) (lf 136354073174106) (lf 221207) (lf 221207)) (node (lf 51132458688581) (lf 136352864206894) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742795) (lf 127551134302271) (lf 7315742795) (lf 7315742795)) (node (lf 3424597) (lf 118758396592166) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 10939269136) (lf 7453367414664683094076) (lf 13221666949)) (node (lf 11289920815357025861650) (lf 98966247276568) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103367511432038389123694614) (lf 8265042165009354391606) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315186392) (lf 666609714423037964) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 13892706443) (lf 119859854393390) (lf 111063962566726) (lf 13892706443)) (node (lf 1548349) (lf 963853891463200792) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 963880279742267464) (lf 53332555817037) (lf 53332555817037)) (node (lf 3318163) (lf 972858889278357524) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 112155286855744) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466157489704943750) (lf 1008926169741606940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8929278100447367282850) (lf 12818743332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277107) (lf 1062952873400696868) (lf 3277107) (lf 3277107))) (node (node (lf 2214830097) (lf 83567178874896) (lf 2214830097) (lf 2214830097)) (node (lf 130306960629963) (lf 119855089664046) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930667) (lf 990873288056143880) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473761) (lf 891806192492920874) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40133852209159) (lf 107212584632344) (lf 120958896275516) (lf 40133852209159)) (node (lf 103366241173652) (lf 963853888912736280) (lf 103366241173652) (lf 103366241173652)) (node (lf 5973401625) (lf 136351924617274) (lf 5973401625) (lf 5973401625)) (node (lf 16846250171) (lf 765688906225369100) (lf 16846250171) (lf 16846250171))) (node (node (lf 82814444134824463330082835) (lf 109963242963011) (lf 1044943972986585158) (lf 82814444134824463330082835)) (node (lf 70922862567481) (lf 119852807602204) (lf 70922862567481) (lf 70922862567481)) (node (lf 68725718491165) (lf 112158508449868) (lf 68725718491165) (lf 68725718491165)) (node (lf 3440913) (lf 8117414150532183326740) (lf 3440913) (lf 3440913))) (node (node (lf 1269787) (lf 13087244352) (lf 1269787) (lf 1269787)) (node (lf 128107668906183) (lf 123157382692910) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 129755190755384) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 14093533220) (lf 3408193) (lf 3408193))) (node (node (lf 1368227) (lf 123151744991248) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 100067638738998) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 11408850952) (lf 7584211023) (lf 7584211023)) (node (lf 3260781) (lf 8560199075189475590194) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 945863679390810168) (lf 77978150488493595035746308)) (node (lf 32438747488267) (lf 12080611344) (lf 32438747488267) (lf 32438747488267)) (node (lf 5973368901) (lf 109963243389000) (lf 5973368901) (lf 5973368901)) (node (lf 7986896947) (lf 990899676335603720) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624254603) (lf 107214597963804) (lf 891820486144081988) (lf 13624254603)) (node (lf 1107989974220062870) (lf 1116992773347000344) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1008925627905540248) (lf 109959484866624) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 115457138689183988937637950) (lf 8560172032700990390284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 83572884127876) (lf 878304194132918326) (lf 129757136912476) (lf 83572884127876)) (node (lf 112713432342661) (lf 900822184887795740) (lf 112713432342661) (lf 112713432342661)) (node (lf 12987084341976450662432) (lf 105014769303560) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3473695) (lf 8117540251321749930004) (lf 3473695) (lf 3473695))) (node (node (lf 51129237020685) (lf 113260637323342) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314784459) (lf 112155286831150) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621357445551800420) (lf 14496292952) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293515) (lf 7231970444888118886438) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 83565232717840) (lf 15838576696) (lf 1089541)) (node (lf 129754989936780) (lf 109958679560208) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241689621) (lf 123157382922336) (lf 6241689621) (lf 6241689621)) (node (lf 16712130803) (lf 990907372917112840) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887797112474035109892) (lf 10939760668) (lf 8707809066472044118084) (lf 9887797112474035109892)) (node (lf 94905178124558541550600218) (lf 8265042148516679974936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 8322416704) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657969217) (lf 8117513225325939146764) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429659287) (lf 918836589504331834) (lf 1044953868591235160) (lf 14429659287)) (node (lf 98531217821732469624815622) (lf 109958679560220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 9396019212) (lf 1892581) (lf 1892581)) (node (lf 3195179) (lf 107756703383588) (lf 3195179) (lf 3195179))) (node (node (lf 1319067) (lf 123158389456992) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 1008918473160097838) (lf 51132458688525) (lf 51132458688525)) (node (lf 7181262891) (lf 76969572139016) (lf 7181262891) (lf 7181262891)) (node (lf 3473751) (lf 8707836071577133973542) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1543577607) (lf 113260637044752) (lf 8117450201319434911804) (lf 1543577607)) (node (lf 102816485367955) (lf 918817891967795224) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415303) (lf 1117004869988352054) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315186392) (lf 7969660049559096819724) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 18143082815497) (lf 16643547182) (lf 120959567364166) (lf 18143082815497)) (node (lf 68723839311901) (lf 1008889887736987672) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369947) (lf 1117015866312753224) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 7748380189865518874644) (lf 3211529) (lf 3211529))) (node (node (lf 84626873552489231146975240) (lf 117660831105088) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 40136939708425) (lf 136354475016220) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 105014769418282) (lf 7047258181) (lf 7047258181)) (node (lf 3178809) (lf 945863679390810148) (lf 3178809) (lf 3178809))) (node (node (lf 4362346521) (lf 963853888912556048) (lf 4362346521) (lf 4362346521)) (node (lf 130305886822541) (lf 16643915822) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 107756703219720) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162467) (lf 127554758180906) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40133852274697) (lf 900827138058944536) (lf 7969939299124273365052) (lf 40133852274697)) (node (lf 31339772796967) (lf 136349642768408) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 1117002671233499194) (lf 6510288969) (lf 6510288969)) (node (lf 68727732084797) (lf 846753699786588172) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14161191059) (lf 112162266251331) (lf 127556905664586) (lf 14161191059)) (node (lf 11806492703664705568800) (lf 8321875996) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123160135155916) (lf 1008919574550937678) (lf 123160135155916) (lf 123160135155916)) (node (lf 3391763) (lf 7969876226739257507860) (lf 3391763) (lf 3391763))) (node (node (lf 6107144219) (lf 109958679560227) (lf 6107144219) (lf 6107144219)) (node (lf 1044953874296258756) (lf 100059853537326) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047274535) (lf 12819333180) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 15838576676) (lf 3522881) (lf 3522881))) (node (node (lf 160535408844834) (lf 100059182383120) (lf 160535408844834) (lf 160535408844834)) (node (lf 1071978770998051014) (lf 102266661994554) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449731119) (lf 103358120001544) (lf 7449731119) (lf 7449731119)) (node (lf 3375473) (lf 127555295051826) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1062957271447273528) (lf 1335429)) (node (lf 10994736874783047434250) (lf 102258876825616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852499027) (lf 112162266546252) (lf 7852499027) (lf 7852499027)) (node (lf 16846315731) (lf 945864778902454280) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 109964249595932) (lf 8117477227315245695044) (lf 13624369291)) (node (lf 171528109367350) (lf 1116994972370288664) (lf 171528109367350) (lf 171528109367350)) (node (lf 1117015867454455960) (lf 112157702848576) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2105535) (lf 111060070252556) (lf 2105535) (lf 2105535))) (node (node (lf 98966248267908) (lf 918834390481076278) (lf 15838642284) (lf 98966248267908)) (node (lf 918844288368394372) (lf 136351924568092) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764448) (lf 111063492804616) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195173) (lf 990873289667346452) (lf 3195173) (lf 3195173))) (node (node (lf 85837127537679366701088780) (lf 981902379597906006) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129206509461643) (lf 123151745286190) (lf 129206509461643) (lf 129206509461643)) (node (lf 1621357445551784008) (lf 15570821224) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3359055) (lf 7748515307749944885286) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630585349) (lf 13086457872) (lf 1044953867785797688) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 136353132675088) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 7379535399074901999670) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1062968266563715080) (lf 16577880279) (lf 16577880279))) (node (node (lf 112159649513604) (lf 102265520603182) (lf 8707836088069808390212) (lf 112159649513604)) (node (lf 102816351084699) (lf 7896125281440327368728) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 8043699260418551283784) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 8707854071681992327180) (lf 3162371) (lf 3162371))) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 1062977063193772136) (lf 14429642887)) (node (lf 127008023060679) (lf 963882476215304220) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 909832138022010900) (lf 1876131) (lf 1876131)) (node (lf 3326251) (lf 115454224302116) (lf 3326251) (lf 3326251))) (node (node (lf 1269911) (lf 16644595824) (lf 1269911) (lf 1269911)) (node (lf 59928551661581) (lf 1008919572671741998) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1062926485121237000) (lf 15906726059) (lf 15906726059)) (node (lf 3391835) (lf 93466273447978) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 119859854393360) (lf 108864268189756) (lf 4765048839)) (node (lf 6863008549520194945170) (lf 83571205439512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 1008906380411404342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 882782497342259212) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 8322048046) (lf 8117513257211776352326) (lf 1204243)) (node (lf 12685099188) (lf 12079972380) (lf 12685099188) (lf 12685099188)) (node (lf 8389402717) (lf 136352864632904) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 7969759133148945661972) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507029) (lf 123158389325888) (lf 119307280507029) (lf 119307280507029)) (node (lf 57730333745221) (lf 16644014108) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 846774592856358962) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 1062957271447273508) (lf 3359035) (lf 3359035))) (node (node (lf 6510092321) (lf 136349642588176) (lf 6510092321) (lf 6510092321)) (node (lf 1062962225558880396) (lf 100067638247478) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429788191944845590604) (lf 120952453365768) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342691) (lf 846774590507515954) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740205143287027277830) (lf 963859940656201752) (lf 8560262131081817030716) (lf 9740205143287027277830)) (node (lf 30239992635415) (lf 900818891721736216) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210438467608) (lf 1117004870256787514) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 70926889492541) (lf 990868890009927692) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161240211) (lf 117660831875158) (lf 8707854105766852788298) (lf 14161240211)) (node (lf 614467) (lf 109963242962972) (lf 614467) (lf 614467)) (node (lf 778331) (lf 136353804157014) (lf 778331) (lf 778331)) (node (lf 3408153) (lf 8117459186528457113620) (lf 3408153) (lf 3408153))) (node (node (lf 6107127819) (lf 136352864206915) (lf 6107127819) (lf 6107127819)) (node (lf 50033081294923) (lf 100063074762798) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 13153894463) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 115456506216484) (lf 3293509) (lf 3293509))) (node (node (lf 1368103) (lf 123151745138704) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 117659824472128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 882808885621522440) (lf 62129856946281) (lf 62129856946281)) (node (lf 3482023) (lf 8707836078174203740210) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 945859281344233528) (lf 155653)) (node (lf 12282290311) (lf 12080119824) (lf 12282290311) (lf 12282290311)) (node (lf 133605361377491) (lf 12080611392) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200723052) (lf 1044938474622779400) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885787659) (lf 10939121692) (lf 1044938475428446268) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 1008905282778824728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441666201) (lf 102262903799866) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792889672658288700) (lf 8707709956493916209164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946329107) (lf 12080930928) (lf 129756465823826) (lf 1946329107)) (node (lf 1728707) (lf 123157382692892) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 136354475245664) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 127553281785876) (lf 3391773) (lf 3391773))) (node (node (lf 14698111115) (lf 963882481382768716) (lf 14698111115) (lf 14698111115)) (node (lf 99739700883462732043010058) (lf 918836583665713198) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 13557555274) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 120954064437284) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 3539327) (lf 108859436351544) (lf 1597575)) (node (lf 1053944578863022218) (lf 102262903357456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241853509) (lf 117659824783446) (lf 6241853509) (lf 6241853509)) (node (lf 8389566565) (lf 14093533192) (lf 8389566565) (lf 8389566565))) (node (node (lf 42332338626571) (lf 113262784528412) (lf 120959433146436) (lf 42332338626571)) (node (lf 33539064487979) (lf 981868287690801176) (lf 33539064487979) (lf 33539064487979)) (node (lf 50033349713947) (lf 1008923970718318656) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958079) (lf 115458116829196) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 1008913531129298998) (lf 8707854110164899299410) (lf 5838675991)) (node (lf 47834058006599) (lf 7516717084) (lf 47834058006599) (lf 47834058006599)) (node (lf 876645) (lf 12818743304) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 882798990016725028) (lf 3162407) (lf 3162407))) (node (node (lf 270363) (lf 1008926176385433690) (lf 270363) (lf 270363)) (node (lf 8634058123378647646346) (lf 927851479636181038) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712016073) (lf 1564788) (lf 16712016073) (lf 16712016073)) (node (lf 3539279) (lf 7969885243834116915238) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630814725) (lf 107214597963792) (lf 127551134302264) (lf 4630814725)) (node (lf 63225878437907) (lf 16643915792) (lf 63225878437907) (lf 63225878437907)) (node (lf 103366625961301253300994070) (lf 7527172402059630149686) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9150697582724241866934) (lf 127551134302216) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301739535) (lf 109964249595950) (lf 8707908145663846449220) (lf 5301739535)) (node (lf 9224227824150620029082) (lf 918817895189413912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 927851481917931592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 882786895388770324) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301641) (lf 109964249595968) (lf 31337759301641) (lf 31337759301641)) (node (lf 7896134315035445444742) (lf 112158508154908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925315) (lf 12818251812) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 12616957988) (lf 3506479) (lf 3506479))) (node (node (lf 8191210140627507527822) (lf 83565970915344) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 121509793849541) (lf 1008926169741606958) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772246187) (lf 9932275720) (lf 15772246187) (lf 15772246187)) (node (lf 3375457) (lf 108863060230186) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 16644595728) (lf 909830486607085628) (lf 13356032135)) (node (lf 103915996995733) (lf 900803493190025240) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 927843783054721082) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 76973598867468) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422773267) (lf 12080930880) (lf 8707854103567829532742) (lf 3422773267)) (node (lf 516143) (lf 112155286683676) (lf 516143) (lf 516143)) (node (lf 8389369933) (lf 1117015866581188684) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 7231970434992514236436) (lf 3326221) (lf 3326221))) (node (node (lf 118757524684948) (lf 16643547200) (lf 118757524684948) (lf 118757524684948)) (node (lf 12101532535098123517960) (lf 113261777895470) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638241477) (lf 103360468844600) (lf 15638241477) (lf 15638241477)) (node (lf 3326269) (lf 13556596772) (lf 3326269) (lf 3326269))) (node (node (lf 319523) (lf 4295196688) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 1008906384169500726) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 945847186716147720) (lf 1957999) (lf 1957999)) (node (lf 3178861) (lf 8117459203021131530290) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 103361878130744) (lf 155655)) (node (lf 1908903) (lf 123157382692880) (lf 1908903) (lf 1908903)) (node (lf 1089990970752647314) (lf 981894682009878600) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986913395) (lf 13153894408) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033517067) (lf 12080144412) (lf 7969885260326791331908) (lf 5033517067)) (node (lf 855784546461073558) (lf 819738699360550936) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930329) (lf 1008916274136809536) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007735) (lf 7748515293456293724172) (lf 1007735) (lf 1007735))) (node (node (lf 99516071190675) (lf 12080611363) (lf 129756868477016) (lf 99516071190675)) (node (lf 4899512325) (lf 100059853537308) (lf 4899512325) (lf 4899512325)) (node (lf 12986944728738600517664) (lf 12818571320) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359007) (lf 8117513229723985657876) (lf 3359007) (lf 3359007))) (node (node (lf 33537051025421) (lf 963883583041880142) (lf 33537051025421) (lf 33537051025421)) (node (lf 120410416455883) (lf 136351924568110) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 14093639762) (lf 1908841) (lf 1908841)) (node (lf 3162443) (lf 7231889380094826070054) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 109964249595939) (lf 14496235576) (lf 1335443)) (node (lf 1548429) (lf 16643522576) (lf 1548429) (lf 1548429)) (node (lf 5973254165) (lf 119858848039002) (lf 5973254165) (lf 5973254165)) (node (lf 7986896951) (lf 15838576648) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887580933094851559428) (lf 123158389325852) (lf 7969939303522319876164) (lf 9887580933094851559428)) (node (lf 67623924949035) (lf 83571205734424) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357895706) (lf 136354475016256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067553) (lf 129751768203276) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268893331) (lf 102265520652346) (lf 8560280160873489334360) (lf 10268893331)) (node (lf 98531217821735768226848834) (lf 927851479636181020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942187) (lf 882810539720867852) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 11945787428) (lf 3309863) (lf 3309863))) (node (node (lf 221199) (lf 119857707188314) (lf 221199) (lf 221199)) (node (lf 59928551710789) (lf 109959484866606) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 127551134302303) (lf 7315742763) (lf 7315742763)) (node (lf 3359063) (lf 129753513033766) (lf 3359063) (lf 3359063)))) (node (node (node (lf 107762072780933) (lf 13086752784) (lf 107764756545596) (lf 107762072780933)) (node (lf 102816619602099) (lf 837753097467166744) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 900819988549009462) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200477928) (lf 7231790286609372577804) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 13892706439) (lf 123158389325870) (lf 7748542346939895201862) (lf 13892706439)) (node (lf 35738222026781) (lf 981868289972715544) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 981894677446475848) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326211) (lf 990873288056274964) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846101) (lf 112163272884288) (lf 48932092846101) (lf 48932092846101)) (node (lf 1646665) (lf 136354072313884) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 846767995786592294) (lf 1876069) (lf 1876069)) (node (lf 3326259) (lf 891820483057057828) (lf 3326259) (lf 3326259))) (node (node (lf 4362346525) (lf 900803493189845008) (lf 4362346525) (lf 4362346525)) (node (lf 121509793849485) (lf 123152819290158) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722712141) (lf 1062930883167813640) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490145) (lf 111062083518506) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13745036271621) (lf 107214464548888) (lf 127555966140476) (lf 13745036271621)) (node (lf 12148162708) (lf 981868287690653720) (lf 12148162708) (lf 12148162708)) (node (lf 53332287348809) (lf 102262903406650) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846119099) (lf 93467883945996) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 109964250480712) (lf 115462277578826) (lf 10134659219)) (node (lf 11806208975238779568160) (lf 123151745138716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890977997) (lf 136353133068364) (lf 123709890977997) (lf 123709890977997)) (node (lf 3457297) (lf 846758101591228436) (lf 3457297) (lf 3457297))) (node (node (lf 1946378259) (lf 963880284506996808) (lf 1946378259) (lf 1946378259)) (node (lf 128107668906181) (lf 12080513070) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 12818743352) (lf 7449944167) (lf 7449944167)) (node (lf 3440961) (lf 14496235556) (lf 3440961) (lf 3440961))) (node (node (lf 1400995) (lf 16643227664) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 102266661503034) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 972870983906312200) (lf 7584210991) (lf 7584210991)) (node (lf 3309933) (lf 115460666966066) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 972885277557686328) (lf 1106053)) (node (lf 58827831894059) (lf 900819985864507408) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852466259) (lf 927853685504589900) (lf 7852466259) (lf 7852466259)) (node (lf 7718199347) (lf 1062957271447273480) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 102265520603164) (lf 111063828348996) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 837753097870065688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570648) (lf 963882476215304256) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2105595) (lf 8707745985290935238668) (lf 2105595) (lf 2105595))) (node (node (lf 98966248267922) (lf 100066497396790) (lf 14764900444) (lf 98966248267922)) (node (lf 125907571875973) (lf 918836583665713180) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345474265) (lf 105015306240008) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490079) (lf 8707836061681529323540) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569877) (lf 113262784806990) (lf 51131384569877) (lf 51131384569877)) (node (lf 120410282221707) (lf 113254932676654) (lf 120410282221707) (lf 120410282221707)) (node (lf 13282160193960349040712) (lf 14765514844) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342667) (lf 7305757421183091310630) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 83567380201488) (lf 950328) (lf 872488965)) (node (lf 25841409253391) (lf 136352864206864) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852498965) (lf 16644472944) (lf 7852498965) (lf 7852498965)) (node (lf 16712130791) (lf 115456506216456) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797112474236461060) (lf 12080930862) (lf 945863681672626244) (lf 9887797112474236461060)) (node (lf 94905178124557991190806554) (lf 900803495874592792) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138003542139083) (lf 16644014144) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657838145) (lf 945832895347048460) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282159251) (lf 963877535123947578) (lf 1062968267100749912) (lf 12282159251)) (node (lf 118211393167559) (lf 136352864206876) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925349) (lf 105013292859412) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 108856349229092) (lf 3244331) (lf 3244331))) (node (node (lf 1319063) (lf 136354475827296) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 112157702848558) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 882782497342062600) (lf 16040960235) (lf 16040960235)) (node (lf 3539287) (lf 1044926380800540710) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617319431) (lf 113262784528400) (lf 8560172059089269456956) (lf 2617319431)) (node (lf 133603213615283) (lf 981868287690506264) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441649815) (lf 918834387863830582) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200363224) (lf 8117234002149041668108) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 1224996691971784716) (lf 16644595758) (lf 127556637229126) (lf 1224996691971784716)) (node (lf 1423172670715281436) (lf 136349643309080) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6241869853) (lf 1008916276016054344) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 747678909788897300) (lf 3227913) (lf 3227913))) (node (node (lf 84628054144109948558278664) (lf 119857706909760) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 57730333745223) (lf 123153624596508) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 882810541734133802) (lf 7047258149) (lf 7047258149)) (node (lf 3211577) (lf 972885277557686308) (lf 3211577) (lf 3211577))) (node (node (lf 6509830169) (lf 981868287690473488) (lf 6509830169) (lf 6509830169)) (node (lf 130306960629901) (lf 8322416686) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788193594314408036) (lf 294920) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195235) (lf 129753781469226) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9739988966106397196292) (lf 918817891967852568) (lf 8117513251714218213436) (lf 9739988966106397196292)) (node (lf 31339772698647) (lf 83571205586968) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288921) (lf 900822188377571386) (lf 6510288921) (lf 6510288921)) (node (lf 68727732019293) (lf 909804095509299212) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013723795) (lf 113261778591822) (lf 129755928952906) (lf 12013723795)) (node (lf 1597507) (lf 100067638165532) (lf 1597507) (lf 1597507)) (node (lf 14832845004) (lf 136353267187790) (lf 14832845004) (lf 14832845004)) (node (lf 3277077) (lf 8117450179329202356244) (lf 3277077) (lf 3277077))) (node (node (lf 3959644179) (lf 109958679560259) (lf 3959644179) (lf 3959644179)) (node (lf 127557845983430) (lf 900819985864507438) (lf 127557845983430) (lf 127557845983430)) (node (lf 7986798663) (lf 12617244732) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 950308) (lf 3547567) (lf 3547567))) (node (node (lf 1315106069256880132) (lf 102258474074128) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 999912930287337614) (lf 109963242963008) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 458760) (lf 16040943823) (lf 16040943823)) (node (lf 3408241) (lf 129754318340146) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 107759924707384) (lf 1597573)) (node (lf 10994736881380117200906) (lf 900822184887795728) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241804309) (lf 136353133527116) (lf 6241804309) (lf 6241804309)) (node (lf 16846315699) (lf 972886377069330440) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 112155286593564) (lf 8707773037675025088580) (lf 13624500363)) (node (lf 1405158271937331224) (lf 837753101896597528) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1794139) (lf 136353132675136) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 7969903243938975268876) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 927848737836482614) (lf 8117540285406610391122) (lf 1237015)) (node (lf 8412634141899923931268) (lf 109955995140124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 1564680) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227941) (lf 801731996492808228) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736280084) (lf 1008923977362178134) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314768011) (lf 7516717102) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712016103) (lf 15570108511) (lf 16712016103) (lf 16712016103)) (node (lf 3408207) (lf 8707745999584586399782) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409392645) (lf 13086605328) (lf 1062968266563715128) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 136353266909200) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254343) (lf 1116994974383554614) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 118755041148936) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 107214866432046) (lf 972885279436898372) (lf 1171471)) (node (lf 138001260109995) (lf 8043699234030272217112) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675210) (lf 8265060189303468556360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 990868891620835340) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 102265521045562) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497927) (lf 981896874993221660) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 12819005460) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 118753161838628) (lf 3359023) (lf 3359023))) (node (node (lf 1269903) (lf 10939760752) (lf 1269903) (lf 1269903)) (node (lf 59929625468941) (lf 136353266909230) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943819) (lf 76973598670856) (lf 16040943819) (lf 16040943819)) (node (lf 3473755) (lf 7305793452179133595690) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208351879) (lf 123156241842192) (lf 8560181066288524214332) (lf 11208351879)) (node (lf 8929061901273753084066) (lf 98966247424024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191327264458147414166) (lf 136351656575030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 909804095509135372) (lf 8389615675) (lf 8389615675))) (node (node (lf 1543675923) (lf 100067639058486) (lf 8117540278809540624454) (lf 1543675923)) (node (lf 1564735) (lf 100059182383132) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 1117010369022967884) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 97866467393556) (lf 3178765) (lf 3178765))) (node (node (lf 119307817394325) (lf 10939662400) (lf 119307817394325) (lf 119307817394325)) (node (lf 48933166948361) (lf 102266661453870) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 882810542271004722) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 107759924707364) (lf 3391803) (lf 3391803))) (node (node (lf 15100813465) (lf 83571205406736) (lf 15100813465) (lf 15100813465)) (node (lf 1062970472097464460) (lf 900819993112412214) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429788193594314358860) (lf 129749620129800) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3178857) (lf 107764085456946) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9740205143287027277828) (lf 963877532842246168) (lf 972880881390387260) (lf 9740205143287027277828)) (node (lf 65424633258023) (lf 918833290231250968) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509769) (lf 918836586887086138) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329366109) (lf 1062926485121597452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 119858848358490) (lf 1062960570519355466) (lf 14161436819)) (node (lf 680003) (lf 112162266251292) (lf 680003) (lf 680003)) (node (lf 778327) (lf 1008926171620704346) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 111060607123476) (lf 3424537) (lf 3424537))) (node (node (lf 6107389979) (lf 136352865214536) (lf 6107389979) (lf 6107389979)) (node (lf 58829174317131) (lf 136351656099886) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577798375) (lf 13154902084) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 990910671452045348) (lf 3342661) (lf 3342661))) (node (node (lf 30239724199943) (lf 7516569616) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728595) (lf 119858847760448) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 891816085010481160) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506545) (lf 882808885621522488) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 972880879511109688) (lf 286725)) (node (lf 15503646887) (lf 109963242962960) (lf 15503646887) (lf 15503646887)) (node (lf 1089990970954113218) (lf 918844287226576968) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657395039200723048) (lf 1062952873400696840) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033271307) (lf 13086605340) (lf 7453376426261984362564) (lf 5033271307)) (node (lf 93696104730988573316399126) (lf 98966247964696) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043033) (lf 136351925108794) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852675792889672121417788) (lf 846753703544717324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946361877) (lf 13087703152) (lf 14093811794) (lf 1946361877)) (node (lf 1613893) (lf 12080513052) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 16644014192) (lf 1827023) (lf 1827023)) (node (lf 3473693) (lf 129752305074196) (lf 3473693) (lf 3473693))) (node (node (lf 14698373275) (lf 112161125695564) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 981886979388424238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 13556768842) (lf 16577781959) (lf 16577781959)) (node (lf 3408201) (lf 1062977062656868388) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1204363) (lf 13086515216) (lf 13556596792) (lf 1204363)) (node (lf 1548459) (lf 109955995140112) (lf 1548459) (lf 1548459)) (node (lf 7852499033) (lf 1008926175378800730) (lf 7852499033) (lf 7852499033)) (node (lf 1675407238955417700) (lf 14496235528) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 15944059559941) (lf 117660831105052) (lf 127556503011396) (lf 15944059559941)) (node (lf 33539064422427) (lf 1008889885857677336) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961290) (lf 136353803845696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445859000902036996286) (lf 118756651761676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3691175955) (lf 100066497790006) (lf 990907374527807570) (lf 3691175955)) (node (lf 56630687899719) (lf 16643522588) (lf 56630687899719) (lf 56630687899719)) (node (lf 942181) (lf 860268902083624972) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 909820588183601188) (lf 3211559) (lf 3211559))) (node (node (lf 270359) (lf 119857707090010) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 1008916274136809518) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425608) (lf 950367) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375445) (lf 8707755006783841157158) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 102265520603152) (lf 129750157590584) (lf 10000375941)) (node (lf 11289920815357227327522) (lf 16644014096) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 103367511432038939215151126) (lf 7896107283534492270646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 666609713080860684) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3154239499) (lf 113262784528430) (lf 1044942873474957380) (lf 3154239499)) (node (lf 9224227824150619963546) (lf 8265105198911463276568) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 8265105225299742343240) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 9932406804) (lf 3285391) (lf 3285391))) (node (node (lf 48929945346057) (lf 112155286831139) (lf 48929945346057) (lf 48929945346057)) (node (lf 8486430125394151096454) (lf 1008919572671741980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 1564708) (lf 1925283) (lf 1925283)) (node (lf 3522863) (lf 972880879511109668) (lf 3522863) (lf 3522863))) (node (node (lf 1318945) (lf 98966247243792) (lf 1318945) (lf 1318945)) (node (lf 130305886871749) (lf 119854284357678) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 945837291111350280) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408225) (lf 7748524317148222898218) (lf 3408225) (lf 3408225)))) (node (node (node (lf 891803995751956615) (lf 10939760656) (lf 115461338054716) (lf 891803995751956615)) (node (lf 103366241173652) (lf 918817891967942680) (lf 103366241173652) (lf 103366241173652)) (node (lf 6510288983) (lf 1008908577555349562) (lf 6510288983) (lf 6510288983)) (node (lf 16846315707) (lf 91268860657676) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 12080144448) (lf 990900777458040902) (lf 5570256915)) (node (lf 1564859) (lf 113254932529180) (lf 1564859) (lf 1564859)) (node (lf 6241755165) (lf 1008918475039309900) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 103364025614356) (lf 3375377) (lf 3375377))) (node (node (lf 118757994471574) (lf 16644595776) (lf 118757994471574) (lf 118757994471574)) (node (lf 119310502125765) (lf 117659824472110) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 111063492804664) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 972888576092618788) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 109955994845200) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 100067638640694) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211051) (lf 91267250044936) (lf 7584211051) (lf 7584211051)) (node (lf 3195245) (lf 111062620389426) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 155659) (lf 3375485) (lf 891820483057057848) (lf 155659)) (node (lf 1900710) (lf 12080513040) (lf 1900710) (lf 1900710)) (node (lf 8929206034056095482002) (lf 1008916279774150728) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 945863679390810120) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 13087703068) (lf 8117459212916736180292) (lf 9597722763)) (node (lf 1107989974220161190) (lf 7379517368183718068248) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903761928345) (lf 109958679560256) (lf 136903761928345) (lf 136903761928345)) (node (lf 1007727) (lf 7969876222341210996748) (lf 1007727) (lf 1007727))) (node (node (lf 99516071190661) (lf 12080930940) (lf 14496464984) (lf 99516071190661)) (node (lf 97926681079912863791333380) (lf 918834384642424860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106390194929471084095537184) (lf 107764958093380) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408159) (lf 8560235087493820203028) (lf 3408159) (lf 3408159))) (node (node (lf 33537319477261) (lf 981897981551394894) (lf 33537319477261) (lf 33537319477261)) (node (lf 129206509478091) (lf 102262903357486) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454243913) (lf 14496235583) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195211) (lf 7305676356389798494246) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 112161125400643) (lf 14764703800) (lf 1597587)) (node (lf 1941693) (lf 8322023440) (lf 1941693) (lf 1941693)) (node (lf 7852466197) (lf 123157382824032) (lf 7852466197) (lf 7852466197)) (node (lf 7986798679) (lf 950280) (lf 7986798679) (lf 7986798679))) (node (node (lf 9887797105876965343236) (lf 10939662364) (lf 8117513256112264724548) (lf 9887797105876965343236)) (node (lf 94902964506261946789871642) (lf 7527172385566955733016) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733439179) (lf 123153624596544) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 9396191244) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268893319) (lf 107214866481210) (lf 990910673062690904) (lf 10268893319)) (node (lf 98530627489893313900199942) (lf 981894675969933340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876611) (lf 9395757068) (lf 876611) (lf 876611)) (node (lf 3326247) (lf 990889780730806308) (lf 3326247) (lf 3326247))) (node (node (lf 188431) (lf 119859854671962) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 927853678659469358) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 666609712007053320) (lf 7449960491) (lf 7449960491)) (node (lf 3408215) (lf 11141021734) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 109964249595920) (lf 7748515319844572790844) (lf 1105927)) (node (lf 100617462112403) (lf 83567178907672) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415315) (lf 900819989354315830) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754200477912) (lf 81373255860236) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 113259295359110) (lf 13087146030) (lf 115462009143366) (lf 113259295359110)) (node (lf 68723839311931) (lf 1008889886931681304) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555816989) (lf 1117012567777820744) (lf 53332555816989) (lf 53332555816989)) (node (lf 3350935) (lf 81371645378580) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188937) (lf 113260637044800) (lf 31338296188937) (lf 31338296188937)) (node (lf 48933166964805) (lf 119855089664028) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 12819152934) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 909834881834975268) (lf 3359031) (lf 3359031))) (node (node (lf 6509830173) (lf 918817891967762448) (lf 6509830173) (lf 6509830173)) (node (lf 130306960629957) (lf 136354475016238) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930661) (lf 81371645247496) (lf 68727060930661) (lf 68727060930661)) (node (lf 3514795) (lf 115460130095146) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133315338245) (lf 89620398735384) (lf 129754989428796) (lf 40133315338245)) (node (lf 12617949332) (lf 1008889885857529880) (lf 12617949332) (lf 12617949332)) (node (lf 53332287348761) (lf 8265042167208377647162) (lf 53332287348761) (lf 53332287348761)) (node (lf 1130536563082215610) (lf 765688910251900940) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10403094675) (lf 112162266251299) (lf 118760812511306) (lf 10403094675)) (node (lf 96718788228421268288241696) (lf 7516569628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123160135155916) (lf 1008919573745631310) (lf 123160135155916) (lf 123160135155916)) (node (lf 3490065) (lf 107762072190996) (lf 3490065) (lf 3490065))) (node (node (lf 1946378251) (lf 981894683016511560) (lf 1946378251) (lf 1946378251)) (node (lf 118760746303684) (lf 16644472878) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986815079) (lf 909832140706365500) (lf 7986815079) (lf 7986815079)) (node (lf 3473729) (lf 14764703780) (lf 3473729) (lf 3473729))) (node (node (lf 1466531) (lf 8321728528) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 900822192135667770) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960527) (lf 882803388063301640) (lf 7449960527) (lf 7449960527)) (node (lf 3342701) (lf 118759201898546) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 990899676335603768) (lf 1138821)) (node (lf 10994520702000933650442) (lf 136351656099856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5973368853) (lf 963882482523619404) (lf 5973368853) (lf 5973368853)) (node (lf 16577880275) (lf 107759924707336) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 10939269148) (lf 7748542345840383574084) (lf 13624270987)) (node (lf 35737953558553) (lf 7379535382582227583000) (lf 35737953558553) (lf 35737953558553)) (node (lf 1117012018962432152) (lf 981896874993221696) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2105591) (lf 882782500563746828) (lf 2105591) (lf 2105591))) (node (node (lf 810731505810817156) (lf 107214598045750) (lf 129757942218856) (lf 810731505810817156)) (node (lf 125907840311429) (lf 1008908577555300380) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961569) (lf 12818251784) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522847) (lf 972858891157831700) (lf 3522847) (lf 3522847))) (node (node (lf 51131384569869) (lf 113260637421646) (lf 51131384569869) (lf 51131384569869)) (node (lf 129206375243915) (lf 117653516058670) (lf 129206375243915) (lf 129206375243915)) (node (lf 1621353597059760200) (lf 14764728412) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391821) (lf 7305793449980110340134) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 107212584452112) (lf 990907372917112888) (lf 1409359877)) (node (lf 61026049810471) (lf 109959484866576) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852302357) (lf 12080611440) (lf 7852302357) (lf 7852302357)) (node (lf 16712130775) (lf 990910671452045320) (lf 16712130775) (lf 16712130775))) (node (node (lf 13758472331) (lf 13087703086) (lf 8117540277710028996676) (lf 13758472331)) (node (lf 103916399648923) (lf 1117002668951797784) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 7600977402648716738632) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 8707836057283482812428) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429642899) (lf 981886984287633466) (lf 1044956067614490716) (lf 14429642899)) (node (lf 127007486189767) (lf 109959484866588) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990885) (lf 860290892853379092) (lf 1990885) (lf 1990885)) (node (lf 3260715) (lf 111055640920100) (lf 3260715) (lf 3260715))) (node (node (lf 1319055) (lf 123156242071648) (lf 1319055) (lf 1319055)) (node (lf 59929625468997) (lf 136353132675118) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846266603) (lf 9395339272) (lf 16846266603) (lf 16846266603)) (node (lf 3293529) (lf 846770192461004842) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4764803079) (lf 117660831105040) (lf 8707746011679214305340) (lf 4764803079)) (node (lf 133603213631667) (lf 1008889885857382424) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 1117012566569861174) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 666609718449569804) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784712) (lf 8321876003) (lf 129755660517446) (lf 1224996691971784712)) (node (lf 1423205656064114716) (lf 83571206127640) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725718605853) (lf 136352864534600) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260681) (lf 93468420816916) (lf 3260681) (lf 3260681))) (node (node (lf 84628054252200188107210772) (lf 119859854393408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 48933166964745) (lf 16643915804) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 12819185706) (lf 7852630117) (lf 7852630117)) (node (lf 3277113) (lf 990899676335603748) (lf 3277113) (lf 3277113))) (node (node (lf 4362346513) (lf 1008889885857349648) (lf 4362346513) (lf 4362346513)) (node (lf 1062970472097464516) (lf 16644014126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429734148749317144652) (lf 115454224138248) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3228003) (lf 11409457194) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9740205138888510980100) (lf 918817891968114712) (lf 945859283626115132) (lf 9740205138888510980100)) (node (lf 65424767508519) (lf 837768496938434584) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973286937) (lf 8265060181606887161914) (lf 5973286937) (lf 5973286937)) (node (lf 70926889558125) (lf 9395699724) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 113262785364046) (lf 13556940874) (lf 14161207443)) (node (lf 565315) (lf 102266661453852) (lf 565315) (lf 565315)) (node (lf 15034196172) (lf 1117015867252277334) (lf 15034196172) (lf 15034196172)) (node (lf 3293461) (lf 882786898610257940) (lf 3293461) (lf 3293461))) (node (node (lf 6107127827) (lf 109964249923656) (lf 6107127827) (lf 6107127827)) (node (lf 127557845983428) (lf 918834384642424878) (lf 127557845983428) (lf 127557845983428)) (node (lf 7986798631) (lf 945860937725395004) (lf 7986798631) (lf 7986798631)) (node (lf 3195205) (lf 972892974139195428) (lf 3195205) (lf 3195205))) (node (node (lf 1315106069256880132) (lf 4295344144) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998050958) (lf 112162266251328) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 115454224302088) (lf 16040911055) (lf 16040911055)) (node (lf 3441009) (lf 11946328114) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 13288128568) (lf 1138823)) (node (lf 12550758539) (lf 1008908577555300368) (lf 12550758539) (lf 12550758539)) (node (lf 7852417093) (lf 112162266644556) (lf 7852417093) (lf 7852417093)) (node (lf 16309182643) (lf 1062958370958917640) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 112161125400604) (lf 909834884653596740) (lf 7453250302387237781643)) (node (lf 171527639580696) (lf 900803493190172696) (lf 171527639580696) (lf 171527639580696)) (node (lf 51133398278219) (lf 112158508154944) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 8117477196528920117260) (lf 2056431) (lf 2056431))) (node (node (lf 1677910035) (lf 963870386754863158) (lf 8707836095766389784658) (lf 1677910035)) (node (lf 1026930679425286276) (lf 112155286831132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564941984) (lf 778248) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260709) (lf 846767993437601828) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663781805736280076) (lf 117660831318102) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8634058124478226456770) (lf 16643522606) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15638257865) (lf 15838576703) (lf 15638257865) (lf 15638257865)) (node (lf 3440975) (lf 882796794214907942) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483134469) (lf 12080930832) (lf 1062970465587003448) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 136353803845648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106488855) (lf 918834384642506806) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1062970465587003400) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973579) (lf 10939269166) (lf 8560280149878373056580) (lf 1140973579)) (node (lf 138001260109979) (lf 8265060162915189489688) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 918844282663174216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195139) (lf 1044912087149379596) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 136352529596474) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127008023109831) (lf 1008918473160097820) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 9932890132) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 120952453529636) (lf 3408175) (lf 3408175))) (node (node (lf 1237135) (lf 13087244400) (lf 1237135) (lf 1237135)) (node (lf 12249124504285601153092) (lf 113258019799086) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943787) (lf 81366276538376) (lf 16040943787) (lf 16040943787)) (node (lf 3490139) (lf 107763548586026) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355835527) (lf 123158389325840) (lf 111063291478076) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 819738698689396760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 136351656673334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255332443) (lf 9395535884) (lf 8255332443) (lf 8255332443))) (node (node (lf 3422724115) (lf 102266662314042) (lf 8560262136579375169606) (lf 3422724115)) (node (lf 532543) (lf 102258474074140) (lf 532543) (lf 532543)) (node (lf 68725987057741) (lf 8265123241897275113548) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195149) (lf 891794094777892884) (lf 3195149) (lf 3195149))) (node (node (lf 87971199107220) (lf 13087146048) (lf 87971199107220) (lf 87971199107220)) (node (lf 57729259970569) (lf 12080119854) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 12819251250) (lf 7852564517) (lf 7852564517)) (node (lf 3473723) (lf 13288128548) (lf 3473723) (lf 3473723))) (node (node (lf 15033704600) (lf 3087237136) (lf 15033704600) (lf 15033704600)) (node (lf 8707854107422429315212) (lf 918834391621926966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 7784923144) (lf 15906726093) (lf 15906726093)) (node (lf 3211625) (lf 8707746006181656166450) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1138699) (lf 1008913529116033048) (lf 8560280145480326545468) (lf 1138699)) (node (lf 65424633258007) (lf 927840489486008344) (lf 65424633258007) (lf 65424633258007)) (node (lf 136904298930391) (lf 1117012566838296634) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329366077) (lf 7231970430594467725324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220629) (lf 119858847760451) (lf 118761349382226) (lf 1220629)) (node (lf 1614019) (lf 113261777895452) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 136354072494170) (lf 778319) (lf 778319)) (node (lf 3473689) (lf 115458653700116) (lf 3473689) (lf 3473689))) (node (node (lf 12550627475) (lf 109959484866595) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 100063880069166) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257863) (lf 13154115652) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 1062968266563715108) (lf 3162439) (lf 3162439))) (node (node (lf 10846928735012479320070) (lf 16643375120) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107619411) (lf 123157382692928) (lf 6107619411) (lf 6107619411)) (node (lf 13577380161132323242088) (lf 12616957960) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539313) (lf 891816085010481208) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p31010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116a22ec50508b91476280851c898b140c26244c18a06130225fc503097d130e28184c28a37140428d45198a02146228fc5010a3d489e18092268e9714143a551af83de46ba8bec2e922f948be0ab922d8f921bf640486fc8e1f1c3c0d8475190121d4276aced11da916262c485810c9948ae0ee848b02cd48a60328372a44f01942c5834aa44b0ba431c81310521488e27c86b50a1d450e0c191429da73b4c20a842f08563bc2769ced30846107c7794ed39e1610dc856440b860a102a768ced11da610dc7cd4ed18846107c768522189ba482a90fc1cd059a48760b8819ca437108c85741a782e213f490a83ff0f721eec40d88130e061ebc0ce81a7088d48660e792178fa20674385c7750e15482e0ed920aa42b05f433183ff0955144e27c8512a4270ba4098828ca42313e40e784dd0a1d483e1d683bb1d45483677b90bd082e42d27d8cf1b21861084893440b8c3e102a76aced51f6210847cf440b81fa102a905c4f90d6a143c8db82f0a4130c0c2e2854aa2d701248b542c585ce0b12903c1b30376057a902c48b03ba147239dc7670e750c861e28320a40703cc20652018b121614353424983d209228c9c30501e6102a86fc30508151f862b880570b2e01e43f086d98f861b6285cc30106d615fc1a3473da3261cf275dc0c3047d3a862bb861304fa14c410182010fb50b1e17382c69d3f154c2cb421783ce021410b4e9183ce021410e4e899d1242e41ac908c9d130d7c1a990de9cf311bc2388cd29c9739e40a8814b1c9539e673c81491ca52fa65f48e891d220eb475d4e8997d23a241d58e949d130ec45f4cea11d3e0edc7444a8995122fa414b8c02a3ff1a7434a8652a3fb1aac34251fb8266117a8bac2fb0b6645d48fb51f987660ebc86051f783ce023410e477b8f861dea8fac1b30376059a37bc7c30ded384e7198e41083e384a8f9d1f1086a107471a51f19c66108c720466f8a7a14fc33747358a6a14dc33746ed83b21ac427c85ed05ca030c15187c50f96206c3fd870d0e7a206437687f923de08fc06a80d70c0a181c108857300aa021401a85ad0a9e087439c87350f86201c36487d70e52004c2988203024e18b40d8869302d6195c16351ef8bda0b94061823c8feb204440987f485df1abc17751ed89f21ac428851eb807207d28f4c5570cfe176a8f3c55b0b5a079c042919b043647968c28718a3c7023410d474990161d220b4c1692152157488d41698aae1564855416582ca06d40b451e181fa103a141c2e30505477e3698776a36b0b7c8da51dd80760c3a8edd0a307763a9a8ecc76923af206c39e51d589f214440cd91d38f8e1c164098704a3a304cc0b351cf8c0e47368c9879aa39716f42fc51c1a39242a48e09094a39347241d783ad1d59472687a83bb1d35471e2e083a3073e00a4332854aa38b06b406a51c382e612b28e0c3b5075a3a2a8dfce0d1c5a0eec6db51bda37a42a41dc8eaca37b0edc1de8e8aa3773aa488983bb214946e627c81db236a14448dbc7710f9b1f3c3e651b583b60bca8d9c66302fa0ac28d8c04b063946be30f80fd04bd4676298919d0bb507de2aa81f6a35b15e402d8332a35707d48d4c077234f1c6c369c80d0da519560f1871903ed194632a86970ca1469629291a38fd21c728d0c0470175467e33e83bd0bb546763f2880b0fa507ce0f181f2a337078c01f81f8a33316ac2eb518b8b5a175a3bcc30f0bb61de43f4c8070fd117362e685948d971dec36591818e4207d28bec643027a0a423c6c78d10161c628bcc5490a6e45ae1e883209003157c0fc474b8c8604f422f4731839e06c4287870d10361f1237ac7f10de91776059878d10161b7208dc0490639045608d80190229148628085208bb3191c32486a68a4b177429285d88e5f16ac1d885da863f0bfc1b6831e800f001c002872e8e4b03bc07681c4801300248b491790072462417f8033064200e42b38f728d7b165c8c587248013030c03780c522d2002401c8f7522fa08b48c08f450e621af43a5431b85fe0c6a3a5c8010fba153c33f85970a56189a004d17900723dc43a5856505fe00cc004916a8e5f184412446cf8262057a1fbc50707ed0806367872e8013002400380010af2080419891978e5a1e0e3e18782a32b1a4c30388192327206c3f9519190161e328c7c2ff06411dfe35e877ea31b1dfc8c5c80b0fb946261e98f72a30f08c47bf4f278b5a16ac793518590161cc28c1c7810f1d45de2d69176a303001c00185ad043545fe2b883308fbf165c360c6c10fbd1d2e1068f228d8f1b1c3a547818d821e028bec2291e5145ee17f831ea2f300ec01c8f50a2ef1f942ed5175870e45ce3c98738a2e3176c8b7c78d10161f928b6c6ab0c0d1c9e4068726a2d73d7c1b4831ea2d300e401a8e5ea2cf03c408c47938d961e4a8b2c80b0e49458e392880b0ea545864038734a2bf03cc08c40d981b245763e5915b8ff61bb28acc137027600c28abc139026a00c28aac12f025a00c28a9c0c301ad45463ad881b101d0bc616f82f0a29f0254112514d88ea119c564514b8262059a8a4c3bb2095451e0f580250a82082a8a2c431083240e270ec35106be0d6c70e41f583c607d28a1c69b0d2a087c163514180ba01840e2513d809244f2723d13f228200d401c8e46a28344fc6df803f1b5d44fe01b803d008636c289ec3c90641) (ReplayFast.packedGroup 6 0xdec961c5f307c94b0633382c5257f186435352bd8be608f295dc59725731b0438d52b78c221c5a3c9c7710f9a144a389c7930e254ad602080b2a567170c11252b18cd60b1a957c6bb0ca94ab606185ed237549ce169927296df2dbc06a52ab81860352954c4e30d5a1442953c2d325194a9632e82b2a5471abc950c2f10d0e200c3b5529f8f6211228e8c48123a12dbe0618b6ea53b01cc06b46df8166165c36086dea537076c92b5247a48e181294cc37907c94a5e024831aa52b1bf43755293835a4a023bec7230ef94a468ae8512a51f475c373527d837e057a61ac1dd0a39242e8ab8292921303241f3453198722c2460182db14222dbc61a82a3059617b406192610ed2475c11f823d0ede1fe43b886ef039a1abc16f890b121249f494186070eea172c2e78e910ae60154399918522c21c9c38c8531040607cc32c862d1a921f52946c1cd09c6495a945c66d09894a26318812b08914a1e0988290a4ab17ac92a5285818a0f9c1ac8606a507030c940c2f124b6035293fc5ed24fb49849258604a4f71a1c93cc70b102d48e60cf923901a949de0988292a42b485428851c5a38a067a93ac567063149ce35782f09857131c2768c2b02e6196c255819d08461a12938c5eb07c949be2c58348a4db05cc26b84ad8cb612b2225c415089549ae2ad91b324d3468c2ed52678722027a932c7fd0c0d498e0c3866d09851a2e19a83f48c13041c0ce46038c121a2c3015261839a497e35982f0a4bb035c92dc6ef0ee1496635a82f0a4af1ad417891b70a21495606283e4a4a708bc11683e0a4a3456c06b524f8ff2181a926c5eb064a0f9a925c7730ffd49260ee848b0a41491e91f85128e031c043b8524582e6196c921c3ff09554906288923f8f9a1ff291ec79b0dcd48ee2f9823ea473456c38352378cb612aa91ac1bf02cd4856343920d90061f1a8fcd23123c7457406b473b8e761c528eec3e107b60e3427851d5824a055a8e3c6c90e25036606c9230a38706c43ec51bb81aa18148dcc6f10ffd46ae1b48460a33f0cd4230517f818a035a8bac7f90c09454e07e861f04c13aee34285570d0d1bb617386ec834f13540d3473189f21cc23bcc2f70ef13a860f28ea08fc30d643f04825839e4752411c03923552086769920c903f155c8cf481d85be46e240dd1bd2375204e27d921490230ed48fc480d811a45d2190c3030641202e1728eba85df0b7c177480985ee4772403c5b323c5200627d91c28ff70be48bf47cf808620023e1c55f03e907de0f181f68f7f0c0c8e341f183c607c2179c2df05e508f6172823c8433079c10c421d83ce087210dc1e704350e2e17d838a8eeb075c8a9451189f21442196c2f906590cce17c8332850b0b8c142420383ca080a0ffc1e503fd08fe172823e84730b9411c438785f60e1a143c2e3050d08ee172823a849707a4125424783d2091a176c2df05d90c3e17b830e865f0be4197433185f20cc2254c4fb095112b627d84ac87cb13fc1f244a789f6129a386c7750e191dce3ba87728e8f1dd43a346f18eea1bc20d8c7cf03611c263e787088f331f3c3cc47a38f9e1e8a3b3c7cf0f7d1bbe3e786ee8e031f3c38040138ece004a3b2c7670ec91c8e3b387228dcb1d9c37246db8ece1b6a3a6c7670e991b263e186c88f6f1f0c3db46e38f861b8a3fcc7fb0ff11e863fd87a08f171fec3c547438ff61d0a3d5c8090f551ec640487b08f1320243c440eb902603aa401c81310211eee40987ba8f53204c3d4479790261e5a3aec8130eb91f5640d87d48d9b206c36647b990361ee23d6c81b0f591e6e40d879a8eb7206c3ad474f90361d3a3f8c7f110051d8e3f887628eaf1fc43ab4791900e1e42370c8070dc11d5640687548e2f202c38b46bb90161aea349c8210d25206641286928fb7207434947d990461a4a3ebc81f0d251f5640c86928a631f5c29847d38faa14c238bc7d30a611c563ed85308e271f6429841b18e2a06c2388c71303611c3638b81b08de71c440d846cd8e1a06c2075c6f301d5004e36680128d931b2400946c58d8a004a361c6c300251afe35f80128d771aec00941f983c6155c0fc52338096463a15ac2e105690abe17082ae85630b8415842b385c20aca255c4fb0955111e27e8446889713f4225444589fa1112224c4fd08910fa627f83e887cf13fc1f3438585f60e121c4c2fb07110e0e17d83828a1f13e4287450b89f2142a286c4f90a19488e0ed9222a40b1404902516b85fe45aa8fdc50523f548260f69208a4070c14901523183b247b28dac6b5236947de2d991f6a3c3187c8f051b38ab6466a8d8c2e1236546b617c91aca2f301248bc450785fe46c208dc2ff02350c7e2b2831e87f7141c1fd513d860644f218ec2ff063912f628184bc86330bfc18c43a786060e9a1d0c30307410e7e181839e87eb141c1fa43f38a0e0fca1fcc50707f10a3e174828e85270ba4149429585d20a52203c305080d0b2617382c885870b9c16142c185ce0b02105c1eb0415453e0f6914e84b707bc12d425f83de097a207c305081d1026182840886930c041a444638a0a118a230c50508c1117e282845e851b0ba4146429185d20a42131c1ef04c509760f7825c84c307bc130422583da08921a5c30106950d1e180834686870c041a1434586020d121d1c30307450e9618183a4881b0c14206445b8a0a)) (q (ReplayFast.packedGroup 6 0x1142b0822d1a52349c06f8d0f1a55344693986cd0ed1343e13981f50e3245943a482490a56080c02a8d109a17073460148e18ac201140fa41fd9ae64f3c0fe8d2904ce23825ecc3ad0b56176a470cd4f27b609cc69541fd9a8e4f3c6858d3904ce4f3c6ae80df0086343c6a781e505ce0b7417482291aaa0a944708b5d17da2f6411a827b03fa4cd438c86bb140602249eb4d0d84e60a7a685c2671abe353c17382e91a16343413993d89a1b08a46a94d0b8ac201146a782e705ba0ba415281f516ba2fb45ec8719046a09ec8c28d0d1a1608c45018d4303ae16b410e80892595343615282e705d22f646a78b5d04f609cc11a81fd17da0bdc0f282dd01be1aec0448d0d27ae280a9edc2e705d24f665ec8bdb059a2bd29ebc1d725954f5629f85370b4d4f4e02a814900e94f462e991baa7934f246a753cfa6ca4f366be93cb9b16107c6d253c983f6083a9e3c019004e02ea9e2c72303ed207e2d6881ea72f4e5c9a85399a346175a9c1c5d71b374e0c3f74d4fa732351c6cd855503ea1c6c3608d4f0ae234749c6c3590b2d353e9c68d4e8efb1df40fb53999a8e00e468e4d9ba732366a68ccd19007600d46964d199a32010468845958ae21652372c0b30dca1cba9e1c01522f54f0639c86e326a14efe0a8932ca70f1a0c9c34d8186a636029dec54304491cee2d9873b23ed4dfe13793b904d11f8e9bf87e2a77703a435d53b38a664eca9dcc2e705d24ede0788262a76b4cf439e880aa76714f42f14d4b886e352a9d8c69b0d4619329d3c045274e07d29d7c05700f14eb6021814926554eae00a8021022d4ea695c8592a74f1c6c3608e9ea74b021405753a3a7061c52365c6cb061d4e369c68d80a74300e438c81f6a73f171404e8224a73b00e40fb52dfa5be165a9cdc5ad0e2d4e661068d4ea72b16cc1c34c5395864e5462953979b2a064c69e5395852e32729c9c20b002a463a95dc555257607da9c8c20d06e94e3e27f80c903614e36174938b8b1601941055389803e082a9c3c55b03ea468c3975385803e02ea9c1c72303e94e063f7937f8e4607ca9bed27326f72dbc0ce537982a201e29bbc56524654dd604393738e421b8c059432d8ae20cb29b8c08d0b660e229b7c08701654db638f87f10c4d0f4e1e9918e8deb1bd438f9334a6d70db418c536986da4d9e2b28318a6cb0b9c174936381fa187c13153618b72178a9afc22d04dd4d762b2836d02354d6e024918e863f012c18f535983e24d2e9a580ae863b0f4c18e5357895e13d29aac5ed04761d1c40c535382921f825f9c2cd17e54d4604280b2a69f0a949a6c5ad1d214d2e370871c95ef2be457b82cf16154d262b383cf06314d1e1ac857100ae0cca74fc3510ae23a7a9a2c44d23254d0e226836b268315fc1a4533f97ba29ec14b8bf4a67b17b4302533b85c219743ea4bef97ea0b3c5f7474f8e9e1da299cc6b32503075c94052bf8c3a4afa99bc65d0d0d4cd602181f0a6670774099851d0d2e1182998c5ed0c0d4b0e06492c282c304cc0b0532f812e023c1ed52fd83b2031497e8512a65b00e42af932b80f2469e8d381f4a653061c33684c0a41b1ab490653278d6e193a92dd25b05e54c960b8865d05614c8e35684cd0a214c8635a931e96130764584531f83b2144a142c63102560a1298ec4e3033d49ee275927aa6371c8c38a527b85a249ea98cd1570062093c14853178ff21c1a73ccad11cf233da87dc473156d43e687d847921f14c5609e8462a627196c90a50fb999211bc55b50f988da2b2284dcbe91022426c1dd90fa81ef03ec07b81c49d6f43e475b83af2175132e26f84e109962d3a967c073259d4c4626d84752415499e0659266850704ac141530f8096045a986c2b325cf1d743b547778eee0c3a92cc1db24b10ad68f792e705694aa60eb91ef0d66475c3b482f2a2eb13ac2e986ab039e4aa48ba9214a617072c35580ab25a14b263ea92c8a38b072c377870923894c2606281cb25524c1e8ae80d4a5974b2c06a52ffa5fe060412d530580aa080a97fd1af25fe0972981c1cf25514ba6974819ca6031a7431e86432326130297fc61d098104d609a828ca5fb0f9497dc7a10f954be6078825aa5ef04f423052f582661182906c50f241a1a1290ac6ad24294bce1828303097d0a0e3188282a5d70e540c284c2a59b17ac37386ef0f361ff4966529f871a4baa3cfd29f0f3d4bc638687a4a5df04ac31891c2a5db06040e252eb8d2a1a6426181bd07ed31fe32e865b18fd4ba63848760a5cf1d7439f52e583f6202a93dc1710cba49ec0cf51758f961a3c8ba52e382e612aa970c1bd09854b7e36087d28e270f9c1f285710e260e2296ec17505614b6e10e80550d921ce23bbc5970d821dda96cc47524454b5e3358221058d4b0617392c09dd341f4774843720a14b56906850ea5a71bf43b682f29873061c1624c318f621f22615c107033530763dd87c698070bc40cf8b6f8e121dc2584c0c501a928468eb91ef042208ca298cc3918062c2450880a10a61284650881cb24e61dc43778b6e8a6328440e592730ee21f349548c310ed6200c38487670d5e0b4c2988e830156307461584e920d54b462e992ac8d8b048408f82490d8e1b12952c17105a24a92967c12302b14b361f383550c0d4b2e8ad8710a5931fcc30246e58dca1fba963c22504654b1631d86a686f7) (ReplayFast.packedGroup 6 0xa52a46c12b088d522e0838b06a433486428851d3a3a6143aa44c26304d9521e6db8eab06be3a2a3cfc79f07cd52161ff844698bb0a5c62e46d38da63dc22ffc1d50bfd50b609b840ca85750ac85546d3a85a3d4235fc6d30d7d520e26184bd0302437aa40c6b10a25142e358850a9d13489c1b84e1d9d1238727a6c35f06b23d32a3fcdd51ea20d7c7b8547d8ae24aeaa34d4691c5917fe35885ff0a25460601c9180a8f70cd42fc54798ce21f52a3bc18702fe1032a3ac13d052551ce2b885929b7700e401f8dbaa8e338b488b835921ad3f261a98fc8a8df107c7e7546d88f24c7aa35ce43218a0d4c87446cb808a1b2aa34d0a906a6435aa33c1b508c151960da8520a8c740446fa8353203d51867df8fc506a637aaa2fc35721a951760e682d305dd516e3dd876a9b5700fc6d593a4800700fc6d58002a8b3516471d8e1f069e3852a2cd45921220d5c85d545986a60d7487041a38f1a0e220d0c1a1034a068aa2bc1ab033951566478c4d052e2ad2a29c3d1063551467b68f5106ba37528efc187059138e66ea91df1ea1387671c8e1d1c21513e0318455069143ee23a90faa89b1b6439c544b8e5a1e0c8d643e5876a0f92a24c065068d477e1a98f5ea1fb0c9422440b581e2097a058c35906be4242001c0b5000602c2404d1df101117fe3e587f90bfd3a0674083ad1cfd3a161d78e849d83432487e83af1d8150d630880df0495469e01c91a6a66b185499a473b85f61cea3bcc5590ef1500e0429402a627133498953b58bda4ed29d3c553274d4c760e7931ca59f0744967527f8d6649fa941c1d7250550a62bd9434a84f50a4a13541b83b2506a5ecc55917b14e3e172938e86f703241bd52ab83ae4aaa92bc1d924ad491626a9244a88f1584a235431827250c29ecc04527b14cce2409332a64b0b449925273839a49ca8e8c1dd23a1201e0f388068f9f078c3e75447808a0c3a9fec55327f9511604285ad0435510e25783a4a8831c9408c52d989924b6297bc64325ed50fe2bd857d0d4d50f60f1943b8d761c640f8411b8aca046aa1cc51125f60f9aa1bc063068950d62da85630a9550ce02f81c4a863081414943e9819217cc1f4542fa85e50c4a148359214d50c6a138e0ca85f50bca138e08a85f50a4844542d86a23d7aa15d0d906a24462a14c35f06a64352a13ce2b06a238628d3d1a700e921f60e9815690f721ec43e854aa84b07340eb81d313854186a1283b7075a4182a12d0530762412aa11c47509ba3c4aa10caf9020e29e2a0fcbcf0186290a8a6d14d15a245342358cf6a50b17ac06287710ede1bbc3d187f9250a035aa0ec5f50a954a7e276838d253e147c0d981b709861a7c1fb541b81864c1c918481d8d6a2072a0cc0c50bd60f9aa0bc09b096e0e92976c50325d950562f59292a827073c0ce5411852e2b42a07c611049150363c18720a8170d348bd5409809e082aa03c03900aa4caa18ec56700920c72a02c04922f503660ec80d8a737079c2a7939aa807065c0595401806a1f829ffc0e904954ff61af8808a7f7140428184f0a7f3076c35a82f3236e488a978d2f107c94a4694880d6a7eb4fd4280850319fb13742748cfca7ef136c61653f58a02140c5a584db169d0cc602d857906610f4e024856707a51e463618791070d17762ee8388a7e70f3c9f8c56724654fbe00c84088b8b02742e283a6a7db03c408b53eb85220a4c12893e9840e152a95ec0c925794f9e0e793e3a4de14429f0c6e10da94f7e35985eb03ae4a868f082f2a5271ac4918926fa47e181a927c6e10d854786927876ea303469c03e513b81e61022842c30523c1300e27580ab03961aac1699293180541163368187058d3f6616982d115293ed6357865b25413afe032926e9b5b15fc1a34dab8dc6460218ac04b062a371233dc5b907450c562118e2e85ab17141d240818092012c0198017002a159c18b83150aca4f7c2118e2f002a005c01993df0102108c7574081802a005c01993df08463dd400a801700664f7c211911b002a005c01993df084602042a6853303ea1c6c36082d5271a00cc0fa87192322005487b838721b20f8c1a342d5806615340fa87190efe108c20b841d0a6a14cc00b8015074a0e8c1f193dd0a0644546d2910f21b212dc1a483ed27c1020629a853322763e2475f80811c89020e04383b5015d02068d9871f0ec61c8437b871903c6038401982fd208a3ed402a80830d7602140408fd91b5a36ac0198017044a0a8c113908503220b5408582d703a6050c0a4867b03621dc41795045802a46cc38f8757041609c48228149053d4f7e9ef8f0481070bf407380830d754f7e6e2854d1c9e4f7c78485350a9a14cc7638efd074a0e8c0fa87190efe0f8c9ee841b082a4f8c77c53e5893618dc24953e38a060d241f68d3d1e063c0425b93e188aa071428b84f6a7bf3c1c76383b50b56021c0fa87190e3a46443f483890bb6127426984f51e050e1e04385ab070d4f762b8835900ae0cc29edc573260908061008714a71b15c49c64387876a0e1a8f2c5ad03ea479474853158c864c528b8c0870b560ed48b88386a7b300fc01c8db4a7af087c0c182c0a66b03a41258d2d03e9357638f81f09aab07d41018d278e4e1c6a687c4af240507f60fe8d0f1a4d34e62af861103ea0924696c7490e31349e1168d2c9a1f07f46a393cf1a9e))) (q (q (ReplayFast.packedGroup 6 0xe7e2e0839eaaeb4af4961943b8f461d129f3c1dd091a44ce35b8520a1c7078c02a943a99471ac49f34c65a2660d648714b21964231941688ca296b30b3c5ac5501962e5402ab9c6b10d5a32ca9e9ccd5191a0b4c5984037806e4f4aaadc21f2ab515662b08558aa3f0744a8f54ab8c7a52aa61cc66d187124262f98908a95318f4a5454758c8651d2978c4ff25e14d5617293548d8b048c362557199a6119c66454f9a9f25202ab7d0331cee0eec808506383aa418a841c03f210555b61dc8e76aad712cc0c455698b7a0e7a86ad0d521120d54853556781320aec07c8188aacb428c1dc8ea6aac74144a9b8f46a1ab0d3c1ad90d4aac315ec2fc42ed90423b4c21684131e2105660ac870105d9557e1d58e9aaabb108c746555b8306546aaa3d55b2a8e3b3aaadc41f086e3b22925d103219e0d6471252418d624904302507ba49654e22c2c5850bf1380683d8e00aab3497c925d24b247d4e560469394aaaf105c21491269e1b10bc21384151e1938d621884191c69471e02d91c6aaab3de476684231f09554e2098f7aaaa315747c4554f84de54cc13445598ab2154c7c3554d8aaa156c2b090c4aa973dcc1d68f64aa9353fc1364dcf9b9e10dc21090389b9f407421190129b8755246e18dc7083e373aaa4d549086e108471a55499c2e108c707554788423deaaa2c04729fd3b167a98ec508463d728d3c055234d550e24d84910266118a663ccc708d62aca9f1c6b127c53cf66ff906d06be4132765cecb02923cf2aa0c3eb239554ee8aa8166a257104c2158e34a23f447c85d90c9082a42ca88fd11f082610ac895511fa26a107c88f4fa780ae01547d355178c1e189a9acc61f2a2d420e04293589e97156c0fa4e078ac236aa3bece0721063d2c82b803b0efa4ff2a7ac05700aa3e82a74d4f52a75295e52b94e8a9f31ac493751e18d66478493054e9a9f253a2a9fc47514a554f607b8408aa772adc2358cc8a9b73c3420f8ef4a1f705cc267941295a343eca6d8ad0aa731acc17955378ac21b2a91fc6b30c09142e285923f0c0554d60e981548f271e4c8da553381e2044a923c6b1248d508e083942298570724615553183b654be35a8513236e4962a96c38d07e954ae925925ea7d7515c9f553e9a8ae04f4a3a94ab27d154a618082ff06e5320618082ff06dd295ea7c81d3039a295a58bcc81059e0b4c58b4c8199020b345aa52798cba05c493c54118cb605cc26b84aaa4f349e43434b1196220a5c52c4c59a822316261eca9b052e30f2643cc87059e0b4c58d4c8796b60b346435489a91209baa93cad9052e317a813c3af204d51ee2c1947aa94b05aca52509d89be144284dc9e3145d2fa60dd81bf013e4552408cbe9213620441de83b9213954963ae9324aa47016c101460989d218224f1c9e313ca0b4450d55218ba64cda8a8d151254940067fe900b075a40024f1c2cf05a6278a0b1c48102c5547e0e981c913c954762da85e2aa370b64163551983b6144aa8bc0fd081937e66fc83532039545685590d906a638baa89c0ff04d9522616c9488aa231a7c35082d929bb0934a6e82c4a8cf519c2904a17945a276c14b8a16aa1f284c16989e0aa1b29241698a74aa1706cc28f43418682019aa84cb930ba62e829c2c0152709541e0da8292a9db389ca76902ca7ff18449ff54a18d3e1a84a5052d589c64b529ebc2d9049a4f5aa82c09929e5540e24d902caa032c8c63382d1195d2c561678b14a9ff03cc0894b13859e2c4a69cc0391a71317662e8cb0a9fb156c9d651a9807246a40f84fa580ae01547d254fb9c4e43441ac910aa9f3076c0e781d5149d53dea189318a0f741ec1ad83611bf541ee82a835d1c09380683d905106be3802a7ac47708d22b22a79c5bf044953c671390a306a64342a77ce2721460d7c88554ed82923c02a75c583068543e6011801f002a08148ab806698d332cc59282d118d139e687c8e78a1bb437489683591c6d311e0928123188d53a655381c91645539e2ad9180a9cb30dc1698b06a9c72b6c1698b708123024404781c4a9c3017c1a354df86e20ddc242834aa5eb121497a54cfa2aa533c01854dd83760a42a6dc47508ee334aa6cc0270225535e0f681ef12aa477c49654d5a8ae24528a8d151266d534e08e8294a9a3133c0b98730a63b06d414851d389c6474c98e54cf821a057aa66d04509dd0bbe29f85430bf1055e08381d305a613a4177876d0ee21bf43848156a99706d422f4c3984aa30e2a4dc4e9293553261268290a98f11fc97b4111808e0442a62c24d0589515e0f581ef051d055ea2b8156a98713f4922865b0f761f6aa60c4e9297f4c94168817125d152f62bd85a6a83b17dca0e54bb84aa0b12916c4dd020e1434831d22d02a93a168318e8520ad52e60238112a96f1a64350864ca96b117c22d813b068d52ce182830108b552c60f783050c3e152aa57c5a50ca552b60288076a957094414854a984a24a1a917c47503aa041c9179210a94f073c4f2521788e6073c26e9216a94b0ff4262542d88c250b422d54a3a1be1312a50c4c50376118aa4fc10715b51e7e064812b0f3d527632d817329371a1493cd27903394b5696a93368f3f0c94318879ea93340c480f835120210f0e18483c2a92f04940aa5495820e0682927d24f0165485e90b850ca927009c01080cea92309348be548f827a) (ReplayFast.packedGroup 6 0x17842ef854a9eb7522c5434c85a0d631a682683b91d052d6625784f0963331a45ac8b1905a632125acc2cd16b12f9e5f38a87052e3002776c095012e171a774c0cb27411566aa685591eb6153c7ac4ee59dd2591c772842b1dd9591e216842f20b15916809841520393ae677b84271de93ac6b098eb1083e3ae2b0fd61f1d55523e31b845ea783077429053a187360fda8b9d39522e6201a9bcc3cb26c1020618d808106314dae0998637090e117a7fcc0c508da493497d95a09fe7073c26785109fdb048c5ed4feb8c86523a7f4c4af26b13f9e9e0934c9fcb05449d74fe180aa4de2797c05705fa1dfc35d8403268d3cae2c5917d0415105e1dd84171fb912d62e084b507493b76ada840c873f12d41cf45cd896e13ba20bc4170b9a3b741d495768b9b3cac17c8417076a0ef41d4834d1fe23b747f3923326ee153429b8ff71fe6343c79685711fda078c3078df1273a4e8438d87170d821732795c3a9077a0ed420b8f2b1fe23b747f38fe324660d9c29b8ff71fde10546878fec9e5755dc76e4417876a0ef41d484170032009c8c785351e5e0ff4b224417a6d637c41da83bd082e3cac797cff708463fb2795c3a921be3cbc2268f2b1fe2590c9b48fea9e5f3fa4b218ff89e57437c21d8f2b2c863f947974f2b9fc23caa20bd36b076a0ef420b8fed1fe2590c7f34fe1ac8e3f827f2cfe52c8f57149a3536b9be20ea41da83bd0a8614dc8c78319002e4dac20b96459fe23f9ca218feca6d70ed41d4936b1e5a3f9c7f7939d07460d9c38c83e31fc61dfc9ee536b9fe64dac7f75643895e1032b20d081086e414ab1fc48f02c9452e0ee914aac7b18e493b563b859a4982b1cc29720f5067e0b882d1033d366e6cd960aac6f0f44919560f810e065c1d980b2a69f583c9a752998ee21e8c2f580c5253203143b8876f0dde1fe406a95a5258b02842e483dc8a0b14149625635a57e098a9e8c6ab27a158ce29b85e2855f05c41574c5d98ba2b52b18c2e302461c32b17c1bb058958b6357817309ae342ab15c0c526714c36166926102e24c32a5dc667297554863559520ac5318e4329451388f2144a937c5ed0d6249bcad044078962101ab10d6211d5d589e9ac9314929325344a48030ac4b45f424b52d383a64b4a830d06120dd57261d482ff046e4702074c0e92b9134b60748d2d2b91588e2aa81f2ac4342ac1dd911aac3f429c1dd9116ac3b16e41d2561b8b3a16842a556198d3a0b12813ce77204e4042accc3d92b320f82b0bd35904d155462a99550ac2b0eec7b95613882610ac75a4c4399ba11ac5614b0da21e107c87f42378a8a14e42f140e38a7a14d42d340ad8c720a42008c5ad23661c648c2821d0e3a1fa438f87570e421b8c3a491e7046a08dc2ad803f0b5a0aac156861104e60924008800d01c63a8462180ad039a072414c40ad815a075c5864c4383621dc43ec96131886497c2ea56138d5e0a6ab08d34d2c1f461438c91b2ac1b00f40c880b2a733156c9cc91b28f3f17cc3cf560b8b5a176ab04c1e7010a1aea8e3c1e5238d19562af8654ac0f159c9b055d78792575a365c56106ba1b2a95cc555273a4ae49c651b7ab4246dca9c560589a6204ab01c07302a94b8e26a92e2ac03030c96555ff8c6e116aafec7bb0f5d57ee2bf8342830306140c055f187e657c41fb55ebabd60fe2afbc1872516102cafb55f9830e57de33682c4902f205c3b982f0abeb13a490f519f8c6e120c8cf55f385a2318aad1c6990d2e568a0c0c181006157c60de83ed0989532e8998637299557be3b59272abdb0fcc1fa86a12bd706fc23155e9837a1312970c3f307ea1a7c970528b830e4a2aaf3c7231e95579633286690a95578e025917aa9b3005ca6c55e1889a12bca218543080d577e35b8518abbb16dc2dc84bcabb70b4c95155d9807e1f0a1c5c4ff09f602342d9838aabaf012405d464b8c6e192aaeac0210225574e39191b2aba3036c08955cf8b5a49a2a06d40d06590e1627f84fb0709573601090de870713fc27d85ab07050cb627f84fd06590e160438384a817012ca0555cba30a022410e81750d75572630a8248ab8f16ac1c455c58f0a1c8c9ce55c3890e01f2618d48118621122a1dc0c9287557069cf83f6ab7f0ba431c86a685ab027416a55b980ca56e2adec1dd0a3556ee31b864ca28345041054fc986be3f227e0cfbd1f820d646f455b98b160d1aadbc63f08c14ba60b892e9254956d630d86170d4d56ce20d8f529ef3107c7bc55b1886210dc766523b819248ea87dc2d321f51e4e35a8792ab5f158c2d3479383b61e4aad6c6350c66152aad5c6b30eea46e499855a983ae0a5c96992ceab4f17b440555a58bd6181292dc1d724b5568e19a919f037e0fe292dd25b01ad1c063809538ab431ac498f445988b2018c1a4407d8c6e118203dc2d31a15000603e800100f5567e35b84890a315676024959b8aca45eaaccc5b9074d53ae1a194eb2b2f161c3535595a87e169a5d2c5eb0bda2e92ac9c56722f537e66fc9024ab23122c28d451d8d6e123428e558f883210c4894558d83ae5562ac5c53322f556260eb82f0ab0f46cc2ad91a3231556160eb86b3250a0bc239ec5ed0c0a1cf411f543b8be64b0ca1d823eab07496c06a558185fe0c04a17557faaf20fcaabec57f0b4d55ee1a195798692017c1fb4d55852e3552abbc04b0635)) (q (ReplayFast.packedGroup 6 0x122408b88ed00e6370a452c1fb047d223e4638443114a22dc47b8301060a4c5447d812506064a2c4cd807b131e06fc83a81fb111d26663598906911f0c14181928b1202074c16f89990e8a06c40b9888e933308fc2f68906931f0c0c18083f4914b01ec18083032ca206fc843807b2ca20474182830325160c0498a899b03a6263c4cc88a5123b0b7c0b98d10918f110c0e9829712be247405e83010606030c06288b7210e231a48ec86912be02f41808303107a21044318865123a421ea8883fa923b1abc03d81ad060a0c0c94580c911ee263c48e9651049a06ec73081fb09a60ffc91b87bd0f821d0c3b9823b05e2084416582c092bf22e4061884490b7220c434895f10b541d631c82928a1f1ab428748098076202242dc303060a216c9458848926b0c0c18289349da316341074ec19106208a4e0c447035648da4ddd28b09e926d6829841f20e92656760920f213e0ed474b450d8a1a265446349ab916257f4b02498983661a5428f495b8eb64c9449fc24104d91afe35f8078925f074ca9c48d59d1608de11b8ea491630ffca4648658bda20f2286c5eb0be6233a03dc8d510ca24bc03d89b51162262426c888303b214343e587f908861ad499e89ba925f21944dd807b136a24bc458898909b2235494985d10d62220c0ec850d0f96456c17f83010606506c06183bb076a035c97e908727ba46349c648b180f626d417f8303137659b445889ab099224fc3e587f911aa2194a0d895b267924fe03d89b51376220cad08864916322c403d89b513820c14181928b127e59b444182ff039e0b440b892d523a6256e2e480a107b508de20f8eae80f701ec4c4895b1da101ee11b88b109da26ac4e0865b098e0bfc1818865039601ec1ed85c92bb6110a03dc237116213b44d581731382433426380a100f6110a11bc2ff060608dc1eb823107b108de4c489bb05fe0c144e0823709ca174c89290c1083e44e290ec91900e6211245ec2e105ca22f290bc5ed10d548360ec91e2a3530b648c3c24d04cd433635589ba933713f427d899aa133030c466498d85a2487248ec301060a247498a898c90af0c041828856a11b17acaac50778d6a1abc4dc503985a658b2640d6450856104c81c497d8d66181a441c88312fa119417f83012cae0dbc4b849a18bda23324bec4671341220e2328c811342220c23493e712f93b4618195c89107220c235846910e5220e44184652cdd26862328ed108ca152429c85450a82268443d847720ed2686846899d27ce2682846c46508e641de4d0966f12d941961d79064a02b41dc2099058910711ac4414fa5a6f656227b3c0ab28353b46b318301060a1174a598ed1110606d434b84750a4226d24cac5ed132924d649a928b13353c5e0e6817303393bd632d86af0d093b4618083052ccd3ade97393249d3b117434b94649d1f3ac47474e618c720a3a60ec1e3007e021c9574bf383c6156c2d593a292d709c41054967ac9a2fca461ceb7118642641da8e8e92bf1ab4a68495b8056007405d48c3875a230a4a2c55b2705230e1dd8e9c90470bfc18094f119020c044a288c304e2389c7b690d10ac200ec0fa871922ca54dc02b88991046110c4bb88c50d6617b440593b50e8a0eec37792aa92a70934147828d0d3a58ba461ce271902251448c89531186255ea9b8f6c91870c041068fa50b1a00ec46191a903e2110c4bb88c503ae1c8435985ed0c0e1b643ff80790ee60a5ca9c4953804a15044a6c20b041d251617f901508860bfc7aa82ff1c220c048468057190200e48d481f112ee231439086d9275e0a5c48c897d257218e4937932712e124be2f688d49013202403c49178d3a1a5432748c385fe0c0c7aa8f67075e0eb48c38e60913315e4a9148719e2e10848904443888625aa176c46505d921360ec80d48887110c44c47bb83b24c1c288444392ce110c4ad84e3039e1ab401282ff0a820c0c18287bb251624bc0b882d10cba21344a984670a1e48343e287c70eb61c1499286092826090443880ff084610dc91290130416245c1398ed0909b0c14181928b125e05c431b936b296621c42418107242e25123ddc44312b6138c0e7802f05fe0074180830512ae13c43858953262a18dc9b58917296621c4089812308ca120c0838efb1dea25141a9922c8e17138c0e786ad08ce491460e850e888725344af965d12a61c2c4ab844310991c2e35b84ed25e5110e26b865b02e613ec0e588c3018617b4355894d07520b941808303060a49141ff94c30f7a1eec385870f0e861e84168844323de506440690cc929b25344af88c3261621329f2c49327ca118ab38c1d9248159be2d2952892df0c0c1828931251625ba42bc845262a215ab36c9b50d6226eab35c3ad21e159a62f592468e170bfc18287c10f721c2c4078609033a47f443880ff1da612344b3566782661172b32c0ab033d598e31b94b2acc30934134565f8cae131228ec1dd0a39597631b847f2965596e168933681b302ac06c5659a23a42dc20f912eacaf0c14239847708d221fc4da936b1339542e0ee851ea5e7542c979565584c609a2b29cb09251e4af2b28c24d0159593e2e99240ac9b0b4c57b4bf397e62bda76ec4e9167d12e635384b91db9592e1e583f6ac93428c88784371e01591e7848421220d485627181cf242955361848362a91716d42db86a6a743) (ReplayFast.packedGroup 6 0x1f2c8ad877500de0c0c494963d041a1b4c11a81f0860705e42218883104601ec017848d1366076c182936b133e0c0c201869110c64c843e487b12a5e22c44d4928b1631100e441882300f600bc24681791366110c43193210f8a475c3e487b1119e030c35a81db060a4dac4cf84fd05be0c0c40581fb2c7a24a4095863111621b343ea89a902d6597a0bcc44311061acc0bc81db29021f2c3fc85410a1a100c303454182f2220c22181db29021f2c3fc915b2a5e0b2c359802f00f6151418083030806181c30185e50bda21942e483fb017a03540508541117218e49128233229e0af4a6e88b68a83110c0bc81db110652043e587f90d66100c303886522b60c0418185e507f602f406a807b060a00bc9b585ed11921f14a9784f905be04ac366818d110d100e76882010b22163400e82ff0602451c3698271064d05e62018883104601ec017848d13420c149b5899d08861acc466885f26621fdc3f981790f62475c4d2880b03f658f449285398c6222c2201c20105fe0c042c6942e82f31ffc3b98883104601ec017848d1366110c1818305251624ecb1d88ac805f110c00e88810d66220c201858d10d620dc9379331005e21fc3fe817910f100be00e886b1102485c22186b300f6152401783010606181c3f987ff23ae1dcc41b880b23de56240fd821105960fcc1fa869f037a06fc16390752caa21b2201d581040105e6062807b2cba080400e88830a9214e42a285410f4649340bc887a864f07cc11ac06b053d080600e80eb10e6110c03d8ec1091a25c4441884f03b254bc4c182d3113505e62468822803b0074075c30105fe01ec2d28370805717b44524025818a4a4200ec02506020c1445e8689262a00740158931109e23144b680eb03a2030c27e81250d9a1b9c06b402b803a0c04182868904e200ac0128545044a0bd417f83032b0208340bc8de11c1e38247058de91ba6385c0f2805b0af2080c30785b30abe08020bcc30102f238846ef8de71132349c47041798aba0c04182841f061a379470d8dd700b615e46aa844280e31dd4947880a80d71d5438d401d803a20f403988c4803b0074344817900e600ac0128545044a218c2f6827110ae209c424806b00e2053c17a82ff06020c1411a8213041a1b4c22186b303e21c6435d83270c0e48fc1ac835f0b1e4e6c201908a864f1ffc3b9925f059e21a211ac20d05fe0c047e48fc082f300740fd8145029e0c041828689262a009445e8931109e25b427e8977018617b411f8745036203ae0b8889a803b05140a7814900f61a241808305262a09c401580250a8a089445e888302823984120823500e601a40368931118a20b44b680c309fa083c0bc8977003a1ce410980eb0e1e110a0bcc0c3105a0bd42c689770bda007444c872d0e561d5c14d897d0ffa06c40ba81790d91007601782ff003a0c140898ed4846b009403d86891cc209040a2814f029209c40158545044a22f417a82ff060a212442b8827109e20f4038806b041e110c2c68863046a1bcc10a865506a60c9c7cd8f211f3e07c4307855f2635195617f8301060a3e8c7cb841f1f5108d627e888305ea195410982350f4203ac387d3050c5e11243da87730e1a0a9c92f40eb89fa0bd439686c902ea1c3c20080ea8f4317b444c872d12fa1b243fe81750361195617f873911320d4c8b28f250caa3f0a39cc2ff06020c147e38fbd083e3f2a379c2ff06021bca344c68908851bce7c683531f1d1a2601288bd052e244c90e88451172257c3ba81d300f6220c373915b0f964c84492965d124213f409286cd02e2224a012c443052e231c34488451172009449286b50de6487448c946d22ba1dd2379c30506064a2c49182a300f6220c2d292d909921f243e287b123ae1ee4a948483124204941ff8447088a1a3434884a7101608f444c872922c247da012c07b11061bcc22182970d1201ecb2e89210e720c14181928b124600942a0820b05fe0c0448c83ff1bca386c707805b0af20c341858d551bad1ce603d8883243a1bce24488228d131a24420868900f60c0c1809651037e1bcca8883fb10a91bce344807b0c72594422188c70e720c0418293150e8220ec08e830506064a2c4cd81d305be1e840b986f30f6220a444189a313060ffc19284449053074c08e891c8f4300bc0a0801d02260a8c180893512de041c1928ef88e7301ecb28811d05be0a8c42f885b10751a26447830506064a2c1809315133601ec463844303a60a8c39c9651023a1a2449a89a3123a229a344c07b049a39840fd9651023a074c16f830506064a2c441868920ee1e8498f87c523ae48ec46594d1110d1e8603d9651023a0c14181928b06024c544cd89a513722474456468980f618e4182830325160c0434488cb07fe1d044628073064a386a3a0c6b7091252ba344c07b049a39840fd9651023a0c14181928b24761d048eb87b10ed21a24ac482cb04d11a2644186890d5e111c1ff89ae8e7322dc4cc807b060a0c0c9458301262a266c47d8125120218e4441898f02ee05ec39c92bd0e8a1f343d1931f11da240a39cc2a3028201ec441802f05fe007418287390f9623da39cc5f31052220c17a915b0f4223b448192fd23ee1dd439c806900da1b22476c07b264e1224476924d120d263e18281d305be050403d8883005e0bfc00e86cd0f8a23de98f89031046)))) (q (q (q (ReplayFast.packedGroup 6 0x17b42ba827f10a6211c43386ab02e20c3c06484ff034a0b2c0f781eb046a212c17887710ed24e3c8eb933b023a08fc3148281052a210a13fc5470aea209c4968969129e20a427f86ab0cba072c18780c30bda0b94476872b106e1d7c388869304fe4c92476c4ff061e030c17288ed122a048c395871091db13fc18780c305ca07bc0f58feb12a21cac0928710904f06942a382cb061e17b40f58ed123c11e0609181250b3115d60d2857505b220fa2bac1a505b215d447a473b834a253c49682d90ae91b6e9618909257a48ec1ab93710f2a1e3c36d8781275e11bc8d645f38fa6258a2a3c993137a22bc18785f309fe24142a389a7048e24f432e817112ba218445781cb061e17cc27f81a505960b940f781eb0d5e0acc3b88769271e1f5408e8629104e0a54493454790c222bc0e5830f0186069416582e50a76151c0b9865b12ba1abc159891d0ed204743ea8629104e22c44934575861e17cc27f888b0396243c0d282cb05ca0b6c47282a3048e1abc93988fd0ee21da43b5865b09ae3ed43b387a323ae1f5440186850aae49b448492bd0aea183439d48df80c650ca46ec0ab238923660c3866d05b25312467c1870cda4ca420582c4919b033401848cb82e648dca2d945c919307648fc479f96be2fd45fc8bdb0f3e2fea463c0d701aa015c01a808700f24f84059459b89be593a2ccd44b1131148e2cd85230b3123162c195968abb157429c401d803a4e8245fc01d2c3522f600e95e4830300740c048bb803a56b245cc01d121522de00e953a916b00745f448b1803a4faa456c01d27d1229e00e90f8914b0074a7b489b803a533a449c01d2839223e00e9428910f007498c4885803a455a441c01d22a9220600e915880630074018454b803a152a43fc1dd2b21103e30d84b1081d20de0f781eb106e245243dc1ef03d6484a0acc1d302b121e62609598908b11d442248738d564b422f7c6af0bdd0bd616982f48887109c22148718bda25f2289c1d50a2521be0328f2a90db076c8db486b8d6a5462203c61b080d21a6245914a90cb1584aa848638126575a42fc47f2995216e1e3960690af1ad4ab948558bea3ba2427c2d124f121260e79218908b0724916484189ae5272362c1e90d8918260e486088e77079c39d483d885e555a41dc633264d20de909886e905b49648ec823e905324b40b888968d871fa436147f78bda55623c1c19701a91ce644b84e312b1069641481a511c909ee32b865b0cba535a0d2c82d034a20a418781ef03d607b435787f7107e23e448281d72b1213f42f687710ed2475c13d816b107a0b04147873911bd09ee187883f01860b940f781eb04f61e0c0d8482d9052243a0d2c829121e07bc41481eb1fd620b441d8837034a1abc3fb82f10ed220f68eb81ef03da05ac160830f05ca20fc46e890511be47bc2f6865d05561f5440582771fb520ee0f781eb121e1fdc6ad8d4d1aca09cc46e48379052243c41681ef03d63fac41487f7106e073493987710ed2475c13dc30f05ca07bc41f88dd120a030c2f681b1047e09ec13a8fda906f20a4445482d91ca20a60f78268904f1da48eb877105ca030c0eb880b10470a040d842b38d5e56249398838842b0ac410a82b290431adc28f48138072438a3fbc2d311151f4e0f781eb1cc11ed602093508f4317241194215842a3a823c1c11d05191d5609995c28e7318a499d472b8ff207ac2f5870f9da2181a156c2ad04f609f48e147018c520a52017c1d70d6600ba379c6b303ae4a1493946d383ae54e2363c4ed074d1a2600d853b22f5195632a88a31166225c2e9868783ae423232ac0ab039619542f580c52c564f444b44655932e300c4a745ef859e56222aed5fd10250df631889aa861f22d444288d903de09a413682d9117605c407f88bf05a60734274937c85eb135c77a4247830e0bd20bac1c9264a138c3b094bf0f9a0534287414f864a1e6c3d683e70d2243f203bc61106a615e42ae803b05ee01540f2827311321cb439587270f061b643bd86c70fa60cc49d78077061e503c12385ef06fa03140a7814502ea4bc22c7c44d1d7d151604991a085db3b4c41082ed10e11436a78834f8a8a14341a78e1882c346840b045498af2471a2a2ce0d0a1b0d5c1ae9088888710ac20a90ae8807109c212841121690c1626a8cfc86070b4460243019d0641ac0c98ee685ff073c0e681cb14550bd60f781ed0cda0b2211ac1cd0396212a100c4e30d0d05e627b84be81d71acc950407b8ac6178a037c06f1bf60d6482a406f86a60d44702402fa50a54e200ec23508861acc0bc80eb003a01ec17a82ff06020c1410089a112e2233442f92a92132075ca9c925b0ee21da43b7806f00e61bbc8eb87f910fe0354405860726d600bc0428f4d133a10048714201888603ac4418823046a007403d82ff060a59742468201060621cc4b681d3024a373c2864303803a0bfc18084030606403a201c01d05fe100a0bcc179088515060e9850d8e0221f2201c353202108d6201823510c601cc100440388863b0403d8881091a05e44d94235846a25da181c01d05fe0c046fc841f005d08d6441882300f612244d9801d1106110c9fc84db137d080600e8df482f300744418792805f007417f8301060a408480983531bed007603d888305fe0c0400e82010886208c017848d02f226cc46788632642) (ReplayFast.packedGroup 6 0x8ca89819c8047009427184d700462172016c65d004a069416582012cb6217427584d710a2008e94f88588027008c1d4802507c60694165802d05b2004c4ae88af127a075c35782f102e219743b8876b0f9a1c244018059134e4a7c4d884e32446504c217868480b31abc178876b10061dc43b3865d09ae40e493692a31d7646648b78246802706940128023005a0b641d483e305960c3c0098895125a498495387710ed224e43b391d7253e47bc49b880d24d9004e355830f0bda06940128023005a0b641d480c307c60b2c17281ef03d6197402d801303ae497c3b887690ee6475c4058059115213ec0be81b10faa128408e8629052a224202cc4e903ae069416581710d5607bca898fa480271aac18780c3034a0b2c17281ef03c207ac4158897105225540e584fb09ae090c38487670362067c4c6926d246e037405180a7048e1e543a68723002607c402c812901d23c72123d395070e4542121c65d0d560c3c2f682e50e8a1d843ec880b264a18a413e94d480b71aac18785ed034a0094011802d05964a7c1bf805b0e8a1d843b891ef1016497c255895880b70094011929f0f9a016c4ac87392461016e01186ab034a009494f82cb06fe497c3b787f9061e17b40f5870e805b0ea418783e3034a0b2c48288e503ae497c3b887690ece475c8f781a505b6222c1518247101a49b447e4023861e030c0d282cb03de00b4011802903d6006c26788f1105e261c16c85ed0d56227c4a489330396498432e8171261a084c3b887690ee61bbc8eb875b10164c9402d84fd1a9226143ba88131fd6090c48d405b8cba0c3c17281ef03d64cec0d884a100b5133e26781a505960c3c457895d01561abc94144cf861e17b40d282cb2616174cac68896895713e418780c305ca069416c8897125a20a42f99325055a2452251c349285d12864118818887f1aac2e9933c887b1acc0d282cb061e02ac94143bd8dba4d421d8c6370c9d0e0620b95cf23650dfe0ec81cb11550dee06188c88503135c465427f8d6e0fdc1f981b70a42122423f8348846b072c275966480b718a4a69891a804b0694165830f0a8e17b411a805b04fe030c14080252b1a4ce494d953124b220b41de87710ed21dbc37791d70ff21dd48f788710b5a153c2b983610b32176a140c1d901861ac427c85ed0f4a1e6c3a386f10f8a1fcc8f7823f01ae0354ad08511267a181c02a8035077a16b42a783610bb61f943f6918522ca1b64371934d27b601e49a881712c6100962a3805b04fe253c11a81d9061e1ac427c85ed24aa50641d8837b004a490492384a1094615d2012c30f0aee0dfc1c082fb0186078401292311192506ca0a87c5006a015c2a785710f72176c8ce87e50cbe572c79784aa804b0c3c2bb81d9099e12842518025161210fc8ad87cb2901009617d81d9061e030c35884f90bda069416582e5050249bca4080250a9e1f1401a805723ae1d6c3ea8fe7042a08fa140c3230d6213e418785ed05ca07bc0f584650c5a181c8ca87fd0fe618a421e938f23ae0474140823e8c5b153c2b883550e5e16663ef87e68aef0e040ec80c30d6217b48f796530e8a475c3e686ef0fe614447f980d7267a181c01a854f0dc915d62328323061e17b417281ef03d64ed430292c90ffa18a421e938f023a0a06140829508c2247a21fc1d9061e030c35884f90bda0b9458492cb0dce4b3421f91d70faa08fc1408598876309fc2a3805b129e495411a830f0d6217b42bb87450ffa47bc99e86070a9e15d41d883b5283517762708f668aef0c3c4a781d901861bbc06a80d70d621f3428895a124aa506404383b306ae119c06185ed0aee1fcc8eb91ef047e4dc48c191ac8aef17b499e86072b8e460c9a34575a6e246448bb405b846a0694165805b109609ee26d929a80b708d42a3857503b21ac4187805b255a030c2f686050ffa1bbc06b80350fe6475c3d181a505964c4c923859b0db6253a02dc94f061e030c02d84e3119217b498187c523ae08fc02a875b03b21ac43e685cf09f2069416582e528720be413d87d90e7605c410a405b861e17b40ec859b01861ac44a7857724ca0c3c06185ed03b2166c2bb8745047e47bc2e585cf0d6213e402d87a50de2035c06a80551056177202dc30f018617b40ec859b0aee1d1411f91ef0b96173c35884f905ca078492a941905f6023402d865506b21774584941b0dce133433a87d50e2618b431585988cab0c3c3a291ef24aa506406185ed047e15cc2e781d90b361ac401288c906aa13349b887df0f1d17763b081a505960c3c17281e1006a3f9c9a8865d0dba1f64ae582148aef172c0ec87cd0dde1e8c99180d701aa00d492a80870bb915d618785470bda08d40ec859b01861ac427c81a505960b94953958d26724a6ca989259105a173c33a87710ed21dbc3ea86ef23ae1fe42bb877523de21c401a8361010a1b7a11ac30f0a8e17b40d282cb05ca078411a827f018619544c8883112b226dc27f86b32b1a4ce40eb95892b0a174c2e587710ed21bbc3d191d70eea4954a0c91ef047e231c01a8055010e1e04059857503611956187827f0186151c11a85ed034a0b2c17288a3112e195427f86b32b1a4ce40eb95892b0a227c3b887690dde1e8c8eb877524aa50648f7823f2532231c01a878109da3f9c0d8817d115115d6ae586dc84ff20e411ac30f0a8e)) (q (ReplayFast.packedGroup 6 0x13ee27d891c9ab717b4b1c4d4d83ce572a443c2d125d121e6a2b888690b30f2c42c8878852b15cc14a4d1189ca2d5267ed1db22190966018817f04b125562128954885333f42148eb899fb42dc85e84351de51b1e36383da92ab10ac4aa4cf9a0e2413421b8ee699e7404477084372069337e6198bff05a62c12316c4730c59331e65784e5193132f614894571109258e4b181eb051932968788ea9075e4292493c41d124e42d262dd193098922e6a2b88b898b331646564be5950a0a5c5f24c4b95a60a5c62d4ab398962acc14b8c8c84b3069412c82c6991703e40e24c2784aa0b0a5f9cf03086e44525f4c25305812df65b781a0967b559488442c5954e11c4652425984420964162430386062fb2589d39f29764822584c2cd18e929ce26d8c9e94bb07545504a4d81320892492cfb1124a486c41349bd89b226f2515cafb17ea0b4c60949bf9c6e42dc1af912c937b136c26e8b44937338a4852835f222126de12093248a0b141435349b381360e824d8c67f1c5d26be087810d006126b618883708dbf353c36f49ab8fbe24c24d4c2fb17e5269e1ac8dd4934b060425f49a38376027c44242bf857e03e413149a1858e05fc43382c283ef4ea40fb4159824605624cfc6dd0225267600f834a933755b4817499989922d3a4cbcf5f1eda0d5c6ea4993a78636b24c8c05700aa3e524c7c3a926cd152617c8548931718447ba4987930e3a0222ac30f08aa07124c3c3b5229126168058e7307763ff24c1ccbd19862cac2718cbd253632224bec05b14b525de30e826892e318dc09f496f880a124a4b6ccf325862f424b4d29b19a5258e31e8290923f18f49434915923e24524afc04b2b2525761c785c692b3527c52e495588523c6a4a8c10f1135253e32188a49293199c33588be92834434716835d215124ee34e893a927b16243268639041524ee2e3863c927319b48ef49378c6a082a49ac74d21bd24ce1c883f692630c3c1a4492d8c7a1a9a495ce3b21760d7c8984929886610dc7c249278866209a492c827086e3ec2491c5b70cce152a282c5050c7e152a490c35f06b2422c849841b211d247e7258daf029a36e22e2c4af0b89246e21084371d6903de07b90de9233393472b841f1ca124567258db2922713dc5ac83da921f2d6c26d8b52921710dc21a90b6885310b42178429218524266fa903106b2407a483cee32082108c81b463d8c8218f42a549058302130a2e0c5c10d4d240e831851286a33a6474583511d5517ce2f98c8c920337cc7fe835d200d23f604a80ce91f72df414b8a72816351ac0588e1506a2387a47ccdff11f241b2472c15b02ba0712037c06f11ca412247cc35920b523de31c864c91eb07ec6a7870105161f642a548f182f213ba476c69d0d2a1932472d05d06be37f212cc2590a95237e82d8dff06a64132465c25504d1115622a8344918f0bbc44748c58e02152a459c6df041522be07880309157271c08389e090b322f442c48a985ce094c04880309147026c0e2489f917a12f244bd37303e1225683a82930afa169a448c6830d02446a22ec88108b9193e351869b0c9d222e31b94b4834716ac0d142b7856e0aec11948678e02097a430c1e303ca3c8a008c085002121762388cf890b317041d343938726171a429c8bd09850e560c08395013d060e0c1817f006121462b193789097435470e4847836e49f2421c2e90262071241fc48d229520e68229358906f0e6433495e907f520c690485bb07b520be1b3858e82c707740998162905b018402e81c4905751d420548298c6e121c3274827904e20a478884311de120a620c841b1ded209ea6d8f1a904702640e2481384ca0452406c6370906194a3f6c7ed101a05440a58ec2901b37440a68dbe8fdb3b2c6ec47e78ab607ca187c30f11bd1f7e18788c48fb30c3ca4544b9861e12e22ecc30f0bb11e3e18796348f030c3ca9e4761861e5652048c30f01211d3618795b48e770c3ca754739861e4502395c30f2b7d1c9618794408e1f0c3ca1f4701861e4afa07bc30f01ed1b9618792c08dbf0c3c90046dd861e1c92353c30f0d4d071618781c48db722ec32744cb861e237c1a34005801e001405742438996090a325c6b708fe192a342d1b3007e4d2a33ac5790e2d0c3e18793fb1b31197e01c92ba8cab331c316c46708ea2ac22f9cc8b08de2a7a08dc3d1023516662cf854a8aef169424945758c1e4e6a192cbfb064a2fe22a3c3bb2a6d140e33f87788a0346149a644cf84e62262266c02309c6133458144ab84e603a2250c57f069510f666a837f1571067e0cf8b3686ff11bc23c8cca861f1404281830527ea13242698b548567014c35f429580864aea13ec20d0525091e1218cdf09a6339a121c4dd09922cf2100c31b06320054299834683c31a8434c864e833f2c4c58e405b9fb229341678a4e80b318c4a46402d88e611dc55f4023960a135c61340138026008c43340258e323d2a011c013004a069401182d912d2250445989bd02e2075c18780c3034a0b2c17281ef03d617b43599261087a1dc43b4898b23ae1d6c40591ef005a26b427d91b10cc606c415687d5023a1c04495402d8d660c3c2f681a505960e3494f89b724ae4a0cac684c72589008e4878013834a0b2c0f78013107e2184355884b05b220e41598847039a1dc43b581710e12200c01685d310a2) (ReplayFast.packedGroup 6 0x2d3c8aa4b4b9d7e1d2c9c5424384862d2a772c44d0815209e1818443104d37ee77282ed08860c0a584d4ef16120d6c1b08e0c9613429c1ae8e2a833f067c58490b11bf542f61738302a1630a8c168819e9e23323c66c82d316652c862f585ed16423c441698bbe95ef41b46ff8f452572416a181c96706062bda856c3b31305419635686b11a0d233685686a68197032c4664f8180ba0fe267bd11921560d7c71749ab88d233da0e1c407038626ac25987809eef3ddc20f8f809d0f419474350ad8dbe17e2840c55f20ff4db40fa507d95562b641698a58a0f3429c881841f2231262617b82fd214124a608a84031dca110c57b805b207e2624494810701563952775d109221e10c48514425884a3baa829d1411e89262657b896709d23012160c2c313120b02828c8650abe15548634f499e9244e48284f798e9a464a701ce0320a60d7c83f4413ab1e3de2201c40308254146ad98f5c9ef342c420d90c6969f139427384d1169d2c265848c929e933e147bc8f569c6b44dc85f841f224526d64da90809bfb3d24a9b9052954738d4707841b1c2d100e2018aa3086242b2551c4031bfa42f2264c4c927ed10965518425084e4162551d07d08624142282c6970a0929de53b8a8b059e29e2221d04526b22a8a209d6590886430c20991269dd741e4840842b20a52a9655284dd09b62c2a552cb0509d230ca551c2c30582186ca3b4a95ac823baa2aeca8d152a2a942ae8aa29697091c26884e7169545568809115083e4292539c4d914e54546a809045060a3c765aa84d3169539367928f1d1c99141634e86a10a0945269ac904522a5451e2ef833b28f61c0400e5141aa6e413289cc43108323dea896c2e52c01449682284f4a1fb465c44c50f9810a50f2871c69d0d421a8c28250ad883642b241cc83926c543561d4961d09de0eca4c1cf2b1305246e45e84c49233246448d955d1d2d070e0de81c313554336808841f205542de16992209dbb26f476e8ce68dcb1b947f98fa4a16b077436750af861e071426580cb0061427e4418066a13318f493b509380ae53f2847cfbf28de3f5a411c09510453e963728fa48a4b1494846d1a30fcd422e2d5926a933b0d24498801f0311215642a899ca10f38bc20f8e24884344142108f06a0ef11dc5614caf80e607648f1851298ab327c62a82971589313e6498ab9052e313a625cc4b195d0d0609d834092ef25dc7f55073a8ea124a831c5ad12890d060668340a07f543c5024b1196222c9a73ec3db18a5268e0df89a29cf739ec1dc83bb207d39ee73e83b71cf5374601d80451ba1417680885f3aa6e3ce2162c5f3058a11e42368aa297cb4cfc5408be4a0af339423a8ac284a7556c1618253058e00c40dd9055837a019a827c091017528fe51f8a42a01f41f4828841f20e5401e110951a9fe708842a54feb84d24edc1374fe5802a0d227edd5792bf528fe2338a3e9627089c5894a9d9ffa54dc798497d819e1b7202dc05b12fa2ab41668a9c9dd3321c774482d804220b27eccdf51f97052c770406b854201ac0fa4587ab72161a7e4cebf12a53f1e26e92569f87012c45b4fc1837207040b34fbd867a019a7d8c57f12613ea6353870f0bf1161ea3a8343286e161c1494fa5a562152a7d1c1b325613e7e35387df0c893e6e00f80212ad60c3a416c01f031220b27cac0152ba93e3e31e828e9f1b20ac9b14f7d81ea098a7b3c04b2b353d56ad291cd28312a06236847915013d4e2f692469337266c8084f4f91260fca7a6c78f04c614dca8e4f4baa72340a4ccc30509b62662774cee918d60b4465a4f2f810e3f324aac95508513cae6618c8905a62caa63ecc7d193e0b345a24ee39272089cafc4ec597de304a652d5471d890ece6528ee30765249628a892509e91f663ec807a9e4b4294a9b8f6e9e43049427d498b93163cb278ed5371e373dac20f8f749e2317b42f58ae69def2fdc57e82d3183d3bce7798f5c9d1b10547464ef39eaa10547a94ef1885610548274ee9990e2c9a771c3b92abd3b560c084c492771a8449d4c8b875254da07ac0f51915249e82b90590cfa414a492c8bd0d4d209e4928827086a249a769c6b72c513b2ea2185432c853b0e2e083a49d833d44b0a8e5e8b8316f42e04409895e10221d9ce8b0766425275dd0ab2a6e3dd272bd0a71cae43ca75cc2e90c721f62750cd2b077635aa740c4e1166d39ce34792a2925b0ba44964e5da0d63aa40c88f029caf0ebc7554e4da142106c85544b5896a1a9a15dc2bb1c974ef41314e378c7221e2418c53d0a6a150c4184e1f8c82190c31e838f0695387626e84db166d386e33f91a49c170fe4702c6a10d3e188444945c587b617141f046c78d8e0f826fec4192241000e2aa80029bf70b4c6304929885254dcad889291d9d07b60f680fd26c6087c0184df7a16e54dc7be495792ae428a6f9c89307f137a60e4810709d2213a337c4ed0a2a19bc36f4de799da32741698b429bcb150cb194dd79bae37947ab83b31cb537961d583af1cc5375e72e8f4f07723da26e7c3571fc9370e0db923489f7073427d4d5b83a6356a485c42f1215309e2ad960a915b190c45646678cce309a6dfc04928a520de2fa88369b670f342a242bf8c3a0afa6d7c4af078a14d41d280270a6e10326ccc01300611b7e0fd86de9acb13f49774c1d83963e9248ec2fb1839))) (q (q (ReplayFast.packedGroup 6 0x41d2494c827046208ac0098c6910b209f40b28fc10bbe17848fa897d1e3a083c134810f0b3e24a4a58836f200e56f41ec86b92a821c02803c3cb116a246c91584f09e3b209c2988c698b4a19424bec827116708341bb44c9a9b225f408940238992008c61948279e3a08c445985a50912123c41383671f462a9454ac26f0096553a413cf1d046222cc2d2848f0912120c115834d002628944138aa504d2451c4de915118d2414a413c22b104e09a42059154904f045454a8115104d3e8e8698e291ede4ae48884f25a326099a78ec99909121694115834d00263c741d483cf09e241147d18a25228e09a278ec9991327122427b495586ce264a15dc46512a9026604c82ba8cd719ac80348af83de22ba008d34f002108563468214855b0b841564c5b917a316a709c1cb24710e062ad8380920711e448148a983de22a247ac1ef11e935961718d6482b30a5c0ac4999846222ca4a8c9991e3922ce13e88b310b20db41b383cf091605044878e29222a44448698ea91ede00d42af87e08bd3179c2f4871691672164242848b028209f41d4834d0026177c2f0822b0d72438c1ec909b041a24a484c8f250cce09bc134897702ba20e47a48e132a6e013c6be8951072222ca792caa51e49426e512820f06e2247c84d8e8907d623d2871c859069a122c115827d0bc2177c1d48013079613c482290e302b6473413486e51fd6043c41c8a250a7e246c8c1836b041a41528e6c34d1f45438e1d4826f1f470c0c829485984fa216485885309c9b0da410680669bf7083c9c5837490b321641158e4d04f924a62b1859886730ce4499485990b237ec1a68231045624a2458c63d116137ee13e80130456438c6fd4e4d90b20ea41a6801306ee167c00e86671f4537ee115827d079e216408a8dfa90b308ac42c847d0a6209a4205827d07520d3400990e32162393247dc8fb173d0ce619c919ca1c709a41d4834d079e414c8719147a136094400e50e3944a167c00e86671dd142c6189954e90b308c442c4e5d9caa3af42118eb290b3451c24a853104fa0d3400985df0bc209bc11586b9115a09a4aa794d910723974871831308c628941ec81bb0b3e21641c690b0a28f1254298827d0796004c2ef85e104de08ac35c84f1115a09a441c90e31cba4a2ca5080f108c607043c74f2f92660d2a6efc0851e5d225e01f88969bb7376c6ef84311ba539761b3836b228d06560ca8e5ca38f451480e40b9817201328a3ca2506e20ba48a3917ca24f268c14851258856554a866c14d02a23712844c89921113a261068e889163268c45850c3a19a40d284fd30105213a1e7a195372039248e34b90e29087076450240d989c2036233dc1d9294d13ce49182c684fb14c413e82691d0e3794279826f09ee4fc40788843092a5364a5c9475041a19ec9a283708cf70d3498a83350cf6430a421c26904de13dc9d993f101e20d34009810f02ba1214205909f041e08144a894df0196210c0c290b0a13f0d3403d95dd21613a1e13e826f0456379413480f104c6411427b93f1069a20e48584e139e924f640f887210db201e4551caa31c2513ce13793f104fa09bc2798de526fe1ae49d9801309ee0ddc2d1820d111e4d84a3a8f79113e449a279c27d04563794137826901e2098c82284f2918f48a410544f389e609a441c8402918b04c4372c63d116109f6298827d08fa23146f2826f2a9e09a49bf93f129b2464c02386e5049a231c107828b27660d3489285351d0e3ba48298c6913693a1e1a683711dd2414c743909f096947160558ae0a24b0a2c9d980132a3a4d8449283b31f473ba482948c7869a168c9b08ee91d0e414a372c26f118a553c023822b29b24fc46f2834d1fd64114b0e84f50766314c6f38a9c84fb09f4137853084fb231408a827d27e20dda2ddca1701562c4213ec8c70dca1a5c6f2807b0b763e8c28d81b504f93e8e7d18fea918f1b9434c86950d2e37949d993f306ee0dbc03d88510b76231ca188f4d23260d2caf884f49e9b0834a3a48c7a24a3faa372c51927e60ddc9f9826901e237949bf88c52766004c2d187d9111e214429081b3036e1b941b783f71e9a190c7ca834a918b37940098531091607740b3812f02ca21a47f589512286087c8929204916722cc107859f118e231284dc59f040e083a512c37113df4e2c10749e3a136278c51282cd13dd46ee1698a26a36f072c05591ba9f473e8c28d45f786b2434a19bc3370bee0fca88ec3f707ea17dc1a44e9da23a10d420d8efe86033a7422d4195832a0c028d2cec71ed6108c7ba51a3a23a44042118f02a23b3c24883841d2229338626a8ce0a0a33c4c8978423223931966328e3c9ebb38947b590cf2572440a22ec0f308b93d66884910f083643fa432d05110ca3d742a88f58a33b032c1fc4e879d0e41348cbc41f20cd4636173825aa307060448d49338062032c4995157a2ae2c1a8bbcf45032e397a8b7d36d03e545660db8520a2af2b6c57c8a4b1ab62bd26c0cd7d1b0234728a0ceef1e0a0d7c6e25139a85a53a2893c4f30805427e1f585f8832b06540cb8e4e84b306949cf809d04b138c671e841f1c61405684f8030921f243c26e84e91a092cbe2f68b6a89a3134459584d51975134626884e7165d3bc67789014a0b3122c1b94e879d0e416225ac5150969430e1d98e4ca17f110c0cf50b19c9a) (ReplayFast.packedGroup 6 0x466216ac4af05a9448620480272bc120f696e883d086a1074890490b8852242c15d8433225d40de8e98dc48ceb0be433a4ecb8bda08fa5f4cdaf231e005c00c8eca92ab025c06583a282c304cc0488160926f05240854395a9b202ea014c02907291f4e3e98936918b0bf481b41a38ab6068a2dfc5bf2ac121ee43d88c489ab1354921463f8aca25520eac4db03a90cfe31f833e91fb05fc5f440f980ba23f204cc0f9013119ee0ed867a924b249427b4253834a094a156c2ab05593d2e8da8f4aa1fb515c8934421877610827d2c1a51f49268617389a0872b007c1ca4e31a25638c27edc57f1fb50cc687e8330a2bf061c336951a926f18e4452450f8d6e194c769893683ab075423a850e9ef7012c8af45998b461662767c6ab19b539760e481cb039a272a4d3cf71134e3d7a728ce5d1ca23c2420e8eb49ca3106c21a8e509d93106c6e345f9aaaa17e4767841d1ef517e620d84351d9116d62da85f8a647131c1ee82428d6b334c35a8c90a63f08bc1374541852e150298dd31b0d661abc675531b99361aac64f52dd907a41420d1c3b5010e46cc0d185ab076a3a3c26b926aa38f4f143ca51ab82a21f828a2c1511f0101f623f807c88a336dc2288eaa9d03432c1ac8e229c6738cc891835921b5137e74084eb09be2cc2740ce8119a943962b193b30b4d41061ea8da58c9e468402392e929b10ebe6db8e0d075e388a47acd3d086e3692440d17d11ea51d2231c88108c538fe8608e3f06a6439281bc1e92775404e1af8e249af304e41464d779aee471c8204d779aee40dc20f90169aef451420d90128c9f08b43278d7d1af2107c96e91ab1aed4b7632793cf008e09a48af51ab8c9e4f3c17391aa9af34f3c1738d79235709a41814be59b4a10c46ca464f97ca193c18f93b097cb353c0fd820f03821a6c0dc86a3063e364429081671ece46ac8a642c597ca0b1235ece372c49149e1b0852b0a4e165a330c6bd27b50916330824525b94c6623b8156a133081c84c53138a9e1f8245bc013116d4c3677c842321b14c1e7b3820e830b061c0c29298914700fc9d240f583d603d414488a300614c06132828ea5ff1394a904c7d84fa49d258acc7d25fe2c5458f52ff85a657ca979d1b30e3246442d580870712127427852f1820e2df2282c50508b54bbe151939ea5d305740ad904ea5cf21bc75f52d9807e4204296926aa3d7157c8f552d58aca4b461b495e2a58b15541ac80571f0116561ac8594a58302148b086e10fd24d3405982d12c15485632e82d124294afe39b876305ad4ac6ae293dc97bf2fdc5ef8a7c8d17032c34552af87ba4e7c11952ad80ba083a950cf8b0ab6445a94cc031040a098a948c5ed29f10eb679b83ad1e814a1656895029fcb0c6418d85331fc903de07b81c4a507161c98a4e8f807e4dd48cd4e8d9d1a3a3a93ec17118d549e686f8402a46b46bc99492fe8aeb0bf42ba5159a46a4562921c173248525c63958970a4a31f2c0d79250a4cb131cacf52618c721d0292cc587298d456623e83352b4645641fc5239818a45fc0a786e687cb41ec3b886ef0f460f9406a5235866a1a64350847d28cd0dbe1b783769f5317047d4522d8b5a087275bceb724e545bea95887094bb297464c81d3157d29760ed8a5c9c0f157c8b74d459afa34ac6a28e071aa548ae9b19548804b45940124bdf852e2f7a914c3b72cd543ae9a08f889f8705940ee8fc29adb09948b34d619a9e35b46868d60935755c423989aa9f0300e4995482b905620e274bd38b1f02082a19fc33f08c12cb659989e7165a1a1c58e4e33862a38ca746d6131d1a3a5a490cf952441104e55189210825066e0e580ab0335391659680c915c53886722835506c23882722d0eb06ae3912911ca5105a62a7a910c34708fa0d2a2c1c5832a813a76717911906b24362623cc8f1666333481c8cd895633a748d1445186b23a6207bc45101ed2a3e6238ab102562a3a101c5730405449611182329eef304c60885d3180d10462088427220d3bce8928f771de53ac60de95052b813a367588e8ca24b449477947df8fbe0d22707c4151c1d4876aa58f509f0f156c7c350d589de435440d50259af210dc69b4edf9dbe40942119020a43714ccaf15219868a0d0c00a958aa42f021cae3520fac4e45f2806c34d23194016802900d083e3ff2902c1eb00ca00c2279c1a509e54806647953119a147e60fd8d4f0d9e481c39c51e386f250ea8efd4752c7a12428edcb312a622c72231c92308c5474e1a98ef8a39b2c249a0850ca31b083c75f942e9d0b12dc4d94987930e3a128a8c67f0161253629f85370b4e25327c4cebf041d3e1e7c58f870aae3e227c5c5550aa2153c7c55147a232440c2118f04a0ab071407a80988bf717eca3c4cc7898a415476a4a7394e6331a433d18d10cd11be612846f1865438ea128a4ea16315c43f1409fa3ea370c04f509b997a1a7476a48c7a726231a13ec22f04f9268e4d19098a00f13ac4274f1d8dbe082a726c123050d210e4218bfe9c6b4d8c10394b0923f45f448f8494934723d448f44d989b230cc2728c1889b3136426d8c1e925353648d0436f89420dba209c4131c69209e3558b5a84fb24a413e8313078e004c2ef8567045608c478e88b1104e42c41378dc323ea043445a8dfb013e3934018427d84fa209c63447e38aaa1f8c2cb497d9346)) (q (ReplayFast.packedGroup 6 0x44846c1832f1a3d354e2158d7e89fb09f46d392751b2e10c46bf4385875208ac1178d331ab235246ba803f2bb21c6439091910dc60e14a018d870796365a1d8c47f0d6e0ec2197c4ff09fa015c1a9832e9aa313fc6a7c3872ba61e526a5c073101e4a540aa416182c23e626a3c5c30bb1351603082051a25350e79983bb1e8135067b59537214134f6a178d3b27de0c6a69dd42f0102492a4cace411f0a4b1487348c3918626541da83bb082a425a69bc1d72b0534d67d380789a630c3c1a24d2b835e203a0cdc6e90e0a066a694c8bf23fd34962478c689a470c3c6d64d218d5649ea68dc55b24d207d241ecd1b107a3c3478442b182e20ac268ed1f31e123b246e54d1b907a4144784841b1e15058673383bb1f59001600281608e1f00143874d19800a3df24cfc005133d03d600280f49a2f00149744823800a208a282c0050a0934560028fa88fbf00143ef4d13800a4152264c00509913426002904e838700140e14c45800a3de2466c005119912d600284b4933b00144ce4be9800a42ba3ecc0050fb12f960028f9e926b001449a4ac7800a3ec2416c00510592a360028f9a924b0014492495b800a3b0a2e0c0050b81115600284549263001449848e5800a2392265c00509950c3e002830e8973001425c4725800a1c922ecc0050bb11e3e002878e8f0300143c04761800a1d82048c00501211d36002874c8e77001439d4739800a1ce24a8c00525d91c0600287008dbb001436e46a7800a1a9a0e2c0050389195632a847708d22b1a49bc36128bd15065478cbf191231142a08aae81ef001407b48f586ea501243ece031bf90c16182895090134304a9b8f828be3015c4044433886617c2427d0df000a0bbc3a6480f83a24a721f2c1d70bd603141f286d28f6b00143248fa88f2350ac8a8806e8eef4334a7646a58396073451446a385b2598234dd4e316bd10b6215842d1e11128e1a684a2875748a487a83ab2225198694780d48c9f19f4b0545f188623c221c0c565231d0ba654582d314950b9e57a8bdb05a62faa16ed337109e203c07f895a8383012c02383e0837315cc33041a39dee41aa002cd4f03f600141074193abc614dc9a24011a5a621f2002cd470702156c16e8011000a070401f91b30e421bdc37181b926ce0ea417382e9032635040d18d3a8327156c6a781931a42362402a810512390ba601f80b31d1e003c6b38d3b126e346a173c3a905ce4e7c9cb8d5683830ba4698400585d234c40dc80051ad106e616e8f67002100166a38381038206e40af858d05ba004468e8d3d000a36142a9c3c526cd00162ad8d4f00aa4eb48d987210dc61c643a49165010e0ed448e960d000a03846af93651b150e066a382e905ba004468e8d311b4200e41178d7310b607c46c287210dc6583c9a48d9485ef0bec043879085d300442b2940505bb0b7400881c10d464f241b4836d0b4a11846c88fc122990b7634d8011037214841b693c884933974a8f90e283ff0f145f441fd8ac201040fa872107761c743f486e30e3246146d582dd0f6904662a9877680234f246a3864f1a6234746be86a503fa0044a9b86cb069a36446c08be5279a23d422680f308123f6a008c1191a9e35f42b0801105ce0c24a03814103fe358c6b5827d1d8907fe1748a890b4a4cfa0fec0110be235f208ccd7d002207f42f88d4f0a8e0eec8d9871d0fd21c7c3ab87210dc601542b0804505ee079408c8a8d01fe07fc03980d304924ad436480db02da0e02546d0bd2049046637182f71a9e079400b807f004e4ad43648105217a046469b45f184d24d949e54381842246cc38e87e90e3e1d5c17382e9044a392c2d485432732176c35584e91ac24dfc44391e9183a2fb2124c2e7273e01fc04382251ade16a42a191e9277235820ffcd4f05ce469c057814100fe089408a854326fd07f62e480110c9e08ca008cd7d1a8e158402281fd03ea1c743f487210dc61c648c28d231a3203fc165864f0b1a089c0088d31077607fc1248d130f6a4e9416ec1cb05b909266be8561008a07d4390854707761c743f486e30e321d248b291850b9200146a98d4501a60b720ffc3bb0ac201140fa87210dc635441c087b503964e92002cd4f00aa0ba4139930503fe14a429585f1273209240078005112e01cc8f08a8c802335f42b0804503ea1c7c3ab8d1901fe16346a78141002234a46868d2a8023158402281f50e3a1fa438f87570e421b8c38c91851a9e0eec69a801101a60e0416e8d0d1aa50b761dd918b288a4d343da960b09d21aac4c69317266100466a782dd05d2344c6848d171a2a00446924d359a9e469c6d58d128703158402281f50e420eec3718719230a35441c0934d29821ed2691c22f1b41346617382e904ca4be23fac44d2bf507f60fe8d7d1a9634d20fec22f1afa07f43278d19037207040af82cb0b1a348c3fa82271aad1fd62b0919b0e3a1fa439086e30e32461417b87b51a86561ca22934d184e17b435584e90fea181c21b87fd0e1239744c64d43a25e353a691c5611a9e3a841dd8d231a86015418493ac8feb15848cd871d0fd21c843718719230a0bdc6a787b50fea44be6918d4300aa0414b0447f5ab0e51149a68c270bda197435584e90c0e1fd48fe4d459afa3a846a2464f8142193c0fe470f8e1e194a895c51f26450fd606583f4a24311348905127876a) (q (ReplayFast.packedGroup 6 0x30ba3b0c5d90ec12b3e94d8a6f22de2b3a236cacb08da2b4a61ed4550ba6313a5bec6490c8e358a11acbb717ae27fc578823517192b563578d06920b02ac9858d3302e231b2431cad519ae01cc522479585ca17b465e46f583ae45ba2fbcc1b17ee45bc5b1403d807a1bd408580a3287915d665b8aaf04fe32ec6448a311972330c0628f20872b38a42fb911081774d7410093c7252e4d6c29b80bb072a10342ba848b29722ac22bac2431f4514ee6ab9129086a3c3a1cac0bb09e906962b8857481ef3b1c2118f6a817706948b5853b22f2012494b8395270a02ec43193c70302023c3ca80f702f212249af85308f2b145c0bc90df090a077a0d2c22d034a4a5c024820110c64e1405d93c703022694482808f0d3a186c86f80f725ea11f40ef44b589b23e8a229c3591e0908061b3927508a6080488283670101114e1b3844d1fc908061b38081063214cc18d8015069211347b58367252e02049b4820107c60c64299831b002a0d24226910708a6005cabb8e471d4a1e5487683eb156212d427b4795870e1e5439191c70f9e3c3a441c043270d216634c83f68823099405a40fd8b7201ec32840678aca4d6c07e822d002656741b68369009202dc106826f021a019a07ec5652b3a0da41b6822d0b4a21649ad83a922d644f407e841120d244248868f6d21de443c3408e270b563522208d16b009253fc135c4112202105488a40fd84d620f407e93590c3e102c93192f704c5019e01881131106370c0334b4592760a3a5a1c67d20d525264a485d8968334f4a178d3b06360c646d784b3003214dca514b3f950e174c5454ac9952618c45644b3b8186035c91e92c29673121c86f4b2b87b6470413f4b1f8ab63a3a587c0130a6614f484c4afda962258a022c4eb16fa49ca020c041007601146d84881a8ea081c4404ae5987a31aa55ed1130cfe4452529d0ff221e108c78049e9957a14e455d492f824a5212450c2051af11a0e09281d100e648e230ac4e919d909fe5a0861504fe294c4508b0f163e0a5c49787710f9a1a0cad089e891431a0c30a8b1f2a620b2c58a966115f922764a491fe8d071854a9f827f963e18545a089e9113a22843418b2b04fe4c84a9882cb16722c52341cd25168509fe30a8b4308f211b45298683167503361fb80cd04fd20362d08e0a8c2b2cfc5a18b4113d22b9459585a509124f9c5298b1f0d6e2274450880d1da62cec5878297125e1db43d8875105062d1413e846b20760164944903d0ae218546c2c5cf1b07172c96f4ae59b062b949f38a5300e62c7c35980c32b56496c2c682971da62c3a6c1d3e714a601cc58f81d30d661194ad48b0f15fa2b942f6877500e2456c0fd876f1cc2497c1268b149b030904afc468396824f9c59f86830fa21dcc4f486b32b122c54165889d11422ce63768ae48d0704cc4f4875506462cfc3418b39233e3604595468383ae1acc06285eb28323d54a1c87a50ee656243418b449b0311cc4354cdd99ba119c6724d7f881651d48d74d7d83b259a26bac8e5133d35ce13e82329a8f351c45f4d6f976a2b948f08b929ad71cac6b4cf1d041d0d6e6b4835d06b6390a6b4d0c506c238526b3cdb706ae3a62660d0771981358e35388bd12b50eb61d68f329ac341bc7a28e8325e6417a624cc3b236231226afce2f0cfa38b26acc4972a1612426abc41b083a3c226a2c05d1a89354e02395329a5b34b43f34d51915a21ec24b48099c7e20225f2c45317c9352601c8d1a9a7f00843c745fba2ba5682196c32d0bf534ce196912c855b0cb41564d1f865a470a678c32d259132f6196919492170cb4b18488b865a4cea40cc32d26a91f6e19692ca8faf0cb43eb4711865a1c420d8c32d03611b3619686cc8e1b0cb43864693865a1a4a3eac32d10311e3619687da8f0b0cb43ea468b915e32f2214c85909350aee15d8429121610cc78944ff865a04ac17187c90f8a1ec436694a500b113e670e8cd509d22cc21c2c57f111657ea1c1c1dd29fd0cbe2438114865b0e141978da71b4634cc19687851b1a13e46bf842b086e364c69f80472a8a345c68f8db3075235246c383830f1a47aa27ccda7070a34cc196804907a245ac18d85651a92367427f84f91a7d13fe27f842f1b260d9c68f92b11b0513e61c28d33065a45ac2b2853b00920f4418d8da70f0a36340ff917909fe13e4aa280f32326345c002868b03ba19446784785883e10542118d7f1b2634fc02483d1072b345c1ca432d9b2e0cbc6d18da70cfa0e146998431084e10d46bf8d931a7e352468f831f1b3a00e46a89577069a0d9c6c1832d2bce1e126a8c03907520f246c385ab1a350e161978da71b460e146cb8d491aa210d469f4d51884e364c2188d7f1aae36346a88d8303270d9c0c94d51886235fc6a884271b25354627f831f1b3a4ac468f43859b4e0cbc6d18d571b1a354c6c98d491ab235fc1dd84371a7e03cc6a88d87081211346c183852a6d35666ab8d8d03fe35446c34d539aa6355c6c681ff1ab2361a6abc41f1afe35646c3841b1b2e355c20a8d929aaf0f146ab4d5989fe353c6a44d57a6d236740408d1f1a920d341b3939d281a360a27ec4b301ed0e2e3a68c452406113c25886a6870b0d4c68f432f846234cc6d38231070a09f493a8d531b4e13f413e92751a92576438c822b1afe46443bf841f1ab2364c6c6838b1b0e) (ReplayFast.packedGroup 6 0x33407e820d03421a945b1858d1dee2fdc8b78ce88343006c00b8015135e254c62940fd8096005410780fd040e06842ba8411021e21a48e884a3180d10460d080fd041e07ec06680ff0a62092420888d9162a104a208c1a1019a19840258411162a13d4268887c882313d40d080cd0a6203f4a488c430cc2012c2088497069a13446f38dfc89a3185413f4411a9220054025841106ee13446e9884a8aeb068407e80cd0096137c298905719ca15d446c949109de090c24a89bf1bed15d658a9531193906860d084df821e0fba0d0c66101fa083c0fd80cd022a598477484df049203fc0d08b9f101a15d459489e5104e2cb22bac575196920366598575164917a612485e88cc303f410781fb019a012c02380ff0036005c00a82cb045e0fbc4d782d904ca09248be8413237a17a62f481a18cc21d843b887690e12475c0d0819d243e02ac0d689f51d9628823b0c2f124be2b52330cb5716b61abc178876b0ede200c3fc9521087e2b7a2f4c2490b9b2e7c5938575155a32cc6548a2f024a24122baccb11b1a4c2c50d44df89ce13945ad4413a63609fc64e861505e21dc43b4870923ae067490f81ad18f23b2c5c2441186ee37dc87590dc87df033429840fd819a03f4298801b002e00544d7839f942e23ec6298c5d1622177462c40fd841e005410581fb019a012c023801b002e0e7c07e82cb05b6006c00b8015135e285c47d8c5318ba2c442f680c3047e139c46e8744873f082c29f853d0a664e2c2f180fd044e0b6420889391512480c1d284f520b220442098c0681fb14fc29e85330bc608cc10880fd016a26bc50b88fb18a6317412491ef018616ec33040fd84d214c2066c01509be0334107820b0c6a03f435b864c81fb012c26f80cd01fa13dc00a820f041614f4299938b008e006c00b85e3073e26bc52b83ef044e2bdc512942f096b38fc79543ef81fe08cc16582d9127a1aa4232883714e63e8a1cfc4df019a13dc107938b0969091e77192c6819b03f432486470fb21694066820d10c203f432386490b4216742c684df0096011c019801b0032005c0b4824710364704760839f2c4217342e08d6303e2224ca2185e50b060fbc38c860b101a2624472908114ae204c5aa8be70bd232da123c5a5019a03f432386490b4216742c68465009600cc00d8017002a13dc12389830b82256c6b188bf0b06182ca8a94691aae2b4c33e9155135e25ba123c465009600541238f6f214a38a4a9b835322aa4d0c8694247a63603fc5398247162e498c58a8836819b03f424681150b4a005407e847f2682123432386490b42167426f84650096011c019801b0032005c3ec89450ec22df449a80cd124a22f48e0857518aa5454a34867d22a925162f2858d01fe1f645aa82cb044e099450f839f1289287e2f28e050bea287c40d8944943f510c8e089458a8238e412494611ade51a42d68a1f22de25125aac2690466392c2df82551125137e07e8047003618e426f820d0b3a16842d28649112a51d4b1e8e61036a06fca2784930a3e204c08a8251117e37cc75c89250b7e08ca26fc63909be193250fcaa11452325464481d1018604946a544df841e081c07e86b7143e137c08a4b2d8ba64ed22f4c59b0c4617a226fc04b002a121c24784f70946260c26f90eb1f452c5e0e681db13d7075c4f54a1f809603f443286b70d52083c138804701fe00cc00d8017002a26bc3518a5709ee287c539829b0eae1c7c0fa8f6e943f13dc2328837162a2c5c40d89bd04fa3e8c2c79154906f54c417887710ede1c243fc883704fe339cafa8c76906f17dc50f883716a9287e38488dd243e287a41bcb51087e2bb22fbc4e71a210b762d2837681fb012c07f801b002e005463481e1122e03f416e89af0bee1adc1d8872b239a32e42a0846b155d17de27b8983005a3baa16ec6510b1a09fc77b86a50bed03f632885a10b3a03f402580470036005c08a91f527ce435427b885326c2206a07ec04b008e0b7427b881b01fa0eca16ec0150036005c4d78249122e07843288c6900960064aef86b722660ec46d784c709ea1cac3ef81b3126a473461e9455189e20dc335819f18762cb435582dc9c7f206c9b083b29c3b2fd4608916f16c138569f381149877318454b82971875380e274888691ef1adc47b4dd3a9220b647e44db180724cd26d7c6b70b421b6a6d3d29b141a30bc37a8b6a9b471d9ca084da197fa3014a088af8870b0da41c24d9d806a00fc6ea404180824f646e980351cb5026e27883d88063032c018809b07ed365e7b7803f1d5104662b881189b2b075c40b4d15a65e026e04d81c4873f470440d839f1a291fd61b587f49b27065c13f4d91893a4dc240bc6af102e3bd26c6c6ab0ba6401a6c5c3f307ea03c4702493b927643f26c4c7e31e891d4e1c78f4e84071d248b28273281e0034101400782a209cc14f87530eb21d2436c80071fc112ce226913b09664d0c02f88e51f29361e2b6856f19e126ce2bf89b29af31c443a1823c8eef53b43bb8fd89aaf38e484095149a7b048c6a54cbd815628d2591c67b05fe2c8a65dd46320b926ce1b5944e8f7f169476943a18f7e26cc1d095691dda071265bcc0f141a2dac6198c2f150a030c8b691b9101d2b4e6368ad3207e1a6c66f926f29c92b4ea988ad3160a072c5064c6d940a30045af926f17fd2b4ea988b6b22de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a479642ad885a5922141ca9f1d6e2a5a0f3d1371c820d6487341b99e8a41346428f3d2a6d05562358f0081d715941b4957c81cf1acc075829702aa1dbcac4812503ae0b7c0618711054e039a0aac0c30d66456c3a187f9101e1dd4765933d10e217440dc40e781d60a0c0aa87ad0dd6039a0aac0eb0d661bf43d880e722b61bbc3b787fd02aa5622073c2df03ae030c09282830d9a02248eb8ecb0f36079c14b880f25561dd4054815100d20ab4982872d0e52458410e91f70a5e4954364833101ce1112156c62f0af211220c5c5d3257e48b20aac2df03ae030c09280eb05061b3404491d71d960a5c359933d087e21c42e8922d0ae61cdc39987630e4e1b0416b93db0b2e062c238815485071acc37387690fe64aacac4933d087e02ac95f934c81d7030c35985ed03ae1b4c83d92a91a6e496c075876d0ed21744039875123ae3b2c2b981b90b2e0a0c3ee82ad0a012b566af8e28958b11fcaef4ac39bfe41b41b09068926347d44984ac18c3e29ca410c56f2575105e73884171fe90a4ea3a8abf24ee0a4c2498497036a208255fc6970c72356255dc1730c812abe0b88640954346cc9ce911695330b4c07e4045839602ac02248cb85b2232a1cdc01f07360dba548cc9105a62cd2547c5eb0d624bf253ec92521e529ce22695cd2685299e2a18257044929765a984671691291627685188cd33bc480746658cca19a4694478d8cba49dc9098629048254943c64a219a2a0f6a12ecfeb04b9287e241865094373e54137434586860d1429f95cc942315fcad7457d8afa56ba4f4c485081526f627588dc925f3dcca9b90a88bef26f42fb8edc855f072c05582ae919349cca2d926c908b202c96d823c8d1b21140d788c889ab1354346892e93cb223c2ec487985b209348d493d71142011c0c1961910f1215629e8854939f16947b3426b84d63d6211ace31046926fe113826e88bb009c22e499f9f4651c433e8e9c932b446c87b8f7512a63aba4c9c995226d25c68fa873892df446c88b8ead1c5a435c2a8940087230e441ed495b8806257c41e4953876a2c7a497c46b125d1a0e2388682929304ec7de412f825e057a387c551271919d631a870e83cb079433a4029802e00a24a2c6b315a924961da92f289933e5426449058ca214c2129c2d904a506160f7818490fb07bc94c45fd92e21a9a196c5fd065921de7108c6490eb011c68b4873929225dc2ec4861849a0a3241bc43f10e61fcc0508a10904f174c272880d9ce655623d7c6ad21390bd621182f48f4309fc2748ce08c8349cc1698b6f0c1118565628aa10f420b3c54c8a670596190430a8a5d157e2b0443a887723da1bb44e747a18c2a273c5628aa1157e136c92b4663814e173c3f046158c2a2abc5618661891231a2320cac509d209fa30acaa1139e075c5608ac514ce18548b782d304fd18564e78a6701862a840eb8ac10b1a2b0c3258abb08d2198406b86eb0dce456c3d891d70ede47bc92f861504220b2c320904513d22a42330c58d15822b0c3258abb08d2299c2f689cf06b2198454892890f66083c3a192e48cc3299c56089cf154203f4320cac5059e29f43518a988c2b2a8454c85ef158917e6a2d92728b9b015c99645bb85a602ca273c04b133d000e00185a509ce000c4c9865089cf000c3288489040202ec1a68edd1ede44446cb947d21a5137e2058ab080074d9c26f8003040213dc76e8fa28007137c1008465060e123423f86b726ce020432688ed0c5218e400184c716822abc5478cb9088e1ebc3d484390633041c13f400389be11fc18d8019063214dc86f93670d6e193431c8081091a02ecabb82010bf2139c719948914fa307c7288d1d09d214ec039800289cf522460344dfa6ce1942229c4531df10fbe2af855b22350abe2e98d20851f42247cc42359c22383c70b41a1818600aa0cdc4db0dda48c2015d26f2b42163401587c481fb030c0eb86b32b1245bc3b4858d0057475c015820e819b17b437386ef23ae1ff4765860703f63b42022c0c310e6035437787fd10e232d200dc0cd01fe006c00b801503420fbc4d78249008a314c50b88fb162216ec57280c309ce03540b8819a808b0fbc0228251055d011607e820d28ea005400d801707de26bc0d080cd0096011c07f828f0c82137c022841104561852022c2490b1a0b2c11a85cd16ae341c52280ab008917364068b9c846b0b2c12485cd0ec21dc4384916f0469137e106828f0c52092458a931b193a1d843b48ce9176e33b463d85ed11150ad61a69052855f006407e820d28ea437c00a801b002e0fbc4d781a1019a012c023824104ca137c14981bb0cc233a402380cd01fa005400d801707de26bc0d08661162a15d4119821104fe092415a925f0ed21d6c1578c7a8cc315d402580470cc10ad60258047056a2c542ba8661846618569cf91c0856b012c0238017056a15d613e90e4856b08cc108939f256613144c38c9704fe28a46318b9302e6198c15a44df8c821044108822b273e137c2ba8ee9130e32722bac249190e261c92f827f0ed228ec8eb875b23de0abc5c244df9632261c13f8c9d19d63adc63c41a1819a068416c853089a3119456944a3869a47320d0c0fd041a163406680470342137c08a824912a6285c47d8c5d0b76030c06a86e70dde475c3fe91ef0c0608443d04411846635ccad741a184fe) (ReplayFast.packedGroup 6 0x290c54c8bce857315942c085a6855711941068650854b08bc23282a505560ae4a74939100960454a6c8f9529d20af41888227188611948a6811301de0454a6c8d6d03f607ac16580ff271622945a4869d098e0b242f442bd809635b4919822703d608b49c588a51c3e24ea15cc1eb08ca012c15e845d02250aae15284650596012c6b682ab0aca0ae48e8886f06ea334c648890f25350ae611782a505561594299846503d60ae41ba89ab1f86452c9c442b98a6e464c299804b1ada01941a48311045a4e2c1388869147e297466e80ab082e397c7568d2d1d490aae298804b1ada578c15582d5232652a49c582b885ab578c2329391057b012c6b6886e8557578c23282ab2cce1d2c19d833d04150aae91995e3021a012c15c858b05550ae62329390855707ac03292271c0a3cba152c465139e194214ecd2d220d0a3e03a820f0aca0c7c147826500ce0a747d5902d1c4e443c7f78f6d23d609cc38c916511324b44868429d863e0a7496a82a51bea378c6f88e191baa36dc139803f1132349c3e142a5a2d20a9479c8f231e5a265c00342a58abe07d439086d9054a3e446e78fa0854b157c0fa871f0eae1c8436c87190efe0a940a88dcf1a1a3f8a152c55f0e66407ca03846b23590a762b290351c5e3ebc7fb916902a234343ac86d92bc60d347f0428f939e14c2130c46f1515087658f8f7a843738b44d88dfe84334acc35342178f021882101ca671fe609820c7c2bd057209a203ad0ab1ea201d47df8227045608a482690a91d16010433f90810a5a183c93590a10752470416a881a818f01d41158fbe80eb01d485480c7045e4132085d4b72b763112063c0752152031c1188e8a818f3d44855855f00ea40446bd803f010a576438c87210e3e1c6c8c286e30fe21d5c360810b1d2247dc10b85290a5a16bc2d880c7214e189c2c986ab0d0233c430287fd0fe61e648eb83bf01664e94169880b04ee0a6a063cf512156576438c9185021647dc84a8e910b521c84371803f00ea42a403d8851018d042e08582a31631042e1528fdd05520a8c7a890ab2bb21c7c3ab87f10e324614042855f00ea42a480882cb1af6042c6f2825d04e20a6c0c785ed0bce086a0c7c2eb059e33c43068626821701d485482a304fa3d4485595d90e3e1d5c39086e30e324614042803f0abe40441d4960d0166500c9d2818f059a42940cf83cb212a201c061829b00d611dc69e40c78752500c85240759c1a031c745829d1ea2080c01c855b03ea1c648c291f7212a16b403a80c71d163d4401c855b03ea1c743f490ab23d20ea42a240c79ea200e4101855b23c901d610185ad1ea2156c77780431c1a404414781f50e321c8438f871d230a1bdc36c87570fd24d3410e821923ee002c00780c7011201d408581cb1a66035437386e923ae1e5c15585d70baa13941e042ab9d9609d414f426384e252248d742038546080c74582ab04c61c54850935f22a51c5685584231ddd098e8558f5105560a8c078871525f2098c132860b209a19fc70347158556080c74580470b5a459c8558f510fce1c743f4871f0eae09c4132904d23d20ea402390112156228c38a90a29147105414f90a1028253fa40ac151053d1c5602388752a9d0aae1018e8b1fba0a9414ec22d2099080e85582031fba0a747778f51007e0284151855b0b9207d438c871f0e3a46443f887570fd2207c85282ab209a19fca8b893f21410aae13292f904e2404414f81411025080e0428f51007e16b42ad81e30c2207d438c87230e924044101898921421c5446284ab01d215ac027896b1f31080e7a8934f053a00fc2ad81f50e3a1fa440f90a516de1c8437182ab014217248088203033a072c5be88a2840700fc2ad81f50e3a1fa440f87210dc61c648f38611269e02842d685c90e061c1c38491d70ff220545f382030bae2df61d48b7c840717b4a90916d274a080c4054be78ab641fa5b7cf51007e156c0fa871d0fd2207c8528be70e4124fe7f49359212a47046c8429d9ea216b461e8c5504222dbc82687cf0e3a1fa440f90a518ca3d443e7871f0fe202842ad85c9053a49ac31391c10c223fa47ee429d9ea21f3c38f875701fe0a8c16d893f05463f7475b936304e20a748084c65820e30f262ac423214130f67a887cf0e3a1fa440f90a5007e1c8421190a117cf1b8c9a883a9014217245bed35723812dbe05085c9059608ca0c5c08503163f9a5aad25525f648c25a4c5190a361a5c98e44eb89d6203259fc26d051252224cdd56f1336158c9bc9026965f20bc1074b2d8ace09f4af14b29a61a433a58fc40b04d12c5e353858309850ab6b2482ad215610bc7774af5985e2cbc65b43fb871e0fea54bcb3f0c292a1657c8a4b052e2bd2481cd431cb10a0e1418ab890e306c43a28eca8cab146428d86972a0d18b6316865490bb2a140838b048e6f40b4399c357203d064673b819120051c9e0cf90528e230b441668cb48ba303142f591cf24e10626472810d03110a3e70681491ddd00968548e0d1ea23e647ee803904e60094147452f862a45ea15dd279080603cc15d4513886e40da002c1dd09020012280c0d102a50666068819889c313843dd449f8b421942236c493205911260ec851324a2240a21ec47316a510b64649411093e3ed21bfd1192206106c8884345887a11b41bf885c866311341a241e983c6)) (q (ReplayFast.packedGroup 6 0x3a3c38c82d1230a1d248fb8fd5052206047fa95f927fe0a3a0c0c04b030a459a07cc0ef075219fc7ba8eaf21ee26543f3803f124a0b4438c871d2582145c27691911fae480c1c3910707c64cd47fb95332ace050426583c0810f01d402e808301b6012cabb83a92bc614dc2a69593034e0f441e280f9030207ac72f8f650b56021c8f487e50fd646443f88389093a480ca8b8f6a83d701d402e80db0096069cac9957707a206041d483c501f2578c2a681ea8303012cac9957707a20ea41e280f92bc614dc2a6831f1ee6445c0f987190efe38b40c081932326435c21d93468523453c1128a4d11ca53620d3c083009655dc1d495e30a9a564c0d383dd05220a7488d91131ee657640cb871f112e1d8c04282d725de3f5214ec1a7010655dc1d495e30a9a0a747ba8f6f22ee0a9415182d70ec61d943f588050bb614b431342a58096564c0d392af2aed0a76abb804b2b26578c2a6829107ba0ea48d9926b0e3e16b43b1829d222a3f5c0cb92ef05ad0a76abb83a925b10a461d48eaf1cbe3ab40f5c7e70e3a1fa42ed852d1c0d069e0d381ea851f480c88241eb81b60c7c0259593222e444cabb91892236578c29b854d03e61c643bf841b220a064c8c990d708764d1c71641a781b655dc1e483a92bc614dc2a681a71eea0f247b28f6f0e5e1f943bf845d063e3dc40c991931ebe10ec9a38dd4834f1f9c38e87e9184e176c2d582291f99020e06d804b2aee0ea4af1854d2b260c7c6ff907120da3d14837939d0e3a1fa404181a720d607ac74183c90e5e417a0f5d2d920dd069e1d483d1078a3a0c845905e8107036c7a2804b1bfe0c7c836939d0e3a1fa439086e30e32464401c959320de41c46b895770752578c29b854d01fe19f483583d1078a3584741905f09da254c04180872b8e466490181cb20ce1294307819d13521c0c2b7832c83374b348bf4185a0663ab487a8f731d1e00fc169954f028201aa06dc0db260d0606703860f1d4a381c01f852d0c1e346c88240f9a2363abc87b908b1ee903be4488abc81b73d9c328804b22f6153429980db1bfe3d14801906920e241b4561803928fa054482d8ab700d6109c5a5845902ce07744b440db9ece1944482804b22f614dc299959301b603bc9c596611dd103be48282690ca203c4b0b8185163e4bdc9b18739070603bca3894fb10ee11cc33f8d0481df25ec4bc8bab19a6335c51a819b19b5036e5a58f5d01b62a4466d40dba9f6105443b405d80ea0a3c06d82a500ba443c02595931ece45ec18d910d221619447b68533075214c41328fef0c2203bc75391b325b21c6c33e86c122120f1471390ef0e1e353c86883e3289103be7b6910d07a2442433e8e0680bb08b4af1854d0a66012cabb831f054a0b2c07f829d0282056c6b680ef037a0174973820b04e245f414880ad092218a434e86a1157e0f1427683f301f20b240d340ef80960a746b6815b0282578c2a6831f054a07ac16580ff11ca03bc138917d052202b41028ebf0c5206040c181a785aa2cd46398cc9034e333a16ac909064e269a077d38b00960c7cabb95e30a66153429b829d1ada057436e80ef05960b54175ca3519ae324407e8baa85ab0c7c025829d1ada05041e095772bc614cc2a6853711ca057436e80ef02d61c9415282cb01fe24244d3845103e600fc38f806b0fe254c416a848114862d4c4a2890f18390b56af185370a6a1534299804b2b2655dc18f81eb0922464c3228f5d2a2e267c1e2851509da0fd416c8735119903be0a09593090e2ce49f38ebf07823d744b7820b009e089c077841b1f4503be1e083c505560b540778f2885ab3e0471590b11c310aae4d38451124a3a04879429dabc614cc0258d6d1f2a0454a6c86bd0415036e03a8b2d01b503be0f4898b1ebe3dc47b282f90ae215442d992de81b701d414780e905aa0834155822d04ca0d9c1a682cb0096089c16c94ff1f2a044ca6c80db01da03bc175833d1f460e941d48311053a104c22e843d0ad6082a22ec41b1ed510f61f781f30e3a1fa421e8ad51c5a4b646db443d87de10f4327865f222d10f632f8fd2882738bc86c8f751d5e3f5c17c8057007243e214ec27112c616a42098f7522360a747fb4413882638b47b98d391fe9104e7c3867d0bb61f943f787490e46503c3f38f2c874b012c8c785330a6a0e9484f820a867b07ec07f84c7078a13dc244847d049217a420942eb809653647ca94ff06ce07ac175833d062224ec21e84f10cde082a21ec4ed23063b5429e88ed08c6125219ec1eb231e13d4299909b04150bae1ee8fa3134a2d3c3d042d5845a01d414780e90916123c155820d054a0b2c16c833d06ce122c16a8311091e012c07f82eb07ba131c21e90652a6249f4424443d995a340c52180fd179d105e53e8f70878338bc86c8f75258a446219ec2cb16a654c459342eb8642243c7d142d589ee0af62fb8fa2855714c4247811481d309f403a828f054a0834885910d0a9e0dd47138d8f069a03fc88786511eda00e48f592bb104214c438c871f0e3609943a487f10d823fbc29180e90a56189c196867d0f4e10e2074c0e904e24e2a152c2ab054a0d3415e846503d6012ca74811301e62d2c22e42bd854a0d3415582b902821194025940b0a6615341168d6d25ce24244cb845103e600fc38f806b0eae0a7c138897103ba11cc21e8d031a0a) (ReplayFast.packedGroup 6 0x393c3e787191d16157c2118ea503c610d475481ff26923a6c75682fb0b561144417844d1cce102c2b992b71ce10c7689f858d063a3abc2178ea71d1616342118b2f1d4910361b38e9887f32ccc7888cd12536138c66c43f581862ea21e0c2e51af10e96430899c8707336c1baca3519222eac59a82d301fa335a1aac0c30faa347c3a3827510150c7674c8eab28fa397a18dc9371c320d5471542c1869a509c04184531b8900fe47081f12c4600fc7494285961e268a10bca19145e0a5c4ee41f7ab7207a6508820e8243257c019c27d269209f418e826d045e00cc0ca89e1160a07645858b070b922be456d80fd0bda0c0c92095f9099900ce13e831d045e09b40ca8b0713c22be411582c115b60c0c07e4027852e0a12011c02302ba009c7b38650804f008c0ae8c688047008c2d28023091e04849128dfa8047048491282ab0a3a008c00a80190066012c0248165108e481c2328487004e07a4476826d21d60fe40fb8a07181630446078bdd18122bec55881cb29020314547878106f213fa0fbc141078223b424382ab072a269c20d924b16721e0430584c32102216c33e896e83d31a7c34c8d68804f008c02582ab02ca121c4238019002a0484009856526824da40f480272a5a1e0470541e98c92121c49a8ab0804f0aac011804b024205949b48487240e211c02480130af6009c8e583dc804f15ec34f93690c8e15941e389e510a6085a011d59b02420aac183802322f6564c299854d0a6e1944243802700420d240f49111222a3dbc86980831fe23c0c88987cf05f215c430880430e3207dc38b85cb2101009e32882ab060e2ce404191a280470484155851d22f60c6c29994b70ca2121c1ba8383004655fc1c68304804704b401080270556147401180cf12a10e0e8bd853705560c1c59c808315610dd6183808304d904866928121108e1b3c1558165090e102c903837523460aac28e830486eb1304994861d1a310aae1ba85a505550dd6155848f0ca10cf6437922685570aac32882ab0aca578c0b242ab9b7e131c2328487091a4d24155959b063e4d9c00a8019108e0f1488e8375041a58f42df858d04660bbc165948906790dd615585650bb21234009859d117a13c219ecda70f3d0aae24382ab06ea211ca5b833d07f20f141004375abc655dc29983c5296e55fa155d349091a121c6df921905560e941ba42ab9b7e0c1c9a480831c8e121c90c814105563dcc7af854f0fc23752155cdbf060e020c7238555090e48640a082ab1d321f846db42ab891a36fc18380831c8e15542439219269205041d282ab07050e961e281ff01023d721c1d0d70fc238b2155ce4705562494a3e90ca86eb3aac20b911686975224433433d87ee55fc90d884682430c1c041411f823e048436441b182e206c2196c35f00e90c9e2899514864333dc21b9140826b51d4205813521bd0c6603a8419086210cc88393452a290466183942f2a6e3dc408c8f5e85b701d47b98f451eea4874793850285af433c20f90d885ab01d4ab785f28323064477042c9987e54c462842a585b60c0c77342a18632185214ec2d309d50a4614b8b7e851f167432842479ea659a45ca421b89fa10320f5c639264d03ee39d8d3101f6103a0d3ce8d1186447a0c2c0f3109d0606039844881f324f410740ef82b605744118d451135023eaa78114810f37fc7a28039010e41b41a692bb1bfe00e4295908120e1021e8018dff06d2416c02b831f20d20d3483893bf1e890016002808300ba09f404380ef168641c2043c0ef20dd0016041805d00ea03e404393f31ee641bc0c2858d011e3ab40028374811f4fcc88d855523361c6c360803f1b3e0d3433c86732576361c291408780ea017404180f9030206142c681a706ea0014043854f27e6131c1a6808f028207ac6b88e831e8a41c401a91b31f02539c338867725761c8438d805301a615b42b787b70d821e143eb85230f8a1ec48f6844b08f507ae2c6854f0cfe3dd4757803915423e04390871b00161b8c360867f0a9e40d4291806b0ba616ea047d3f3030a16340d38375000a153c02581eb011e0c841e2853527e6012c27a953329b2091a0f5c181009653fca9981eb0cfe0b447ba91071b623fda0f5d071082a419a047c9950cfe3a0c82f89531e8900161e896370a6613dc6d991a112524e1404793c1000a21641a541a7a7e6086a0c2d3f3034e07ac0c2836920b619fc86c4185830a41b20f5d11706d2435a0d3d3f30096069c88691170aca4ddcb1b83211c5a0ea487a8ead006a41bc81981511b9e1b5c36a87570dc20a84169936e834f4fcc043821a830b19fc88c40878646012c1ba85652c6e0c840c2808720be19fc87b41859d0619fc75740878096015c0434181a0d219fc8874087869a060433f8557010e3d120c0cf750ab6021e0438f8081f301d402e808301f2060433f836d22320d9c86c93f304360d347ba803928f906061b3836d069a41b482d85711b1241b207cc36727e6435c1b69117069a03e487a83c501763dcc6dd947c81f34fcc1b6911701f215547b940f986ce4fcc86b8e2d06da445c0258181017603e20c0c36727e6435c716836d222e012c1e880f99d5a3dcc02b92c5010f24740a095d08107017403a804b01b60c7caf195772b2614cc2a685350a6e0ea4041808701de0f441e280f922363ab47b990f503e6))) (q (q (ReplayFast.packedGroup 6 0x9f41dc441780f60bb412f86190a7e09f499383b9ab5e083a1c5c07b05da097c12d85370a7e47d4115822f09e50bb613e80192b2603c403d91af05d909861c58e6a80f709f4130807b1da614c21d9c207003901ee0f580e300f656bc2c08b0f0caa0f3c6bf811505d90986118802d045608bc2ef85e1089224142c6820d112a51d493b81bb036a2b1c2988917058e295c06f8af51b3a0ecc1308a8117de38721d9d02d1eda443c7138fab21a241a4636855f29ea15e46aa8a76818f4834ad0402d805a09f4118822b045e31f406381a301be13dc0dc83b3077226e485f9154876709fc4c181971371068e6f293b300f6104420b85b70bb100b663e8231045e17a4328856326c200b426c84f70766068a016c5e90ca2158c9b0827d041a08bc63e822b1bca4ecc118931f04d21834265825d0b9a53342f991f50bc60ecc016460d803617dc27b902e8be7533485645e9846231f413e822f04564ecc20885c9041e2c240fd8101146a1ad49da8baa8bc7037c59e90691b2644222edd1771edd175e41281ad0f75126622884f08027004c4408498864f0c9c03a42d785ae0d4c84345d591562174a10895910d61f2ca98879322b61dd40a482e881730c4c05c45cda97619ac20745bb846e01d22d9c883045a41c22d8d0e71df6108c86d43fb881e10641fd45af85ca030c386418991ca05740ad83db07c2345425b81888b33505c28288e4852b44c47bf8f15052a3eca142c0431b35004e00982848b27004c48f42038026080a2bdc013116103be00980ee8adf004c3324561802621ca2adc0132029154600988788a97004c6c5452d80261d4a018c013006114ae009889c8a53004c36d451380262d12282c01312a9140e00985988307004c0c144ff802626ba27ec0130a0913ee0098e04899b004c66344cb802625f2257c013129d0ce60098338894b004c7c7447b80261b92237c013134911b6009919c88c7004c499445d8026460a065c01301951166009892288a7004c5f444518026246a227c0131259112e0098c5a8893004c31e443d8026227a00ec013003910ee00988be885f004c45e442d802622ea214c0131169106e00988a48833004c44944178026223a209c0131109103e009854a880f2d042038d3a87f3476493943f5839a1d821c5d3951ce90e06023808e867718b423642f7a44e56e419d9220839354245ce41b185c206c2094c61f1a1d021e1838086824f11ac8ea410198220e0455a8c8f02020724599410182520bdc6478cd907022ad466b8b331e220404274812709da41aa094ccd9191e0e0455a8129197d0e0666b93e705ef0fe464741c985b233645578c7082532ccc1c58380824f333409381c91569049e59984d70cb605cc662897312ea20fc5198c4d039603147888e130146029c64788c9102e13ec95186250252049c3619126839333346628c8f1666072426b81730d5e0b4c939877114661bbc0628c1d22fe050c27d41019466074c3578f1105e21dc43778b330ece1f349818cd1137a32fc1fa80d700d20e04053870912e60f8c94f8ccd24da10b426b8f1702020bda1c0cb3303a61abc78882f10ee228cc4de8cbf25020e040628cc4881b13a4a4a438b815628ca1c0cf11188e4a7c9888cd083530e0413e85c9276a1cf451389cd03521fdc6ad8a152cc228741678a36870309f435986ab19250c76a1788f905f631f218dc5c906360bfc18e8f1124010c765d29247174e4f4c93f8c8c8637279c5718b331c8a00ac59842fb875250bca1389a710b60f3c02b8395032e377c44b42f9a9b20892141c28314a10ae69c091e884c754dc6ea4237ac8e107c21b8efe83df0c6ca7d4087800a021a06fce7703de015c72f8561060e01040fa871b0d821c7c3ab80df1d563a7c14f8e9904e227ba0f7cdb700ae397c2b0830700823abc0fa871f0eae037c0f2842b1d323a9c1b5829f03de163c73382731dca39c20f2c3530b99037e06f8ea7028236dc73b81491c9e079402b82371d5210c475742379d56015c18394871cbe4e9c74c953711aa0ea49a291210a8614dc2f191c883cb39dc02b8ea71d5e098c15c8e7103de10c4754881303c907be11b805683cb3a9c0f786491cbe3abc8f5871d0fd2015c183861f08163b947f4838b111e120c74c83db03ca47041a98c0685733abc02b83071a5e0ae2131ce771d5e015c1838d2f04c639c415cc43111aa3aa42598e9900ee083473342639d5e015c13184311d51098e7578e5f23d61c743f4853104ca07940f78057083e3a9430f96170816223c258844f0d4e145421441e59d06015c756867f083e2f6475284311d36585c2578ea881bf39dc0a88db680af037c72780571d4e10bc75740df9d5e017474180051d16020c13e8ead0aae0d340258e5f03e6381c38e852d0a561fa48f487e307520e0475540579cbe3abc74580571d4a037c18f84231c9d064e025916681bf3aac75782fb1d160c7406f8e4f0ae2103404140579d5e3a2c02b8eab05f60c7472781931d3215c406fceaf1d560bec3f140579d160c7c1b68eaf1c9e1f3c38c959b00321c7c02b861f1b6e1d5c73b814904c60a7a02bcdb706da566c00a93431d32015c17c8749002e1a2418f8e471c9e157c0f18e710066037c30894351d5a1aec21a82a31d5207fc74d85ab011a07947368e67057253cc324874d1a8d0bee2c6834d0106) (ReplayFast.packedGroup 6 0x18bc31586051b0a181a1e3c02305890ee65ff8c01140a3014271941b16bd0e86600838b96be2be45ff8a05180a4c0c3e587f909c61ac4061837b26620d8401543858bca08fa1a3c015003e3e540ee88b6867705045fd9421024a09e2198c1450e610cbe376851081f7192407d432785b2173218dc63f07090bde03282f6824314d4090430b869a101a181c5d91ad50bfe263912a858b004c8ee42938b720e8213cc1d11a95097e009891282772f9435341218a8614b202bc057252e01d2016c2e504ee09e44384013805a004c0c8812108ca04ec2c68563045609f41069475045e177c13795e30526113450885610876121c2f2866700ea097c8cb90708527004c09d856304fa0834a3a822b02420b141498487045e064413795e30b1a119401683a90b9232ec176810109f2142c55942ed85ae020a162c0130276158c016812104fa177c22c820d28ea08ac1499542857f01d467b9079083e404a09dc27d027607a62b395e3263e064209dc1e9032200b4009813b070507a610781e9057e0484232831a857f004c01685e10bbe0644456938b08b208aca5b82932bd507a60c88013005a04ee118822f041e17842ef822b115a4e2c17d806e82430644009802d03d206ec0da81bf026604f413e822b045e177c2f08121152a0a4c27e8d2314220784b258402824300b42f085df045e08ac13e801303d204f409d83a9041e082c2c584fd03de110c41c81210e4d07a613e8013005a07a4adb84610c7600720f4c2bf032200b40f4858b00ca0074a55894c83d307a415fc013291e19442b1820d112a08ac149c22f1072064a0fbc53f0e71004e009819081b717ec4264013805a178411781f704de09f4af18013032642142c685df04561724278830501b610ec33389b512b62c64a8084650a15036e00984f101b6100a12fc5c9163254042ff805a83ef09f411781f704af257c13741f784fa083c75f8231008200b41d481c3823201d206dc9990921026e17f82928027070c016822b046209f411785df0bc202d48228013041e3afc04d80db037611ec0fb84bd1c6a064a0fbc02d057e04841ec40db898612fc30d8e351e49026e822802d07520f1c04d4013805a177c2f08013085a09f4115822f208a070c1d4859d032652c4217843d078e0e34afd87b50a1a1c9a009c02d04fa02d4115822f208a17842ef823103861ae40fb841127aa52f41378feb161e004c73c80db1dd507de016827d016a178411781c30752083c75f8491135609bcaf1884b09f237da0e1c1c3005a0f2c11795f6838700b41e581c304fa08bc2f080b50bbe21ec115814107aa0f3c263819304de25dc7f5840b01fe13140b591f508ca095c0fb825e852719ec4f58b2284bf2c645a8920b1649095e305804105fe07dc58c819d200a41c47a287051c0e1894af7806a83ef14fc020802d0752172406f80750e4e423c16b830b21863c6cabd806b1b561794b3895012b19070e13e822f092618b40e1906900b6278c039819e838709f4249862d1c4d064e1178269032309f405ac531006702d4117822b046200cc57b831d145500ce01980b5005a083c00384650b163afc9c592e7003a121c19785d504ae0a9205ac0330b1a134400340338066001c35b847f091a02d40c985df0bc238542168231045e0644149907528620f2c0df911c8323001c2e491570322065499f83cf0a2e0c9c03a81c3046d064e05a80070d6e03ec10740b58d6e1624019820d296e23dc74b409ba85e1c9a03dc40b194900ce117827d0b9200cc0808a0718122fd45158686806701ec04d8033156208ac8a4409b800e09f49a4807500f607dc11b407b84fa00cc0c9808322ce0054115914900f60b5c04190c31e36322c00d407b8b0e0d1c29f80b4806714c4003807b091a1adc04d851f022a00cc0da80ad04fa33cc558933f03ef0cc4193409b800e09f403d851707621adc2468115013503ee32387d881374d2404d8075046e03ec193409ba69201d411b822f0456110c7628cf880f70b1413e812100ea01ec003820f03ee57ec6d687f5090e4eac11b407b84fa00b4090807504be5454218807b07960f5411788df01363b8c18142c584fa56e4090825f041a50ba12fc00708ca17240808a07181e35f4604407b9c52434c1d481211ede01d41a99536800f09f4482825f142201ec162802d024208341d4850d00ea4174a9b8f2d1eda3dd46ea80071e450b0e7ed850c84bf0a3c176833b120a158c16289170456083403d8e610b92150c294822f0d520b0c12f838b141a280c50789f1140a284c0ed82cf0fed0e2e16285c9071630dc5f88c2f242a2c1a1c5c9050b1a172430187ff0ee60e2c5b88b5d0bde2d7a1c5c3030b924ed42f689050b1a180c3f9890101fa2f6c6028bed04ee222a19dc1011456281c5fa80fd16c10bb6162801d00590b16482858d04fa08bc1158531122e07840f586b713420b140808bf516c2281c76286f4858b24142b1827d0a624c9c21685b9076207847ed807b120a158c13e8531264e18d4319801d0a1a141c019425f81b600ca12dc1dd02cf10a40b3407b80f60834482407b80f60bb412f86190a6e14fc12d91af0716105c1dc86510b1a08bc11584f304fa06ec22f833b058a2b4a19dc07b05da097c29f8537082e08ac12d822f071609f48d7861909e606ec22f833a877301ec176825f0a7e)) (q (ReplayFast.packedGroup 6 0x105e05d83c907520f441e983ef085210b487885ab0572105a216c67d086a3bf4846872e88533c1c21a9112882f08b4835440780ea54dc76384371ee90fd6245848d0b4d0fc6992898d0482544a1ecc53b1e3244dc211912287ab05941e3c10f116d0226295955a80db01b455c832f19aa4f9c1c1406d811201b40a08c4f0d46304a044c06d146e07440a0810118ea2cdc6498c4f033e58ec3b687710ed21bf48eb83c7020e332c092846b033254d2036ca370202324c369876f0ff21da48eb86b305be0f540e8898112fe37d40368147166e2eb42f680c325521b34044819b0b5a4cf21eacc9319b628dc08086d30eda1bf40e8832f19aa40b423f8ccb024e041c59b43c7946e0404a3a81fb2b4e2eb20ccc70902e206640d8432f8a1213e408086b1146e07644c0897f19264a6c165819f065e2eb21ded3030f961fe48ad84e30d5617ac0629309282a50e48bf95a5014e4c4a09dc3f102750ee606994be876b30cc2e98c2e851b104c14643afa3e2372a1d2c42f09820f14228438b88a2112c2a18afc86c344ec901863b25e90d7e16591871629033e1e68498812f025c067433b86260c441e2857a829740b40a58df486570ed490b430b8bea171a16ec293054b4f9c2984293a3a20774087810d05ba12340ad832b0a2a0cec15285990a7a14d42a185c10c8a0c2c742829311ca0e7495680ce861714f42de846d07323afc1d242a586760b7443a848d2aee0a9472b808301be0ebc1af8cbd16690a96195833b23a2083c75f830b05490cee08691d105ba123419593d521be21d4abb8575021e038c2cc8b2b2382131c07f813d13762c541fa87710e12487c63d432b85ba0cec1959577091a4f541c183598632455219dc2dd091a0e0cabb942f23a23e22195c2dd091a55dc8e8832b232614fc29b85a723190cae16e8325891a0e0a16ed3e7068e55dc8e884a307050a9613f813d198604045188a991745091e00a801f116d04f664e80c7027a198464442458b3a18d4329413d818e4f9c5148c9f027a325430a81d1024a11c464d931b048a30fc17186311726030c2f6880f0dd61b9c37e91d70d9a1e1444592cf23de05ac32b8c6317be0844a8d4245972618e451480c70c2a4c6c64d86b7018617b440786ef0ffa181c2c6864c827b327412280c7107e185413f86a5027a041c02c9491015a318c12094c1193d091664e863704fe28a45c980c3187e031c3a08c8927ce1854091810708ee09e20aac03500d2493a08fc4811869036e23b9602818f2e4c64c81550c2a28a44a58947193611d42f680c305ca0764a4080c71ea649bc06d87c50fa201a403691d723de202c2d68085023e35340cd83bc823f242c36693db023e1cb20cdc0c302e205b442241559932066c64d8b930bda28a4061814103b2251c4a59481018e3d4c93780db0f8a153c8eb875b23de202c2b98055048a0d7c0aa8c9c848b16b4042803500f21afc36886d5230a1c5c96082452459066e232819b19123274b1f802305b9066e2398c9882ab000c03a40598a6205545ff805908ca066c35b824714f211ac5fd8637295d091e0aa8bff0d6e49240cd415580b2281457c81cb180205542f580c50d621374a1c847508ce14c41918a790eaa2fea02ccc0502aa28146008af9064a2ffc26e8b5506f2072c35885110f8a17ac0629439054a2fec3858bfd048e0e2c02c424795f22fec3858bfd09ba2814600815503961ac428887c50eb62d541bc824108164c949458bec80b32be41928bff09ba281460081cb0d6214443e487b1054a2fec02c8bdb048e489429842a5848e0c945ff8a051802055457c84dd03961ac42f580c528720c8c3aa8530848f05545028c0115f20c945ff84dd16aa0de40cd8a79284204541528531048e0ff49458bfd09e21c2ca11848317f5091e298819b0b4a091c50f8bfa848f2814600815515f20c945ff84dd03961ac428880c50f921ec42f594390656091a192c5310336122435b924928420454780419b86b230145fa8a05180205542f580c507c6066c8b687fd0dde1e8c407941914f24744192419b980230143558bf5140a2be40e58155018a0cec1b0819a86772fd4298835902aa281406283e3077229e4a10833b04f249647f643b98a6216341ac815507c620fc325879e86b32be460284e918021aac5fa8a05039605542f580c517fe11cca1c80c706b250521d0c3d101bd0e2e1fe84412516222c5f6424782aa30045028bff1ff229e409281d107c6238c47384470c56091c6c28c6c82ab2fe4298838b0742456424493e717f629e4a10811502a90e861c583a11a4a29e21d0c38b0282169413e834d1802238c4738af90742508408a8ef91e123c147838c050ae2155c3118d82871730045fa83b927ce0e2a1dcca0517ea29e41e3858d077211dc5af80c30c960cea1dcca79140a2fd45ff847900e60ee460043c794f2300460286ab078e1fe49988b5e878f28145fa8c01180a1aac3e587b30f7a51b45ff83c7253e2ff46d08af907fa135442f8bfa879f0c2402b43c797ee28146008c0515f24c2c5af43b9818e030c5af43a1940a30041dc80ab17ee0c8c5ff86b110860e845fc80c50bd61374a1c43a181422ffc60083a117ea0cd45fd85310d62238c4738c0526061f2c3fc83cf08ce0e845fa833517f60c8c5ff8c01108630c40928a79091e0f1c0b243cf8d22) (ReplayFast.packedGroup 6 0x6e602c86b303724f9c02c81d701861acc2f681cb038648fc8db87fd0f9a2c2c3d78b048397306460f92a704fd070e2e983b50bba2c2a0dcc0c30bda070c0c881b91eee32bc1da8c18837301640e88213181e301c2cd806c8323070c0e880c30bda064402c81cb0426304c0dc8c068427203c8dc923e8397016435981c301863ddc40786e722b6475c3b783b123de562477b80e78ba6039c61241c38c2a17b402c81d703222a2c54b81b9ab1a0b2c41b419d8b5e1f020cdcb57149e56ac524411f9232108403a40d58a8e01d2022ccb5145a32c40228cad164e4c0c3e291d7173e17b4061823d042203548af805881ab32c45cf85ed196a28b40228cad164e4c0c3e291d709c60dec4b08965283600d405187cb0ff21ac499e80c3047a16b40cd85cf1d9601543ad8c6b1dd208544454045808a31ac6588a2d01aa327459382af196903560228c6b023e28b406a8aab008a32c494f8ca1037249543ce8705033a32d20dcca2d01aa2aac65a929f19420ea40228c6b093a25944b08cb1164e3ba406285eb03a2197435584e9020e37a4a4d8609110e172c2e786230e061c1c046879b0ff21c4c303419d964e3ba4304411f82e22c9a06ac04518d632d432e8cb10d564a7c65085eb145a0314276887f164e32440e5817101aa1a7434a811f194e49346b2879d18821d744db928681ab32c494f8ca10bd628b459381cb196a1aac062804518d605c432e80d5188235948e88ca681ab32c494f8ca10bd62c9c65a86ab09da21fc0228c6b0a620b84a5485870f1a4ccc5cf81fb23c6520a022c19d030e19b427684c306f20a8c65a8045164e24e4a8d80d504e248d20ceccb1196a32745168b9f26162c9a06aca2d039632c43558b9f01864c2c09e929f194249542e88b3b287655d43d2879b27b61bc43f9872901aa56948b0934c808b28b46588211173e47bc3a291d70f461fcc92a843f19424a7c09e402b98ba17b450b80c305ca065401586e723ae3b2c3c28277188100ae50b81d10186317440780d70706054413e802b18b2011441b8c53000a06e2016c5ed01860b94016835482cf2c4462e8a1715322aaa022c8fb142e2a240ca8c5d16224c2c62982d915ca05c432e86ab04920b2c2f680c305ca011418981671bf60da40e1819d24560c020e1c6410c121c0c62081230d9906760b8865d05ca2b241aa8a9282cf0b9423e836d041e07ec11f87450e861c2434986091591011647d8a171512065462e8b112616314c16c8ae504ae28942c6834d02ce01142034167944a16340b38c53008b285c62e88fb008a2c420b3ca1718ba23ec51280ff08fa11940b38ae501860b940dc82cb24a608b40ca82491622131c27680410d56197470194c102e2067460e855d0426526c381862303861b3212bcb1102e2065432e8c5d0d5609241658a1701860b94929822d098e010415680ff297e0674a4d8c1d110e184438182130d9a2aac0e1c9650d8906e657283a915122c443888a95056900165448a1718ba05fc0ca82490009059e0bf8a890b46167c0b340058bda1aac0dc80a11ae608448f791d70fe6181c2c68a25060e001413741b98186033406a4195aa4e32d20bfc3831512317447d85ed142e030c1248b11037208f4108915f032a02840bf81731956340416993388373030c3a286ef101e41f407e8aaa832b2a2416c816b806608ca0b3c32702ce00cc5888249030e05ac16c88fb142e31740bf80a104660adc1108267081e3e544a6417f81860b943ed80d50dce475c765827518ae310481c8c5e82cf09f40bf82d904de09a4a5c82b6810b0214b08867d297e225a08cc30712060eb41db8db31e7d042e1ef8811162a109207dc0b7144102d6a9b8074806709f405a822b046207a4019816701f6046448b810a82cf00cc003822f04de004c16e81dd021e0f2c0b341198066001c117826904de03c40f4801301f6158c08581e122661adc0f5867503663e943c7410b802628449ea857d0aea14341d484ed2272255a07dc0330ca207a40198007045e083c58481fb082e040205ac1e90066001c009822f2bbe146c28c81b30d2a08c411582c7016a195410395af1dd206e205ac26926c609aa019c013045e02d4118822b01f6042c019831d04ae01b402081c307524c7c16e81192a9e13d48af801b033e400a08cca911909042e07d822b046200cc117831d045e03ec11880b500661724080806d0d56042c2b393492bc6065410789e703f64ed4571410b8026010403a93e70d6e09bc08c810b0752430c00d954e81f702d40198013045e09a41378083063e0f4c1d880fb08160ea41768ebb083e35021e9c22f016a09bc1068269045600cc1c1882b05d900ce05a822f00660f4c0808013041e07ec75f848108fe105e0d48baa8067004c508857f07624f9c0198a1b06910f4e11783d3060e020c13780b487a708bc05a82691dca0afa1e8c04928fe375403a803b208236cc114822d05b507e670d81f887933b2c40594ac81773b9c82d90932005012618380bb07920ea41e9804921ee446c2d583d1000a3dd46a48e2e87a3012478483d3223602ec1e89115079243dc2d98f74843b3c1c079c4232209012620b80f3009202ec1e4830701060c441b3805d063e0f440478fa309160c14107846f041210f2079c3070106017407994b9090a087220bc0bb07a2105c76384351edd)))) (q (q (q (ReplayFast.packedGroup 6 0x388c0f290ca8373455494584ee80bf007c1a680e327aa08340168083028e05bc00980c102ee0d047a68feb03720644176815d00be11540c383a709e20f5a0dcc82b045217120c8c23506ba2c320bbc02d010626ac2488b1f161905be0608147069a07740bb816f23a20b741f180330106403494f93d526b205ec16b93410afe24c4187835903220f341194191896e559a0bdc3a9069a00cc041816907b63c6c470830d04521c648479191272a43d487b867f1b3505de0a38069069a474480693d523260d34afd82ec82a70d3416e82fb02a505be034814702a6474446f834d05ba57ec94f913b02db41c40aad1970105054e1a6806f1c0212047c4414780d20516183834d0105050e24b842302862adc0838b34828751c42269104824f0d3401982d481af041c06b412188ce14e208ad1c513ed042616c802c81cf17ac8b640dd81a21b340a180dd0565035e0e88d2b01b503261ad892a818309a4016409f813e13fa05fc26d0059022e2de858480b3016424a4071843a446a034c26f005901661c68335024257b41f984050832140c4d6402f805e27744e5806900b227544e181730bf248da017c02f13b601644ea83fd07fe217c4e9402f805e275a034c05913aa270c26b89dc80b327644ee86ab138a17b424e89c3106620d401789d7005a272c12482d324e649fc8b787710ed2173c2e985cb0f46475c3ad8615253e274406492bd25860844046915f0e26272432c888b0c260ac2017c9dd13864a9c4e5402d80b214c4017802d01ce1dc437780bf0116075c2448e1500d206bc06b8143028e3c02034c109005a039c038802f0d6e122452280bf01820ea43b886ef0ed21acc04581d705be01a4444888d1606045436680c315b504560eb81ad02ee05ec69b815501ad01a6084802d01ce01c401786b70912291470a80bf0ee21c243b686fd0116075c08a8c2d11fe0b4c3208107081a05b40b78153014e01a4a1e8ec6822b042401680e7005e567c26387710e121db437e8769011602fc0eb82df02e61b34083850118550426016802f01ce01c435b8489148a1dc43b3876d0f62022c0a08297076207ac5428be109aa2f8a073c0c10d6602fc045802f005a1b4cac48531052e12243df82e680e314c401680c10116050401780711dee039c34d40718ee202fc017802d00e22c2c60f8105a4ca2372038c02f005a122435b80bf0182075c038827f0ba62034263851880e31db437e80c1017e300c017802d0912022c0a081d7054213a40388c150f7e45645ef8127182d030604580bf186e2c1c16981050ee203043848c1b01561032082cc37160e0b4c3579589017d0306017802d160e30dc0458141018230a4276959f0a6103063b8870905a6135c7ad8f16811700b4298808b27ce2a2a045c08b005e00b429884890d6e02fc0608a4b05d249cc60187710c2a1c243b3959f148a131c541865b1b2a040e78b842325c503069f3802c811700b429893e7150d01c601780bf03ae00b440680710ba649845ef4071817e00bc1a686d307ca4f7c47788f303161852017c14501821acc05f8071011601cc01795852b121dc4377877516c900be045814100e206e40a28531017e030401682d315fe00bc3418a8524b20412045c02d0a624f9c03881450182045405f40718372064429880c10d6602fc01693e7253e01c452582e9150613a493981731b2a30743b884231b4501c605f814500e603040c8802d0a624a7c35980712b121db43b887b10dde1d9c3ba802d07622b6c5b484d516cd01c605f814500e603040c8802d0a624a7c0dc81d705be0b4c581847709a6196c1d88adb160217b406195ab0eea01c409283ff0426164437586e704f2070c2e587b10f721b3408181090c561114253808b0a9106e60a28531017e00b49f38a8b00e62c2c70a81071b8906460168531018206e49f3819116e106e629880c1017e06e405f8b6318062b6a0c8c0bf032200b20a2c531017e03040e782151812051453d802d18264a7c6068abb15f5085606086b3017e17ac11f86070ffe1dcc10a423f828a29ec47488eb1826030435980bf031608565159588839f06e45b0418b818a17ac35981d705be1dc43b4876f0dde1e8c3fc917f07ce569403485710b9e172c96f85970cb21f743c2877f0c560cca0a2c2a50059045653f82e92b09041605f8c210de62c02060c531005a4f9c61b8b0705a602fc0808a8700e61abc0eb8b6d01864974ac440bf80b202fc0e98a0f1426030450485d313c240fc27540c1875200b402c80bf03a605045078a130d56278481f82f10ee21c24455811509d2190455d840d101a05bc505868509da3b3205fc531005a4f9c4e3402d805a02fc56d402d954a08fc05f821500b2076c40e929b13c247b43e291d70fa217b492093e30d62506c1bd91ef101600d40c582a7055216bc0168145053e458c9ed40bf842a137405f8215039e08fc8f6805925364a9c165903f122224343768966817f08545b892a700b100262eb80bf0182002408286bf069a0f3a11fc23f00b1095e05584e0847f085461b92a7160d08565068c2f19be016407e8b6a83973dfca9b90ba83871eb43dc89c081cf070c81f81c30596016413e81d7106e01642448a8b0f7e2fac14b8d5b25520f9407391591845070e02c85ed0386030cac693390ba602ac58541c3938e284c0e985d30fed) (ReplayFast.packedGroup 6 0x229c04c8e4b064e045a021c067030601a201ec45908c100de93987710ece1c2416984e90cb6040c40b4003806e08347b3803d00860594042811b1c8e02340ef8777000641d4a3a80f3037640b46fa8ac70e65000e04280371ece02fc0468165005a1ddc03482d9007a03ac34b809b098e0b2c0f0858d26c6294c316845b291e0c6c0df83f7078a2b3c0018aa9149e2ab48ba8aa681e709c483a9475053e06ec56387571aba265a075c08d0026021401e803703c2245c7b380690aca14a411385530b8d023601e803703c2245c7b380bf0d6e566c380872b00320d2a042c03d006e577c7b38037005a019c723806905b200f405f8043010a4d8c41e4085802600dc7b38165041a09c483a947502724d044cb8777010a389c56a8344810b07c438f8757053e1cda021cf67006e05940218085011a038601680bf048203ac03440859ece02fc1208069006e059402181011bea00b403382d900da092414187ed029a2454113822f1e1237346e085d30109010e08080371ece16340708dd91c7a3724021802d00ce36e40368069017e26fc11782411bda38ec2e981c281c300dc7b3816500d202fc12080e1005a03ae16c828281c302fc120902d00d204043f68149007208b411782271e123b6c78a8e53033a174c036403d807a0e0a046c1511f9500f601e80f306ae3d9c034822d1c8e0384075822f044e02346b380bf048216347e290d91df2263c0e140f381c203ac7b38069045e08b401e8227011a359c72380bf048200dc0b2858d1bea37140a6802f033602ac6f581c31c5d03860758037132d02367b38e47011a37741ab8f62811b07c439086d9206638b46e790d6807b3d9c034822f006e44340758037007a265c01b8f6700d208b472380bf0482089c2c6936707523f4406f81c3221d00f67b38f01006f3d9c01689bf017e012410680691c8e0b647c680f31e1200dc7378e651cd236f475a841d00aa0bf40708ebd287a4da41e2808d1d4500de106802d1ece01a405f82d91f1a46941068049005a3d9c4df8069017e0b647c680f31e12391c2b2910703e21c8436c87190a5e3ebc07082fd00aa58247dd8149007a00da079c02d1ece0124723820d017e01a416c8f8d01ee26fc12085650b1a45ec9b383a901e6059c0d784231f9e070e2af81f50e421b8c38c9185050a418c8f3934d26a219dc992875f0ff24cc20d7c3a90092391c0d78dc7033a3b620d7c3a9062a3b5c0cec55f03ea1c743f487210dc61c648c28d9b21064d349a8881f0771059e0799367075200b47b380491c8e083405f806905b23e3407b855f137e059c7248d9b0cfa0e8472a41678092108c21a83a11d6503ce7b38069045e3c1c7b38069045e083401680bf05b23e3407940f79ece03da015c02b02cd05f627f816482db169410682711e9a41d40f580630272004c2518997060e0fbc04181f30eee1c7c3ab829f205a1ccc6fa40638b4a08347a6907500c643aa09fc02d093604fc54a8a24827f0184a6c802d0d7203b6a4886430385018610794d9005a2c7c24b8061152a289474488d91d624acc9cf84c480c301841158211005a2c7c107803b01da13d40ce81af028212540dc84972a3e04fc67d8b5b17ae291c092816c827f25140a081fb005a196c55d89ed15e24aa409f8819162205f431494c9163506e66838abb16ad06be67f8d0114822f245a683f923dd0676076822b042200b458f820f007632ac6588cb5028212545cf84f5092e547c09f81ab02f504fe28b81fb098e17b411d87450ece04fc25640ed805a2c7c107803b033a2aac017821103f603b45368a55159a030c1fc8238833b00b4107810f02e703bc13440ed845608440fd84c70492125c24a851709ea03b409fc379037103b607681af035604fc25684a907fe2b2a09fc7bd0f821d0c3b982392a1a1d82076c0ed02e62962076c02f0d1e196c52d8a7501860712030c20f02b603b4030813f051203020b9c02f119220040b9819d14e907160b983c082f72c9c5cf8cb1195628b40b6c173018617b41e040c7928a4194656403b9b4a0ea46d990410452011c02480c7041a0304047882b00760d3402082ed0c9220a42ce834307c605ec0b640c7845200b410781cf297223f4063834d0389031ea5c80ed1f2a011ca9995451b66369401692e727ca145c33784c9018e57b424b41cf841e369405b8047009200b40869205285e07166d283a9009202d41e841c3a9e608620dcc3db00960d9c188854b099100ee03a95371baa00ec16d4017a4ee41ca00ac233002a005c101820a832f3d5c2f88f6083230c1c02e4183845a011c8b380c082ef53841f683da82ab37e474340e3844a4acca7985d901c5051e246847f09121adc7ca934111da1f7a063d4d9008e38dc1054041828e0d3404180c7041a03040b78177005a3d340878155032220ac0c1804103d9060e6ff835d20d105561a680c727aa051c0b781771e9a00b47f5810f0266038c1068033028205740c180410682237c83887f502a9060e18c802d018203c445781831152071406f932f0a0a06e2063c14700bf2c24a17834d041e163c15f4041841a05bc0a3814100be007c8d080df00820d3407193d50b1a020c0098309018e09fc58a817705a6065c1a083a303722504a2885251a36179c6518ce4837300b41a68083002606e4b0b8a7324c638e4a8a9469124a)) (q (ReplayFast.packedGroup 6 0x1bf43fc929f01b604e45de409580122bc2017c00913fd009e00480ab13fe2bc45eb81d718062edc0138bbd253e00dc5e440278d6656243b787f90ee21e8c37781d70d0e58aca0c917f0cc6039a008c0d9179d002601780090022136c5794011805e1374004c02f022602ec01781db015600448f687d10ee6142404a92570da60b2c34d86a300122b745758297030e30e452492d70876083c9c5875515d2233cafb8ff9004e13da004c0950d4602ac0178011254e236c46b8b7f17960a5c0c38c3914ea4b5c21d820f271600243aa8bb9178657dc7fc8027871a009a05dc02f03b602ac8f687c710061c143e287b9012a00b435182d901ae28044ef80bb05ea504206bc011005e11cc24e87c90f6202ac35980d715ba14e4ad48ae901ee292206bc011005e11cc24e87cb22b61f243d886fd254e035c5bf8a750a722f0c07bd61726d502ee50090fb13bd0256081802e802300bc0088ae3254e0cba046c6a3005900be016808d15da025424f802f015602ec93987690eb61dc437787090eda1bf40088ba705a656145dd811b1766075c274803701ae0fc45e28a6f01e60e3404482d9030e06d4afb833f064d025601780ab017649cc3b4875b0ee21d9c3848011174e0b4cac28bbb02362ecc0eb809514de121c5e0924509d22f141c683f101e60b64afb4095805e02ec93987710dde1db437e801101ae2e9a046c02f023602ac046827f01ee11942468157012903de01780ab0176046c046827f24e61da43ad82d30d6e20ec24f8245081e03dc95280f30cd60b64351822103662ddc7db8089052e025207bc245093e103c08d8011174600bc05580bb05a656145d781e124e61dc43b381d7042245cc9368bb10ade0e64353830b0c6e172440684c72905023605d80f7030602340cc8166811b060c055802f01760044571819901e6023408b418381ee02ac01780bb00221acc232847f02ae2b8c57495a90d062b74351811682af00bc0eb80bb002249cc083864102ae1db40d58171052e1bf407980db0d462dd207bc0ab005e075c05d8011030612345248a65006e0b4cac280f714d9060e0c181998d6e091424f8327031706cc8994183805e02ec07985ef07621dc43b393e72bbe29ac276960514d900be05d89fb005a060c9f3802e8307277c00889f926320a5c4f986a302cf2abc079411b8176046c05589df0257174c0e6829c823702ec0558c0315da02ac05d8c0300222b8c05d80ab1806075c3598827059e1a6c07986a315ba046c524848d03ba0222082c033220902ee05d8011015628045e8806d03ae497c9f3876d0ee229d437e86ef01ae2bca05dc01101561acc5008bd100da4f9c53a869b15e60b3407986a302362dfa013cae7254e2efa008c5a50ca200b4247848908ca059c055801117a229d4081886d0d460a42008c483091e1224055816703ae04142d2827d025629bc5e08125041e07ec0138b792cc203cc16785ef1bfe1dc43b5880325fe00440a4819915d900466ff8465069a1acc0088a9d1e62402c07f83670175009e14b80270e9e1b4a095c16701561194ad087c90ea21ec408281030906123c2d286a3041e07ec0c18a5f14d604ac3188121050e36045364183a54e02ac436829715b9059e33089fb0227044c50041058b4a059c082818313f504162d2810503071224328410582ce041405586b3059656243b8870903ae2bb42748d2514de041c4c6810901e5041605586b3059656243b8870902ce2f4435b8489020a2bcc5dc959f148a49242638bcb14ea041c78b41678596059c92b84db09ba2bca0b3ca01059609ea09cc18b01cd041605581d7020a2bcc2e992651019041605586b32b1204143b840ab97aa02ac577411b88ee56a2055c16714e20b4c0559311179902ae0b38a7102362dec14b945d0eda1bf44fe80ab08ee4b3a055c16714e2046c5bd829713fa04040558bd302722ed208dc2d302364a345e6411ba4e61dc4384876d0dfa0b4c4fe81d717a618e43a0811b0201059e5e993e702cd022604483d482cf2bbc9538bcc8157139416980ab25e2517209cc4890d6e1abc4fe81d7249229145778a71178e0b4c08382970502210420a815682372f544fe93e714e2041c30481ab01b5045e08b8aeb253e2b9a08bc0f30bde1dc43b38af107625814574410381e6040c5d08af314020b347e341038cf603cc08b810315c2138c981802d0f8a1f1c3ad870507e1040e26d8102822f27dc089d2a713bd040e167925681ef4a7c53440f3971a03cc5c48b8f15be4a9c5c040f3971e2b7c5c089f524e61db43b886fd0dde03cc5c193e701ae2982079c9f517162e046018b850d6e075c2448a45006e2e1a06cc0eb17ad002626e86b1075202ac06c800904ad0346ad087c70e0a1374615868d01a20cc2075caf1254e2e7a04aca751492300c30a408d859e5612021c4ff0059000e183800306da010c046805d02c9023600185a500860db401682d9032209b4043c2410eee019e5558a5915b23adc54d404380061694001836d04fa15942c68043041a167c11980690182012c0788067037a06dc0df8dc3012a032c9878327010e01a406080f1009609f4725939f28ea0e2c45c86970a42026c17f8b192a022c849f14067818201a4001827d008608cc2cf8565041a0da4033821f1dd2021a042c069018203c4025811280cf03c4025855b1b32) (ReplayFast.packedGroup 6 0x2403780bb0352040200ac465000e083c9c580c510ca0024053801500b608a401d8381028205740ad8875107202441d484ff009e082406b848d154605bc7c040d78ad2219405a8667208a103c18285a913260ae4404405b841e0314053823300b6043c077405b800e029c1198099018a083c9c580150ad2016c03780bb01a20c9c0c7821f04121b7c4578515144a070425a40d181e20206a6c8e4a80df23b4a5b86b71f2a0c0a02dc007014e08cc04c80c5041e4e2c00a800903be1ce46a2853f0ad63fac10f88af0492119402d83a90bee006c27b8e7b202d016e9ec806f2a6e4aec8639019218a07e433f805a80df50ac05883510f224b6202dd2911895005610780a700de0364a9b83a9002a21d46a940158752029c1198985003603bca994007805a001c06280a704a20054b30820d00b607ac040405b802a5984106805b2c7a020609a8ee90cd1016e00a820d2cc2002404080b500b6540477484790b4a067a040c1350cd10056b30820d002a02040a08131107e122c149816f112a0ea40cf95370a9a37fca038f9281035984040827d0462158c11581a3003a177c2ce8d5081030e04023c233273e470402383db1629011e119939f2382553ca6c80e3069a0f6c00d8a9c802b1194b308f4d041a00240098169002a0504b1e8491016a0d341b58dff13223e0200acf4d0aee1252003c0d1041e081c06280f10012029c023914b0102001c08893ed0ad20052040d14b041e0a2405382511aa659848a582490ca2083c0fd80d70b9209f47748e010101035e1038569046611ec90488b310622c248e08ee91982558a023c0d10026011c01681410ad219441078289040a09c4053966108f605f4111823301263ba443281f30e3e1d5c700829f20022a72023c0130ad2083c10380c501e2029c0238111002a4fb2023c1df002615a40688651041e0a2c1448205018a029cb30847b01ae22bc023823329e6170c35c86a681a303140168251041e0a241028009014e034406d84ff02ba122c149809110460ecc11940db814e00b4b3080f100aa0e04aa780db1dd2219410781f30e361b04390877b03f637fc836806f01b24ff41d4801b1ffe26140d4859481b341b406c8dfe81b7029c107802d2cc25364aa7838104a23b9406d801b2185036e1d9823310624b1a06cd2b920910346016820f040a081c0098569081e16a406884ff02ba035e048912481a300b4b308465001202d46ff803920da004c43281f30e421dec1c08233273e261c3be93fd1a3639fc8258925124d0316053806881770d34037949902fe3ba205acb1913c60684a8040aba0c237f2053c0a70153099401640a7845a0ab411780a900ea029c05a80ab206d02d621b951501572b0411b40a7845e029c054c0752a6e10cc5f991c11fd2047a053c32100e90296a1780b4814704f451d8ce91bce03f2050c2cb0055025614d87610eda1dc43c486ef06c60d943ba9473148e04ac4f64089891a143a040c1011d9e1fdc9da8a2680fb0a6c4a282f10ee21da438486ef0eb61dd45238a2307e227b2015cc5d032a2b9450b86ab0cba03f401540578ec203f40178a3c80ab52dc35b88f70f1d00de476948912ba081c2074035a3ae3b2a017c76923ae1dc43d192bd24764dc444c83e8804f138c01382d10021009e35880c305ca138c981801106f61eec3e28171014e028c06e8848802317b4061967106f6506c91885cb006a1f148eb8ecb047a0154748944d00f100260048b9f0022198401680091722015c0138009005e04f40088ba1173a27dc5708a63055e0774246808901e5009e3c386fb001227dc017813d004e00440e8807308ee036caa68037023a0c8c03e8b9680af015c2638009172200bc09e81c90f2e04541e1405780122e4400889f7004e1474531807300ae2e5c23880370df61bfc3cb87a90f1600245c889f7005e04f40e480271742230427283090786553421c83bf014202a40528329080202041bc943d1bad015e5628010805f00240178b91001200443308b9e805f00240178b9e806f07440399496805f0024008802f07622e5a017c00913ee00dc02b8a6303a20044013802f1741015e9f38010806f00440048477173e4f9c531402f824a036c37c87b9005e2e5494f8b99248a2b82017c0c5029d009e0048011174203fc5cf86b7005e009c5319249091a147441f8163005a2e440cc84ed16e62e5c0798b9908d20df2017c01100122e7c35b80ff039200bc5c8827d0b4a12249f387bf14c6127c0a58245118e053414a402f801204f4184834d022a015a013c009020e2b82008c011004e04240814027802200dc0088103005a004401780eb012a1ab4004802701fe27dc5318b7303022e442d281d50f921ec43a8820f03f64e2c05595f90482393450f8631172d02ae0048b992c2e04845cb84832bfd009e008802f012a1ab400489f7173a298c5b982e302462b8423a8107004e48bc773818d01a10256008802f001205044fb8b9d03b22b8401683bd172a09bc00480eb15c2040c087810d01960234243815d1aea2e5c0c3870b173102368fa849f051e0c9a01bc08d020500be0048ba0804f137408385d680232e6c004c02700120042013c02f00122f5c57882d3004d00be017800917ad00be0048011015600bc0e98009012a49cc6018107006e19043b6876f176e23444698bc90356))) (q (q (ReplayFast.packedGroup 6 0x81412789e9005e016402b4029802a0014001820f049e0024132822d1c8e0b6495081f30e421b640fd82cb0482092402d8047005237d4018847d08160d9c7708003206a108c7ae4031820201b42f68ecf07921cfc8eb875d0ed20bcc6309325163900a6165826505b2093c02d8009005211f420580311561016605c831107ba36641cb847a80630014001820f001207ec120803109ea092416c82cb00ce01143b0876923ae01646838b571d6e320a02cc5ed1d96202c0d68a470c8227b2018c4c704e20b640028003041e4a840f9871f0eae07ec1658241075213b41248067053600c40dc8cfe808f0b2c132822d05b2093c00a805b092a001424d8367241e077c001820f044e01bc15e820507ba0164045804680df126c0028367092a483c24e9315018e1ae40ef8003041e0a2c1028251049e119400482651c8e0b6495081f30e421b8c38c919103f60b2c12084f70962086c19d83a90172016435380bd0b5236641c2807f01be1d1439f91d7015e225c1c487cd0f461d743b49589242225b49928c6680b70014001820f040e08142328241296e23dc0ef805b1dc201bc241840b005e011c2fb902e80df0a0c08391da80b7001400188f7296e09c42328009254207cc38f875704820a6c00f848308160014001820f040e0814017804700af17dc8d1404781720ce41ee809701e900be27b84f101720c441e2845c803f01b400f8eb723b500a60808a3501fa324200fc10118de068450e4015800a000c107820704a2093c138846500120b64113822d254207cc38f87570e3209941658015028247e442390b5038e007c4178b3926b2016c0148299121100a60fd87610ed2475c91d849d232245941d4802910fa0c5c1fd80572a6233ba00fc265216a481c0a0834d000a000c1078207051609441278271254207cc38f8757003e1244aa192830402499c43e8317074a0c14278829f120d007e1558ab0802b09c400482d9044e0014001820f0596092400f882f008e2424002834d09364d64001820f105e4a840f9871b0d821c7c3ab8241005e028c2328003060e0054160402f8492000c95081f30e320ea494f849d23224594022876100ae00bc67a4047800a4d64001820f105e0a2c23292a103e61c7c3ab87192322459416594b711da23dc32686a900b624241d4849d04e20a7c14d82f10eda00bc3d5804680b7000c27b85f70729011e1448251049e011c975887d062e0e4c23d404787fa0c1c26381ff241610e41f98107168d007e1a680050006083c1448251049e09c40048265045a0b6411392a103e61c648c8801f092e4c54941820107c60ea455884c7078a011c7708261206a050c21183872051011e1a680050006083c95081f30e3e1d5c0fd82cb008e0924431807c808f0924018c5ed05361acc3b0876923ae3b2c405823b035a27b48418d0a803f0d34001820f040a52dc47b81df09264f949418201006e0c5c01840158492019c0a48094800f02641938e4a800b00b40028015018a001c053805b23ea01bc00f81dd23a20d1c1e3840b008e02dc04982930b3e168c22884f50805011e0ee83c7021e011c8a193c0808f25dc12e853f0a6e4f54208825904fa0f6c22884f50215007e0628007002a001402d80a723ea007c1148839008e095482282c70d3a13c48fd82ba808f004c0b4806f014e47d412e93d5069a011c2a2817911e2090c77480aa808f050405b817d009e3e0411a401f802603140038015000a016c03780a723ea08340788233003e095496b8046803f4f64009816903e61c8436c91f50282029c12e93631c964e7c29f85370c324f548fd801f08a2069c085834d09de54dc1c884a1046a4ebca038f9680df043c05391f501e2169424f859d03c202343c7825d26c61a5c35b854323f6004c03780810a8a020c27b82c3075654da040c0cf080501be00992c70466007c04e845d09e2042a02dc0c5014e0e04037805b000a00540628007014e020412a816b0442140c0bf902d0176266c66040bb9bea0ea43658c81203a585c21384ed202d0206053825d0a7e150c17c841080df031405383810026016c00a858d018a001c07f8009014e08cc06882550442140c9428249142e31641c18c5d1622030c35881810bda4a4c0668aab0f064782002c0c5014e0014037801304fa12340b7838280df0314002815b021e001c053815d0282005410680f102d207cc39086d9010208a401d8091107213fc027806f154600e4020807880df029c2b0869f00de094c2ad825d01960bba040c15b021e029c0ae80f10466208c6898e4b019609540c782210b7e1764023c50300820e0a002c015000e0024053805b008e09f4118822b14224f540d18feb0752001482281551bea40449ac953706a6107c8104047818a029c1c08015018a001c0538233013202042cf85a3064e011a040c081014e005411980c5000e016c9ea8feb031e05fc05d956f197502ee0bf93d51dca26cc2bf89211aee145c28a813b1a25020600380a7002a08cc04c805b09360d342cf85a31626470419383db2a6e2c541cf8ffc80b700cc05380c50702016a037c9b30b060f5c684405b802a16842ce80c5000e03c4053823301320c9c0404015805a083c003938b002a1944425837307050056003820f271603140538015002609f4118822b00b6054c192405b84fa004c107938b03f6) (ReplayFast.packedGroup 6 0xc9ec816903ea1c643a48027000a02fc0058003000237d40418de31c5e37c401984ab086238942598e288067000403a8e2f0856389a014c00303123e5416290b8804f00046fa8005001602fc013801b005a030416c8003041a4f640b481f50e32459401480ff059646fc98d813d04fe54dc3529515069e421c1788431241653fc3b882dd0e12487c63b4029800237d40028de11bde133c70440278016000c1ed83e10752001405f8001005213b4013920322760ec49ea403180060f8428b810f02b604341fa818901f614d406586c68053001405f83a90016000c0008b59004f0bb41318074801700cc005834d004e00fc390877b000246fca2380748017083c0058028804f083c0188005018200a4013830701d24b9a013c20f000a009a014c047000246fc05240018066000200fc10f04b5002e00292e680030014060822d008e0144000801f00a2011c014804f007205a40fa871f0eae0014106800a809f011c0288005009e083c45992e6809f013c0148051008e516401c800502d207d439086d900a601541068d3502a23fec6d4913521c201dc7d94055a122373c85d4053a03640b42159046809f00a402880470072156402781f50e421b6402a910d2356435a028c04700020ea40148039000a0144029820d018205a411681f50e324704b10881b2ade1d24890805700dd014e018800107523694023805100020ea401480532382588440d912100af107c08240538ad20014107858b00ca0ea47ef90c90c22381c27290c109ea13dc21791c105ee14541cc83eb089e082a028c047000200a401c800500a208340608169045a07d438c916500b255bcb10816121ae367c03b8ff480a300c400083a91b4a00e4023855903ea1c6c36080010052587cb10870f21ad0006000800d800a08b40604001805200e4002804700ae0004106816903ea1c8438f877b0eae002ca2380291281002e80d8fdf1f3a42ec1398814800300a401c80050ab203240fa953703961c64390871b20363f7c74a90c502a245143a486d90dc61b04000800b001a01440298523257601ac29380d30166092c0d8856d0ffa48fa02bc04700ae016c1068005006200a40b4803903ea017438c406f9fbe3e7425590b280bb1d248198fad00ea446c7fa84ab08624414259911280b7015c0238029125e083c002834d25cd015e02380290072001402b820d02d207d438c872122ca1dec02c9469288d016680d8fdf2122133c7ce4057805200e40589537212251f48624055a262373c874404f807207c438d86c10052410c2aa9043271a408a014c005018200a4023822d01aa037a014c22d005200c402380ff044e2c242c680df00ea0d740fe8fd08053011c1138009065a00a4018822d08ca0d341658047009e01d406f83bb027a005413f9531039a0b748b78ce2809f00c4116804701fe0f8403a80df03fa5184259908e80530d3402380050052083a023c3070062001402e80c08063001405f402fa5ce07ba014d2e7285d009e1b392e6803f58842158cfc803304f40ac8614802b04f430a81d322de01cc51c4005805a001400a827d03d100560028003041e007c6fa8029004e4a84017938b002a354c47a8141028a14cca048f80802b0014001820f005e009c95080f10096007c6fa80150466006410f8d99009e2a540a081451f0100be01480050006009c328804b003e083c00a824d040a0a2c345802f016e53648a58ee90bee13dc804402f800619449508df5007207c439086d9041e07ec00482330062084404d8a95028205148c080790186014c11c91d70ed23d2c022817a803f001400a801f005209bc0178003028a37ec1c1402f800a000c00a802904de083c1458289005e00c68a58a94805f012c001820f040a1a2c13892a103e61c7c3ab8031005e0242018c04b0006083c102868b0466208c0018271254207cc38f8757005f077c0a0829e80530014001820f002a01241198027009603bc0474027802a09ba00fc015000a09bc0258023011d00667f58e4b0a7e4e2200ac22f002a0014001826502ca194416c8086802b09941168e4705b20014001820f254207cc39086d9002a4e2c9b18019028200a40ee801f1bea009c9d78ede8053211c8fc853f1a31007e1329363000a000c107938b1c8e007c1a6914728fa2ca200fc14108ca00241328e47000a000c95082cb048200a400f806a805309949b180050006083c9c580290d72550c34e86a11a7e3c72014d20700064a840f9871b0d820aac47684c1060a079c1d785b10e1e0f6200cc2d9002a4d8c0028003041e4e2c11392a103e61c6400c8fb9206640ac81a9031034a407a013c0031211006600a800905b208b40028003041e0b2c013802908ca090416582d9005e077c9b1800500064a840f9871923221dfc13280310a6614fc2b594891a321f8c00c9493231e0cdc1e2837e8063077c107938b001207ec105804f105a127406f8071065650ec8a387fb165100be141806d18762acc0ba91da804f005400482d9000a000c10782cb004e00a6015802180aa1adc010893c804f0d3416c801526c60014001820f271609940ef849327ca06ec09b81f7167d0056232800905b208b40028003041e0994165824103c6081c00a8029028247e485a81c7005e040403691db003e250c6468027144d00be13290b5000a000c10782070512)) (q (ReplayFast.packedGroup 6 0x5a4008805b00ca00041168109015201c4029815d02b6121c4ce8453069257ec21781bd07c6176427d858300522a342fb80270019014e0168031004601cc0084043802200c4016802300bd00ee9f38030802300c4016802300ca0044106859d0b4258f49f38013007611940ae815b090e010c06080478142011a021c009000201061658109001500ee018801127ce000427c809b0b421674004858d23ea028c0cf8035820217b48b793e319190046000803100da04040a08009041e00d427c803b000a067c9e982a3002246ec4f3403b8012000416581090ca21194005403583ba12341238088806300b40188041006900c6016805b00ca0004117822d021200ec00193d5070600f40ae815b006201c49a2857f0102114c27b81bd005100c6001807100020b742bf8030807b000c039403b800200b4054820f25ce024401a402f805e083a016c02d00d100d60008382805b00b401a8165090e013201ac0bf00060aac328848709bd00b60b2802d000200d410691df006a000c01cc0bf02124d8c2dd403582ca00b408482cb001200041078465001602442c7803e801704040058c8d0342289a016c1dd025e000485a815f129a04b403b400b8136040403684f923b6497c90587710ed231bc384875b01550006016804300020e0400585a50002014c13e8003006a030401c806f0a0651d404a8009005a1634119939f0b86088c8e0803b06d6464c418801b027a01d42098ce90c521334359879518fe33b201dc095007a030201cc00b0002014c00180c1005a01541148039007620ac040403980aa08a40058001000600e4060405580161694000804304fa000c01a85a30b3e0304119809900f6470473e4053841a002a01ac34d00c2374401a40438016000403480650182167c2d1820d0012010c232815d02b6122c4f48053012a02d400240538016168c2cf80c1000609f4023c081007608cc022c823000d010e00080c10016000c8fa80a3007b3e3404640399072023201ac05900aa011c06080690cfe10c4053877900ba16ac01c841f0252015a000c22d0016000c13e802d0b4a042405480010b46083401a836b024e014c8be84a50a86464c012403584fa002c00185a5005a089c0848001041a168c054801f00a622848be84a50a2600d4146801b071e0dba01ad17d0735007e0308047085640b2000c02d015208b4005800304fa05a42d2834d0282019400f836b090a122c00786b9041a0114000802580fe0092000c14104be0d84000884f09764b8200fc02d00ca050411682270016000c13e85a51b8647d42d1820d011a007c35c80011292010c04f803508ae160c25c4035826600f41ce8360800305a41a691932276061430d8617058a13dc2fb881b01162c5c000401f80ca474400f84092b7900b6005800304fa0d3403c800f080d002e016827d006a002c10780af0126120c244808501420e0404084f7058a3a22049c0af001600b41bb94d90096024c6fd40af84fa00d4034402d9a4a002e13e800b005900a6014802c806300c4016401f803e00b2003c007005902ae1f8802c800300040cb4037806e00b2053c0010231027e04f802c814b4c0401640a3864e00b2050cb1f00590276465802c812f15840164095acc200b2049c7d30059024600089a6811b0004779408b8002376a041c4af005902060008f4880ff000478d407d9fd600b203dcb13005901e69af802c80ef52240164075883600b2039c00128a101c60008e3880df0944016406b849e00b2033c24d00590196086802c80c30004799405d80023cfa02dc10f005901660008f3080af000479d405580023d02028c0011e3d011e0008f428073000479b400b808e00d401c8001152a014411480551d82289400594d9027e018428a80ec80ab00040288229152a3b0451291a9273e0f6c1af800480a335cc54a8a250aa200047748f44809300046ff81511e8d011e0168047041e00d4028815b02ba043c086804900ae024402a4057821a043c0ae815b041e35cc4118055a40a0dc2024c10f009205cc6b94051806a09ba023c02d007300d40008f45018237ec1268ee8806b00d401c84830912123c016820f045a011ca6c8191144a013c74487d3058a006a023c035007208b42418047009b000403d80be808f391c1b3804f000237547b88ec71ebe3e2c9a9403998d200d60008039041e00b41168009006a09940238191144a3b041b8917d067a1254000807501464a7c89d8f1a808f0994107848b090a043c08681910ad228941b8859310aa4812022c0011bea3cd42f88f32806b0004004822d005a0b6401c820f017e011c02881df092a00d40268cf300a60a2425780fb1d82028a01ac4950492119410781fb05960d9c0278053241e00d402240538142002201ac0090ec254c43b4941f006a340a028c039017e11f4205803e809f000479c4047817e27a401fc001234900e601682d900720ddc18380e88073059400087ed017e0904033403380023db2013c0011eea3dbc33e8f72801b00040068e62801f0004760400d9f0645c47b4400b87c2176c13f40059e8a00060068001000a064a000c00b00064f640008df5000a08340b481f50e321c8438f87490dc61d5c0138de11bde36d470b82730c22503c8df800f01ca02cc6868e070c820a6a013c027069a002c0018001237e54da013c00b041a) (q (ReplayFast.packedGroup 5 0x1c0008005001600240068109001e007c08085ed070603fc12482cb020201b435581eb264e30ec314888b0e061da4aef925f098e263458e400f8596001c00080050202002400687770029001e0038001000a0e0a003c00b0762005c00780a1002216342ce820d0b42430c06080f10482002c35b8001000a040403686ab001217b4006808f0702536400d80070466172400e860100de1c0404e87f3033e30ec2da875b1116014494f82771891001e00980068023005c006800b0d6e3e5407c400f8016005c0a380ff07621adc2328005001a0004116822f0152003c7ca80f9041a39842a083e120ba13b489d8024800b0064001800b0022008c01380c1000a00a40338ee8804f000400580190022000c0068109004e02a401740278046000c043802e8047000c0f580288023004400c8003041e003400080230096578c7ca94d9092e14cc041820a8047006400180910032000c107882f007d004600c8003041e002c00083b100210066039804f001a000400c8023092e017c9ea8f4d02fe01f2011c0190012003400082cb0212017c106849728ea00ac02740198016005c0a38070802f002c1d8804c802718e404a9075286253cc95985fc80170004006801300162b440194013801a008c005c001001a00240058013005a009c018806d002e006423a92228063002c000800d0012004c0168027012a067a013c0590092009a016c00b007a1942009c2cb0016003452b80090002004c328858d09f200d2009c013001600f4014c20f271607ba013c101002b273407e8a9e802718e4005800d0002004c00a820d014a1ddc070401580161942009c16d0ca1002e000800d001211940098015001600660368101002e06844f390b7144d005e55993d300b1002e0008013002a11940048095033e002a00ac0010026119402080088027004c232800d14ae002400080270b1a000c00a8017012e179400c946328d25454002867f1896085c42b94f9018632bc56b4019818201a44d980f10b42167400981df008a0e0411940178c8e083400b4015804e004c001859d0b1a1194004800d00020b2c1168109001e00b400a801900e2000c0098177005100660138003005a00e200ac2c9002a0062016c00300c601c2013c20f005a009c00284650012025405a4027841e009c016d38b0121009e00681df004e02a402f80ad037e139a013c20f000252dc1028227002602fc037806b00be024410095b908c60c5c01b40238002126a008cebf01210036018802d00460194008803b0026010c106859d0b4258f400680c1004e05740ad8487008d009e0118072801b010c01885a10b3a00b4011803b0026) (ReplayFast.packedGroup 2 0x4002806d000e00241ba80030ca10026003800d010a001c001800b001a000400495e301523e54299820f041623dcb1240098002001400482cb05d5002608480070006002c05f8021041d001e00080050706001c00581eb0d6e091424f883b001201f40c580a28013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31010 : (runProg 6 (evenMask 217) (s31010,get4 s31010 0) p31010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h60 h68 h78 h82 h84 h86 h88 h92 h104 h106 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R Z7635 u92 92),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4812 u72 72) u87 87) u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2087 42),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R Z2881 u24 24),(R Z6834 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4112 u120 120),(R Z7729 u122 122),(R u1 Z195 1)⟩,⟨Z1361,(R Z4973 u26 26),Z1361,Z1361⟩,⟨Z2275,(R Z5704 u126 126),Z2275,Z2275⟩,⟨Z3196,Z6984,Z3196,Z3196⟩⟩,⟨⟨Z460,(R Z4404 u26 26),(R (R Z7819 u40 40) u104 104),Z460⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5109 u26 26) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5868 u60 60) u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3437,(R (R Z7153 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z657 79),(R Z4587 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1886,(R (R Z5443 u87 87) u96 96),Z1886,Z1886⟩,⟨(R u113 Z2624 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3644,(R (R Z7286 u82 82) u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3884,(R Z7654 u92 92),(R u65 Z25 65)⟩,⟨(R u86 Z1058 86),(R (R Z4846 u72 72) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2145 42),(R Z5560 u26 26),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z2961 u122 122),(R (R Z6855 u68 68) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z247,(R Z4155 u78 78),(R (R Z7748 u40 40) u104 104),Z247⟩,⟨(R (R (R Z1420 u20 20) u26 26) u60 60),(R Z5003 u96 96),(R (R (R Z1420 u20 20) u26 26) u60 60),(R (R (R Z1420 u20 20) u26 26) u60 60)⟩,⟨Z2303,(R (R Z5730 u60 60) u96 96),Z2303,Z2303⟩,⟨(R u127 Z3257 127),Z7014,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4448,(R Z7836 u122 122),(R u15 Z517 15)⟩,⟨(R Z1763 u106 106),(R (R Z5140 u78 78) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2505 u104 104),(R Z6014 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3495,(R Z7178 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z696,(R Z4688 u60 60),Z696,Z696⟩,⟨Z1919,(R (R (R Z5463 u87 87) u96 96) u126 126),Z1919,Z1919⟩,⟨(R u84 Z2688 84),(R (R Z6646 u40 40) u104 104),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3684,(R (R Z7363 u40 40) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3996 u26 26) u72 72),(R (R Z7684 u92 92) u122 122),(R u1 Z42 1)⟩,⟨Z1235,(R (R Z4896 u60 60) u72 72),Z1235,Z1235⟩,⟨Z2203,(R (R Z5606 u60 60) u96 96),Z2203,Z2203⟩,⟨(R u127 Z3062 127),(R (R Z6880 u68 68) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4327 u87 87) u96 96),Z7764,(R u15 Z305 15)⟩,⟨Z1494,(R Z5026 u120 120),Z1494,Z1494⟩,⟨Z2344,(R Z5759 u60 60),Z2344,Z2344⟩,⟨Z3320,(R Z7036 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z565,(R Z4510 u126 126),Z565,Z565⟩,⟨Z1809,(R (R Z5162 u78 78) u120 120),Z1809,Z1809⟩,⟨(R u113 Z2532 113),Z6154,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3539,(R (R Z7236 u82 82) u92 92),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4732 u60 60) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1946 u40 40),(R Z5495 u87 87),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2743 113),(R Z6733 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3741,Z7450,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4038 u72 72) u120 120),Z7708,(R u65 Z128 65)⟩,⟨Z1286,(R Z4954 u87 87),Z1286,Z1286⟩,⟨Z2240,(R Z5653 u96 96),Z2240,Z2240⟩,⟨(R u63 Z3137 63),(R Z6912 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4375 u26 26),Z7789,(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5091 u78 78) u87 87) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2363,(R Z5810 u126 126),Z2363,Z2363⟩,⟨Z3375,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z613 u68 68),(R (R Z4545 u60 60) u96 96),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1838,(R (R Z5421 u26 26) u87 87),Z1838,Z1838⟩,⟨(R u49 Z2551 49),(R Z6446 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3595,(R Z7261 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z811,(R (R (R Z4754 u26 26) u72 72) u78 78),Z811,Z811⟩,⟨(R Z1976 u104 104),(R Z5515 u26 26),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u86 Z2798 86),(R Z6769 u68 68),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3799,Z7597,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R Z7639 u92 92),(R u1 Z7 1)⟩,⟨(R u84 Z953 84),(R (R Z4817 u26 26) u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2131 u106 106),(R Z5543 u26 26),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6839 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4133 u26 26) u78 78),(R (R Z7734 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z1381,(R (R Z4977 u26 26) u60 60),Z1381,Z1381⟩,⟨Z2285,(R Z5708 u96 96),Z2285,Z2285⟩,⟨(R u63 Z3233 63),Z6993,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z4413 u26 26) u60 60),(R (R Z7823 u40 40) u104 104),(R u42 Z474 42)⟩,⟨(R u42 Z1723 42),(R (R (R Z5113 u26 26) u60 60) u78 78),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2454,(R Z5875 u68 68),Z2454,Z2454⟩,⟨Z3456,(R (R (R Z7157 u40 40) u104 104) u122 122),Z3456,Z3456⟩⟩,⟨⟨(R Z669 u78 78),(R Z4616 u60 60),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1896,(R Z5450 u87 87),Z1896,Z1896⟩,⟨(R u113 Z2635 113),Z6614,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3654,(R (R Z7291 u82 82) u122 122),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3918 u26 26),(R Z7661 u92 92),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4850 u72 72) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2149 42),(R (R Z5578 u26 26) u120 120),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3018,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z260,(R Z4170 u78 78),(R (R Z7752 u40 40) u104 104),Z260⟩,⟨Z1456,(R (R Z5009 u96 96) u120 120),Z1456,Z1456⟩,⟨Z2317,(R (R Z5742 u96 96) u126 126),Z2317,Z2317⟩,⟨Z3264,(R (R Z7018 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z529 15),(R Z4460 u120 120),(R Z7841 u122 122),(R u15 Z529 15)⟩,⟨Z1774,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2514 49),Z6050,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3501,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z728 15),(R Z4700 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1924,(R (R Z5470 u87 87) u120 120),Z1924,Z1924⟩,⟨Z2700,Z6681,Z2700,Z2700⟩,⟨Z3708,(R Z7369 u122 122),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4004 u72 72),Z7688,(R u65 Z68 65)⟩,⟨(R Z1259 u26 26),(R (R Z4906 u78 78) u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2214,Z5612,Z2214,Z2214⟩,⟨Z3114,Z6886,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z320 15),(R Z4348 u87 87),(R Z7768 u122 122),(R u15 Z320 15)⟩,⟨Z1499,(R Z5045 u60 60),Z1499,Z1499⟩,⟨(R u42 Z2349 42),(R Z5777 u60 60),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3325,(R Z7047 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z579,(R Z4518 u96 96),Z579,Z579⟩,⟨Z1815,(R (R Z5181 u60 60) u78 78),Z1815,Z1815⟩,⟨(R u113 Z2537 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,(R Z7244 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z759 15),(R Z4739 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1957,(R (R Z5501 u60 60) u87 87),Z1957,Z1957⟩,⟨Z2753,(R Z6743 u68 68),Z2753,Z2753⟩,⟨Z3760,Z7458,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4048 u72 72) u126 126),(R (R Z7713 u40 40) u104 104),Z146⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),(R Z4958 u87 87),(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨(R u42 Z2244 42),(R (R Z5660 u96 96) u120 120),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3164 127),(R Z6931 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4381 u26 26),Z7794,(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5096 u78 78) u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u42 Z2367 42),(R (R Z5814 u60 60) u120 120),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3393,Z7123,Z3393,Z3393⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R Z4550 u96 96) u126 126),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1847,(R (R Z5426 u26 26) u87 87),Z1847,Z1847⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R (R Z6466 u40 40) u92 92) u104 104),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3614,(R Z7268 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4759 u72 72) u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2003,(R (R Z5519 u26 26) u60 60),Z2003,Z2003⟩,⟨(R u63 Z2811 63),(R Z6783 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3813,Z7607,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u1 Z16 1)⟩,⟨Z1023,(R (R (R Z4824 u26 26) u60 60) u72 72),Z1023,Z1023⟩,⟨(R u42 Z2137 42),(R (R Z5548 u26 26) u120 120),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u49 Z2921 49),(R Z6843 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4138 u78 78),Z7739,(R u65 Z225 65)⟩,⟨(R Z1390 u92 92),Z4982,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2289 u106 106),(R (R Z5715 u60 60) u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3241 63),Z6997,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4419 u26 26) u126 126),(R (R Z7827 u40 40) u104 104),(R Z506 u78 78)⟩,⟨Z1750,(R (R Z5125 u60 60) u78 78),Z1750,Z1750⟩,⟨(R Z2478 u40 40),(R Z5954 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3463,(R Z7162 u122 122),Z3463,Z3463⟩⟩,⟨⟨Z688,Z4634,Z688,Z688⟩,⟨Z1901,(R (R Z5454 u87 87) u96 96),Z1901,Z1901⟩,⟨Z2659,(R (R Z6634 u40 40) u104 104),Z2659,Z2659⟩,⟨Z3665,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3959,(R (R (R Z7670 u40 40) u92 92) u104 104),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4859 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2153 42),(R (R Z5582 u26 26) u60 60),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3037 63),(R Z6869 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4184 u60 60) u78 78),Z7756,(R Z271 u22 22)⟩,⟨Z1470,Z5015,Z1470,Z1470⟩,⟨Z2327,(R (R (R Z5750 u60 60) u96 96) u120 120),Z2327,Z2327⟩,⟨(R u63 Z3272 63),Z7022,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4476,Z7846,(R u79 Z544 79)⟩,⟨Z1788,(R Z5153 u78 78),Z1788,Z1788⟩,⟨(R u49 Z2524 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R (R Z7227 u82 82) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z741 15),(R Z4710 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1932,(R Z5476 u87 87),Z1932,Z1932⟩,⟨(R u49 Z2718 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3719,(R Z7387 u122 122),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4014 u72 72),Z7692,(R u1 Z89 1)⟩,⟨Z1265,(R Z4911 u78 78),Z1265,Z1265⟩,⟨Z2219,Z5621,Z2219,Z2219⟩,⟨(R (R Z3121 u92 92) u122 122),Z6895,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z354,(R (R Z4361 u60 60) u87 87),(R (R Z7777 u40 40) u104 104),Z354⟩,⟨Z1510,(R Z5052 u60 60),Z1510,Z1510⟩,⟨(R u42 Z2353 42),(R Z5783 u120 120),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3351,Z7058,Z3351,Z3351⟩⟩,⟨⟨Z585,(R Z4530 u96 96),Z585,Z585⟩,⟨Z1821,(R (R Z5187 u78 78) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2543 49),Z6298,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3575,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z763 15),(R Z4743 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1968,(R (R Z5505 u87 87) u126 126),Z1968,Z1968⟩,⟨Z2765,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2765,Z2765⟩,⟨Z3764,(R (R Z7469 u40 40) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z156,(R Z4080 u96 96),(R (R (R Z7717 u40 40) u104 104) u122 122),Z156⟩,⟨Z1341,(R (R Z4963 u87 87) u120 120),Z1341,Z1341⟩,⟨Z2251,(R Z5669 u120 120),Z2251,Z2251⟩,⟨Z3182,(R (R Z6964 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),(R Z4386 u26 26),(R (R Z7799 u40 40) u104 104),(R u65 Z440 65)⟩,⟨(R Z1630 u24 24),(R (R (R Z5100 u60 60) u78 78) u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z5833 u60 60),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3399,Z7131,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z621 15),Z4576,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R (R Z5430 u26 26) u87 87) u126 126),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2597 49),(R (R Z6505 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3618,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z4799 u26 26) u72 72) u87 87),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2022,(R (R Z5529 u26 26) u120 120),Z2022,Z2022⟩,⟨(R u63 Z2824 63),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3823,(R (R Z7614 u40 40) u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R Z7649 u92 92),(R u65 Z21 65)⟩,⟨(R Z1045 u22 22),(R (R Z4837 u72 72) u126 126),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2141 42),(R Z5555 u26 26),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2953 113),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4148 u78 78) u96 96),Z7743,(R u65 Z237 65)⟩,⟨(R (R Z1415 u20 20) u26 26),Z4993,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2293,(R Z5721 u96 96),Z2293,Z2293⟩,⟨(R u127 Z3250 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4432,(R (R (R Z7831 u40 40) u104 104) u122 122),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1759 u106 106),(R (R Z5135 u78 78) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2501 u104 104),(R Z5990 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3488,Z7167,Z3488,Z3488⟩⟩,⟨⟨Z692,(R Z4648 u126 126),Z692,Z692⟩,⟨Z1911,(R (R Z5459 u87 87) u96 96),Z1911,Z1911⟩,⟨(R (R Z2672 u20 20) u60 60),(R (R Z6640 u40 40) u104 104),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,⟨Z3677,(R (R Z7355 u40 40) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3978 u72 72) u78 78),(R (R Z7677 u92 92) u122 122),(R u1 Z38 1)⟩,⟨(R Z1150 u24 24),(R (R Z4873 u72 72) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2158 42),(R (R (R Z5586 u26 26) u60 60) u126 126),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3051 127),(R Z6875 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4320 u87 87),Z7760,(R u86 Z292 86)⟩,⟨Z1482,(R Z5020 u126 126),Z1482,Z1482⟩,⟨Z2338,Z5755,Z2338,Z2338⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R Z7030 u122 122),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4498,(R Z7851 u122 122),(R u79 Z555 79)⟩,⟨Z1798,(R Z5157 u78 78),Z1798,Z1798⟩,⟨(R u113 Z2528 113),Z6130,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3524,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z745 79),(R Z4720 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1942,(R (R Z5480 u87 87) u126 126),Z1942,Z1942⟩,⟨(R u113 Z2732 113),(R Z6726 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3733,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4030 u72 72),(R Z7696 u122 122),(R u1 Z102 1)⟩,⟨Z1280,(R (R Z4919 u60 60) u78 78),Z1280,Z1280⟩,⟨Z2230,(R Z5648 u60 60),Z2230,Z2230⟩,⟨(R u63 Z3125 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4366 u87 87) u126 126),(R (R (R Z7781 u40 40) u104 104) u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨(R u86 Z1531 86),(R (R Z5056 u60 60) u126 126),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u42 Z2359 42),(R (R Z5787 u120 120) u126 126),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3357,Z7076,Z3357,Z3357⟩⟩,⟨⟨Z590,(R Z4538 u96 96),Z590,Z590⟩,⟨Z1828,(R (R (R Z5191 u78 78) u120 120) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2547 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3586,(R Z7254 u82 82),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4748 u72 72) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1972 u104 104),(R Z5509 u26 26),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2777 u22 22),(R (R Z6759 u68 68) u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3773,(R Z7487 u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4092,Z7723,(R Z165 u20 20)⟩,⟨Z1351,(R (R Z4968 u26 26) u96 96),Z1351,Z1351⟩,⟨Z2260,(R Z5677 u120 120),Z2260,Z2260⟩,⟨Z3190,(R Z6977 u92 92),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z449 65),(R Z4398 u26 26),Z7810,(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5104 u26 26) u78 78) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5859 u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3432,(R (R Z7138 u40 40) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z632 15),(R Z4581 u60 60),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1871,(R Z5439 u87 87),Z1871,Z1871⟩,⟨(R u49 Z2610 49),(R Z6530 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,(R Z7279 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4803 u72 72) u87 87),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2028 u104 104),(R (R Z5534 u26 26) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R (R Z6828 u68 68) u92 92) u122 122),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3829,Z7623,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R (R Z4814 u26 26) u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2099,(R (R (R Z5540 u26 26) u60 60) u96 96),Z2099,Z2099⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6835 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4116 u60 60),Z7730,(R u1 Z199 1)⟩,⟨Z1364,(R Z4974 u26 26),Z1364,Z1364⟩,⟨Z2276,(R (R Z5705 u60 60) u120 120),Z2276,Z2276⟩,⟨Z3197,(R (R Z6985 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u42 Z463 42),(R Z4408 u26 26),(R (R Z7820 u40 40) u104 104),(R u42 Z463 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5110 u26 26) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5869 u60 60) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R (R Z7154 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z658 79),(R Z4588 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1892,(R Z5444 u87 87),Z1892,Z1892⟩,⟨(R u113 Z2632 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3649,(R Z7288 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3885,(R Z7658 u92 92),(R u65 Z26 65)⟩,⟨(R u86 Z1059 86),(R (R Z4847 u60 60) u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2146 42),(R (R Z5565 u26 26) u126 126),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2971 42),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z249,(R Z4158 u78 78),(R (R Z7749 u40 40) u104 104),Z249⟩,⟨Z1447,(R Z5006 u96 96),Z1447,Z1447⟩,⟨Z2304,(R (R Z5731 u96 96) u126 126),Z2304,Z2304⟩,⟨(R u127 Z3259 127),(R Z7015 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4452,Z7837,(R u15 Z518 15)⟩,⟨Z1765,(R (R Z5144 u78 78) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2509 49),(R Z6022 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z697,(R Z4692 u126 126),Z697,Z697⟩,⟨Z1920,(R Z5464 u87 87),Z1920,Z1920⟩,⟨(R u84 Z2689 84),(R (R Z6647 u40 40) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3686,Z7364,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u72 72),(R Z7685 u92 92),(R u1 Z43 1)⟩,⟨Z1247,(R (R Z4899 u60 60) u72 72),Z1247,Z1247⟩,⟨Z2209,(R (R Z5607 u96 96) u126 126),Z2209,Z2209⟩,⟨(R u127 Z3063 127),(R Z6881 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4328 u87 87) u96 96),(R Z7765 u122 122),(R u15 Z308 15)⟩,⟨Z1495,(R Z5027 u60 60),Z1495,Z1495⟩,⟨Z2345,(R Z5760 u126 126),Z2345,Z2345⟩,⟨Z3321,(R (R Z7041 u82 82) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z567,(R Z4515 u96 96),Z567,Z567⟩,⟨Z1812,(R (R Z5163 u60 60) u78 78),Z1812,Z1812⟩,⟨(R u113 Z2534 113),Z6162,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3540,(R (R (R Z7237 u82 82) u92 92) u122 122),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4733 u72 72) u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1950 u40 40),(R (R Z5498 u87 87) u126 126),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2744 113),(R Z6738 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3756,(R Z7452 u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4040 u72 72) u120 120),Z7710,(R u65 Z129 65)⟩,⟨Z1287,(R (R Z4955 u87 87) u96 96),Z1287,Z1287⟩,⟨Z2241,(R Z5654 u96 96),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z6913 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4377 u26 26) u96 96),(R Z7790 u122 122),(R u1 Z420 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5092 u78 78) u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2364,(R Z5811 u120 120),Z2364,Z2364⟩,⟨Z3378,(R Z7114 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4546 u60 60) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1840 u40 40),(R (R Z5422 u26 26) u87 87),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2568 113),(R Z6450 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3602,(R Z7263 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4756 u72 72) u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z5516 u26 26),Z1977,Z1977⟩,⟨(R (R Z2800 u120 120) u126 126),(R (R (R Z6772 u40 40) u68 68) u104 104),(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩,⟨Z3800,(R (R Z7598 u40 40) u104 104),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R Z7641 u92 92),(R u1 Z8 1)⟩,⟨(R Z969 u87 87),(R (R Z4821 u26 26) u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2133 u106 106),(R Z5545 u26 26),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2912,(R Z6840 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4134 u26 26) u78 78),Z7735,(R u1 Z212 1)⟩,⟨Z1382,(R (R Z4978 u26 26) u126 126),Z1382,Z1382⟩,⟨Z2286,(R Z5711 u96 96),Z2286,Z2286⟩,⟨(R u63 Z3234 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4415 u26 26) u60 60),(R (R Z7824 u40 40) u104 104),(R Z480 u26 26)⟩,⟨(R u42 Z1726 42),(R (R (R Z5114 u26 26) u78 78) u126 126),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2475 u40 40),Z5883,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3458,Z7158,Z3458,Z3458⟩⟩,⟨⟨Z677,(R Z4618 u126 126),Z677,Z677⟩,⟨Z1897,(R (R Z5451 u87 87) u120 120),Z1897,Z1897⟩,⟨(R u113 Z2636 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3656,(R (R Z7292 u82 82) u122 122),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3931 u96 96),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4855 u72 72) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2150 42),(R (R Z5579 u26 26) u60 60),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3030 63),(R (R (R Z6866 u40 40) u68 68) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z262,(R Z4174 u78 78),(R (R (R Z7753 u40 40) u104 104) u122 122),Z262⟩,⟨Z1464,(R (R Z5010 u60 60) u96 96),Z1464,Z1464⟩,⟨Z2318,(R (R Z5745 u60 60) u96 96),Z2318,Z2318⟩,⟨(R u63 Z3266 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4466 u126 126),(R Z7842 u122 122),(R u15 Z531 15)⟩,⟨Z1782,(R Z5148 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2515 49),(R Z6054 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3503,(R Z7219 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z731 15),(R Z4704 u60 60),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1929,(R (R Z5471 u60 60) u87 87),Z1929,Z1929⟩,⟨(R u49 Z2706 49),(R Z6705 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3710,(R (R Z7378 u40 40) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4006 u72 72) u96 96),Z7689,(R u65 Z70 65)⟩,⟨(R Z1260 u26 26),(R (R Z4907 u26 26) u78 78),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2215,Z5613,Z2215,Z2215⟩,⟨(R Z3118 u122 122),(R Z6889 u92 92),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4352 u87 87),(R (R Z7769 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1500,(R Z5046 u126 126),Z1500,Z1500⟩,⟨Z2350,(R Z5778 u126 126),Z2350,Z2350⟩,⟨Z3326,(R Z7048 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z580,(R Z4519 u96 96),Z580,Z580⟩,⟨Z1817,(R Z5183 u78 78),Z1817,Z1817⟩,⟨(R u113 Z2540 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3559,(R Z7246 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4740 u72 72) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1958,(R (R Z5502 u87 87) u126 126),Z1958,Z1958⟩,⟨Z2755,(R Z6744 u68 68),Z2755,Z2755⟩,⟨Z3761,(R Z7460 u122 122),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z150,(R Z4064 u87 87),(R (R Z7714 u40 40) u104 104),Z150⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z4960 u87 87),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u42 Z2246 42),(R (R Z5661 u60 60) u96 96),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3165 127),(R Z6934 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z429,(R Z4383 u26 26),(R Z7795 u122 122),Z429⟩,⟨Z1619,(R (R Z5097 u78 78) u87 87),Z1619,Z1619⟩,⟨Z2368,(R (R Z5815 u120 120) u126 126),Z2368,Z2368⟩,⟨Z3394,Z7124,Z3394,Z3394⟩⟩,⟨⟨Z618,(R (R Z4552 u96 96) u126 126),Z618,Z618⟩,⟨Z1852,(R (R Z5427 u26 26) u87 87),Z1852,Z1852⟩,⟨Z2594,(R Z6486 u92 92),Z2594,Z2594⟩,⟨Z3615,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4764 u72 72) u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R (R Z5520 u26 26) u126 126),Z2015,Z2015⟩,⟨(R u63 Z2814 63),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3814,Z7609,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z7646 u92 92),(R u1 Z18 1)⟩,⟨Z1037,(R (R (R Z4825 u26 26) u72 72) u126 126),Z1037,Z1037⟩,⟨(R u42 Z2138 42),(R (R Z5550 u26 26) u126 126),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u49 Z2927 49),(R Z6844 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4140 u78 78),(R Z7740 u122 122),(R u65 Z227 65)⟩,⟨(R Z1392 u92 92),(R Z4989 u60 60),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2290 u106 106),(R (R Z5716 u96 96) u126 126),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u63 Z3247 63),Z6998,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4424,(R (R Z7828 u40 40) u104 104),(R (R Z507 u78 78) u106 106)⟩,⟨Z1751,(R Z5128 u78 78),Z1751,Z1751⟩,⟨(R Z2479 u40 40),(R Z5970 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3464,Z7163,Z3464,Z3464⟩⟩,⟨⟨Z689,(R Z4638 u120 120),Z689,Z689⟩,⟨Z1905,(R (R Z5455 u87 87) u96 96),Z1905,Z1905⟩,⟨(R (R Z2669 u20 20) u60 60),(R (R Z6635 u40 40) u104 104),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3668,Z7343,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,(R Z3973 u72 72),(R (R (R Z7671 u40 40) u92 92) u104 104),Z35⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4865 u72 72) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2154 42),(R (R Z5583 u26 26) u126 126),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3045 127),(R Z6870 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4186 u78 78) u126 126),Z7757,(R Z272 u22 22)⟩,⟨Z1471,Z5017,Z1471,Z1471⟩,⟨Z2328,(R (R (R Z5751 u96 96) u120 120) u126 126),Z2328,Z2328⟩,⟨(R u63 Z3273 63),Z7023,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4478,(R Z7847 u122 122),(R u79 Z545 79)⟩,⟨Z1789,(R (R Z5154 u78 78) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2525 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3519,(R (R Z7228 u82 82) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z742 79),(R Z4712 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,(R Z5477 u87 87),Z1933,Z1933⟩,⟨(R u49 Z2719 49),(R (R Z6719 u68 68) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3721,Z7390,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4018 u72 72),Z7693,(R u1 Z90 1)⟩,⟨Z1267,(R Z4912 u78 78),Z1267,Z1267⟩,⟨Z2223,(R Z5623 u60 60),Z2223,Z2223⟩,⟨(R Z3122 u92 92),Z6896,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z364,(R (R Z4363 u60 60) u87 87),(R (R Z7778 u40 40) u104 104),Z364⟩,⟨Z1516,(R Z5053 u126 126),Z1516,Z1516⟩,⟨(R u42 Z2354 42),(R Z5784 u60 60),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨Z586,(R Z4532 u96 96),Z586,Z586⟩,⟨Z1822,(R (R Z5188 u60 60) u78 78),Z1822,Z1822⟩,⟨(R u49 Z2544 49),(R Z6302 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3581,(R Z7251 u82 82),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z764 15),(R Z4745 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1969,(R (R (R Z5506 u60 60) u87 87) u120 120),Z1969,Z1969⟩,⟨Z2767,(R (R Z6754 u68 68) u82 82),Z2767,Z2767⟩,⟨Z3765,(R (R Z7471 u40 40) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z159,Z4084,Z7718,Z159⟩,⟨Z1343,(R (R Z4964 u60 60) u87 87),Z1343,Z1343⟩,⟨(R u42 Z2253 42),(R Z5670 u60 60),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3184,(R Z6971 u92 92),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z441 65),(R Z4387 u26 26),(R (R Z7800 u40 40) u104 104),(R u65 Z441 65)⟩,⟨(R Z1631 u24 24),(R (R (R Z5101 u78 78) u87 87) u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z5834 u126 126),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3403,Z7132,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z622 15),(R Z4577 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1868 u68 68),(R (R Z5432 u87 87) u96 96),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2598 49),(R (R Z6506 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3619,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4800 u72 72) u87 87),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2024 u104 104),(R (R Z5531 u26 26) u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6818 u68 68) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3826,(R (R Z7615 u40 40) u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7650 u92 92),(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),(R (R Z4838 u72 72) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2142 42),(R (R Z5556 u26 26) u120 120),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2955 113),(R Z6850 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4152 u78 78),Z7744,(R u65 Z238 65)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u60 60),(R Z5000 u60 60),(R (R (R Z1416 u20 20) u26 26) u60 60),(R (R (R Z1416 u20 20) u26 26) u60 60)⟩,⟨(R Z2294 u106 106),(R (R Z5722 u96 96) u120 120),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 Z3252 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4434,(R (R (R Z7832 u40 40) u104 104) u122 122),(R (R Z511 u78 78) u106 106)⟩,⟨(R Z1760 u106 106),(R (R Z5136 u60 60) u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2502 u104 104),(R Z5998 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3489,(R Z7169 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z693,Z4676,Z693,Z693⟩,⟨Z1913,(R (R Z5460 u87 87) u96 96),Z1913,Z1913⟩,⟨(R (R Z2673 u20 20) u60 60),(R (R Z6642 u40 40) u104 104),(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,⟨Z3680,Z7356,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3980 u72 72) u78 78),(R Z7679 u92 92),(R u1 Z39 1)⟩,⟨(R Z1151 u24 24),(R (R Z4874 u60 60) u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,Z5588,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6876 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4322 u87 87),Z7761,(R (R Z295 u72 72) u78 78)⟩,⟨Z1490,Z5023,Z1490,Z1490⟩,⟨Z2339,Z5756,Z2339,Z2339⟩,⟨Z3317,Z7032,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z556 79),Z4500,(R Z7852 u122 122),(R u79 Z556 79)⟩,⟨Z1799,(R Z5159 u78 78),Z1799,Z1799⟩,⟨(R u113 Z2529 113),Z6138,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3525,(R (R Z7232 u82 82) u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4724 u60 60) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1943,(R Z5484 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2733 113),(R Z6729 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3735,(R (R Z7433 u92 92) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4032 u72 72),(R (R Z7698 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1282,(R (R Z4920 u78 78) u126 126),Z1282,Z1282⟩,⟨Z2236,(R Z5649 u126 126),Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R Z6907 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R (R Z4367 u87 87) u126 126),Z7783,Z406⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z5088 u26 26) u78 78) u87 87),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u42 Z2360 42),(R (R Z5788 u60 60) u126 126),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3359,Z7077,Z3359,Z3359⟩⟩,⟨⟨Z595,(R Z4540 u96 96),Z595,Z595⟩,⟨Z1832,(R (R (R Z5192 u60 60) u78 78) u126 126),Z1832,Z1832⟩,⟨(R u49 Z2548 49),Z6407,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3589,(R Z7255 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4749 u60 60) u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1973 u104 104),(R (R Z5510 u26 26) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2778 u22 22),(R (R Z6760 u68 68) u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3774,(R Z7567 u92 92),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4098,Z7724,(R Z166 u20 20)⟩,⟨Z1355,(R Z4969 u26 26),Z1355,Z1355⟩,⟨(R Z2267 u60 60),(R Z5678 u60 60),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3192,(R Z6978 u92 92),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z450 65),(R Z4400 u26 26),Z7813,(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5105 u26 26) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5862 u60 60) u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3433,Z7141,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z633 15),(R Z4583 u60 60),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1873,(R (R Z5440 u87 87) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2621 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3639,(R (R Z7282 u82 82) u122 122),Z3639,Z3639⟩⟩,⟨⟨Z917,(R (R Z4809 u72 72) u87 87),Z917,Z917⟩,⟨Z2029,(R (R Z5536 u26 26) u96 96),Z2029,Z2029⟩,⟨Z2860,(R Z6829 u68 68),Z2860,Z2860⟩,⟨Z3830,Z7625,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R Z7637 u92 92),(R u1 Z5 1)⟩,⟨(R u84 Z951 84),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2121,(R (R (R Z5541 u26 26) u96 96) u126 126),Z2121,Z2121⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6836 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4130 u78 78) u87 87),(R Z7731 u122 122),(R u1 Z200 1)⟩,⟨Z1366,(R Z4975 u26 26),Z1366,Z1366⟩,⟨Z2277,(R (R Z5706 u120 120) u126 126),Z2277,Z2277⟩,⟨Z3200,Z6990,Z3200,Z3200⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4410 u26 26) u120 120),(R (R Z7821 u40 40) u104 104),(R u42 Z466 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5111 u26 26) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5871 u60 60) u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,(R (R Z7155 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z659 79),Z4598,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1893,(R Z5445 u87 87),Z1893,Z1893⟩,⟨(R u113 Z2633 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3651,(R (R Z7289 u82 82) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R (R Z7659 u92 92) u122 122),(R u65 Z27 65)⟩,⟨(R Z1075 u87 87),(R (R Z4848 u72 72) u126 126),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2147 42),(R (R Z5576 u26 26) u126 126),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u42 Z2982 42),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z251,(R Z4160 u78 78),(R (R Z7750 u40 40) u104 104),Z251⟩,⟨Z1452,(R Z5007 u96 96),Z1452,Z1452⟩,⟨Z2313,(R Z5739 u96 96),Z2313,Z2313⟩,⟨(R u127 Z3261 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4456,Z7838,(R u15 Z519 15)⟩,⟨Z1770,(R (R (R Z5145 u78 78) u96 96) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2510 49),(R (R Z6026 u68 68) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,(R Z7192 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z726 15),Z4696,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1922,(R Z5465 u87 87),Z1922,Z1922⟩,⟨(R u84 Z2693 84),(R (R (R Z6650 u40 40) u104 104) u122 122),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3688,Z7365,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4000 u72 72),(R (R Z7686 u92 92) u122 122),(R u1 Z45 1)⟩,⟨Z1254,(R (R (R Z4901 u60 60) u72 72) u120 120),Z1254,Z1254⟩,⟨Z2211,Z5608,Z2211,Z2211⟩,⟨Z3068,(R (R Z6882 u68 68) u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z309 15),(R Z4332 u87 87),Z7766,(R u15 Z309 15)⟩,⟨Z1496,(R Z5028 u126 126),Z1496,Z1496⟩,⟨Z2347,(R Z5765 u120 120),Z2347,Z2347⟩,⟨Z3323,(R Z7043 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z573,(R Z4516 u96 96),Z573,Z573⟩,⟨Z1813,(R (R Z5164 u78 78) u126 126),Z1813,Z1813⟩,⟨(R u113 Z2535 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3542,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4736 u72 72) u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1955,(R Z5499 u87 87),Z1955,Z1955⟩,⟨(R u113 Z2745 113),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3758,(R (R Z7454 u40 40) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4044 u60 60) u72 72),(R Z7711 u122 122),(R u65 Z130 65)⟩,⟨Z1320,(R Z4956 u87 87),Z1320,Z1320⟩,⟨Z2242,(R Z5655 u96 96),Z2242,Z2242⟩,⟨(R u127 Z3162 127),(R (R Z6916 u82 82) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4378 u26 26) u96 96),Z7792,(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5093 u78 78) u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u42 Z2365 42),(R Z5812 u60 60),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3380,Z7118,Z3380,Z3380⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z4547 u60 60) u96 96),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R Z1844 u40 40),(R (R Z5423 u26 26) u87 87),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2570 113),(R Z6451 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3604,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3604,Z3604⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4757 u72 72) u78 78) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5517 u26 26),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,(R Z6773 u68 68),Z2806,Z2806⟩,⟨Z3810,Z7601,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R (R Z7642 u92 92) u122 122),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4822 u26 26) u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5546 u26 26),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2914 49),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4135 u26 26) u78 78),Z7736,(R u1 Z213 1)⟩,⟨(R Z1388 u92 92),(R Z4980 u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2287,(R Z5713 u96 96),Z2287,Z2287⟩,⟨(R u63 Z3237 63),Z6995,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z488,(R (R Z4417 u26 26) u126 126),(R (R Z7825 u40 40) u104 104),Z488⟩,⟨(R u42 Z1727 42),(R (R Z5116 u78 78) u96 96),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R Z2476 u40 40),(R Z5907 u92 92),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3460,Z7159,Z3460,Z3460⟩⟩,⟨⟨Z679,Z4628,Z679,Z679⟩,⟨Z1899,(R (R Z5452 u60 60) u87 87),Z1899,Z1899⟩,⟨Z2647,(R (R Z6631 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3661,Z7297,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3934,(R (R (R Z7668 u40 40) u92 92) u104 104),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4857 u60 60) u72 72) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2151 42),(R (R Z5580 u26 26) u126 126),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3031 63),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4176 u78 78),Z7754,(R Z268 u22 22)⟩,⟨Z1465,(R (R Z5011 u96 96) u126 126),Z1465,Z1465⟩,⟨Z2319,(R (R Z5748 u60 60) u96 96),Z2319,Z2319⟩,⟨(R u63 Z3267 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4470 u96 96),Z7843,(R u79 Z539 79)⟩,⟨Z1786,(R Z5149 u78 78),Z1786,Z1786⟩,⟨(R u49 Z2518 49),Z6062,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z732 15),(R Z4706 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1930,(R (R Z5472 u87 87) u126 126),Z1930,Z1930⟩,⟨(R u49 Z2707 49),(R Z6707 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3716,(R (R Z7381 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4008 u72 72) u96 96),(R (R Z7690 u40 40) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨Z1262,(R Z4909 u78 78),Z1262,Z1262⟩,⟨Z2217,(R Z5614 u120 120),Z2217,Z2217⟩,⟨(R (R Z3119 u92 92) u122 122),Z6891,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4356 u87 87),Z7770,(R u79 Z344 79)⟩,⟨Z1503,(R Z5050 u126 126),Z1503,Z1503⟩,⟨Z2351,(R Z5780 u120 120),Z2351,Z2351⟩,⟨Z3327,(R Z7049 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z581,(R Z4520 u96 96),Z581,Z581⟩,⟨Z1818,(R (R Z5185 u60 60) u78 78),Z1818,Z1818⟩,⟨Z2541,Z6251,Z2541,Z2541⟩,⟨Z3561,(R Z7248 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z761 15),(R Z4741 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1959,(R (R Z5503 u87 87) u120 120),Z1959,Z1959⟩,⟨Z2756,(R Z6746 u68 68),Z2756,Z2756⟩,⟨Z3762,(R (R Z7461 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z152,(R Z4068 u26 26),(R (R Z7715 u40 40) u104 104),Z152⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z4961 u87 87),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2247,(R (R Z5662 u96 96) u126 126),Z2247,Z2247⟩,⟨(R u127 Z3166 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4384 u26 26),(R (R Z7797 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R Z1627 u24 24),(R (R Z5098 u78 78) u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2376,(R (R Z5816 u60 60) u126 126),Z2376,Z2376⟩,⟨Z3395,(R Z7127 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z619 15),Z4568,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1858,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2595 49),(R (R Z6490 u92 92) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3616,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4766 u60 60) u72 72) u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R (R Z5521 u26 26) u96 96),Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6788 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3816,(R (R Z7612 u40 40) u104 104),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7647 u92 92),(R u65 Z19 65)⟩,⟨Z1038,(R Z4828 u72 72),Z1038,Z1038⟩,⟨(R u42 Z2139 42),(R Z5551 u26 26),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u49 Z2932 49),(R Z6846 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4142 u78 78),(R (R Z7741 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1393,(R Z4991 u96 96),Z1393,Z1393⟩,⟨(R Z2291 u106 106),(R Z5719 u96 96),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3248 127),Z6999,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4426 u96 96),(R (R (R Z7829 u40 40) u104 104) u122 122),(R (R Z508 u78 78) u106 106)⟩,⟨Z1754,(R Z5129 u78 78),Z1754,Z1754⟩,⟨Z2492,(R Z5978 u68 68),Z2492,Z2492⟩,⟨Z3465,Z7165,Z3465,Z3465⟩⟩,⟨⟨Z690,(R Z4640 u120 120),Z690,Z690⟩,⟨Z1906,(R (R Z5456 u87 87) u96 96),Z1906,Z1906⟩,⟨(R Z2670 u20 20),(R (R Z6638 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3670,Z7344,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3975 u72 72),(R (R (R (R Z7672 u40 40) u92 92) u104 104) u122 122),(R u1 Z36 1)⟩,⟨Z1141,(R (R Z4866 u60 60) u72 72),Z1141,Z1141⟩,⟨(R u42 Z2155 42),(R (R (R Z5584 u26 26) u60 60) u120 120),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3049 127),(R (R Z6873 u68 68) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4314 u26 26) u87 87),(R Z7758 u122 122),(R Z273 u22 22)⟩,⟨Z1473,(R Z5018 u120 120),Z1473,Z1473⟩,⟨Z2329,(R (R (R Z5752 u60 60) u96 96) u126 126),Z2329,Z2329⟩,⟨(R u63 Z3274 63),(R Z7026 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4492,(R Z7848 u122 122),(R u79 Z550 79)⟩,⟨Z1796,(R (R Z5155 u60 60) u78 78),Z1796,Z1796⟩,⟨(R u113 Z2526 113),(R Z6102 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3521,(R (R Z7229 u82 82) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z743 79),(R Z4716 u60 60),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,(R (R Z5478 u87 87) u120 120),Z1934,Z1934⟩,⟨(R u113 Z2727 113),(R Z6721 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3724,(R Z7396 u122 122),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4020 u72 72),Z7694,(R u1 Z91 1)⟩,⟨Z1268,(R Z4916 u78 78),Z1268,Z1268⟩,⟨Z2224,(R Z5624 u126 126),Z2224,Z2224⟩,⟨(R (R Z3123 u92 92) u122 122),Z6897,(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4364 u60 60) u87 87),(R (R Z7779 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5054 u60 60) u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u42 Z2355 42),(R Z5785 u126 126),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3353,(R Z7067 u122 122),Z3353,Z3353⟩⟩,⟨⟨Z587,(R Z4534 u96 96),Z587,Z587⟩,⟨Z1826,(R (R Z5189 u78 78) u126 126),Z1826,Z1826⟩,⟨(R u49 Z2545 49),Z6310,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3582,(R Z7252 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z765 15),(R Z4746 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1970,(R (R (R Z5507 u87 87) u120 120) u126 126),Z1970,Z1970⟩,⟨(R Z2775 u22 22),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3767,(R (R Z7472 u40 40) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4085,Z7719,(R Z162 u20 20)⟩,⟨Z1349,(R (R Z4965 u87 87) u126 126),Z1349,Z1349⟩,⟨(R u42 Z2255 42),(R Z5671 u126 126),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3185,(R Z6974 u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z446 65),(R Z4390 u26 26),(R (R Z7801 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1659,(R (R Z5102 u26 26) u78 78),Z1659,Z1659⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R Z5835 u60 60) u120 120),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3417,Z7133,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z630 15),(R Z4579 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5433 u87 87),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2608 49),(R (R Z6507 u40 40) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3620,(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),Z3620,Z3620⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z4801 u72 72) u87 87),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2025 u104 104),(R (R Z5532 u26 26) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3827,(R (R Z7616 u40 40) u104 104),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R (R Z7651 u92 92) u122 122),(R u65 Z23 65)⟩,⟨(R Z1048 u22 22),(R Z4839 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2143 42),(R (R Z5557 u26 26) u60 60),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2956 113),(R Z6851 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4153 u78 78),Z7746,(R u65 Z239 65)⟩,⟨(R (R Z1417 u26 26) u60 60),(R Z5001 u126 126),(R (R Z1417 u26 26) u60 60),(R (R Z1417 u26 26) u60 60)⟩,⟨Z2295,(R (R Z5723 u60 60) u96 96),Z2295,Z2295⟩,⟨(R u127 Z3253 127),Z7011,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,Z4440,Z7833,Z512⟩,⟨Z1761,(R (R Z5138 u78 78) u96 96),Z1761,Z1761⟩,⟨Z2503,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2503,Z2503⟩,⟨Z3491,(R Z7175 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z694,Z4680,Z694,Z694⟩,⟨Z1917,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1917,Z1917⟩,⟨(R u84 Z2682 84),(R (R Z6643 u40 40) u104 104),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3682,Z7360,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3992 u72 72) u87 87),(R Z7680 u92 92),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),(R (R Z4881 u60 60) u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2197,(R Z5596 u60 60),Z2197,Z2197⟩,⟨(R u127 Z3057 127),(R (R Z6877 u68 68) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R Z4324 u87 87),(R Z7762 u122 122),Z300⟩,⟨Z1491,Z5024,Z1491,Z1491⟩,⟨Z2342,Z5757,Z2342,Z2342⟩,⟨Z3318,(R Z7033 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z557 79),(R Z4502 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1800,(R Z5160 u78 78),Z1800,Z1800⟩,⟨(R u113 Z2530 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,(R (R Z7233 u82 82) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4726 u120 120) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1944,(R (R Z5486 u60 60) u87 87),Z1944,Z1944⟩,⟨(R u113 Z2738 113),(R (R Z6730 u68 68) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3738,Z7444,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u72 72),Z7702,(R u65 Z126 65)⟩,⟨Z1283,(R (R Z4952 u26 26) u87 87),Z1283,Z1283⟩,⟨Z2237,(R (R Z5650 u60 60) u120 120),Z2237,Z2237⟩,⟨(R u63 Z3128 63),(R Z6909 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4370 u26 26),Z7787,(R u1 Z408 1)⟩,⟨Z1553,(R (R Z5089 u78 78) u87 87),Z1553,Z1553⟩,⟨(R u42 Z2361 42),(R Z5805 u60 60),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3372,(R (R Z7100 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z604,(R (R Z4542 u96 96) u120 120),Z604,Z604⟩,⟨Z1833,(R (R Z5419 u26 26) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2549 49),Z6410,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,(R (R Z7256 u82 82) u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4750 u72 72) u126 126),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1974 u104 104),(R Z5511 u26 26),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2779 u22 22),(R (R Z6762 u68 68) u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3793,(R (R Z7590 u40 40) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4100,(R Z7726 u122 122),(R Z167 u20 20)⟩,⟨Z1356,(R Z4970 u26 26),Z1356,Z1356⟩,⟨Z2273,(R Z5679 u126 126),Z2273,Z2273⟩,⟨Z3194,(R Z6980 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),(R Z4402 u26 26),(R Z7817 u122 122),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5106 u26 26) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5865 u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,(R (R Z7145 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z634 15),(R Z4584 u60 60),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1874,(R (R Z5441 u60 60) u87 87),Z1874,Z1874⟩,⟨(R u113 Z2622 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3641,(R Z7283 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z934,(R (R (R Z4810 u72 72) u87 87) u120 120),Z934,Z934⟩,⟨Z2083,(R (R Z5537 u26 26) u96 96),Z2083,Z2083⟩,⟨Z2870,(R Z6830 u68 68),Z2870,Z2870⟩,⟨Z3831,(R Z7633 u92 92),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7638 u92 92),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),(R (R Z4816 u26 26) u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2130 u106 106),(R Z5542 u26 26),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6837 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4132 u78 78) u87 87),Z7733,(R u1 Z201 1)⟩,⟨Z1367,(R (R Z4976 u26 26) u120 120),Z1367,Z1367⟩,⟨Z2278,(R (R Z5707 u60 60) u126 126),Z2278,Z2278⟩,⟨Z3201,(R Z6991 u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4412 u26 26) u120 120),(R (R (R Z7822 u40 40) u104 104) u122 122),(R u42 Z472 42)⟩,⟨Z1712,(R (R (R Z5112 u26 26) u78 78) u120 120),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5872 u60 60) u120 120) u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3455,(R (R Z7156 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z660 79),(R Z4610 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,(R Z5449 u87 87),Z1894,Z1894⟩,⟨(R u113 Z2634 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3653,(R Z7290 u82 82),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3894 u72 72),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4849 u72 72) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2148 42),(R Z5577 u26 26),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R (R Z2987 u26 26) u60 60),(R (R (R Z6864 u40 40) u68 68) u104 104),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z258,(R Z4168 u78 78),(R (R Z7751 u40 40) u104 104),Z258⟩,⟨Z1455,(R Z5008 u96 96),Z1455,Z1455⟩,⟨Z2316,(R (R Z5741 u60 60) u96 96),Z2316,Z2316⟩,⟨(R u127 Z3263 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4458 u120 120),(R Z7839 u122 122),(R u15 Z524 15)⟩,⟨Z1773,(R (R (R Z5146 u60 60) u78 78) u96 96),Z1773,Z1773⟩,⟨(R u49 Z2511 49),Z6030,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,(R Z7194 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z727 15),(R Z4698 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z5469 u87 87),Z1923,Z1923⟩,⟨(R Z2694 u120 120),(R (R (R Z6651 u40 40) u104 104) u122 122),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3707,Z7368,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4002 u72 72),(R (R Z7687 u92 92) u122 122),(R u65 Z66 65)⟩,⟨(R Z1257 u26 26),(R (R (R Z4903 u60 60) u72 72) u126 126),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2212,Z5611,Z2212,Z2212⟩,⟨Z3105,(R Z6884 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z314 15),(R Z4340 u87 87),(R Z7767 u122 122),(R u15 Z314 15)⟩,⟨Z1497,Z5043,Z1497,Z1497⟩,⟨Z2348,Z5775,Z2348,Z2348⟩,⟨Z3324,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z574,(R Z4517 u96 96),Z574,Z574⟩,⟨Z1814,(R Z5168 u78 78),Z1814,Z1814⟩,⟨(R u113 Z2536 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3543,(R Z7243 u82 82),Z3543,Z3543⟩⟩,⟨⟨Z758,(R (R Z4737 u26 26) u72 72),Z758,Z758⟩,⟨Z1956,(R (R Z5500 u87 87) u120 120),Z1956,Z1956⟩,⟨Z2750,(R Z6742 u68 68),Z2750,Z2750⟩,⟨Z3759,Z7455,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4046 u72 72) u126 126),(R (R Z7712 u40 40) u104 104),(R Z139 u68 68)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4957 u87 87),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u42 Z2243 42),(R Z5659 u96 96),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3163 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4379 u26 26) u96 96),(R Z7793 u122 122),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5094 u78 78) u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u42 Z2366 42),(R Z5813 u126 126),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3392,(R (R Z7121 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z4548 u60 60) u96 96),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1846,(R (R Z5425 u26 26) u87 87),Z1846,Z1846⟩,⟨(R u113 Z2573 113),(R Z6462 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3613,(R Z7267 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4758 u72 72) u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z5518 u26 26) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2808 63),(R (R Z6778 u68 68) u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3811,(R (R Z7605 u40 40) u104 104),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R Z7643 u92 92),(R u1 Z12 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R (R Z4823 u26 26) u72 72) u120 120),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨Z2135,(R Z5547 u26 26),Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R Z6842 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4136 u26 26) u78 78),Z7737,(R u65 Z221 65)⟩,⟨(R Z1389 u92 92),Z4981,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2288,(R (R Z5714 u96 96) u120 120),Z2288,Z2288⟩,⟨(R u63 Z3238 63),Z6996,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z499,(R (R Z4418 u26 26) u126 126),(R (R (R Z7826 u40 40) u104 104) u122 122),Z499⟩,⟨Z1735,(R Z5118 u78 78),Z1735,Z1735⟩,⟨Z2477,Z5915,Z2477,Z2477⟩,⟨Z3462,Z7160,Z3462,Z3462⟩⟩,⟨⟨Z685,Z4632,Z685,Z685⟩,⟨Z1900,(R (R Z5453 u87 87) u126 126),Z1900,Z1900⟩,⟨Z2653,(R (R Z6633 u40 40) u104 104),Z2653,Z2653⟩,⟨Z3663,Z7298,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3939,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R (R Z4858 u72 72) u96 96) u126 126),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2152 42),(R (R Z5581 u26 26) u120 120),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 Z3035 63),(R (R (R (R Z6868 u40 40) u68 68) u104 104) u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4178 u78 78) u120 120),Z7755,(R Z270 u22 22)⟩,⟨Z1468,Z5012,Z1468,Z1468⟩,⟨Z2326,(R (R Z5749 u96 96) u126 126),Z2326,Z2326⟩,⟨(R u63 Z3268 63),(R (R (R Z7021 u40 40) u104 104) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4472 u96 96),(R Z7845 u122 122),(R u79 Z543 79)⟩,⟨Z1787,(R Z5152 u78 78),Z1787,Z1787⟩,⟨(R u49 Z2519 49),(R (R Z6073 u40 40) u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3506,(R Z7223 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z735 15),(R Z4708 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,(R Z5473 u87 87),Z1931,Z1931⟩,⟨(R u49 Z2713 49),(R Z6713 u68 68),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3718,(R (R (R Z7382 u40 40) u104 104) u122 122),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R Z4012 u72 72),Z7691,Z88⟩,⟨Z1264,(R (R Z4910 u78 78) u96 96),Z1264,Z1264⟩,⟨Z2218,(R Z5616 u126 126),Z2218,Z2218⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z6894 u40 40) u104 104),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4360 u87 87) u120 120),(R (R Z7776 u40 40) u104 104),(R (R Z349 u72 72) u87 87)⟩,⟨Z1504,(R Z5051 u120 120),Z1504,Z1504⟩,⟨Z2352,(R Z5781 u60 60),Z2352,Z2352⟩,⟨Z3328,(R (R Z7052 u82 82) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z582,(R Z4522 u96 96),Z582,Z582⟩,⟨Z1820,(R (R Z5186 u78 78) u126 126),Z1820,Z1820⟩,⟨(R u49 Z2542 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3572,(R Z7249 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z762 15),(R Z4742 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1967,(R (R Z5504 u60 60) u87 87),Z1967,Z1967⟩,⟨Z2764,(R (R Z6747 u68 68) u122 122),Z2764,Z2764⟩,⟨Z3763,(R (R Z7468 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z154,(R Z4078 u96 96),(R (R Z7716 u40 40) u104 104),Z154⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R Z4962 u87 87),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z2249,Z5668,Z2249,Z2249⟩,⟨(R Z3175 u126 126),(R Z6945 u122 122),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4385 u26 26),(R (R Z7798 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1629,(R (R (R Z5099 u78 78) u87 87) u120 120),Z1629,Z1629⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5832 u120 120),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3397,(R (R Z7130 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z620 15),Z4572,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R Z5429 u26 26) u60 60) u87 87),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2596 49),Z6502,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3617,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4767 u72 72) u78 78) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,(R Z5522 u26 26),Z2019,Z2019⟩,⟨(R u63 Z2820 63),(R Z6808 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3817,(R (R Z7613 u40 40) u104 104),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7648 u92 92),(R u65 Z20 65)⟩,⟨(R Z1044 u22 22),(R (R Z4836 u60 60) u72 72),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2140 42),(R Z5553 u26 26),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2952 113),(R (R Z6847 u68 68) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4146 u78 78) u96 96),Z7742,(R u65 Z233 65)⟩,⟨Z1400,Z4992,Z1400,Z1400⟩,⟨(R Z2292 u106 106),(R Z5720 u96 96),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3249 127),(R Z7000 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4428 u96 96),(R (R Z7830 u40 40) u104 104),(R Z509 u106 106)⟩,⟨Z1757,(R Z5134 u78 78),Z1757,Z1757⟩,⟨Z2493,(R (R Z5982 u68 68) u92 92),Z2493,Z2493⟩,⟨Z3467,(R Z7166 u122 122),Z3467,Z3467⟩⟩,⟨⟨Z691,(R Z4646 u126 126),Z691,Z691⟩,⟨Z1907,(R (R Z5458 u87 87) u96 96),Z1907,Z1907⟩,⟨(R (R Z2671 u20 20) u60 60),(R (R Z6639 u40 40) u104 104),(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,⟨Z3672,Z7353,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3976 u72 72),(R Z7674 u92 92),(R u1 Z37 1)⟩,⟨Z1142,(R (R Z4867 u72 72) u126 126),Z1142,Z1142⟩,⟨(R u42 Z2156 42),(R (R (R Z5585 u26 26) u120 120) u126 126),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3050 127),(R Z6874 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4316 u26 26) u87 87),Z7759,(R u86 Z283 86)⟩,⟨Z1479,(R Z5019 u60 60),Z1479,Z1479⟩,⟨Z2330,Z5753,Z2330,Z2330⟩,⟨(R u127 Z3296 127),Z7029,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4494,(R Z7850 u122 122),(R u79 Z551 79)⟩,⟨Z1797,(R (R Z5156 u78 78) u126 126),Z1797,Z1797⟩,⟨(R u113 Z2527 113),Z6126,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3522,(R (R Z7230 u82 82) u92 92),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z744 79),(R Z4718 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1941,(R (R Z5479 u60 60) u87 87),Z1941,Z1941⟩,⟨(R u113 Z2731 113),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3730,(R Z7423 u92 92),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4028 u72 72),Z7695,(R u1 Z92 1)⟩,⟨Z1274,(R Z4917 u78 78),Z1274,Z1274⟩,⟨Z2229,(R Z5645 u60 60),Z2229,Z2229⟩,⟨Z3124,(R Z6900 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4365 u87 87) u126 126),(R (R Z7780 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5055 u120 120) u126 126),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2358,(R (R Z5786 u60 60) u120 120),Z2358,Z2358⟩,⟨Z3355,(R (R Z7075 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z588,(R Z4536 u96 96),Z588,Z588⟩,⟨Z1827,(R (R (R Z5190 u60 60) u78 78) u120 120),Z1827,Z1827⟩,⟨(R u49 Z2546 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3585,(R Z7253 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z766 15),(R Z4747 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1971 u104 104),(R (R (R Z5508 u60 60) u87 87) u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2776 u22 22),(R (R Z6758 u68 68) u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3769,(R (R (R Z7473 u40 40) u104 104) u122 122),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4087,(R Z7722 u122 122),(R Z164 u20 20)⟩,⟨Z1350,(R Z4967 u26 26),Z1350,Z1350⟩,⟨(R u42 Z2257 42),Z5676,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3188,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),(R Z4392 u26 26),(R (R (R Z7802 u40 40) u104 104) u122 122),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5103 u26 26) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z5858 u60 60),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3418,(R Z7136 u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z631 15),(R Z4580 u120 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5434 u87 87),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2609 49),Z6510,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3633,(R Z7278 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2027 u104 104),(R (R Z5533 u26 26) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6823 u68 68) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3828,(R (R (R Z7617 u40 40) u104 104) u122 122),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u65 Z24 65)⟩,⟨(R u86 Z1057 86),(R Z4845 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2144 42),(R (R Z5558 u26 26) u126 126),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2958 113),(R Z6854 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4154 u78 78),(R Z7747 u122 122),Z244⟩,⟨(R (R (R Z1418 u20 20) u26 26) u60 60),(R Z5002 u96 96),(R (R (R Z1418 u20 20) u26 26) u60 60),(R (R (R Z1418 u20 20) u26 26) u60 60)⟩,⟨Z2300,(R (R Z5724 u96 96) u126 126),Z2300,Z2300⟩,⟨(R u127 Z3254 127),Z7012,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4446,Z7835,(R u15 Z513 15)⟩,⟨(R Z1762 u106 106),(R (R Z5139 u78 78) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2504 u104 104),(R (R (R Z6003 u40 40) u68 68) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3493,(R Z7177 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z695,(R Z4684 u120 120),Z695,Z695⟩,⟨Z1918,(R (R (R Z5462 u60 60) u87 87) u96 96),Z1918,Z1918⟩,⟨(R u84 Z2683 84),(R (R Z6645 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3683,(R Z7361 u122 122),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3994 u26 26) u72 72),(R Z7683 u92 92),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),(R (R Z4892 u60 60) u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2198,(R Z5599 u96 96),Z2198,Z2198⟩,⟨(R u127 Z3061 127),(R Z6879 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4326 u87 87) u96 96),Z7763,(R u15 Z302 15)⟩,⟨Z1492,Z5025,Z1492,Z1492⟩,⟨Z2343,(R Z5758 u120 120),Z2343,Z2343⟩,⟨Z3319,(R Z7035 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z562,(R Z4508 u60 60),Z562,Z562⟩,⟨Z1808,(R Z5161 u78 78),Z1808,Z1808⟩,⟨(R u113 Z2531 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3538,(R (R Z7234 u82 82) u92 92),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4728 u120 120) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1945 u40 40),(R (R Z5487 u87 87) u126 126),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2739 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3739,(R (R Z7446 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u72 72),(R (R Z7705 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1285,(R Z4953 u87 87),Z1285,Z1285⟩,⟨Z2238,(R (R Z5652 u60 60) u126 126),Z2238,Z2238⟩,⟨(R u63 Z3136 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4374 u26 26),Z7788,(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5090 u78 78) u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2362,Z5807,Z2362,Z2362⟩,⟨Z3373,(R Z7109 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4544 u96 96) u120 120),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1834,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1834,Z1834⟩,⟨(R u49 Z2550 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3594,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R Z4753 u72 72) u78 78) u87 87),(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R Z810 u72 72) u78 78) u96 96)⟩,⟨Z1975,(R Z5512 u26 26),Z1975,Z1975⟩,⟨(R u86 Z2789 86),(R (R (R Z6763 u68 68) u82 82) u122 122),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3794,Z7595,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z194,Z4108,Z7727,Z194⟩,⟨Z1357,(R Z4971 u26 26),Z1357,Z1357⟩,⟨Z2274,(R Z5700 u60 60),Z2274,Z2274⟩,⟨Z3195,Z6982,Z3195,Z3195⟩⟩,⟨⟨Z459,(R Z4403 u26 26),(R (R Z7818 u40 40) u104 104),Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5107 u26 26) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5866 u60 60) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3436,(R (R Z7152 u40 40) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z656 79),(R Z4585 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,(R (R Z5442 u87 87) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2623 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3642,(R Z7285 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z4811 u60 60) u72 72) u87 87),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u42 Z2084 42),(R (R Z5538 u26 26) u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z2880 u40 40),(R (R (R Z6832 u40 40) u68 68) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3832,(R Z7634 u92 92),Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31010 ok31010)
