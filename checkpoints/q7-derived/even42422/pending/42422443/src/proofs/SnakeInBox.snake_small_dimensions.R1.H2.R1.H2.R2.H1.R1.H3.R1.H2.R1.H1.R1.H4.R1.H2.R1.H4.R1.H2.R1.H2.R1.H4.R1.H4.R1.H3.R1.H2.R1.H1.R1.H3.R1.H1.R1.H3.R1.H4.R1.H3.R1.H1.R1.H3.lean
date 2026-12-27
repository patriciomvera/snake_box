import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s37054 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 8117504231320823922724) (lf 57349)) (node (lf 2751782921) (lf 589840) (lf 2751782921) (lf 2751782921)) (node (lf 6510223439) (lf 1117005965339246664) (lf 6510223439) (lf 6510223439)) (node (lf 16846250187) (lf 936857580520210502) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 3309941) (lf 8560136024794692288562) (lf 13624270987)) (node (lf 3154468903) (lf 138548935098396) (lf 3154468903) (lf 3154468903)) (node (lf 14832803989) (lf 891787499385962504) (lf 14832803989) (lf 14832803989)) (node (lf 112434676557187077582389332) (lf 134153237332076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 1080971124496269356) (lf 9003002003250161090620) (lf 14429642887)) (node (lf 1405189058262908968) (lf 783720897994670124) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 6241820701) (lf 1004411579561197604) (lf 6241820701) (lf 6241820701)) (node (lf 16980599027) (lf 846751503984590856) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826971) (lf 1080980471888609364) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511622) (lf 1116988373153153070) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7315726437) (lf 93465736896554) (lf 7315726437) (lf 7315726437)) (node (lf 1056889) (lf 891794097328144404) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1335435) (lf 3244363) (lf 9002812839971183280166) (lf 1335435)) (node (lf 92919941079177) (lf 1080966172666970128) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750363153) (lf 7896161339924160348238) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449731119) (lf 936859779543466058) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 3408255) (lf 9003056040948131495986) (lf 11745222795)) (node (lf 925743) (lf 8855211866882985787432) (lf 925743) (lf 925743)) (node (lf 9076798001593970114710) (lf 74774039224328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982748884) (lf 6272631650169745866760) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1515657) (lf 13826023502) (lf 8560280150977884684358) (lf 1515657)) (node (lf 103916399583387) (lf 131952938975276) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232520860) (lf 90167202013220) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366077) (lf 945830695786921992) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1843361) (lf 1135030264486920288) (lf 1843361) (lf 1843361)) (node (lf 7047028745) (lf 123157516910646) (lf 7047028745) (lf 7047028745)) (node (lf 7986815079) (lf 990889780932476978) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 9002956945263654748180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3490135) (lf 9002956955159259398182) (lf 1351813)) (node (lf 58827831894059) (lf 1135023662652096528) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470404365078758055954) (lf 9298167939321234718810) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8657969261) (lf 945870277333106768) (lf 8657969261) (lf 8657969261))) (node (node (lf 10403094675) (lf 113262784528400) (lf 8560199078488010473528) (lf 10403094675)) (node (lf 102816619585683) (lf 117659019165736) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 860290892853379092) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 7674593206973476683784) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 1080963977066709046) (lf 990902975944425546) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 9298086849239174463532) (lf 4094009373) (lf 4094009373)) (node (lf 106390194929471084095471648) (lf 936839988334166054) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872513900345000124) (lf 738671709997269012) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692598437) (lf 819747494782369808) (lf 125905692598437) (lf 125905692598437)) (node (lf 8634058124478159274122) (lf 16643981384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 945860937456959544) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 8560054952304818077732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3260771) (lf 7674737340853250474026) (lf 1122313)) (node (lf 1417261) (lf 8043537106642709839900) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 860277697908342792) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1098993770618060882) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312403) (lf 878301994170105896) (lf 8117459208518689669180) (lf 10537312403)) (node (lf 11437512781245968597014) (lf 1080956277062434856) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6510321755) (lf 1044916484390510612) (lf 6510321755) (lf 6510321755)) (node (lf 141303956283625) (lf 9002812823478508863496) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14832607389) (lf 123158389325896) (lf 9003056058540317540434) (lf 14832607389)) (node (lf 466977) (lf 117659421818926) (lf 466977) (lf 466977)) (node (lf 13060808272824844976162) (lf 860285396771553322) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2056431) (lf 8117396136133673811988) (lf 2056431) (lf 2056431))) (node (node (lf 100616656707719) (lf 1080958476085461008) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858300615) (lf 136354072559706) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789388457) (lf 936853738470637628) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277107) (lf 8560136017098110894116) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 286727) (lf 3260741) (lf 8117513238520078680100) (lf 286727)) (node (lf 57727112241161) (lf 14630469648) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434569) (lf 1008922871206674504) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194667) (lf 1004418178912763974) (lf 7584194667) (lf 7584194667))) (node (node (lf 11611119755) (lf 3424633) (lf 891810590002561074) (lf 11611119755)) (node (lf 131403384971407) (lf 8043735265026314502172) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 1004413776705437704) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566740) (lf 6124985639985762959368) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237141) (lf 878304193596047406) (lf 7674755370644922777670) (lf 1237141)) (node (lf 16711622825) (lf 8264925065921484406828) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 936853736860024868) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315739) (lf 8560181037701221892104) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564815) (lf 1008923977362178134) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442498) (lf 8265123225404600696878) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852630117) (lf 860288695843356722) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 8117477200926966628372) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 8560118003799113007142) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 123151745351696) (lf 128104447402121) (lf 128104447402121)) (node (lf 131956429430990) (lf 8265105231896812109908) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194319) (lf 990902975072010314) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 1597475) (lf 7674692312553558081592) (lf 13892968591)) (node (lf 368657) (lf 6715398561528040243240) (lf 368657) (lf 368657)) (node (lf 16711950551) (lf 1099000913752653832) (lf 16711950551) (lf 16711950551)) (node (lf 8121147479) (lf 7453223270889304653832) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 14631329882) (lf 9003056051943247773766) (lf 6107144219)) (node (lf 138001260109979) (lf 8855256905078282829868) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 1099000915631702052) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 9003001974662858768392) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 417827) (lf 756690501989793808) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 12482838586) (lf 6107553867) (lf 6107553867)) (node (lf 7986798631) (lf 105015306715186) (lf 7986798631) (lf 7986798631)) (node (lf 3457297) (lf 9003056024455457079316) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3342685) (lf 1044926380263669798) (lf 4764803079)) (node (lf 102816082665643) (lf 1135024762163740688) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953392339) (lf 105012488036360) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419314385) (lf 1044949469739343952) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161207443) (lf 123156241842192) (lf 8560226100085774745656) (lf 14161207443)) (node (lf 837769598262853778) (lf 136350717116456) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139035) (lf 909832138022010900) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528306077753) (lf 747672312182259720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020239958036) (lf 927848738104918074) (lf 8117513262709334491216) (lf 10478164998020239958036)) (node (lf 139100906021037) (lf 8265123224305089069100) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 1004418176765280294) (lf 15101304993) (lf 15101304993)) (node (lf 1056891) (lf 8560036929110215540756) (lf 1056891) (lf 1056891))) (node (node (lf 8412490009117514285188) (lf 1008898681950502928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 893003) (lf 131955220676686) (lf 893003) (lf 893003)) (node (lf 66528037642313) (lf 1004423675531460664) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 801730900873592868) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 8560199070791429079082) (lf 79791760605864921497911300)) (node (lf 33538124898341) (lf 9297915703657241051164) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158293) (lf 747672311309844488) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 1044956066809110620) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474325) (lf 954870334661230632) (lf 8117477222917199183932) (lf 14295474325)) (node (lf 135802102669479) (lf 8265096200508301541416) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 1098983322371915796) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641238713) (lf 7674674271766769500168) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 221207) (lf 138551552344136) (lf 1098999263142969436) (lf 221207)) (node (lf 1663171) (lf 138550143057966) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 891817740988891178) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 7305757411287486660628) (lf 2023647) (lf 2023647))) (node (node (lf 127005875364007) (lf 819750793317302288) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858267791) (lf 138553498501216) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579048063144) (lf 990896933999181884) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424567) (lf 7748524313849688014884) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 9003001990056021557284) (lf 1138821)) (node (lf 31338833158153) (lf 16912449552) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434513) (lf 1008923970718318664) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389501029) (lf 1044943978019749958) (lf 8389501029) (lf 8389501029))) (node (node (lf 11543855236) (lf 3187075) (lf 9002920932959310135346) (lf 11543855236)) (node (lf 1071961176664260750) (lf 9298140883638609985564) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248573974) (lf 945830694914506760) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028053) (lf 7453151213295266594824) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10805747849) (lf 981891932828155950) (lf 7748569368537659473990) (lf 10805747849)) (node (lf 33539064487963) (lf 100067101294636) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103053766813) (lf 945846088077295652) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 7748542312855034740744) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 1008926174237950042) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 9150593962542034059310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564517) (lf 909832140035276850) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 7748569341049868779540) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 73733) (lf 3227987) (lf 846767996659007526) (lf 73733)) (node (lf 128105521160329) (lf 954876376337989648) (lf 128105521160329) (lf 128105521160329)) (node (lf 131956429430990) (lf 9298167936022699835476) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040911055) (lf 1044957722653294666) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512728584) (lf 107214061027344) (lf 9002857885863061717048) (lf 10035389081661512728584)) (node (lf 925737) (lf 8855220874082240544808) (lf 925737) (lf 925737)) (node (lf 2040021) (lf 747678908379611156) (lf 2040021) (lf 2040021)) (node (lf 16712130791) (lf 8560027915313891016712) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 16644333688) (lf 8560226109981379395658) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 927836086473392172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 1004403883113906214) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 6789140490831622602772) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1466531) (lf 85766739034128) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 136351925076026) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257863) (lf 860290895269298232) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 7674593222366639472676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 7305739408983605051434) (lf 11208302727)) (node (lf 129205167038635) (lf 1135039055815114768) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953375891) (lf 105015709261880) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541456) (lf 990907379560972370) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7748434236364146507923) (lf 136352529055760) (lf 8560235107285029503032) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 8264961092519480180776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 1004417076045676564) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710259417144) (lf 7674611221371986198536) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12684861595) (lf 1080966176089964602) (lf 8560280156475442823248) (lf 12684861595)) (node (lf 138551150198956) (lf 9150666019036560490540) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101206689) (lf 1044940128051331110) (lf 15101206689) (lf 15101206689)) (node (lf 974959) (lf 6936777493816350752788) (lf 974959) (lf 974959))) (node (node (lf 56628540203047) (lf 783720896249823248) (lf 56628540203047) (lf 56628540203047)) (node (lf 893021) (lf 131955623329876) (lf 893021) (lf 893021)) (node (lf 108807751488355205487820840) (lf 122607895412792) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260711) (lf 7453313358275015016484) (lf 3260711) (lf 3260711)))) (node (node (node (lf 92368171745412) (lf 3244397) (lf 9002947950159027896362) (lf 92368171745412)) (node (lf 7315234853) (lf 8855220867485170778140) (lf 7315234853) (lf 7315234853)) (node (lf 7852433429) (lf 860285394489851912) (lf 7852433429) (lf 7852433429)) (node (lf 16309182643) (lf 1098999268176199772) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 1080971124227833896) (lf 8117504244514963456060) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 8265123222106065813544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 860280998322323492) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018041) (lf 828737105475076104) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319067) (lf 1008919577168183374) (lf 1319067) (lf 1319067)) (node (lf 1459221260487163908) (lf 9150404811357684154414) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1892547) (lf 936842187357421610) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 8117414150532183326740) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8486322021408760414342) (lf 954858784151683088) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717199) (lf 1116992771199664182) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117024664621449384) (lf 105015977803836) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391803) (lf 9002902910864219226148) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 6936741474914936373286) (lf 1138823)) (node (lf 7046897705) (lf 981884780365135888) (lf 7046897705) (lf 7046897705)) (node (lf 7584096337) (lf 1080987063388209224) (lf 7584096337) (lf 7584096337)) (node (lf 7584211023) (lf 122608834936902) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3416479) (lf 945853785531105330) (lf 1171471)) (node (lf 3154485265) (lf 6420241649148895789096) (lf 3154485265) (lf 3154485265)) (node (lf 16577650887) (lf 1004423672310235144) (lf 16577650887) (lf 16577650887)) (node (lf 1135043461982863588) (lf 8559955857719852957704) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1515669) (lf 1135014320159031342) (lf 9002947965552190685254) (lf 1515669)) (node (lf 11585104750433446215706) (lf 116559775957036) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103053717661) (lf 1004423674189283364) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727731888189) (lf 8560226073697495678984) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 6509830161) (lf 1080987066810892384) (lf 6509830161) (lf 6509830161)) (node (lf 57729796874311) (lf 12214403126) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1004417078058942514) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 9002947938064399990804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122437) (lf 3359063) (lf 8117504232420335550502) (lf 1122437)) (node (lf 8560118005452542083208) (lf 1117005965339246608) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 63227757764691) (lf 8855419057754612645974) (lf 63227757764691) (lf 63227757764691)) (node (lf 1974385) (lf 1098989372571549770) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 107214597963792) (lf 891813888537444408) (lf 5570207763)) (node (lf 63225878470707) (lf 102265856147496) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 860285395295158292) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880247) (lf 6789149491433807593480) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 927848737836482614) (lf 8560235117180634153034) (lf 14698111123)) (node (lf 4094124077) (lf 1116987273641525292) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 1004411579695415334) (lf 1843297) (lf 1843297)) (node (lf 141304224522429) (lf 7674584206371291693076) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88255274378863047984037892) (lf 1080949679992307728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173398212802) (lf 14362001480) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577781959) (lf 909832140437930040) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 6936741473815424745508) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 7674692304856976687146) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 6715371533333206204444) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8043744303020015894674) (lf 12818677855) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 1044950569250971730) (lf 7852679251) (lf 7852679251))) (node (node (lf 1243039678521843730) (lf 107212853280796) (lf 1044936275868319800) (lf 1243039678521843730)) (node (lf 65424767508531) (lf 927833887450136616) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029609626) (lf 990896931314827284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 6936777487219280986120) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14832378013) (lf 116561319460936) (lf 9003056057440805912656) (lf 14832378013)) (node (lf 1564859) (lf 102266258800686) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 91266713640998) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 7305739396888977145876) (lf 2105583) (lf 2105583))) (node (node (lf 88859811120682653817520134) (lf 927836086473162768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465414) (lf 123159664394326) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803303) (lf 891816086688284732) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244331) (lf 9002839860469435924516) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1269899) (lf 3285391) (lf 1098971775352274986) (lf 1269899)) (node (lf 12684992683) (lf 116558702215196) (lf 12684992683) (lf 12684992683)) (node (lf 134705007206611) (lf 860290892048072712) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306159701) (lf 127550597431391) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1761431) (lf 13087637548) (lf 8560235109484052758588) (lf 1761431)) (node (lf 1515577) (lf 9298239969427482083368) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 1004403882979688484) (lf 8389402717) (lf 8389402717)) (node (lf 8389615731) (lf 7674692286165279014920) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826977) (lf 1135020368882270286) (lf 1826977) (lf 1826977)) (node (lf 12027736550504854519879) (lf 8855274920576303972398) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1990851) (lf 1004423674591936554) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 7453376399873705295892) (lf 8658067553) (lf 8658067553))) (node (node (lf 31338833174565) (lf 1116988373152940048) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 9298113878533520130106) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742763) (lf 1099000917242314812) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 8560199067492894195748) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8560226089090658467876) (lf 155653)) (node (lf 7046766631) (lf 13825064976) (lf 7046766631) (lf 7046766631)) (node (lf 7583965263) (lf 1135020364117164104) (lf 7583965263) (lf 7583965263)) (node (lf 16846250155) (lf 1004417079401119814) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3252619) (lf 9002857882564526833714) (lf 11476885643)) (node (lf 7449468971) (lf 7822257242551085383708) (lf 7449468971) (lf 7449468971)) (node (lf 16443416725) (lf 1004411577682149384) (lf 16443416725) (lf 16443416725)) (node (lf 13724936103172250681444) (lf 134148204101727) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429905047) (lf 11678277678) (lf 1044938474891575356) (lf 14429905047)) (node (lf 12416639145) (lf 7600842279266732589100) (lf 12416639145) (lf 12416639145)) (node (lf 8389369885) (lf 909832139095752740) (lf 8389369885) (lf 8389369885)) (node (lf 16980599019) (lf 9002857859474782650376) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237135) (lf 1117009268907638868) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 9150512897748741242926) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 122606955888682) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 9002902902068126203924) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3391821) (lf 7305739406784581795878) (lf 1597579)) (node (lf 128104447402149) (lf 113254932742160) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843385361) (lf 8265096221399022469198) (lf 62127843385361) (lf 62127843385361)) (node (lf 110620845065368920025317422) (lf 1004417079669555274) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13892706443) (lf 3441023) (lf 1098976173398786098) (lf 13892706443)) (node (lf 7583686673) (lf 9150359772062875484200) (lf 7583686673) (lf 7583686673)) (node (lf 15101255893) (lf 122604674187272) (lf 15101255893) (lf 15101255893)) (node (lf 2023543) (lf 6789140484234552836104) (lf 2023543) (lf 2023543))) (node (node (lf 828750302433935496) (lf 14228676692) (lf 990900776921169990) (lf 828750302433935496)) (node (lf 138001394393259) (lf 136350985551916) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135028616763703452) (lf 122606553235492) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329235005) (lf 9002956938666584981512) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 303139) (lf 1117024659922944112) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 131953610063926) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 1004423675128807474) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 8560280123490093989908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 8560280133385698639910) (lf 11074183301)) (node (lf 90068884532267570048622626) (lf 981902372551442448) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12470512451469814947858) (lf 9298239996915272777818) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7584194641) (lf 1004418179583852624) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013707411) (lf 116561319460880) (lf 909828287046959160) (lf 12013707411)) (node (lf 133603213631667) (lf 119858042454056) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 891817739512496148) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 7748380183268449107976) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1080971125167358006) (lf 9003002010946742485066) (lf 1286173)) (node (lf 8389107757) (lf 8855392013067104190508) (lf 8389107757) (lf 8389107757)) (node (lf 12987084341976450596896) (lf 1004417077253636134) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153060609606779068) (lf 9002749779680795328532) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 125905424130181) (lf 92363808899088) (lf 125905424130181) (lf 125905424130181)) (node (lf 663627) (lf 16912449608) (lf 663627) (lf 663627)) (node (lf 66527500755017) (lf 1004418177973239864) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195173) (lf 765702103854563364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133315338247) (lf 3309923) (lf 8117459198623085019178) (lf 40133315338247)) (node (lf 3020251173) (lf 8264898035527627112476) (lf 3020251173) (lf 3020251173)) (node (lf 6241820755) (lf 738665112055087112) (lf 6241820755) (lf 6241820755)) (node (lf 16846332147) (lf 1098993765584724050) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408787) (lf 878304193193394216) (lf 8560181066288524214332) (lf 14295408787)) (node (lf 101717107957927) (lf 1116985074618269736) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 105013293449236) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018101) (lf 6936804508817045258248) (lf 17249018101) (lf 17249018101))) (node (node (lf 8117414157133615939732) (lf 131952334995528) (lf 1098993765584830546) (lf 8117414157133615939732)) (node (lf 1056825) (lf 123156980039726) (lf 1056825) (lf 1056825)) (node (lf 1892581) (lf 860288695306485802) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 8560117993903508357140) (lf 2056415) (lf 2056415))) (node (node (lf 127005875314855) (lf 1116987273641295888) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967755) (lf 138553095848026) (lf 131405666967755) (lf 131405666967755)) (node (lf 136904835899561) (lf 936852082962071612) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309875) (lf 846766897147379748) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 945846088949710884) (lf 155659)) (node (lf 3825541157) (lf 15033171984) (lf 3825541157) (lf 3825541157)) (node (lf 44535523123217) (lf 1080980466318344264) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389501035) (lf 990900782491205702) (lf 8389501035) (lf 8389501035))) (node (node (lf 11611119749) (lf 3449251) (lf 9002902918560800620594) (lf 11611119749)) (node (lf 131403384938639) (lf 8265096193911231774748) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003799) (lf 936823495659749384) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028083) (lf 6789068426640514777096) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416376969) (lf 107214061240366) (lf 7748542346939895201862) (lf 12416376969)) (node (lf 136351858475176) (lf 8855220876281263800364) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890977949) (lf 936838888822538276) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315707) (lf 891787500258377736) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826959) (lf 1080981569252753494) (lf 1826959) (lf 1826959)) (node (lf 963883583311200390) (lf 8855419035764380090414) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 893029) (lf 860290894866645042) (lf 893029) (lf 893029)) (node (lf 17249050849) (lf 8560199058696801173524) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3490127) (lf 828753598149492774) (lf 1089541)) (node (lf 101716168319113) (lf 131948912115728) (lf 101716168319113) (lf 101716168319113)) (node (lf 15034097870) (lf 8265123246295321624660) (lf 15034097870) (lf 15034097870)) (node (lf 16175194287) (lf 1004423676739420234) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837190347636870) (lf 107214597963811) (lf 8117414170323392626744) (lf 927837190347636870)) (node (lf 925741) (lf 783718698971414568) (lf 925741) (lf 925741)) (node (lf 1843415) (lf 860277698713649172) (lf 1843415) (lf 1843415)) (node (lf 8121147447) (lf 7674584199774221926408) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644171) (lf 15033983072) (lf 1098987168515063878) (lf 3959644171)) (node (lf 138001260044443) (lf 9297978762848117375020) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 860285396503117862) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 1044909887589253128) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351843) (lf 783712100156669968) (lf 1351843) (lf 1351843)) (node (lf 7181295691) (lf 116560715481146) (lf 7181295691) (lf 7181295691)) (node (lf 6912794663) (lf 122607492759602) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 1098959680724369428) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 9003056034351061729318) (lf 4765048839)) (node (lf 96218878664843) (lf 1008926169741606928) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361361107) (lf 105013293342740) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731804368) (lf 114356457824336) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013756563) (lf 123158389325840) (lf 936849884811231288) (lf 12013756563)) (node (lf 1089973376620322978) (lf 138549740404776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855819) (lf 909808494965243924) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515496) (lf 9002758780282980319240) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361557) (lf 963877535123947578) (lf 8560235120479169036368) (lf 10537361557)) (node (lf 139100906021021) (lf 9298140892434703007788) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474257) (lf 990896932522786854) (lf 141302345474257) (lf 141302345474257)) (node (lf 1056887) (lf 9002758786880050085908) (lf 1056887) (lf 1056887))) (node (node (lf 1026913085091496068) (lf 1080956277062172688) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7315628107) (lf 136353267253326) (lf 7315628107) (lf 7315628107)) (node (lf 66528037642281) (lf 1044936275599810616) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 9002812838871671652388) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 909820590465564714) (lf 9740205152082650513412)) (node (lf 59926403964965) (lf 6420241642551826022428) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852499029) (lf 1004393985495842824) (lf 7852499029) (lf 7852499029)) (node (lf 16577880243) (lf 120959097733212) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 963877533915988008) (lf 8560199080687033729084) (lf 14295408773)) (node (lf 100617327796375) (lf 8855392010868080934952) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 1099000914557960212) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114361) (lf 7748461248061741924360) (lf 16712114361) (lf 16712114361))) (node (node (lf 221199) (lf 954876383787122766) (lf 1099005860212736104) (lf 221199)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 891806191083634730) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 7453331363877431509012) (lf 2023615) (lf 2023615))) (node (node (lf 6715398561535624495238) (lf 837765192095219728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967695) (lf 136355548954736) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080992019110461608) (lf 990895278490615868) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506487) (lf 8117459195324550135844) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1044925280752042020) (lf 1204357)) (node (lf 57728185999397) (lf 100060390408208) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510223433) (lf 1117010363385823304) (lf 6510223433) (lf 6510223433)) (node (lf 8389500973) (lf 1044943972181205062) (lf 8389500973) (lf 8389500973))) (node (node (lf 11544002698) (lf 3219847) (lf 936846586276347954) (lf 11544002698)) (node (lf 1071961176664227982) (lf 9150593952646429409308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134471) (lf 1004418174752014344) (lf 14430134471) (lf 14430134471)) (node (lf 136905641205973) (lf 7674512142180183867400) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416458901) (lf 1008913530592428078) (lf 8117504250012521594950) (lf 12416458901)) (node (lf 11584825526706189451290) (lf 102266124582956) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139103322218709) (lf 1004418176631062564) (lf 139103322218709) (lf 139103322218709)) (node (lf 9298289549712696230074) (lf 909801898767892488) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270365) (lf 1008926176385433690) (lf 270365) (lf 270365)) (node (lf 5436416071) (lf 9150666020136072118318) (lf 5436416071) (lf 5436416071)) (node (lf 827429) (lf 1004413779524010034) (lf 827429) (lf 827429)) (node (lf 1157563659344281824) (lf 8117504222524730900500) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 7674737338654227218470) (lf 2483200005)) (node (lf 828755251310133384) (lf 963883575726948368) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16107962577) (lf 9150666041026793046100) (lf 16107962577) (lf 16107962577)) (node (lf 16040911023) (lf 111063493083210) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 286736) (lf 7674737348549831868472) (lf 1204243)) (node (lf 925713) (lf 9150368779262130241576) (lf 925713) (lf 925713)) (node (lf 2040033) (lf 1004393986301149204) (lf 2040033) (lf 2040033)) (node (lf 16712130775) (lf 738665112927502344) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 16644595832) (lf 936859780415881290) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 954857684640268332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 1004406082137194534) (lf 1827035) (lf 1827035)) (node (lf 139105067049149) (lf 6936714443421567451156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1351717) (lf 927827290380009488) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063694858) (lf 138550948364346) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15638257831) (lf 891817741928415288) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 8117315080136474017828) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 7453313361573549899818) (lf 13355786375)) (node (lf 129204227498123) (lf 6346436651858344083484) (lf 129204227498123) (lf 129204227498123)) (node (lf 133605092909203) (lf 105015977697340) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731804368) (lf 990907373118521426) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1220629) (lf 138551552344080) (lf 9002956965054864048184) (lf 1220629)) (node (lf 1499191) (lf 9297978760649094119464) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 945860935041040404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199416) (lf 8117333079141820743688) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14832345243) (lf 1135014320964337722) (lf 990906274479308880) (lf 14832345243)) (node (lf 138551150198940) (lf 9298239971626505338924) (lf 138551150198940) (lf 138551150198940)) (node (lf 17248821409) (lf 1044926379995160614) (lf 17248821409) (lf 17248821409)) (node (lf 14093889000144529899614) (lf 7748434233061047418900) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 88858040197222780681601030) (lf 11543085072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495254456089575498) (lf 136353669906516) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 108807456308923179341512744) (lf 1098983324787834936) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 7674674287159932289060) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3260781) (lf 990885383758381098) (lf 1138699)) (node (lf 7315365933) (lf 100066027552796) (lf 7315365933) (lf 7315365933)) (node (lf 14832804051) (lf 860288693024784392) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056519836713138) (lf 1098999263142862940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237139) (lf 1116999921246863400) (lf 8560226102284798001212) (lf 1237139)) (node (lf 9076653869361651925142) (lf 9298140890235679752232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 860285396368900132) (lf 6510321749) (lf 6510321749)) (node (lf 16712016057) (lf 9002839845076273135624) (lf 16712016057) (lf 16712016057))) (node (node (lf 1319063) (lf 1008919579315667022) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 9297978763947629002798) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 945860936517435434) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 8560136008302017871892) (lf 2105473) (lf 2105473))) (node (node (lf 8486322024707295297670) (lf 963865983540641808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 8265096208204882935862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925227) (lf 103361341546556) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 7674755351953225105444) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 8560054953404329705510) (lf 1204359)) (node (lf 7046766601) (lf 1080963973643681808) (lf 7046766601) (lf 7046766601)) (node (lf 6510223377) (lf 1135030259721961544) (lf 6510223377) (lf 6510223377)) (node (lf 7449960495) (lf 1098987173548294214) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154255887) (lf 3441021) (lf 9002956961756329164850) (lf 3154255887)) (node (lf 7583686701) (lf 94569274638376) (lf 7583686701) (lf 7583686701)) (node (lf 14430036119) (lf 1044940126038065160) (lf 14430036119) (lf 14430036119)) (node (lf 1135043461982863572) (lf 666607518889443336) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12416458889) (lf 13087719478) (lf 8117513257211776352326) (lf 12416458889)) (node (lf 103916399648939) (lf 117659287601196) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520916) (lf 1044940127917113380) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889558125) (lf 936823496532164616) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 794657) (lf 1080987068958376032) (lf 794657) (lf 794657)) (node (lf 57729259986953) (lf 116560447045686) (lf 57729259986953) (lf 57729259986953)) (node (lf 134155989721252) (lf 945860937054306354) (lf 134155989721252) (lf 134155989721252)) (node (lf 3285391) (lf 8117513229723985657876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 8560226090190170095654) (lf 10000343173)) (node (lf 1044936279962468488) (lf 963886874261880848) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63228026200147) (lf 8855446079352376918102) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211049) (lf 1098989367538212938) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570256915) (lf 107214866432016) (lf 9002902921859335503928) (lf 5570256915)) (node (lf 63225878437907) (lf 11274879016) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 801722103908155412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 6936723444023752441864) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 945866979670638666) (lf 12550627467)) (node (lf 4094124061) (lf 1135001672419442732) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695248) (lf 909832139229970470) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139104664395965) (lf 7748371182666264117268) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10773348921001831055364) (lf 774711497837576208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 981897982089117834) (lf 14630469704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781927) (lf 909828286174543928) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 7305676355290286866468) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 8560136020396645777450) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 756690504137375772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929188018558074372242) (lf 860268901815189512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 115461539594322) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243039678052057092) (lf 1135014318951071772) (lf 1098979471933669432) (lf 1243039678052057092)) (node (lf 65424633258023) (lf 954855485617012776) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 990873288258060308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 7748434226463977652232) (lf 16712130793) (lf 16712130793))) (node (node (lf 12684861589) (lf 117660831105096) (lf 1098992666073202768) (lf 12684861589)) (node (lf 1564855) (lf 11677532206) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 122606687453222) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 7453313349478921994260) (lf 2105567) (lf 2105567))) (node (node (lf 100617059377319) (lf 954857684640038928) (lf 100617059377319) (lf 100617059377319)) (node (lf 100948774286038799349235726) (lf 131955757547606) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789404841) (lf 1004411581171810364) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326251) (lf 7305757420083579682852) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1400971) (lf 3482023) (lf 6936804531906789441586) (lf 1400971)) (node (lf 12684992677) (lf 123155772080156) (lf 12684992677) (lf 12684992677)) (node (lf 121510330785941) (lf 846751503112175624) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329415253) (lf 127558314983528) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159251) (lf 94568939323436) (lf 945859283089244220) (lf 12282159251)) (node (lf 3825655849) (lf 9298275998224501112872) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 860290893927120932) (lf 6510321693) (lf 6510321693)) (node (lf 8389615707) (lf 7748479262460251439112) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269911) (lf 981901280086278228) (lf 1269911) (lf 1269911)) (node (lf 12027664488512367419398) (lf 927837185985019950) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1990819) (lf 1044940128319766570) (lf 1990819) (lf 1990819)) (node (lf 1056893) (lf 7674737328758622568468) (lf 1056893) (lf 1056893))) (node (node (lf 22542605918217) (lf 1135002771930857488) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 954876376337989704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7181262891) (lf 909835989198389318) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 909817291930681380) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 936838889694953508) (lf 90119)) (node (lf 31338833174537) (lf 14227767312) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465169) (lf 963886874261880904) (lf 5436465169) (lf 5436465169)) (node (lf 15772246187) (lf 945864786217418822) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3375481) (lf 7748524321546269409330) (lf 13624369291)) (node (lf 96218744414351) (lf 1008892084880998428) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 909832137216704520) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724918087124272316500) (lf 134155384815724) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10134659209) (lf 13087653934) (lf 9003056046445689634876) (lf 10134659209)) (node (lf 136901614297257) (lf 7822203208151649861676) (lf 136901614297257) (lf 136901614297257)) (node (lf 105181121531399715726983196) (lf 909817291058266148) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599003) (lf 7674737322161552801800) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564823) (lf 1135023667417153620) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 8855392014166615818286) (lf 118211393151111) (lf 118211393151111)) (node (lf 860261) (lf 1098983323848310826) (lf 860261) (lf 860261)) (node (lf 1056865) (lf 7674755343157132083220) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1335443) (lf 3359055) (lf 7453313359374526644262) (lf 1335443)) (node (lf 101716168335497) (lf 116553870278672) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192721) (lf 8043744299713359953998) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 945866978798223434) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3506559) (lf 7305757431078695960632) (lf 11745222791)) (node (lf 368681) (lf 9297933724652820332584) (lf 368681) (lf 368681)) (node (lf 16711868629) (lf 1098983321566609416) (lf 16711868629) (lf 16711868629)) (node (lf 8121147507) (lf 6936714436824497684488) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 14362894422) (lf 9003002008747719229510) (lf 1269787)) (node (lf 102816351084699) (lf 138550008840236) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232471708) (lf 1098983323445657636) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68726792364093) (lf 8560280116893024223240) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 319523) (lf 1117024662070427760) (lf 319523) (lf 319523)) (node (lf 12101532530700077023240) (lf 136351656640566) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7047274535) (lf 1044940128856637490) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 990873289130475540) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3391835) (lf 990883184735125542) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1008923970718318608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512453668838203410) (lf 9298240000213807661152) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7584161873) (lf 990906273606893648) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161191059) (lf 117660831105040) (lf 7748569360841078079544) (lf 14161191059)) (node (lf 133602945163411) (lf 123156577386536) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 891794096455729172) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393785) (lf 8117315064743311228936) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51131384569877) (lf 1135014320695902262) (lf 9003056054142271029322) (lf 51131384569877)) (node (lf 8389107741) (lf 8265105209906579554348) (lf 8389107741) (lf 8389107741)) (node (lf 15101305041) (lf 945860936248999974) (lf 15101305041) (lf 15101305041)) (node (lf 1139548161054572732) (lf 6936723450620822208532) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 774711505958748292) (lf 927833887449874448) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7315529803) (lf 119860592590926) (lf 7315529803) (lf 7315529803)) (node (lf 66527500754985) (lf 990896933730746424) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 7305712384087305895972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 8560181056392919564330) (lf 40133315338245)) (node (lf 4094009387) (lf 8855193845887406506012) (lf 4094009387) (lf 4094009387)) (node (lf 7852433491) (lf 1004392885984198664) (lf 7852433491) (lf 7852433491)) (node (lf 16443662547) (lf 1099000918718709842) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 107213658587176) (lf 891816087560699964) (lf 117108525670547)) (node (lf 135802102669491) (lf 1134999473396187176) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 81371108990996) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283577) (lf 7305739390291907379208) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270359) (lf 131954482479176) (lf 1044956067077619804) (lf 270359)) (node (lf 1441222253529727008) (lf 131953073193006) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1925349) (lf 860290894329774122) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 828743702544842772) (lf 2056383) (lf 2056383))) (node (node (lf 127004935774343) (lf 1135001672419213328) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912858300559) (lf 131956428636256) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803241) (lf 1004417078730031164) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 7453376408669798318116) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 9518673074317735018500) (lf 3342661) (lf 8560280132286187012132) (lf 9518673074317735018500)) (node (lf 2751766537) (lf 16107044880) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192783) (lf 1117009263874179144) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389533805) (lf 990900776048754758) (lf 8389533805) (lf 8389533805))) (node (node (lf 94568470102148) (lf 3506553) (lf 8560199075189475590194) (lf 94568470102148)) (node (lf 855780147877691534) (lf 9298113862040845713436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672326) (lf 1004417075240370184) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664576213) (lf 6936642379230459625480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237129) (lf 927848737299611694) (lf 8560199086184591867974) (lf 1237129)) (node (lf 1531963) (lf 9150368781461153497132) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 1004417077119418404) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250203) (lf 9002902895471056437256) (lf 16846250203) (lf 16846250203))) (node (node (lf 8191210140627507527822) (lf 1080981571400237142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 9298140893534214635566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693605) (lf 891817741525762098) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 909808495837659156) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 7674692302657953431590) (lf 1409359877)) (node (lf 128105521160357) (lf 136347495497744) (lf 128105521160357) (lf 128105521160357)) (node (lf 16107839694) (lf 9298140914424935563348) (lf 16107839694) (lf 16107839694)) (node (lf 16040943823) (lf 1044946177043005514) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973577) (lf 107213658325008) (lf 8560136028093227171896) (lf 1140973577)) (node (lf 7583670289) (lf 7822203205952626606120) (lf 7583670289) (lf 7583670289)) (node (lf 2040023) (lf 738671709124853780) (lf 2040023) (lf 2040023)) (node (lf 7986667575) (lf 7748371176069194350600) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 16107044899) (lf 7748569370736682729546) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 8855274919476792344620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 1004400584578973734) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 9003056017858387312648) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368227) (lf 10469212176) (lf 1368227) (lf 1368227)) (node (lf 7181393995) (lf 123157785346106) (lf 7181393995) (lf 7181393995)) (node (lf 16040927463) (lf 1098983324385181746) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 6789149506826970382372) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9002812842170206535722) (lf 9597689991)) (node (lf 129204361732267) (lf 1080987063388209168) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410819158163) (lf 105014769737770) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541480) (lf 1098992666073096272) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161240211) (lf 131952334995472) (lf 9002947957855609290808) (lf 14161240211)) (node (lf 1089971177395601554) (lf 6863008542915004121128) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410684874907) (lf 1004413777510744084) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515448) (lf 6936741458422261956616) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186389) (lf 981891933633462330) (lf 945870278205522000) (lf 103914386186389)) (node (lf 139100905906333) (lf 8855446056262632734764) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890896033) (lf 990883183862710310) (lf 123709890896033) (lf 123709890896033)) (node (lf 1056879) (lf 6936741465019331723284) (lf 1056879) (lf 1056879))) (node (node (lf 1026915284114751620) (lf 1116985074618007568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 761937) (lf 119860995244116) (lf 761937) (lf 761937)) (node (lf 62129453998121) (lf 105015709368376) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 6936804524210208047140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11342520455) (lf 3342697) (lf 8117504234619358806058) (lf 11342520455)) (node (lf 59927477723179) (lf 94568469331996) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241820693) (lf 860280996443275272) (lf 6241820693) (lf 6241820693)) (node (lf 16846315731) (lf 120953527591004) (lf 16846315731) (lf 16846315731))) (node (node (lf 954848892909928580) (lf 981891932425502760) (lf 909830486070214716) (lf 954848892909928580)) (node (lf 135801968418983) (lf 9150539916047970631720) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369947) (lf 860278799299035172) (lf 8389369947) (lf 8389369947)) (node (lf 17249018089) (lf 8117396129536604045320) (lf 17249018089) (lf 17249018089))) (node (node (lf 188431) (lf 963883583041880142) (lf 188431) (lf 188431)) (node (lf 696393) (lf 8264961095818015064110) (lf 696393) (lf 696393)) (node (lf 1925351) (lf 909832139498405930) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 7674692292762348781588) (lf 1958111) (lf 1958111))) (node (node (lf 8486322024707362447522) (lf 95662343831568) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 138554572243056) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117020816129425576) (lf 1004423675799896124) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277113) (lf 8560181053094384680996) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 9003056033251550101540) (lf 1335429)) (node (lf 57727112224777) (lf 954863182198259728) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965257) (lf 1135024762163740744) (lf 7583965257) (lf 7583965257)) (node (lf 110016824881924623630630956) (lf 108864469827654) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 94568470102148) (lf 3375485) (lf 9002947954557074407474) (lf 94568470102148)) (node (lf 8781505959233624260750) (lf 9298167905236374257692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650899) (lf 990896930509520904) (lf 16577650899) (lf 16577650899)) (node (lf 139104664461525) (lf 7748299118475156291592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1319061) (lf 1080971124630487086) (lf 8560226107782356140102) (lf 1319061)) (node (lf 11585104750433446281258) (lf 11543314476) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123709890928797) (lf 990896932388569124) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 9002920909869565952008) (lf 2072701) (lf 2072701))) (node (node (lf 6509830173) (lf 1080983770423492698) (lf 6509830173) (lf 6509830173)) (node (lf 7047028807) (lf 9298239972726016966702) (lf 7047028807) (lf 7047028807)) (node (lf 16443580645) (lf 936853737799548978) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 8560226080294565445652) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3293523) (lf 7674755353052736733222) (lf 172037)) (node (lf 1044936279962468516) (lf 1008919572671741968) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1728595) (lf 9298276022413756923988) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 111057922941002) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 1335312) (lf 7748524324844804292664) (lf 1812111379)) (node (lf 11216124825265393434640) (lf 9297942731852075089960) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 136354475983060) (lf 860280997248581652) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130743) (lf 9002749773083725561864) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 16913031292) (lf 9002947967751213940810) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1008900880974020652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 891817740720455718) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 7305649324896429572116) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773096719422698307588) (lf 954848888546885648) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314800843) (lf 13825065032) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911047) (lf 891813887665029176) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 8560036937906308562980) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 828755797172748330) (lf 11208351879)) (node (lf 102816082649227) (lf 6420223628153316507676) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 115461539487826) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663492304) (lf 1004423677276291154) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1243008891726479364) (lf 13087506460) (lf 990893080339775544) (lf 1243008891726479364)) (node (lf 31339772796967) (lf 7822257249148155150376) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 945837291984273428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 8560054936911655288840) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805813397) (lf 113262784528456) (lf 9003002014245277368400) (lf 10805813397)) (node (lf 1135011022429847708) (lf 9298276000423524368428) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 9445746397716005126304) (lf 1044957720237375526) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105595) (lf 9002812830075578630164) (lf 2105595) (lf 2105595))) (node (node (lf 88859811120685952419553314) (lf 837764092583575568) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1695823) (lf 138552693194836) (lf 1695823) (lf 1695823)) (node (lf 108807751456828358694338600) (lf 1099000916973879352) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326247) (lf 8560118002699601379364) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5033517067) (lf 3309933) (lf 9003001993354556440618) (lf 5033517067)) (node (lf 59927477723173) (lf 102265050841116) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416787) (lf 828737104602660872) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 1099000919389798492) (lf 2007157) (lf 2007157))) (node (node (lf 1237127) (lf 1135014319756378152) (lf 936852083834486844) (lf 1237127)) (node (lf 9076653869361651826838) (lf 9150593959243499175976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 860288694903832612) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 7305757404690416893960) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319055) (lf 1080977171206242382) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 8043618181331607306286) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 945849386612178986) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 846758101054357524) (lf 8658067577) (lf 8658067577))) (node (node (lf 1384489) (lf 1008901980485435408) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 8265123229802647207990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976939) (lf 122608163848252) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 7748542328248197529636) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 765703203366191142) (lf 1597575)) (node (lf 57728185999369) (lf 1116992771199516688) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965201) (lf 1117024657037197384) (lf 7583965201) (lf 7583965201)) (node (lf 7449927759) (lf 1098987168514957382) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301739535) (lf 3359103) (lf 990889781804892210) (lf 5301739535)) (node (lf 385065) (lf 6862963506918730334248) (lf 385065) (lf 385065)) (node (lf 16577650839) (lf 1044909887320743944) (lf 16577650839) (lf 16577650839)) (node (lf 1117027414004498644) (lf 9002677715489687502856) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1319049) (lf 13087752250) (lf 945864780647383110) (lf 1319049)) (node (lf 103916399648923) (lf 119858310889516) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008927827197329564) (lf 1044925280483532836) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889492541) (lf 9002947931467330224136) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1319069) (lf 1117015865977405536) (lf 1319069) (lf 1319069)) (node (lf 7047094345) (lf 117659958689846) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 1004418177570586674) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 8560235087493820203028) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 936839989206581286) (lf 11074084997)) (node (lf 1044936279962452104) (lf 1008922871206674448) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 63228026216531) (lf 9298167937122211463254) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129722695761) (lf 1099000918181838922) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 13086818320) (lf 7674755362948341383224) (lf 5570453523)) (node (lf 11289920813158002606098) (lf 113260972589096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357895706) (lf 860288693830090772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 7305658325498614562824) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 9002956974950468698186) (lf 14698111115)) (node (lf 8389107771) (lf 8265069181109560524844) (lf 8389107771) (lf 8389107771)) (node (lf 12986944728738600452128) (lf 909818390569893926) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1153060609606975708) (lf 8117306064141126238228) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10773348923200854310916) (lf 783718697226534928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053955576127045770) (lf 15033172040) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15503777959) (lf 936849883938816056) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 7674611236765148987428) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 846770195682263082) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 7600815248872875294748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206032956583854226) (lf 666607518017028104) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896979) (lf 115455969452114) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182981046450943836164) (lf 878297596123529256) (lf 7674737350748855124028) (lf 10182981046450943836164)) (node (lf 11437512781245968695334) (lf 963862685005971496) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1810525) (lf 1004423673115541524) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 8117369107938839773192) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832345237) (lf 119859854393416) (lf 990907373990936658) (lf 14832345237)) (node (lf 1564847) (lf 113261375242286) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 1098983323579875366) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 7674674278363839266836) (lf 2105535) (lf 2105535))) (node (node (lf 96218610196615) (lf 963864884028997648) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 123159932829786) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136904835915945) (lf 909832140706365500) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244337) (lf 7453331372673524531236) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1663115) (lf 3178869) (lf 9002839868166017318962) (lf 1663115)) (node (lf 103365704237220) (lf 131951865233436) (lf 103365704237220) (lf 103365704237220)) (node (lf 134704470319253) (lf 1004406080123928584) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867109) (lf 1099005865245966440) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429642899) (lf 107213927022636) (lf 8560280145480326545468) (lf 14429642899)) (node (lf 8120639543) (lf 95669054717996) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057693) (lf 891817740586237988) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 8117414143935113560072) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269903) (lf 1008922875703066708) (lf 1269903) (lf 1269903)) (node (lf 12027736546106405347334) (lf 1008901980485648430) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8929278100447367282850) (lf 1044928579018416170) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 8117459186528457113620) (lf 8658034801) (lf 8658034801))) (node (node (lf 57727112241189) (lf 12214255632) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 963883575726948424) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 909835982755938374) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 9002920925262728740900) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 9002947946860493013028) (lf 155655)) (node (lf 57728185999399) (lf 14362001424) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412361) (lf 981901273039798344) (lf 53331750412361) (lf 53331750412361)) (node (lf 1126030764498567338) (lf 945864779774967878) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13624500363) (lf 3408249) (lf 8117459203021131530290) (lf 13624500363)) (node (lf 131403384971431) (lf 1134992876326420508) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364884) (lf 909801897895477256) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798484) (lf 6051198663690790535176) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12416376981) (lf 878301994572759086) (lf 1098981670956924988) (lf 12416376981)) (node (lf 16711622839) (lf 7895990184446622285868) (lf 16711622839) (lf 16711622839)) (node (lf 123709890978005) (lf 1004413778584485924) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598971) (lf 8117459179931387346952) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826967) (lf 981902379597906006) (lf 1826967) (lf 1826967)) (node (lf 127007486173319) (lf 9150548926545760272430) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047258149) (lf 1098971775352168490) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 7748542319452104507412) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3440975) (lf 7674674288259443916838) (lf 1597587)) (node (lf 128105521160359) (lf 117653516124176) (lf 128105521160359) (lf 128105521160359)) (node (lf 132506252353743) (lf 8265105228598277226574) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 1004418179181199434) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 107213658325027) (lf 7453331383668640809016) (lf 13892706439)) (node (lf 3020234769) (lf 95668786282536) (lf 3020234769) (lf 3020234769)) (node (lf 1761493) (lf 1098953083654496264) (lf 1761493) (lf 1761493)) (node (lf 8121147495) (lf 7305649318299359805448) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959660571) (lf 14630469667) (lf 1044943972449714246) (lf 3959660571)) (node (lf 138001260109995) (lf 819749695013699628) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 1098968476817285156) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 990866692060708872) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 352291) (lf 1135043458626453624) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1044932977064927282) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 9003001981259928535060) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 9003001991155533185062) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 1117010363385823248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512453668972421138) (lf 9298276037806919712880) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 132507192074449) (lf 1044949475577888848) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 119859854393360) (lf 8117504242315940200504) (lf 12013723795)) (node (lf 133603213598867) (lf 131952670539816) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 1004411578487455764) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926621122665) (lf 8560036922513145774088) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10478164998020239958042) (lf 107214866546746) (lf 1098989367538319434) (lf 10478164998020239958042)) (node (lf 103916399599773) (lf 8855401020266358947884) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821469) (lf 945847187588923430) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609204125884) (lf 7748380189865518874644) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1026915284316102818) (lf 954855485616750608) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 761931) (lf 123159127523406) (lf 761931) (lf 761931)) (node (lf 57731273269289) (lf 990893079467360312) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260709) (lf 7674647265562168016932) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926016521) (lf 3178857) (lf 891806191956049962) (lf 40134926016521)) (node (lf 7315234859) (lf 9150341751067296202780) (lf 7315234859) (lf 7315234859)) (node (lf 5704933397) (lf 860278797419986952) (lf 5704933397) (lf 5704933397)) (node (lf 16443662515) (lf 1044956072647655516) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 927848736896958504) (lf 7674755365147364638780) (lf 10537312389)) (node (lf 101717107859607) (lf 7822347321140702724136) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 122605479493652) (lf 6241869909) (lf 6241869909)) (node (lf 16712114409) (lf 7453313342881852227592) (lf 16712114409) (lf 16712114409))) (node (node (lf 270351) (lf 136352529055816) (lf 9003056064037875679324) (lf 270351)) (node (lf 1630403) (lf 136351119769646) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1004406082405629994) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 9002839851673342902292) (lf 2023663) (lf 2023663))) (node (node (lf 100617059360903) (lf 11677319184) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 136354475212896) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117024664621465828) (lf 945860937725395004) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408183) (lf 7674737337554715590692) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 990882085223497764) (lf 1106053)) (node (lf 7046766629) (lf 16643981328) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412305) (lf 981902372551442504) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194605) (lf 1004423676470984774) (lf 7584194605) (lf 7584194605))) (node (node (lf 10470113412) (lf 3539321) (lf 909824988512075826) (lf 10470113412)) (node (lf 1071961176664260774) (lf 8265123215508996046876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672278) (lf 945860934235734024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028069) (lf 7305577260705321746440) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1515671) (lf 963877534318641198) (lf 9002920943954426413126) (lf 1515671)) (node (lf 33539064487979) (lf 9297942734051098345516) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 945860936114782244) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 7674755336560062316552) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 1135024766928781398) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 8855446057362144362542) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958565) (lf 1004411580500721714) (lf 958565) (lf 958565)) (node (lf 17249018081) (lf 9002920916466635718676) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 8560136018197622521894) (lf 2483101701)) (node (lf 128104447385737) (lf 138546787188752) (lf 128104447385737) (lf 128104447385737)) (node (lf 131956429430990) (lf 8855446078252865290324) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943791) (lf 1044946171204460618) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957257) (lf 107213926793232) (lf 846777892263657528) (lf 5435957257)) (node (lf 335889) (lf 8264925063722461151272) (lf 335889) (lf 335889)) (node (lf 1843413) (lf 860278798225293332) (lf 1843413) (lf 1843413)) (node (lf 16712130803) (lf 8117306057544056471560) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 16107724912) (lf 8117504252211544850506) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 9150422824656682041388) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 860288695038050342) (lf 778319) (lf 778319)) (node (lf 139105067245789) (lf 1098953083654602760) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1400995) (lf 819740897712504848) (lf 1400995) (lf 1400995)) (node (lf 6107521035) (lf 131953878499386) (lf 6107521035) (lf 6107521035)) (node (lf 16577798375) (lf 1099000916571226162) (lf 16577798375) (lf 16577798375)) (node (lf 3227925) (lf 6936723459416915230756) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 6936804527508742930474) (lf 10134560903)) (node (lf 102815948431499) (lf 1117024657037197328) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361377491) (lf 105015306608690) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124957392) (lf 1099000918584492112) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14161436819) (lf 131954482479120) (lf 8117513249515194957880) (lf 14161436819)) (node (lf 1089973376418857106) (lf 819747495990444072) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855771) (lf 936830092729516052) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872496543863466164280) (lf 7305676339897124077576) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506572230805) (lf 1008913531397734458) (lf 9002956978249003581520) (lf 121506572230805)) (node (lf 103916332482716) (lf 9298167914032467279916) (lf 103916332482716) (lf 103916332482716)) (node (lf 17248821457) (lf 1004423674323501094) (lf 17248821457) (lf 17248821457)) (node (lf 1007727) (lf 9002776801278559600660) (lf 1007727) (lf 1007727))) (node (node (lf 1368103) (lf 1134999473395925008) (lf 1368103) (lf 1368103)) (node (lf 893009) (lf 123159530176596) (lf 893009) (lf 893009)) (node (lf 66527500509225) (lf 101162318291000) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227943) (lf 7305739405685070168100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11342520453) (lf 3178861) (lf 936842188229836842) (lf 11342520453)) (node (lf 4094009381) (lf 95667980976156) (lf 4094009381) (lf 4094009381)) (node (lf 64327672045589) (lf 765686709819359240) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 122610311331932) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 1008913530189774888) (lf 7748569363040101335100) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9298113868637915480104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 1004393987374891044) (lf 6241869853) (lf 6241869853)) (node (lf 141303956185273) (lf 8560117987306438590472) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10551960966120767406094) (lf 981897981551394894) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 827477) (lf 8855256906177794457646) (lf 827477) (lf 827477)) (node (lf 1990887) (lf 909820589593149482) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 7748479269057321205780) (lf 1958079) (lf 1958079))) (node (node (lf 8486285992611741450374) (lf 927837185984806928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 138555109113976) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117024664621465768) (lf 1044940129527726140) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359035) (lf 891802893421166628) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1098968476817391652) (lf 1597573)) (node (lf 3825541129) (lf 963870381587218448) (lf 3825541129) (lf 3825541129)) (node (lf 5436416017) (lf 1008926169741606984) (lf 5436416017) (lf 5436416017)) (node (lf 1957999) (lf 108858899685446) (lf 1957999) (lf 1957999))) (node (node (lf 11544002692) (lf 3391869) (lf 8117513246216660074546) (lf 11544002692)) (node (lf 385069) (lf 9150666010240467468316) (lf 385069) (lf 385069)) (node (lf 14430134423) (lf 990866691188293640) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618513108) (lf 8117233999950018412552) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220745) (lf 1116999921649516590) (lf 936857581392625734) (lf 1220745)) (node (lf 11585104750433446281242) (lf 113261241024556) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103322218653) (lf 990882084351082532) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084845) (lf 8117504215927661133832) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270353) (lf 1135026965952036954) (lf 270353) (lf 270353)) (node (lf 4899528713) (lf 102266795671606) (lf 4899528713) (lf 4899528713)) (node (lf 15638241445) (lf 936846585403932722) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 936830093601931284) (lf 3187075) (lf 3187075)))) (node (node (node (lf 303109) (lf 3342675) (lf 7748569350945473429542) (lf 303109)) (node (lf 1044928033423917192) (lf 1080977167783411728) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 50033618231379) (lf 8265123247394833252438) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 122609103372362) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 1597456) (lf 8560181064089500958776) (lf 3422724115)) (node (lf 1466419) (lf 100066832859176) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 765693306889125908) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 6272640657369000624136) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 878304194132918326) (lf 8117513259410799607882) (lf 12550627475)) (node (lf 1548349) (lf 1080958476085690412) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 891803992060379174) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 7453223277486374420500) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348923201055662114) (lf 963856087935844368) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 120410416439435) (lf 14227767368) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911015) (lf 1004411580903374904) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 747687705345048612) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 7453331375972059414570) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 92369446043676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056162730178) (lf 127556167467103) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 1044950575089516626) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046450943836164) (lf 878304192388087836) (lf 9003002001051137835064) (lf 10182981046450943836164)) (node (lf 31339772796951) (lf 9150422822457658785832) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 1004418175557320724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130805) (lf 765686710691774472) (lf 16712130805) (lf 16712130805))) (node (node (lf 12684894365) (lf 116559171977288) (lf 1044949470007853136) (lf 12684894365)) (node (lf 138551150084252) (lf 100067235512366) (lf 138551150084252) (lf 138551150084252)) (node (lf 843877) (lf 105014501408806) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 6936804515414115024916) (lf 2105591) (lf 2105591))) (node (node (lf 88859811084653856798556166) (lf 94562832187408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523139655) (lf 119861129461846) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807751488355205353373736) (lf 891817742196850748) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162411) (lf 828752498637864996) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1171595) (lf 3244399) (lf 1044928579286925354) (lf 1171595)) (node (lf 11611234469) (lf 10469572636) (lf 11611234469) (lf 11611234469)) (node (lf 14295916693) (lf 1004403881100640264) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867123) (lf 127556167499880) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1499287) (lf 878297596391964716) (lf 9002947960054632546364) (lf 1499287)) (node (lf 9076653868811560468630) (lf 9298167911833444024360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 828752497765449764) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 7453331357280361742344) (lf 2056315) (lf 2056315))) (node (node (lf 1564833) (lf 1080977173353726030) (lf 1564833) (lf 1564833)) (node (lf 56630687899719) (lf 8264979110216524578862) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925315) (lf 990896932791222314) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 9002857866071852417044) (lf 8658067569) (lf 8658067569))) (node (node (lf 2751782949) (lf 1080959575597105168) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297806) (lf 8265096210403906191418) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742795) (lf 1098983325056270396) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 8117477209723059650596) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 8560090982201348735014) (lf 1204363)) (node (lf 101716168335525) (lf 1135007169977434128) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192777) (lf 1135039055815114824) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927727) (lf 1099000917913403462) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301985295) (lf 3383707) (lf 9003001997752602951730) (lf 5301985295)) (node (lf 385041) (lf 774711499716657192) (lf 385041) (lf 385041)) (node (lf 135804116164807) (lf 105012488142856) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980628) (lf 6125057697579801018376) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1515681) (lf 1597512) (lf 9002956972751445442630) (lf 1515681)) (node (lf 138001394393267) (lf 123156845821996) (lf 138001394393267) (lf 138001394393267)) (node (lf 9298167940976811344028) (lf 105014367191076) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329366109) (lf 8117513223126915891208) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15100813469) (lf 1135030262339436640) (lf 15100813469) (lf 15100813469)) (node (lf 5436416009) (lf 119858981978166) (lf 5436416009) (lf 5436416009)) (node (lf 7449944167) (lf 990896933328093234) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 945837292856688660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3473751) (lf 9002947947960004640806) (lf 1220741)) (node (lf 1400875) (lf 1080980466318344208) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972429395) (lf 8855446081551400173658) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7584194665) (lf 945870283775557712) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 113260637044752) (lf 8117477220718175928376) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 116559507521576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 1004403881905946644) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 7453232278088559411208) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 1008913531129298998) (lf 8560280153176907939914) (lf 14698373275)) (node (lf 68723570860061) (lf 8855364991469339918380) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 1004413778718703654) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975676) (lf 8560027921910960783380) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 95119098552453) (lf 11274616848) (lf 95119098552453) (lf 95119098552453)) (node (lf 1053962173196812426) (lf 16107044936) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9076870068535266164902) (lf 1004417078461595704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 8117333094534983532580) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 9002857878166480322602) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 7822176177757792567324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 1004384089891045384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 122609640243282) (lf 7718199347) (lf 7718199347))) (node (node (lf 1243039678521843716) (lf 13087604776) (lf 7748524327043827548220) (lf 1243039678521843716)) (node (lf 11437512781245968695318) (lf 1008898681950765096) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 53332555817045) (lf 1044940126843371540) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130745) (lf 801715507710803976) (lf 16712130745) (lf 16712130745))) (node (node (lf 121508719730837) (lf 123156241842248) (lf 9003002015344788996178) (lf 121508719730837)) (node (lf 499769) (lf 116559910174766) (lf 499769) (lf 499769)) (node (lf 942187) (lf 1099000915765919782) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 7748461254658811691028) (lf 2056439) (lf 2056439))) (node (node (lf 127005338443943) (lf 1008900880973791248) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 131956025983066) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803301) (lf 909830485197799484) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162419) (lf 7674692301558441803812) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11476787339) (lf 3277173) (lf 7674692309255023198258) (lf 11476787339)) (node (lf 1433647) (lf 136349911810076) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 891817738707189768) (lf 16443482325) (lf 16443482325)) (node (lf 68727597867093) (lf 1099005860212703327) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 1080958479508570156) (lf 990895279363031100) (lf 12282159239)) (node (lf 8120639529) (lf 6715398563727063498796) (lf 8120639529) (lf 8120639529)) (node (lf 8389369941) (lf 891802892548751396) (lf 8389369941) (lf 8389369941)) (node (lf 8255135803) (lf 8560136001704948105224) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564827) (lf 1008922877850550356) (lf 1564827) (lf 1564827)) (node (lf 12027736550504451858438) (lf 1080959575597318190) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1876069) (lf 105014769844266) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 8560181044298291658772) (lf 8658034785) (lf 8658034785))) (node (node (lf 3825541159) (lf 12482723856) (lf 3825541159) (lf 3825541159)) (node (lf 5436465225) (lf 1008919572671742024) (lf 5436465225) (lf 5436465225)) (node (lf 16040943787) (lf 1004413780866187334) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 7748569349845961801764) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p37054 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b20f9c1ad03e509760d7825ca30b01fc8c242c983620b22166c1b10599117e1b5845e88b30dac22c41eb835a07aa1c7c367071d128629a84a085df0d6c17742f386b60bca350c0a10d410b460d882d0859706c416542cf83620b3a12fc1af04bd0e461b38390871b0d9c1c6438986ce0e221c5c36707150ef61b483bc877f0da41df445d86d6117226dc53309b5135e29984d689ab14cc26a44d98a6613628bfc36922fd15562988554a52b0d9c94a528f860e4a3a92ec36b24b949160d79244a573166490a51e5836247928ddc35b237519560d68654a56f165434c52b58c56194a7ecc4711fb10a460f581f10b6e0a42959c03506e14ac693880dca55f120c34d52ad817249d2955c56f0d314aa63f5884190ae21023f4c88b0fd14a9e02a818ca54b18ac32652a384920cb2950c1eb03da003c2b181caa53f1a1494ec37110162202820c0b724e93d1e7a39040a5371ecc44052998b7616cc37a52978ee20a2c0c6529580ba16f41c85293814a028401452918ae200740f7528f86b61ad407b82f2a51b14a43c2853ea2f304ec8bc445b86d6116a7a3c46508e23d1a945c563012d4a263bf852d250e10dc4218845113e2264426883b0a7e05942475287825a1bfc21b84ba8a8714a42a152858a6a14c425a52838b6617b2940c6270c4a15f293fc35b01ee0bba93ec12f005149ee42888899116222293cc5b30bd1457e7d3846722bd49de3ab875f0e7949d601a927381b649c6913837088b719c422d526f8f121cfa820cf4b08ce4102675cceb08ce399222dc0cf08b549b628084f3152549ae1b486050af90cc61ac8330a4d305c40bd81228fb71fdc3ed526782f2061c0915265a4b2498e0ce817b02c54986062845ca4bf01440f8525d8a6614d422b525b8b7616dc3b842bd83520af292cc19d0245495e1b580c508b5495638383309e77495479d84631e7949562368467201147a63c491e8a4a70dac22d52518b4601242ea806b249f21ac3d2c84b0f49493607b82f4a4970d9c2d8838ca49306b42d981ec86670d64199524786b21c1c19952458c0a021c12e52438a2e10ca149c35d052507360d58599039949062c285d4a47f0a3c91ec6330c5e15f291dc3a10b0a0dc2764cec904063caa91cc1a700ea091a91bc1ab04f648b2405c84b101548d62cc8698a46702e40198469236a48c68d680da8f67212c3d9522f80820712916c041039948ae39d922988fe1a6a913c80d0f6b1fdc3da52258ada15bc38952238aca159c38951898b7a46220f4c7650ec21d7c0f482f703060a523bdc77b06c94886044874700aa00a28ebc589005e475a90fc7d70f8148760e487870ee1486e1b385370a6a0e42377c6dd0dde1dc290cc0750489485e125824d077d1f7e44887de969f183c3068b4ea42b06ac02181caa427162c2c7915aa423033c22f520f8f46201a906c597012d482e1b3805701520e42904c029231e0b1417952078b2e481613b92038082025a900c07d077547fe09a8131077547f629a919123f700a4097818ca3f3213c3dcc8990f71072638187010af9025e0d581c88127024c008809683df06b40f751f780fa0ef28c4c1ad231147d630083bd07720084384857c9e1f3c6c1e48f0ea3e71c14288874287ef14dc05483f6a3e301f41df51ef8ffe215642b8854a3db00fc05f8028a3d70d6438791e98c4a1dc28f3c53306b21c443b851e58ce2033c16651e38cc215f4358869ca3c311c405b80dca3bf161c0dd51dd8b56012c1bf51db83f606e403488938f861e8e44987a2a3b318ac32851d78346475613a81bca3a7012403551d183461f040dd51cf8e0e1dc28e6c1610129472e3c4873ca39308540dc51c78f2e20128e2c5690ac60e32237c71f08de1a1a8e1c08d029605540c651c186420632438c88310e146fe0ab808ca37b1c8434351bb8d7e040c17951b9822204140c651b788d202e406e51b58b2206f28d9c659236302e422251af81ba46b63e387b190f21ec236ac6d50dc21dc28d5c6290ca146a63158292a34f1c1426b41c78b2e071a8d2c07b0119468e36d86ed0ee146861b491a08cab16cc11382e700b207c2327c64f0eb219528d0c605010e0ef2060d0af043e40c205fc0c1017e06328cdc1ab043e07123e6d19b0f990fde31a83f6a33f0d7414851738a6e18d41fd4fbf84da3efa3a3c14b02aa02240c680bf22e51d163a287550e8d45ce0d6808f0052052c0aa9172a30306c48c0481d8a6e0fda3ead18d03191e7e3cf87d4902b212c40a480f912220723cbc797101d4676407919b9122219a3ebc8910fad207e408881e906703e40c6479b8f3620ca434c5a306f91e663cc88688fc31e6c3f048118f322042146c35d0519466644887cc8fb3220c3ec5197835607328cac0c508ee03b28c9c8530f5321ec3d4519181fa0404014518f81fe03ec014518d81ea03cc014518b8e0a04d426b518980ba07c28c3c0c305991a863ae875904960a4234dc6a10ace1a6a8c2c1ad050a095a8c1c3d11e2d46060618667059945fe0988135077d06e60d181b8a2fb06b42b782c303e545e63ae8755049e0cca48ad179122a0a7c46749eb85420acc4f54403880645ec60c841b145545ee209841707fe28d2201c4150832100c5ff517985420acc45851778eba1d6c8bac05522e701640c6517185420acc4fc516f807e03b28b6c19b06c9) (ReplayFast.packedGroup 6 0x1d0c93787710a262e96330869c8323283c53f933305662fac2138bcb053e2d9c31582a916460abc564809d0a5e1e440c88ba526062ec25d2c345024e1bf499a87b70f721fbc3ce87fb062e0c643bd82d7047e2e940ed828ea66f092497e817d248d4cd6093833b028d4cce5079333055e2b22984c33f26114cce53f8be709f6283c0c88149126624c421987850a820a7c5b3835d0c560aa4591933117de1e2495285e10bb60724215926f0a6e02a43b8919f0cc209342be53319646213c3dc819102920d14984814717620494094824917c21c44199532f8086048a996c4fd0ef21502995c2490eaa1d64199817d25f94ca612492fd264f1d8419952f5824e1bf418c52c98f221552419c5351065052650792f525920522991c2a916454b265e084af06da2f4a0a4c149033a283c5f393232591206e40d8852a59305241548b23069a2fbc97d829f16ce18ac3c2819925920cdc499893109f2150442c880122da0be48ec864f0d42056c13c808b051e46341148122a647283c1548b2325f60a7c5b3862b264609e48cf532581ce03840145323815210aa990c83d09214c7e42a853aa63b0a34149862f04b905260a48092a63706ec98cc7cb101905260a48a0ea60b060c0914149a60a2f9c298814925f61e2453f819306922ec49648337126624c414f8b6706ba18ac8ec92a50bc2176c0e487712632137428084ef0e7a2f4c5f086610afa09348cf828f02fa076c8d384490d814c662138bcb0f12049c0a387b710864c5c5f085090e7a1984257869ca62f1bfc1d484bca60b106c0a48349176229fc27d9304a62b093430353058f0a4c1453f5313a31e0bd2988c2f902454c3e04f83dea60b049c0c9833725ad1ea60d08554829305241ab416b8e22136a0a4d2f717d629fc5f7930517ce13f43bc8195066e283c1a9841b0a820a7c427885310b22d9c3dc87a9100218ac0a381490ef64bf40b580d305f205d40c180b100c2048a97cd2f909414c361ba930b8d5a03c42485309824e13f40ca92dca60f03dc179530586ae4bec3c892c906a6283c14f8b670c564c0e97e81750c564bf40508183049218ac14792a5044e08a40919301807e023a97fc70b026e0b1c19a52fd8492467a97dd2f717d54be68f28334a5ef0acc50752f5882e2f02979c41b141d4bc602881eea57b4af42a052ef8b6607ba976c19f0a2e1552975c3fd17820ffc8d58bcaa5d304d426c52e78b7a0e3a972c6fb09794b8e09f871109b14b8627c853a8fff1ffc42a8542a5bf47bc2a052dd909e1ee40a352db8b2a17b296cc07d01294b5e0a391f90a814b5638284d8a5a700f492852c9a5922b22968c37507494b3e9268070897704a437d843709754b36315919ea59718d48cf52c9855e283a963c5b10bd94b1613d922ea5871e6c40452c18df612ea95fc851107a123a95ec72b254721e4427529790aa4a32944c80b0f791f6e3ed87bea50f010c928c59703954936026804f031948fe2c7929ea47718a43295233807a0712910c77909fa4aea90cc0a10519485e315828ea413033c33882cea3eb1ca42c4872aa3d300fc91051d18b1e47428f0c35d252d470e01f91c2a3bf0d6c9044291835a0a428edc6a9251146fe1ad924ca36b0d7491f48a587364942451c02f23b514fe3bf853e88df162423748a18b2246f244fc359254522762959286913300c491d48978e0647a2448c1a32465222e2fd921891070da490b487f806646d243dc1a323bd215e01c91be90970da48fa482b806a4782401c03900e106d60d181b48487069c1214247834e091a122c1a704891506294854083b306940ec41d5834a07520ebc1a503ad074e0d281d28377068c0dd41b7834606da0dec1a303790afe0d482be897b14ac25e43dd8a5e0f72400c803100105be42b816e8f77215c3dd47f790ae20aa3e5c7f70f951e9e3fb87a6801b212c0064835909620d2414c87b1051206e43d881a907b222c41e48199116206243cc899112d211644c88449047226441147f191321fc2430c89f10c11e7644f879c9087227c4214839913e20e2412c89f10491fbe44f87ee8fcb227c3f2487790f221fa3f6c8790fd9188e44186229043220c41047dd91061f7242dc89110b51e564488794905b2244416475391421d4a432c8a50ea5218e451875290c322743a9462390ee188a2b0c8610ac1217e42f856090bb21742b0485b90b615823dfc8650ac11ef6431856082df1efc0b7479d8f7a05ba006c79d00191e563ca800ca3ab068c2c491d4897714ac25d448d8a5a1232247c52d091d1246296849087b714bc1ed43d98a5e0f621efc52f07bd4aee294853e8a7714a429d453d8a5214f2946c19b2519469e29991a6a4bf06b492f526b835e49aa92ac35924a949861b59260a45b06ac916522f835648ba91cc5fb247147fe1b491fea4030da490052118ce248428f8c36923e1471602991c4838f06ac0e351f786d247da8d4c35d2351462e288918aa337010c8cd428f86ba0a3a14ac35d0529072e0d581ca838b06ac0e243fb8a6e0fea12bc1af04ad096e0d7825a84b306bc12c44d38a66134a1e0c36907810eee1b483ba87730da41dc51878362461a1fac53707e90fce29b83f287f314dc1fc42f186b60bc217ac35b05e90bde1ad82f688af0dac22b433586b20cd2197c359065d0cb61ac832c83e306b40f841ed835a)) (q (ReplayFast.packedGroup 6 0x351433293cb0d8612cc25686e708ae354425f93cd0c724f3c69a838b086620729e7c3950b4649029e6c5d70ba20e542ce838f1a694f2e9e48caf006e0b5c0fa859303761f243d982d901b611c46ae84671a8a199423081b30d3a165411a53c985ae06cc08b8232a4af124c92b53c789264f162d8838ea78748c40dd53c18d0a34ae43b87c685af0b5c1ad835d1a554efe15e87e326a71ecc06d52bf86b20d6c16582c92553159c00981ca9a572adc14e8b5685b30d641ad80b3016e0b2469542d785ae0be49df8ced27821b0c08c86f3024212b46578d5118ce00cc2c38215114a2b0435680f127364aa424842d79a5e4f049a984b1278612cc2568d5d277e33b41ac835b08e211942358caf26c2045c6958c6705ae0b641088ac1257e2b129e1c2fb157d4d4e69793bf19da082c697835b06b24f0c9b08d2b05b20b5c9e086e7022e12b42598d5118ce2b045628abb03361e141cd83a326a612429e1cd2f277e33b49e08caf0dce12b425884b31aa2084c5608abf158a1ab4078846d08ce4afe95f928ca77f4f040c28177277e4ae42cc81cb007a1bac09153bfa78235749df8caf08e24f0c3798d51024212c463383a1176d4f0e9df93c1030a1d740bb876b0dea165c0e5803d02454f061ad814906160bf469753bf9aba0d6c02181cb0b2e35449df814906161b2469753bf8eba1dac08c86f4a77b00f49ddc59903954ee61ad835d00a207aa9dbc6fd10c14ed619e8ba8a6334c640dc44538ade0e3422953b3835e06b4147445388a612829d8c78d0bca193299ec66f26791cae37e872aa75f151421552cb80524a4c96553ad806606d29d5c68d0d2a48f29d4d19f052609340ef857c907f1d5c3b3864c90730d740c6474d813a20fc41c8829109a0f7c3a6939ca74f00bc1088591274b01ac44981baa74704fc38884d6a6bf1de49af4317824e1bf418b53a18d7a0bda9cfc785273945de3ac917705254e760cc84210a854e6e35680f105c14e6627e8146a72f3f8c1068f00a72b1f2c3df53939e56083480953918b260dc2951d2a30e594e369c6821b041a3f529c6ceef041e3a8a8f6c07b035e47b25a7d38d169e2d329c7c04104794b7696e92ba8be306542f8538d969e184c622538b820612829c4c6fb25794e1e35486cc81930334064818ca70b13e427d84e115214e0e27c84fb09e62a329c0c5e10c9d4dfe1ac813303194df62858554a6f704cc19953798eaa19425d2d17d17494dde31a80a907f14cc60789330a6eb01ec12d4b2386962c8a92ac4010836104c5115247826649523ddc6670d3917c609386ff09ca0c643dd81468bdf17bc2b185f0910704cc92347eb8c6a2f9c0548293110607740ef838f07f505be07886ad02de1fac16f5373814a079c149537181c603ac014536f807202329b6c04703b14dae0748162a67f18d499f536997ce10b29b3c28d03060bda9b2c60304b94d8e0ca841926592a4e27c85031525214e4148852a6c3030c164535fa5764a8c394409b813a026c5c1535d88be121a95ec77925794d6e9498292a6b30dac1b484d4a67f02a414953318d5a0b7a990d321104d4c8e09c818ca5ef1d543ac84d925e705f440e47f58eae1d646f247bb8f761fd2975c03f01194b2e125919ea5931fbc3ce831701de0adc179520382fa13625f7c1db051e0a343b38bee9bcb076c1498bef83060bd25f5c24917cf02a49654149a5ee2fac5f78be70f224bac0a44befa5e605225f0c7650e852f4e0cf92c897830d6499f403b807649340144bb180b6126c2dc838e96cf15942ba869c94ff071490180110aca096a507c83d10a124ce7cb847122b524c6422884e8293283c0a4932283234c641b84149941e06440a48a7f05660a7c5f58b6726ae2fbc4998bb1067a24c49ac49338c564cac328493183222f840a490f102b2054c0a481911bca0224045835d126624c487a8bc107920db48c690e717a6063428780a907754bb63c592ec94ff09845078197032229fc159829f17d62d9c9ab8bef26624d665f3879123b14cc699684fd26614d5e3c491d8a6ab4c349a9c83926a321342a1534f81f212829a6c05100514d262cb85eca48f09249235329825e04c40144ba585d60b32591c133248d2b2609780e502c51d1e3ab875f0e8506460c88a0f029224cc4988ba50a62067c15782b305520a7c5648beb16462d9c2a2808b0e8e05f494992fb81c2058a3a3c08901160d748d4874703ba49f40b14ba5941e06440a4893312624bec157829f15922d9c1ae862b26522fbc3c4864d0bb617840e4842b24de1d0c29b8519174a1dc2994c1490322283c1548b23053e2d9c499893101164d349a78bb1265205d49a4534f83224bec507814905522c8c14f8b6717ce1e140cb8be10a8221343f7934d011618ac1ae89330dfa0cf46f6842b015246a48cf8747047e06740b1812506314d36044808b126624c40a9815906ba10ac29b80a90fa94d2e34d8672a69304cc44f932902c6030c9494be1829213e42708bef17c21e248f9534784464a0a9a2c22325714d0e35b8770a6830ea431083dca67f1c2c198933d8cd61dc299dc043232d4ce62ea93358f321f0a999d17f07f54ca60999328a6071c3c1994bcb8e0a14243a14191a66629fc5078149126624c41598beb055e0a7c5648b6717962fbc2818190979718ac1ae87910a624a942f085db0392) (q (ReplayFast.packedGroup 6 0x182e062847d24a518266fd93ef0c16196c723860919fa385433c8215285919e69f78e15079250bc64285f9283635a2304ce470c12347c01b8679193e4ee411281f51b9a06ec3648c1d8f861e649e74679806e0e542d1865b0352012410a941d284e1e5c42d837106fa11ac23283d5075639ac72d8e33097e4fa2304ce47072a168c32d81a906b20d6c1ae86090cf231840248c1d03ea07ac0f680190ada097c67885f907921ef46818815281e0ef260ec5a303520f24681941b19e217e4a0587bc8cf319d43b7875d0ed64ee4112864d19ea1bd431f86c91839182632d835906b60d7430481f5042a07ac0f693b9285e00642b685f904be31b2305cdfb27de182c7088d1b1cee369401b93110cf2395c0fa865908ca06ec3e487c7101621dc1b888a1072e0f441e48def1936399c716803900fa38160b0808e8c174fbc70d8cfd1b1a38540d18037262219e470281f50cb211940dd87c10f921f1c405887711321a1ca15860b10b5386e1ca93f9262219e40fa8e1b1a3e396c01b846523a306440dd4e1b8cf207d498883950b460d641ad835d0c12343c32c84651c3607cc2b6856f05a2007c061825f195633c401a81a70bf24a241b84e1b872a0d641ad835d008a006400d805105a231842ba889904be201467881a7281119e61ac835b06ba07ac0f6801b27f9182601b81a3072a168c0dd91d10f921f0c405879906e24f3c2e986790c12216a6fdcdfb285250cc70d53f9a7de0d6c1ae8d8d19e636a401b943903d607d4a0b887a9c374fbc1ac835b06ba386ca1b8cf31b5200dc9fd856d287207ac0fa94170372098413593f8a82f07d42d19416a8734fec2b6803706b20d7400c805104be31c46b08215112609ac0dc53fb806e0d641ad835d03da07cc0fa801900a231c444981b904c209ac9fd543786b20d6c1ae82cb059215bc00d81f29c370d641ad8e1aa86b097c13e5433a7de0d641ad83951c3736346a58e1aa8530d641ad8e7d1a9636926fdcdfb1c8d508603d825ea833058413e540f87aa0df2723ce770ede1d7432683d1079e399c72394078a8a10ca6fdd40f28424fbc1ad835d006e37ec64f8e811c2a4ee4028839503ea07cc2b1856f10f61f243e1880b0f320dc49e784610d861a726fdc03728564fbc1e48c85283637ec2fc827118da4ee431f8d69072a07d4a0381bc9bf70f24642942f0cae197ca144c85806e50ac9f78c851bf609c49dc839503ea5062a14c35b06ba50a40fa81eb03da4ee400c856d191e0efc25f83d1192950a6a0d803727de0d6c1ae943318fe31b4647839504d606e43e4880b06e20f442309429192950ce01b942b27de0d6c1ae805103e6158c13881b90f8a1f0c43887990c7e174c2e88615072a1b0c38a8e1b1c0a11d434b54319b660e54a09542f879200dca1581a910ba1efc40887cb285e07d443d542fa7de0d6c1ae81eb03da4ee402280190ada31fc64283bd072a0f54434542ba7de0d6c1ae859d0b4607cc0288c7ea843503c9f7835b06ba318467e8d251a3e0e549dc80510b4607d40f9863f0ade174c43394210792340aa10c1a9283633c42fc942b10b5503e0d493ef06b20d6c1ae940f03ea08540f581ed19fa349468f8045003215b42b7859d0742097c67885f90792340c1de83d510d22044a15885ca81f4fbca07942119fa3854a16d42d079237eaa16c3a1006e4fbca0d8d6904d606e43e487c30f4a1e6431f835b06ba174c2ce81f3008a01aaa10d4211a3e0f2468185a30352506c67885f928161ef432b942b8cbe343c1ad835d07a2345423c9429897e01f422e83bf003615b40f9540b80620e6c024940a912700c44495427805e50961cd941180925042a11d4111131224e1cd804911255086017839b0092507e449887aa83b00bc1cd80490f4201aaa0dc35906ba32baa0cc1b9282f1f0ca0ac799282718fc2e9540f86b20d7470d8d251d0200dc1d0940f1b0a0f2471c8caf80fa32baa08c80d0f4e01aaa07c04904d6503644981b8a8171e9403554098b461e5c42d88690bf617e41ea83bd1c65501e99a85d2a80b17e442d54038f660372a00c21f24294ffe2b683bca7fb15bc16853398b0e4ce443d4893912601aa9fdc2571ac14fe612c8d60a7ef02dc9e653f5906a1f229f9c00d0f914fc692a917b17fe101451453ef86b60d749f6c5bd00ba07ca9f5c03327994fa61ad835d07720eec9f3c56d003207ca9f2c019011d4f8e38a8524a7c30f848d053df8b460de29eec4bf23e14f6e24993d980a60e3a9ebc63f0c291a0e3e388770d054f063328696a6230d641ad8d51819e19c41684d3b90e21852697c35906ba4f42676c2fd05b3036c94d868485af354469d82d919da0b5c116822f1a5e06140bb93109abb058439e4b65853e2d926abc18502ee048a6a5c66705953516540833b176534ee6ab82d919da010c1e883c91a9634ec0ae8d3580fa023a657c60504bd319e9e081ba85b334d416b8d510462319c01781f50b2606ec3e487b30de6046465782d901b6119c23084711a8a357433293d58b2a1a729e9c15d22dd29d653a833d15014f4603d8256a79b036c8d6887a9aa335443b7875d06ba355c326863f16ca0a7c50653cb8736168c024837ea79300cc9e14d3585ae07d40c2876f031205dc2c9803703761f243e187b30f324f24657812305b201b406d846108e211b42338d5d1a96) (ReplayFast.packedGroup 6 0x4a8473041d3806e05bc0dd87c90f66074c0a180de856b006404841d386b20d6c72b82c882df07dc03940ad86b20d6c66f82cb2622334c9dc8cbd254233a432c8465056e1bcc2ba8e15196a159c2b78cbd189600dc03981a503ee0a0413181b90f821f143eb9199105a1f744458cc923e2179c2f684b70c7208c4222843f056a316c00380bb032e02b40b781d2a7734ee41af8cc0a7734c441ac835b1a9601cc0fc8cd3006e33a4232865903761f043e387d7233221dc342807303f20d749dc8d2f012632d40b0828104c6121c58253b980e6098413c8cb519c60a042fc824505fa00140e953a7873e175a950c35906b6352a945c469017248c28dec4690cb246f2120c35906b64d820e8c1d10482216a91cc1f7037538561ac835d284106a61ac835b26c206a26e0c6c90d0906a6988835906b606a46698dc108ca38526e0c03700e607f46e08c5b008e0e84a114dc186b20d6c6e08e159a9633a26e0d31119a61964647c03700e607f443d87c710ee1a143648121197906a601b807303fa4c441ac835b10f61f243e387b3101621dc70a8471113206a4647812101b6370405986c905a2195c3424e15806e01cc0fe887b0f921ecc70a923906b20d6c1ae807b04be15d41655239a6220d641ad8d731b0a02e4233866701ba0b44907c1431caf004c00f808e9c2b00dc03981fd10f601cc2d2835906b60b2c32b866700e606943e0885b0bf23a02708c3e10859382e1d185a30092174c034841106f936362d183991ad319142e94c6190ce174a304c5a30ba50b5e3329252835302e406d41778ca2179a039c2d706b60d740399249044608a40d4860902ee35a401b803118c135a61ad835d0b6607cc00d800f2492088c6c68d251ad231fa6fdc58b1a3d371668a83d11a3d36362c9835b06ba49240fa81bb0f921e941ad835d0b6607cc00c8045001e49240fa93ef1b1a023c035815b072e0d7c6eb4d8d86b60d742d981f30036003c9248229194a35a41af8c789ad3120c0ad80ec99371b9c2f34c95872e474a304c35b06ba492411382290c12355a636d1d30c17483c1b8460983520d6c1ae85b303e60064022800f249207d4114822327de1824305846b1a2a32549d38e0a8c17163c305803118da0dc440687cb0122023c130815b037231fe1af8cfa98db0e5c70583d11c29182e64a83d1193d18261ad835d0b6607cc00d800f02ba120407645d780620dc4907806883530d6c1ae85b303e60064007808f06b60d74924822702ee05746e283d11b9905de1ad835d2492089c1148d5680e70b5c9f7835b06ba18249dc940b1936175c1308177251607d410f8c731b6650dc63f85a3009236240d48d8d0f2e0dfc24480730be615b42ba885b03e6196c32f801b1ba6370415dc47524a501ce9f78db318e601243cb837f091206a4018835b06ba35a46e982bb00e600643ca81f3017a15bc6e0860b016e32f215dcdb30f2e0df41ea87d703520d641ae825f18da0ef46b1885b1b7201d491c82bb0f2935a69f78db318e601243cb837f035200c432d8d69197a216c6368489035231cc9f78db3009200c41ad835d00e6006400f81f30ade1e5405e8dc108ee494a6c6c8671c2135a632d81a9016e11c41b888050f2e216c3ca807318db0d641ae825f1b66358c1be85fb07aa0ef46dc47db902a1ef20c2c5fb0fb648e20bbc1ad06b60d7495093ef2772326c63f85d7286e05dc638827b04ee31b46fd8c7882ef175ca1b93ef2772326c63f81771b1a09ec13b8d691bf6375a0bbc5d7286e05dc13d835f1b1505de018940b27de4ee464d8c7f03ea175c0e08e5704f609dc0bb8184914b1a743619240830b22943648df71bf636120bbc03127de31fc0fa941706e211840bb86c3114905de17c81850eca1d740bb835b06ba1a7434d81230ade1d0c0f9815d27c9505e0189410a81f00c4452528b835a0d6c1ae92a09caf0d6c1ae800f037e07aa2ebcc9b28164fbc9dc8c7f0bae395c10f928b006207d41ad835d00d601140f985632459395e1ad835d03d6003c72b528ba5164fe62cc922ca65f274c14f8afca5174ee43ae876b0dea4fe40a44e5786b60d7494581ec98ff0e541d08c7e8baf1e9c43693b90bae00ac01880352856316c8cd8c73039a4fe410c92408baf1e9c436880d06e24cbc23093b927de06140bb835b06ba158c2cc81ed03e607d410f81c30036384409185d701d938466e68db30b4650c22ebc18502ee048c0ae85d71d0211ac73545d787a218fc73886c90bad326ea0593b927de0d6c1ae8e11193600c41cb940f282e1e9c997880d0ac616641b881ed1cfa11ac2388465043e070c7338cdf1cae50748ca5417a7de38449dc8c9b072e0124018835b06ba505c2b1942703d9505e9f78e112772326c1cb80490062505ca13c1f500d54cbe9dc9417043e4cbc8cb541d830a05dc0ae8122a65f06140bb932ea82f0d6c1ae81eb001e025aa07d40f1af64fbc70893b919360e5c13d8def286e37ec6d2540fa83638b41e48e76a7cf0d641ad835d04b24f9c12b540b8b0a162c73b53b984424ee2304c6090b0a164c68d46098c120b5a54cc29f153150262a2842ea7fb12fc22b53a7872e4e9a9fdc4712081307601b8c1d0375386e0248e1aa7f332943648c72a7d31bd49e7c6c9029138ce01982112749386e10a93a49bf70d641878ba8990b15d434c46798cca)))) (q (q (ReplayFast.packedGroup 6 0x164c01b80b708da11c40dd87c90f6607540a180d483ab01cc0fe8593006e06ec3e288710f8246643eb87cb06b20d3c03985a5034a09846848e810bf20a043df824305720752684c35919e60d4c73587150bf24f5a678cd15196a11b42388d7719e6361215fcd15006e01cc6878d61196a342415f835d05b72d7c14b8b18857f34546b080b70b2600dc19b807304c206f46bf87c10f921f1c3ef882d0f6621dc06e83c907a20f3c6b68d77057e33c46c242bf8cb60af415f86870d0a0b5416d92f50e361b4444487f29a2b09e46974d0f80e60d741408b5e9a1307f49fb4c8f816e48c262dc593006e01cc0fe931b0b2622646478c5a8ba302f42e84d038b2633f601b81bc99eb0f446cf4cf386b2058439d835299e3058439d85230a4a12dc25f8cf1017217442a28d9499e3151471f45d18cbe11120e8c1a9015a17446c580370b2622043e08df119e20f246ee941b03a23592678ccc108e237dc2338de70cca11b46f48df1006e164c44087c10f2e01cc1e48ddd079e0db425f8de12402115c1f0848923ba375a0e8c073034a0d641ad835d17362eac5af82b903a117460d480ad0ba1327e16a830098ff002c15f4c718546075a440d23900e517461ac85d1110232e45d5830f18fd22062c9803706b22eac19c833b037a1f243d980de8ba3164c01b807306b6220465c846708e211b46cd8dad0cca17446c48c9f0dd609a4185869d037a04840fa85950f9231c46d287a5008e0e8403545d1997211c46d6846d1b3e164c01b807303f206ec3e287c310e21e6467882690ba21c5431ecda90bf218541e78cf28ba301cc34d86c30dce36946d485a50ba218f4679c639280e3652678cd61283636a41e48d909103164c01b807306b20d6c4408c7f016e119c238846d193e0b540fc8b9703760cec655c7c90f66035264fccab07923a046e68e5b1afe19943758c9f1c2932ae655941b1c2a38e46dc85650aea33b6375869c995736146b98d631aee35b433293dd0dd6327e2b2869c98ff32d450ad41b19920f246714881861e0d641b68ba888df200444741a9815a33cc0d48cfb00e60d641ae846f19e21f8e187828116b111bea0d8d030792347a0d4c0ad19e606a467a846f1a1e197c3f183591a3e0464655888119fa0d4a440cd1f0b161c546768d25142a1a1a237c76506b21d742378cab007e056c062835301da11f423d873c88df1f8c64f888119da349432d8c7f08dd33b61ac8cec99fb05841e88d14993f0d643d98c9f1a4a33b6676835302c23712676c73b1b89327e1ac882b18fe050c1a7446f8b1e0d64343871506aa058468a846f1a3d31fe32d858f006a01cc0d282791a3e33c42fc8a1508de345463f87bf0b560f3c1e48cfd1a12340c1f0807d097e0eea63fc0b718f31ed406d4a15806a02dc9a988808fc72854687846106b21f8c68a816106a61cec6928471195603148b74a1588ce046465541a986b206a450a8c7f18f2343c2338cab02b60d4a63ccc7f142a0d643f1835302c2345250acc7f19e62854687807305aa0d641ad835d0fc634540b0834f04f22d5c1408cf08fc711b4655803f0fc5285623284631a4a1cec68a48758aca15d434b47e382b646520d4cdfb03511f7605b8035277d06a667981a9195601cc16a87e3017a1f7468747e3995601cc16a88751a1e197c15e87e30fbe20d443e8445142a3494241835b1735285625b86870e2a13b468a815d0902148a43ac07305aa1f761ad835d08ee2dac14f8a14835306a467942418b624f6a0d4c07305aa07fc0d48d0f006a02dc1ad80db0f5646643ef82bd0aba196c0ea8d25053e11d450a41a9806a02dc03982d50cbe4efa056c0ad035209049888d0f06b20d6c1ae82c926c20b2c059801f195615bc32b85750ace199c12f8d2519e21f7463c835306a2058443a8d150e3e347a63ccd251a1e32ac3b283590eba1c5443a8d5d069d21d623382611a3e17e463c8073034a21d444087bd0c2a1a042d286390d86179c68d4c7988ce20d422284b7079247c468147dd86b215d41ae825f19e2343c655846700e633ec140835906ba2d7c5ac8487067a0cec5b4851914dd09060d4931100e606941ac835b06ba090495087dd05920b2c95f801f0cae15d42b3825f18f233a47308d85246e119c2fc8df706be374c115822d194a4a2473e4c7986b20d6c1658567246e090495087dd06b60d6416585670aea0d74164801f04be31e49dc8657016606a498887650eba1cfc6768d73193e3592676c073050211c401a835b06ba33b45ab53b980e61d943ae835d196a48dc39f93b9198131e61ac835b05920b2c2b3857506ba007c12f92bf0fba4a8412080730eca1dbc3ae8c79197a32d491b822d0e7e330466f864d0e420a0431f8b9498f30d641ad82c90596159c2ba835d003e097c32b80b3257e1f7495081a9262201cc3b2875d06ba48dc39f8c791bce35cc9dcc2810e422da263cc47100e606943b2875d0e7e327c6d88d65045608b42fc8c791bde4a2644c85a52511327e238803506b21c848de8bb311020ceca0147dda5423a041208ce308e21f7464f8dcc9cef09dc6974c9f86b20d6c1658567246e0d7c6f847dd80e60d641ad82cb257e15d40fa822b045a385464f8e771afe011c44c85a5050220140e9d19903ad06a62c7835906b6162c6a58e80815b164c0d48241015a4c440e9846708e2) (ReplayFast.packedGroup 6 0x83c6b443c58a6614dc5a783c51bee33425bac5330a6e0ee25a7d2011999175e04b8ce7012e14dc2999201079233321e5c15d0a6214cc240851c812f025c0ae85310a6614742408096839b069c2c09404812f1d8c3ad80970e7a37743a14097879637843b6876303161d6c29881810a66175c04b8b8d039a09dc326919f0666310c62285991c7250045a78e6f1ab637d46c18dab05020c3c5ba84e316ed2d3e0c087630666062c3b6919f169e368c6f68d791a9e18fc187828116f12d3e0c5876d233e14c429987251a662d3c6b341cd808607346234b4f850218fc5c584e3171d025e3b4875b169e323437a8599022e025a5a7c043039a2d3c6234c8d84f6310c9578c44988f310c622ce85188e39d204bcc45008608ec62192b9012e3a1473a827b188f1c946fc4c45988a4abc3b6875b2572193411081f50a6e14d494a8de10a621b0c2148403191a380c2c2940e988b310c7428e750e4a2e346fc4c4398861c7c3918b8d1be9310e73787211bda2e3613d8b4f82b60d5a5a5c2cd0669175e1e58de10eda1d6c32685d7169e2d2c737863f17d92d3e3b6818b0a66310c13b919f1b3d2d2e13085350a662d2c31f91cf04f609dc6ae8df51b0638dc5c681a706d648446878dab0cae0c3c2c28184969714c45a745d78eda1d6c32680431bc21da40e685d70dea2d2c31f8e851ba21b241558b5496972d2c298853318862d3e2708c44969739bc73a8dc90c7e1b2462345d7808607343b6818b23364cec0e282930afe15942b381f50456343c5a58e6f1cea353c64c8e550c7e011c1d0846516a62e5414c85d69697062c3b682930a6214cc29b83b916962e342708b4e971b38dc25c8e5e96972d2c621829b17190f2e66e8ce70a6614dc90083cb199948ae23a8d08a43711e468451cf8a6a14dc2d285a31c31228e02388a2a393045c6444e818b4a011c10481d69cfb161c8e44e7b8b0e06e270cce19252a356a6cac15f0a6214cc2428d949ce30e841ca839d1c0636e46464e6b88f633d2733c5a50b46398667792951a0132ce29a85370b4a168c6599295198d396e2c283a1042a175270fc5350a6e357c94a8e1e9a1f14d42998d0e9ca314c429b85d30c7210ba6e2c75b0ed2371271fc117192538e63338e3181860b3a70ac03d232d0df602585ab06f937ee32c8d6d236d37de3b6875b1bd314c429b864d0851379e93d86d09b0b050c6c24de19aba38c41e48e7a9bbb09ec9fc4dd788ee33d26e9c053243537360b0873e9b8b046437a92849b7314d429b8cf09b5315bc1664da58aea117a6cfc2a11719366e29885330a35365639d851e9b23199c1674d858e2a14826bfc8890da135de29a853319e535ce06d8d6da5361a1a6aec5330a6e4802692c34d0e8505960b285429a370a040eb4d0f818a117a67ac5350a6633d2684c66524b933d6062845899e70dac9084c718ba631c40344cf180a60e2a671c711027e0cca66fc1ad035608d266cc05d25cd14fe29484f50cfe14fc93d86cc99a71e248e74cc386060bd215dc0c90575330610d9412997b012c0eb4cb98ece192a65ac70509a532962b681ee98b718141df4b9f823e043c0c64b978a3604d42924a738a36149450ac13509b52206003806a8fc7168c1cd804906f91c6e17181f08d0b1c1c39f463d8b4a4db22f8c2e30599169e63c88368a2702140438332857f1afc9c542b980320ef2127c24f02760cb20d4c1f7037105be0d480ad02de0ae42c98037057e22043e487b31b1632e423080db01be32e405c8d9b028a330a15fc46100e60d641ae82bf198228543f18cb4857f164c01b80b72462220215cc16f035202b42d382bf066e00dc23083591a2a1a143e487b3057205841a7835304c21c54289850d0c7a01cc2f882d5191e32f22f8c07306b20d6c1ae8b9714e62d5c5d08b9f050217c231ec5930d0a1f14438863d1ac10ae63b283590eba0ae439e83530286334c06e42bf857e33cc15c42bf8d0a0afc6d483d108fe367a342c593006e220215fc0b7006e0afa2d3c1a902de02b468a82f90b2600dc2308073034a329466c8cb9189632d46718ce904d617e432d81bd18b61f043e3885b10ee16a42d386870d0a1c5c38d8861110a1b4266ccca51a2a118466c8593006e337c6788c8f037933c668a82631afd337e2c98037191e09c40de4cd9806e01cc0d28d611b5236b4135887f2516366c1e88cc388e6367a652ccf30b2600dc66187c90f660ae46528cd3816e33d46d442b985723362661c35906b606f40dd826103ea0d44348830a994b118406d42bf88c248c20e8c01f012105be0e881a9015a05ba0eac6eb245505be15f816f197211b42388d9f19e636b20b7c2bf19e207540b7846d08d6118c66f8ce90f2a334a0b7c2bf19e20754661846708e205bc7388e671ca21e562ca86650dce1a720b7c47108ce02dc6788593006e01cc0d2876f031205840b781bb0f8233cc7308d0902423294023879500ea38e425f93dd240214742ba854508ae124c1fc4d0980e60d6c1ae8dd319930b541408b56998701cc66c8cf319d207dc2328cd30b2600dc03981bb1a121f042ad859d0b56203c661849307120e3c1ea801b08b212dc25f8cc900ea0eca0eac07303fa16940ea82b919b234246798ce89a13164c01b8073034a196c23281bb19a61f0442d85f30bf64f7466442b987a2338a0eac07303fa)) (q (ReplayFast.packedGroup 6 0xf14691803703761f243d281170bed249e0048301072a161460e85c10bae0eac01a8371101a1e9c02085990b42072c0fa85f7a3a6328a21dc599043e072a004c5c1001204641e280b90b8204641e2803506020e542c283ab24e500260048219183a086c1078c770b4233e2004c301072a161416e85c10012175c1d5843a86ff0144110807080130c041ca858505ba1704004837f078a10ee01a8371282a201a1bfc3950b0a311c21d803106fd10ee1ca858506e220343d3811723a63192004c3010b820eac1e28009006200dc1bfc11718c900262318461072a161416e85330bee2dd43cb843b10b600241bf8437124d10ee29a8533087210ec5eb4b758a6214cc3e081bb199a34622fbc5850be617dc5ba8d070376224c8e44c1d85ba061c3b485c11932175c1e28cef1bae068c2c38d49196633ac08c8d3105ea084c8c08d2d0cbe30740dd8d5b0f82311442d4ceb88ca357a659c5c119320f142eb8cef0b0e0c0408c8d3104260e5460e91d099330c041d58c990b0a0e5493a4c998a6a14cc05c80b71a9233cc6964c1d806a00dc2eb8cee9587068c43f921f11150eae1d58c9906022b0c2308d090066161c23383951c36324a561c4610756342464c8587060214c429a84670242370c1098ac2875732642c381a308c2034c18082dd0a6214d4299853708e233ac6af836b2422116492e8daf0166007c00d856f0cae15d41e08e3d07560af416981f103ea2b0e5618c1c87571f841d585609933326465984711a5132ce23080d30a6a14cc659847119d6357c10f845925524972659c46101a6061c29a87690a6611c46758d5f06d6484492e926705e615bc6874c9988ce11846848d1319323522641c599190532662cc85a11966320e10f8c6b8082072a363c59919d9167e40a87c8876300b48e943018b0a0c0423083b0860317042cf86c70bae0c041d8c3b118d62264403879907420b746608c9895871b0c25a46c78a6a14dc730459f99ea2b0c70f859f19060ec4635802f042a161c2e08dc5078a1b1c23493c299eb0ec4635802f0b0e155c23083b118d61f244058898993314d429b8e1895870ec463582150b8232641e28ac30366120c08c823d157d32662cf8c8308ce0ec463582150d8e00bc9e6459f8b3e48ac70f459f8a6a14cc1b592110b3e326423883b118d6085401793f6993317046eb83c4991b0d2c3a04c458be617dc5ba8d3e97bf030c0764ac38b820f1429885350a6614dc2308cf519062b0c94a8463199a383a561c5c1078a118467a8c830a6214cc2318ccd1a9d1b1e05c80b7188a320c338859e8b8746b467344b9842a161c9f580071c650ec66dc83b11c0617046fb447d8a6214dc21543b19b7212e46ed86450eb60ff42e0876d0ca634e456186c70ada0b742d08d010b0e083c1378b751bfe0ec42e183c48763068c29a85330a6e11f46418bc917b62f7c0db83b1087a4e5225ccdb90c8a1d6c1fe85c10eda194c56186c70ada14cc64683c508fa36545ba8c831c1e37fc25c8bde991b36e45618d390b4234043ad83fd0b821db432985c38066191416e85310a6e2f245f284070b85319e65581bc988b14d429980b30172117c6414c4382b64baa561ce1f0eb61da42e0812127d23232363cdd30a6214cc29b92011bfe0f0c2158e028b8f00e403d808e8b87161c1078b4f266a06ea2d0c2212779167e29a85371931155e10a81ba85bb168c2d285c705ba1184180c47108ce387c6848c8285bb171c2d185a50aae14d429b859f05ba4a548208d2d1aee4ab464142dd8b8e00d42ab83010b46169416e8e1f0dd6167c1b8880d0f9620143ef855d0b3a34e42d090411b1e199c1668149003617140f881bb043e310a2d0c2d305c6363c05b82bc8b3f168c2d2859f06010b762d185a506020b742cfc3a1024231aa16ec5c7006a170c62185a30b4a0c042d0859f0aae15742ce85350a6e4a7c36385c505ba0e2469c42dd806a0dc440488770d0e0be429a85270a6e4a5410f8ac310c61fa48208d8f05ba0b8c55b4ac3843e14cc37d8ac28b87155c2ae85c28b8f0c042e08c448b87170c94f83710b8a4c6a2e1c5570aba170c2e38c669a5734ac0dd47ad8f461eb2673c03301b533360ae851c9933363c94a8d2c860332646598300990714d429b8d49252a3822180cccd0b4a168c6468c9918d6087464185570ec61d6c2e085d7078a310c0619181090600fc01782d301da06ec0ad815d0f8e1fb418086c30e861a6a666c5a50b4632343ad87690b824fa470f4cb381a6499a64ccc831aee168c6dc8e09022e32cc23380350172155c298853701b61ec44048371085639c2641c5a50b4616740c3876905e632646598ccd1a72339c019802d1886320c687c22124bd33362ce8ccc99cf326465981870ed20bcc2d185a50b3a1d6c2e092671b7234e46c7925f03ea088462193f708c24a1437a8d0908ce382264cc1870ed20bcc2d285a3191a155c2ce85c101a6025c6218213022e31ac01781bb0f921e946668d3919ce0e8c64c4ce780d6011466ec23d03e1333629a8537071131ae29a853719064a546354c999bee380a646c5350a6e36dc94a8d308f4346643d04c47806e4742622c1190789310e29a85371ccd2f160d382650502222a5c6c15b22dd2e2e02393a488fb11f467a43c5878a339a5bbc2e305950eae2998537075a0eac5e24b4f8b0e) (q (ReplayFast.packedGroup 6 0x1d6439f8fa315472c84550c2b313a52a7e199817d05191f6637985ee8a27440c2cb8fe2818315942e080c10a2618fc728827304ce1f642cc8fcd1f7201ec10c825b050e08d488a47d98a2639443b087590e7e1f6254ec2a914191f6631f82a90c2629423e7c9e1053e2c2a289c0c10a2616643e745138a2603043ac87610e7e3e8c3ec4a53a79e41e23ecc5c10ece1d6437a8e3c8a27030428987cf9fc61c6e1af8fd68a271d642e085650ac61d843b385990e7e1bd438d81f51c7a2c848b686451caa144c5298d95165e0a841af902b218642e4025839503ae1f4c3e788150fb20df45e283d520aa18dc12a8db894a71d643b0873f22da0a843b08b2515fa0d14143937b14d91c6e2e087670eb2166437a87610e7e1c6c54e8a53165a2a8455185c9153d39561af90ca9c7b441c9e790ae965b080c10c902a94a716642e087670eb21bd438d87610e7e15a45968333027604dc529821904363bc401e934c953b399c1588aa5067a2a7238dd107215e1b2410c8aa2818317042b2871b0182394413982671c7a39547dc4e3d81821c6c7288761043e070c8bb826704e615941e78e3d23360f2465990569e0b0f241e78fdd1f923f7a728c63f1641030638d85c10aca394406085991fc609947e18e5580f6096c1438c619b7208da060ce510e3617043b087590e7e166c0608761038645da060c22b043e07d417c85651f5e38f406082651e120ab414d8cb3203a1e8476b40c183ea15942bf80c11e0232cc72a85a520ba0a046308f049f5f08ac0fa82f90aca191478480c11e0232cc057905d05021e8271eccb31c79394638d85c11f5e46bc728823700724712728c5670aca158c3b08e5105c60b3400d813703e60a1c19951af9f5e1d843ac8b210c8a40148d794070e8546be8b68fe29f5f1d842cc81c31f5e45dc8d751c58ec245de8ac9176a35f1d843ac873f22d9466e2b2856307c6491431b92190779462e06382cca2ef0ccc9bd813b012945b6592833d16253ebe0e181f505f203047d790f50c8a2c827d7cfaf20ba456603d80909f5f0a0478287cf0fb2222c048807d21d91c6e917871b0c7e44541018b2104e6099c7d78b2d1f7144562b28aa104e6099c7dc83c9079e32cc7ee85131fbd1c6e91791151fc61d843ac820304363edc5968fc304ca1c6a88ad22f1fc615942bf8a9b04ca3f0c596807b1f6e096c2d2827f1b723acc1d08e8118c31e848cc82ad18c11e8601883a1008e3a043d08068a08336e475945138ec20f8c28983bc9f930f8c8fb4fa385563c22529caa5067a2a740998a529cab0e841ca8e551e0139f6029838c8e3739f438d868f0e7d3c261a18bec9e0b3a040eb8f01009639568728b2f87ce4712596c5650ac639520e2c04303891c6e2b285631d660144978871b050e39447e48fc3061e2cb42e58b2e9cfb15942b18eb300a21c6c72882b11ccd0af605b82bc94a72a941a28a529ceb0a1c9ba4e6796a60cf45964c71808e2014406880723321e9c3cc8c709cc30a8c2e94e55850e07bc00c825a9ca31d841978331050e020c12d4e3f825e034271ece3d04e609948374e3da1ea099c82c4e33835a47a26fdc4691bf50aee91582ba9c3f4ecc9654e1ba47a4ea270cc76126f1383e2bc91de9b83160c6e0453f8eea14fa660c5811981382e27193888e9b102c3a64e03843a4faa5d2c059174937fe0ca93989a1f032c68745578b0e155a6fcc03303752dd62c28b7499a70d646694df5814a45da6f6c09f268113ae0969316897713ac25d4da38452368a0f0c0ff03c1330e0178e7c8c7b082431e433f81ee330a18bc33f062d11de23b925691070d244414ddb833e4df26ebc1952659222e0d3888a90ff068c43f4dd38f0a45b26afc03d1abd025e06980969aab14cc8c54c1d983a35526e8c3511b930d5c09983349b8b4e3410582191d6136e601c80909b5f12fc1df4dab817e03b26d1c5950dce4a0a6cfc5ad0b5e1dc264fc1f9193d365611985970475363e2858bd29b1b01ec6c1c077233d35e62a0885307bd35a63c1860d25464d8a6b3c01f002605640474d5f845e48326adc13509ad353e3b387610ce64a02229c05b071503f600d80fd08a5107e210841f080e28da6a4c5b5071934fe02b818c9a73104c20b8415149907860f082f49a67085c9c64d2988d611c47d14d199a320e7c6944d31872a0e747f34d2d9a5a0e541c991589a5b44a41ce911883af16940eb4d2987420e5c88a4d199a323c641ca8f049a330e741c98f089a2708bc9694d0f830205fc684d33d059d341e1e883c921d1340619d8a7a99eb18140438511077d33be316857c99db15540b8817509b21d8440e4ceb8cce1a5a666c085098e0efa659c07b04b932663ac87610e793116299932297af1dfc9c342bd8cb60af25bac3952565249e33385f09127199c34c45f7806646bc0dd43ab81724f22004c301245600242fb83ab006a224c1ca858506e2201c3cc82dd0a6214dc10c85d31b1a18e42148e4291270c0400485f7006a0eac9158dc3112604846494893872a16141b888070f3220343d388050f2e0b7410d8e0b1ca2390a2fbc5850b82175c1e28dd70232344c6e18037042606ec4498e3e80130c042e08009124e2dd41e281191a46374410985f696eb249c0048b75041e348a5bac301072a161401a83ab06e220343e581bb1a4517de1ca85850b82) (ReplayFast.packedGroup 6 0x2a644dd829713792a6615782a915314b4e08182f6a597136c2398524a57f03c42474b4b96964c72957c1db046938f671e89e0a3f347e495d4815902a32f2954d32107bd4a8e6989002a54313f41a28b0aa53f0bf459d471d8ffe1c72945d28b0436083c755529b89b2134c09c9252a517400c1068f18a5131e1496f8dd2a4fb0dd43548490a4f721e444352738f06150a3e7c7ff0e3a1f3a060c56b0181399e733818ca3a3474478d4325864a0632396c4ff0e5948c6065818ca43f16ac1c052118502222a906c13f026e11728e7c867233232f28cdc10305e9464e0908234a24f00dc0dd41d383a61f0269dca0d08162f2251bc4210efe464a42bcf2b072e449a3eac34b0e850e4669d87c481832a8c3ff8635085a15a406091771546473c1c887ff04de09c4131806d233618d488a8a370fa90e46131827104de06cc3ff8635085a1ffc31a9115146e0e423eac0390ede1db487a906f00f60a2442b87d4a3df41dc1d08ed68723158c78d90f520de0a1c11b839123a30e5c88b519b807201e493e936ea32706642a180b1a32602c265ec5ab197942e61668330a0c3058464c504b9dd20e5c8594ed1a0c20e5c7684e75819647425aac193068a1dea3fdc8450ff52d0601981b893ab4a54905828c87470e34052828c873341e402e86351a9103060608aa3074627548bb904b007215a43b7876d0ffe0e641148e6716822d5490843998ffe18d421687ff046a0a1c85c80510c6a15942b18e75222a0e341cc921ea09708843ff8039241a00e48ac828c9fa308640ff8fb493ab0e8c55180c10aca158c8bb8d9513aa165c7e8904b23de2dfc9ba919aa3df165c2b2863524613f462cb85651cea47bc2b28635079e0f0c7e849d5847a16640208d950ace27543ffc2ab0ffd495e02c81f0a49f493c77782031d71493e10d8201205145de8bb8aa2a337466c1cb921ea473085c0ff8e9ea46310a48fb854514d548ae80983a11d65487e7dd82671fdd44561559114a43301f40485177855645da1d1c121074548460c6920d814202428f7c56526ea466c82b839f16ff0aac5bf51e99d660e7c8024b7f852e2dfa8efc13f066929ae5358ffb078e403a85cd1e9202541e602e81ee9f833a7c1018eb0883f016483c43a3883e2a8c1d180c0872318d48ef839087470aac1d190b90ffd39468cd8e5104ce3f041cd8fbaa3d3099c7e04b4b81422d2a3e6c5a51d021f342e9519b9d66099c7504e759cea415e80282671f790e8e15587ff0c6a45dc88a83a30b2a089c8f4905723363c1451bc2a907fe28da8f4c635080647a4782cf051d550e8e31a823703ba0a1c6a48e5104ce3f047de83a31d4147a68cd91dfa496003c5a05057833e152482b4e6782fa399c1464f2d9e1a0e5479651dd80b6126c1c751d1863a0b3a20fc41f239e0304551859722ee1ffc10f8635222a47142cc85630ec21d641c8819f06ae152439e5115855228aa20fc0c11546473c20f47ff85520a5c4fb441f866e107a1c8d1150721107e17c82a9145629340cd829713ee1ffc31a841ea2ef0aa415289ca872318d43b7876d0722482c00c9176a22b18d43b7876d0936352400c80a52229473e1558aa2a39334a47d451c5885a346218dc31b05ed46be2598428a3371dbc3b6863524960064052917780b6445698e91c1051920563e9881523b942e631a842ca0f30b9c0f8505799320d5a825c3e700ba0e327f3c07902a202527e8d1f71ff53ebe25183889ca3404c7288eb29f470f247f24f099d6a0e5c7f84f05872e3f9a40dc81b0a853b2605793a69ccf0c84041931c9ca30e6c7f74de78f02065c6bfc3651afe1ff25e2c19b15492d560c1918d169701ec1464b4182ea055c8d2828c965b0dd42484b2b83361ffa585d28d23de374a3ffc7850ffe374a54ed24f00d127563b0875903b60a1c4ea873d02c202341a7801f00f22d2a4eac2870ec21db43ac876706a20d5c099815723c2462c19a471d85420acc4e8451382c2024a1ecc21b1d91030606081c385562a72060c0c10a260f645908759038615943b0871d13aa165439f860d05420d7c5878635079247dc7e84aa59bce150a4eac71d03860d7c7ea471d8eb2070c3b087671fc23f342ca873f0c1a2a942f182a116aa2c3c17e8b2b0c87076c19f43d98eb21d842cc8b2c8387070c2ca85991fc209cc1ec8b2087c70f8c8d043d9838616542cc85650c86400c7e483c91ff1070e17c87610eb21cfc0e18b0b04e6399c1ec8b530e3a1c943909011202a08c42f18eb516a22cdc1cf90070da61514446931f169919064ea854287b31d843ac873f03862c2c1ec87210c812cee35586d094d70f241e88ff693ab21443558d7e8c8309cc3b087590e7e2f121ecc6410c86399c13982f90c2e405411885e31d6a27545aa8b3b05420e5c58786d30c6a22345a087f707920f624eace67202a089c321900704e61d84392901105420acc4ea8e5114d5399e1398b2104e618345524b0b83862c2a72ac0532495394631a9408954b0ac45524e3d881e2cfa585c5651e09070e2cb922f038638f413982671616416a71ec7610eb22cb639f8b2c978b0acc4f24b2fa4f6150a596cb21056618344f24b0b8aca47146594a9fa096080479645138182144c2ca85992025144e0608b0b0a2529ae2b2937493ab27549bd8a9f14d60d1458749d593ca0cf44ea4b0b8ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x49bc33a89f90d9e287644688411402281c5018dc513f927e651689f9143a28e49a98a46a85b05243c08a17111a2104a15846f032626c44db89b31b8a26baa15ca11068a26b2a11c1490ec21d645b8926f0e8619d426e86cf111a21549468a0a96e350a450892a113591ff60cb8781053e1ff2581c29f01362dc45c08b8316062e1a237c781281211bc50b5171853e242a5b7c29f16dd27a615089e897270e1402f4b8f94a22d961598b6494a3279c1508a0c93f727ec1508a50949b29341598b8e949b508c5264b91853e2e425c7c29f171d293e5279171053e2e4a527d171149d285e3688b3b0d52285aa14ca0b284f0a7c5b15423854227d2a0ec0150042023aa01c7671a020bcca019280a7cb003c9f254179cae0b3a98bd3170802104c4aa4b7d8ec21d9c5be5415872a1822918c76f0eda031c9184d258ec21d6428b8d24a81f08ac11082f4a8170bcc11282f69037020c9e643a590360e92a04c78106c950163069168a807009c1674b6b96d6136aa00c60d25794fde33382cc9aff1e046bf4b6b89b2113429247fd86ca1ff4444929f0d9e2dac33f8b72a7d71d8413c833127994fa62d18cc0a7af01649bc53cd8bfe097a9e1c59512014efe2da83889c1f3e141e48f9698031d843ac868d0e7d1c669df871908023002680c1e11c1d300e6808bac911f07042cd47198f0a066c29487610eb2185c35486d1111a2214447885510c22004946836509ba0cdc38c874318054efe2008bfca7734e9c1508bed068a29f298bc97307fe25826e9cb0b1ba613743fe8c9911124c5a5cec6a91739439e87a83c921cd4ea686590bd879242f291ac0f5021e48d29d3ca6f274b0d145b4539994fa0cec5d753678ede1d843b6875926cd4de63b787610eda1d649bc53958bfa0ef2890c39722414d9e11e823706064de291ad367167d2cb63339234904f066c429416586ea0f7c4138825107a21340b28b2ca71b1dbc3b691c180f201dc0c64e678ede1db414382891ccd09663b7876d04b24d8c8e05387801e0044055506781960c741644e5180ae0e324f1ce5104c609c483b906707363b5a29fc53f13c6070a9bcd25b03e54d9e2d685b70475278e31589e30a7d4d46138905ca69b0b3c17b531d82fa0cd298bc6750d9d4b5e14b82a913f147e627d92d69bff13f48fc8dfe84b317fc12c471d8c721c72954c019014a4c728fdc0412349413e827827304ca4152827d04f04ce42ba82bc2671f71112e287844a9c7b06bc0d681b126cd040e3b381e12376040c6a48b0709413856760820d1f61214e203837510a6150a6f6c5ad0bd5214e429930e813f027c20392a89b8b1aac5864d798b824a7a29fc53f265d33be279928c96a30ffc6f64b4d846a385411d46378ade15d431b47538a5e13ac37f875291ef0a7c47b4b4785e60bc407f81ee967f07cc11d4b2981f212d2582c1ad03620bc24f0c5ff26e91d4e4228752920316b42f346738c6233ba29fc6350c562a8406088ff120248f458287670a7e190c59484a7168e12c45a88673095e2d32339c9e1032e38f43c282fd0a8619cc428474b813a0dd43a683df092220943a593508a7f18ac55089e1167e14fa5a9c7750cfe1b3259fcaa1160a18d43158b3f013a185c3b3864309562ca459b8b471607102c954453f960a2a8429f862b0c6a2d3471e8b3f13c2027430b87670c8612b45948b03166d14fe31a862b169a38f44f08b4316a206643bf854310b2200442888890ec21d643b3864316520bf46e986ab0a7e1b3419b8b530cea1cfa5bdc01700460252225c44b1ab52c3e8c691fa961b03c45964673911219cc33a93869613077402f43198dfe04b419e8318960f06c41b586710af92c1631591768ce71ab407887610ece20f43f4867296074aa45a34b01872e3fb2369c40b013a4aa2339c48f266210d415b86728d9f1b4c3a586ce93cb34cc6e24693852e4de2060c0c10c561a4c4f1c2970552279a4efc9e3053e2c32349c0c10c561a4c4e889d9095e277c1b689da93bf0304315829f06da2c124eec30303e52766580829f13ad274658489de93774d3482b4693818218a43158b7b272a03043158693053a2bf2349c19b0f0a4c5c06086290c561d6430b8767137617844e8829f13c62764184809f0dea1a3c34984ad13ca276c4eb8d7913b927463ac86170ece2c3458189d10612027437a868f0d2612b45878b0516022c1c6bcc4f506ea35e2970c77925c14c5e06086290c564e345bdd317052e2dea9c6d38d272b0a5c15480c10c56279a9c6c77f018218a4315861703362c5457e8b170a862134412930f06ea2c6c253836d16314e2e19e86fd0cfe1ca29c4c0ab03194df631492f4a62f14e498b4b7b8a72104c5bd5379855227b29b6c64f0c5214e4215531788364c5a9b1c07f04b5300e209840118052df626d817b09412dee5be840116f54d36138934ca6a70ffc04f92a981e24aa2396c7750e594d36837826320094d0633f8abe862b1bf418a52a986ea1ab4954532d841e07dc7635323875a216a598cb3108260ffc59e527ba1920e548594b31966a1004598472d8cfe1cb493d9386a643086c100820d1f691cb63ba867f0e594c7e14b89f4a63714449744b09853e2c2298bc9d90802277a3a4c74906314c46314842aa5eb10ac32752e78efe150a96fc01f003602aa54cca9913760a9414e89d09377) (ReplayFast.packedGroup 6 0x487e310930e81fb1adc07e4557805e155a225c7090895466e382931aa0f31afc8cd4fc98b7a41e25f8c5fd1f912b3e1a5924685f72b3c17f82fa873316dc1cc42fb85f62fc28fcc3e71a9147ce4c68995086e26028bdc5fd07714586570841915bd44a60298d48a2330e4c1ce90e2a22301447d850d3a2c2119c7d44af5806a00dc79c46898b1e00d4238929d0d112b8e2db81ec959f2b8c17e8ace95a32b4417e8af49e8f0e841cb91289867173c2e68c329aff3d1c0fd8d7ea14f06bc0d5827c9f834c849968fc08323340c2c98037032141662c792ac9ebf3d9c2328f5e9f6b02e42339274840f119491f4205840a07f47588e9f040e3a8a0fec1fd042607e476341fd83fa3bba102d059043a08141088fb4a0b340cc7d682091fa940ce10a81fb2051409e78783c3079e3c4a80ac58b0b0a404a7fdc3c3079e3fea7d8c5b703dd3cfe80283c91fe507f60fe8eb88f4308243d04ec188e2119c8694e959d823a542328e9c9d8311c42338f229ba7196c3434dc58cb21a1a6bfcf47041240542388f3e99df4d3c25a4cdf882610544cc4c3599be33bc61a8eaa99df08141088fb099bf409c7e981fb1dd130d60fc8ec0985b3ba41d090c8935706c44d54bd7806a11c491f448b8ce2122a5e2c58d03752e56024804720652ca6594812297230e7493d4b878ede1db45c2c0c908b12e0e2328f9a97033b341cf905896e71aa42464b71849204cc1a3833296df09241a4827c95272a4c9368c3496d704e45b54b6d853e2d6a5a8c121046d2cbe5088a01140a19fc6964a51837e01bc11e4a3587fa193a50dc34d23e5285e3bf8b2f17ad27ce1f580aa8ea7106c3a949e98ede1db42ff825f103601fc0c649b7856628d23a9c19923f113d633f84f526bd1cae20088c083b3012c0ec47198c1a1caa320c9f30e31026e29f876d0ece026c5c786290c82022c044819d0ea60c0c07b8cdf03c226dc055856926fe500a3a9c6410a7e2e3c04d875304f6294450b4753971e026c314864116a212ac3b086250a7e47dc5b28d250112185c50d827726f605244f487529437067450b827d143604cc9e64a51833a022413d81511435190652881a10c82509c52881a10c82282a528c09b14a12d9628592e896c342bc1e490a68ea71e0450889fd140627fc3a98a0896bb232c14f891296a32e3c314809b25e92c3601c808e8ea71aac27687529607140c2778501185929be273875294a329449c680f7021a48d2528d3e5011e010403793669473456c2a29168944f0acc5134a35853e2e52513c29f1709287e51f82a113e128760cc92e694370c0c31486270ede1db43a5823700da042c9c446418c822e3a50cc7610eb209ec39f4a17847a08d4028937893f321e439349f385662dba4dbc76703c24c1c05589aba46200a2413c23d046a01b40f9474b8ede1db49eb92a703e5190604d936c816302c42a0446f854226aa04dc09b08de190441386470eb21d9c19f80f703421d2c11481230aaa009c25793d2904f026c320846f122a1d2e3b381e1160a0cfc07b9307034208a49c68123095e00fc061932501d9122e067845c82cb142439e4103872e3bca04dc46f0ece19040f085ad0b82185c5c785e10c8e18943148103071a209c9838b07136e065c14f836301362d8c5ad8b6116ba1084354809d02c9026e04d8b91170e2e0c5c0925506ea1d2c0b2848b222126de314829f136e2d8c5ad8b610d521fda4dbcb91170e2e0c5c0925506ea42ca413c46f0c822e3c31481030c2e05245058a0113ce280c503877f104d26be88c83971e39190632089b70c5226bc255861713d30a7c5ad8b5d16c21b4c5ab49b796ca26ba320c9af0b822d9432089b382920a7c17e8b568c8318a40a48197053e1e045b18b5716ba103c32049af8b8226c44d78a510c5212ac4d98781143a285a4d9c4ab0c52185c4fc49af936211bc5288647135d26c60a482fd13f926be314862523ee4fc49d447fd8d561ff2431ce5109412106025921e902b0a0440a41038b5a1784312862902051c664f48a1a88df2e3c31482f90b82185c23783030e3212ac581829f16ae1e044d88b3a8e330be438c47f7833226ba38cc5c1053e05245ad87190d562d5a38cc197135e2d8a237c53f08de02245c786290c8e08b417c85c10eb2185c18187191a4a376c5e984ab02a605844fc827d27d60adc3c08a17111a221444487f70fca210429686a92662218c50f86fb1431210651389f314662d4452147198c520be40a489fd0f021aac59d888d10aa1c642538841145233bc5124841a2f61ff41b68a3c8e331e0459d888d10aa2104514819b0e32150a420c7811676223442086ab22f61ff451a8b0d14891ff63c08bc488df2e3c32385c106061ff423749af8efe108455247fd821e047c9c6862905f214fc3b787610eda1d6430b829f135e12ac257855516061ff42848e5727ca02ac0c68141069249bc33a86cf136322344208b6116b62d5c6e28b5c8ffb0a7c9d387fc935f065c14f82f9029226bc4d98337136126ce6bf8dd30d562db24d8c2f90ec21d6493787430cea1374367888d10aa4a345b149af94de26bc3558b6d25422dca4d7d3a51afd11be2e08a39066e18a417c861716e212ac4fc878108de285c0c9888d136226dc4d989af108237125b8c14916e2374c5054a3985f21704a1184ab0c520be43b08617285a)) (q (ReplayFast.packedGroup 6 0x2f1c29492c306ce33b45218a49178e0ff40bb8c2f25e61d8450a846127c54bce1fe856b02ee290c5e3852906d6480c249844f07e618a466f8672a40714b42948bd8985f14b42948c2f2406124c5ec520387e60fd43b09202985f134c26a876125e505ae09f816a978f290c5e34bff8a5e14a41b68bfe978f14a42978bc698430ff44be8c0912fe51dc3148c209493290c295852917ba290c2978529178e0ff42b58177148629242948c2f07e60d9c676d47712bf257c20b88c8985f15ac0bb8a490bf6149c3ac87610ede18a461784a5217638bc1e48e78985f18a4521852928e1308620a8c2e982b113c3394a498a5a14a42a48a438966290a523c3c31c5d290e255852d1842290c28485071476291ca23867f1491291e2968c13082e291a524d4470a5a305420b8a48948714ac2968c0f0a5a14ac5214c21895614ac2968c2102ee0ff4a3e92f719d951f62558a32a8ef0fcc40e8493070605f462b84daa5872df41f94c578e121c342be4bfd8c5220720bbc3cd02ee5192519c52f0a5a2ff4296852f082e28ca624c3931c250fb62c792c282ef05dc295852d148a0fb4610cc0f1487105c5214a458a5a14a42a443ed82ee14bc296850707da30841b68bfc87db05dc1f684bf0a0e15ac5229447098a151c2848c490c5212cc4804c498a4e14b41fe83f903121dc436d8a3b1492105c60a867f18252926524867f148d28ee6028417147529162fd94470a5a39647098465072630121f6c1770a5a14a4a3e83ed0a93304420b8a4487db131c26284bf02ee17eca2385270a92151ca3f83ef07da315c8ee93d9031a51dc0188c4898af149c2d885b918ae1dc2a3fc52707124db42d88c56a8fb05dc297852b0a5a14a41fe8c25186e303c1f68547082a194461c547b982e30fe20a8c3ea8f31d9c1f684a0a8eb126c1f7818c82ef51d40bb91f0a8eb12aca3a54778b1e3154624839f258551d62539447097e51d423283cf1cb951d61e784bf1cba511c1e79459106e1ed4a3a8525028605746728035236d51d61e784bf1aaa51cc1cf9457194151ce2948c08a8e330bc20a8c0899bf337c4af46b78b5e1adc2be546f882e28f20bbc56d02ee12fc1da83cf0bf6511c297852d1cf239742c7846528b220bc408946f25860004018837b194239f470b546f87260e7c70b8e55194105de2fe852b0a520f3c0bb84a328b505de2b585fb1cf215b4a2383fd02ee14ac2948c2b0a3a11c40ae8ce482ef151c25481768bf70f3c2fd545b982e292e20b8a4a8c8b124c23984bf1b5e15d422b45fb873a511c2c185c107fa17ec23292c3006a339432783cd0c8a39b42408c0a8bf717ec930c3c31c6917ee1e683a71cba39b4a2d84bf0aea11ec9308ce480eb14bc29580750bf60ecaa36c4931c4951ae1f78e50a8d30104047546784c2024a2b5c56b28c551961e78e6ca8c70f3c1e68e6ca8c3050c049456ba88e15ac2bf9461258600c401a83cf078633946508e3502ba515aa30c4dd0aca0f3c1e1945aa8bf11c406c526188e211cc930545d822e3382930c52b180d11ee23d9260a58711941b892c328b1516e7368e3527ba3972a2cc52b0a5a196421f5457807234d2a2ac03f02ba023aa29c07d0051514603d80288ad70e7c1c9856a988b045c662456b8ad615a42b28563079e0f0c62c8e17194238d48fb83ef0072014c8ee91f100fa00a408e8c44a7bf14bc29693dea89f084c6fc544da586512e295852d01721102a24c04906f5511e1e78e828353164c0d454458f061502a21c7210b121852944c19b25110dfe01e837ea8831a2c3478672a87f0d6c35a877098b7021c62d536580ba4d928bac5df0bb215f20e8c7910c5215540ba83f88043004c0e84015802a00840484eb1a2ea07ca580ceb107422c029b2c5bd07193ac675883951d4d0c8e1919364a87b15b42b285eca8774cf41655439978650cc5db5437926a50cc4914f8d9f4a0f1c7c654338cfe0522a18c279012519a633686690ee150be92585b11ca201748d4542d8b6607c2963c6f3258d509e33186610ee1508e1139282a807166434f53f3a3e21c3c3028332a7d71e348ec46af8d621abc2be53d78c564ec29d4c307237d4e9635a8642a71b109c31487910ca520e629b80a910710ede1db83faa6f31e1c39e535f8f121942558c58f1056196c6b64a27a6be2ac414f89ca943f289c50f4aed95da2b6a9b6c389277e4d9e2dc8770a177367c2f34103820642ea9afc2b3054226f29a9ccd9052618d49df534f81ce03841ae9293031a04c49925029a76600a4949805105252ed60fb820b2051108e0d6829488134d3c2118a010812280a211c42308222ed29a7cd3b177d2c260368b08a66303dc0915235a46a3e52655c033195606ea5a1c56f0bcd276e4ed82b305522d0a4ebd11513ae0acc59b49db947e0aac4ed48fd86862f0a47dc8fb11fa00a2996c56f1ca14c86038804d00a60fe2369c6190da54c6e1c7805710394c3e029807095db2bb42e48aeaa5eb18041dc52e78a321d12956c7610eaa1932953c7610eaa49b4326529d8bbe17640e4527b81ee0bda936c5db0bc20722004c0091bc10eae2f2878d0ca5037e2c984670755036606f800301b149569f981b4a48f089c3ec523f8b5a326a91ac3951ef548c62388190972349ec5c88393216d46f62c491bc974b031c5d251db89be476a80ac5932029) (q (ReplayFast.packedGroup 6 0xbc494c8b46a90319b422b547f8552272218ac84d0fde0c52a3ec19d26fd45863c8842a94eb0d1453a44f5867a13d269ccd3922c151ee5d78bed067a4a22559c771099651e24e6cab3053e2732a3cc66908b951de029880295570a7c5555475894e14927eac29f155d1afe35f82f49fa34a8452d46bf8b721afc9ec4bb5976a3f447ea547189f213cc57754658c5244a2a31d2a113514e268e09388a8b726fc14f8aa6a633164c98c4ac793a60abc54d4325864a2b1c506432585620acc4df42eb85d60c92272c4e51615321699f939528b529c62b28c84937326e414f8a70a8b7468414754538cca1172a28c68b0d1e15f298cc0372631511e5f2841b14194c6698c837095d73f4c13890ca958f0abc5634a3f947e0abc575541ba67e46829f1c761051d075e13381d6a75306bc0298367007251420ebc2810bf2075c0028244a68708ac9de49f1853a0abc4f852038aea480a4fbc2b1053a0abc4fb4fd5976a3eb41018fd4976b083c5da53418c56026a979c07b04f94b7613b937499731d5c65c4c7f861e31fc1234c478b26311a96dc7892549495e07b9256a4e349c406c52d38d7e4b4a961c4bf091549863878334a40709348da4ca5877e3d7c65244c58c0213141df510187c24d927afcc5b17ce0eea040c08107ca0eea7a9c56f0ace179a73bc1f1249201548cf4e6f87c20e32715c4bf08b934ae0ed829299db11c48804cdf8d6a4ea2647c4b10d3d24c6314838507f1211e1598a04905339dc0b744eb84f64b6225ec53526850f762b785670bd9059e1d486ff025a13ac25e884702ce20a41ee4313824e0c4a16cc65901720b623bbc4e1075212f62a0893109791c663bb871898b3158c2b7869e98ab3b047af4c538ada15d41678b4698a34d045654c4f89160afa626c5e50c9d312e2ee85e30af931263af8330987f162c2c2858f22d530f62b685650bcd108e0d7842298770d743c8862b0ee130e6940864c9843109c5e94c1985aa2d5a60ac3e11ca92bf61ae8afc982716942e94c0f8dce4b6a5ffc0f706b61dc417b83291a1d2fde29a853703a92fce2998537240238ac1e48e6e949701ec6dc4a498b2234ac6e24a45817211a4521c659088928ce5198f5508ca3d4a519c47108ce426a0e9c1d3037126467e480a926c9211609a819f0a16058a274c4e9113920ee422883a92fb0d74319877092bf065496e41d58b620e22012c1d509560094519413d827a290a293c03928a5075629685290a5e009461384a7004a14a42978bff184505de3c687890d2d00960bb802508fe518a012c177004a1b8c4be895f0a4e0ff4a318735172e291425f84b50eb21d5c0ea838292fb00942a3946292bf257c295852917b9257e012852b0a5a1e4425589908f1f1e3c3c5869a8a130fcc4cf881c83ab1cd43ae854703aa14921c1c56b07f107560ce9474804b05dc29480250a12257ca3183830ace0754607847f184107560bb94630a1200942958529149605dca31847f02ee0e0ca318509004a14a40ea862928e1075633086670a4e14a4a1391e706b601cca0d8c4d189e2fdc5f9830f05aa314c0ea8c508707518c4af8509004a05dc29483fd1826305423f897d183219cca3b83b50afa1aec5248382983314a4284802502ee518c23f83fd0b2a48eca384c1586d60da41b392c29827518c2848025181f05dc2958529149711fc6154a3ba75a00cc647495fa40614260bb850908fe14b401284ab147514261fe87a8804b0ff452587a912be292c012852b0a5a0ff428491ab132330e420a8c0e92bf257c3618990971304fc0b5845b17112fd629293a297b304fc5c4c7110661257e4af8a4b804a480a523c4671cb9257e012836d0a5a12cc609449f8b624f62012c5290a5600942558c17004a12ac295852914950096012817508c205dc1fe849f09521554284869a893f291c1fe80251492127c1f983b506d21aec0c4852702ee509c0bb852907fa257c2be85951712192c514841d1831127e3af849f133d29260c481830a4e0ff43b88a4907de2912524c4a109960fca523c02507e22912012ca45004a03e45239479097e518a523c025148a0ff41fc8499079a291c1e78c58948f149c3b884c528c92646230869b02ed00961fe8025103a12ac314852b0a5251ea012c369148e0ff423081770a5614a44c8845d092600941fc86730b2a2e245244991895626425e3c5950d2d0e0e318838307f12e261ce8c48932314ac2948c1713220d74039941b189a0a045c4499182ee291c294852b13220ff407c947907f20e0c24c83690a4e1dc4300857d0b2a192c61f4a47948e05dc5e386650cce14ac2938529095603e4a3c942706b601cc6278c4b17ea0b5408c8c50978f05dc332852701f251e4a13846718a9291e295852907fa20743148a47149312ac60b4a4782ee159c91f839d148d29161e79260948704e4014499f82fa0fbc26d4177948614ac294817728b517ee1f983f50ece15ae0c184a08a9305f426d4177978e05dc52185fb0a9218a41b5856b0a52291466f8c148a9314b429483fd07e6124c2a445fb94922f1c52181770ad614a41fe8bd925860d9c2fd881d28ee05f44cf8c2f8e0a136a2fdcbc702ee290c5248bd90bf615ac3148a47095a24025ecc3fd0a5a14a461e8c110e0a136c0be8415103a18a461d4a49948614b42948bd902ee4bcc1fe856b1486) (ReplayFast.packedGroup 6 0x50120b3c5790ad205b434b83db0efa1bfc0968369129e254c27c867f0c1a451c8b481670a361bdc4a243ad8dfe04b41ed816d0af215a41b3836906d6137c34b82b305420eb40b58953121219fc27f860d291e44ac8a38a3907ae25221d6c5790ad205b434b86ff07b60da447b88d30cfe18341d6914689bf0dbc37f812d06da251a1b7c70706de1e2c0b685790ad21a7439f436f86920d2c5bd412d825a1bfa0b3c4f907860f244fc92e0825b04b443283db09ea24aa096c3db02ce525443284df11aa524c2bc856902da1a5c27484ff0cfe1dd437e86a90d4a1a9c355863b115604b4393836e89d313fc33f87752716226c4448b5305fa24f425584e91275137e46c9495112a524c26f489586ce0dac15f816d09691c9e1b487db25ca210c2a28895226a0f3c39347db87920eb61e18a3886df0d9c1b49143224a0ea41d6836f06da1f6c1bc48d986ce0dac15f886507b619fc3ba85790ad205b40b38697124a24a4274c4ff0dfa0da41b5843709d244f442183c9112a1c9a27ac6fd033613d2463c4dd26b223da432c16712691e0e281850113091dde68390ed078e43fa0b3c02302ce005c1b58d55011d059ea4a81670dff05b4491416782ce137c28b836d12aa523c30cc90b053e22f226fc36d11b1059e26f8167132605b44bd878909e64a34428888907b6264c3bf816d06ce0dac67784b50ece0afc3268d791279059e26f816709c21bfc295878907b605b41b3836b096a33bc15f86a30c32246a0b3c4df02ce10aca478b5c82cf0f6c3c094a312e6059c3109357122518663bf928d10a221344448861253e185c4d345fb886e4afa26fc3db02da0d9c1b4836b0c32137c3bb8981133626548ed898d086617ea3bbc61909be523c3bb878312260a8c46547838dfe14aca47878307b60d9c1b484e1083214ec42a88c710ca185c21983f2918f1aa435594b50546526a3bbc9110546231a30cc7830c32059c4ca82b3118d18ee1b3836b0d521aac4c341678c76138420081668c770f6c0b6893f14de25fa30cc74f0c32266c4ca819b080204b43bb44df8f060f6c0b6896b12e625dc4b7852923b6106426f86ff127214ec355885110aa2194444863b253d260ea42894492cf1a74937494586d20dac26d8b9709a524662328f98922f11c40ae8f8691e7524c04748dfa5da023a468d15d08ca45a2454cf07072a3c921edc96702da0db44c1416d87b605b4257899d0e2a234415982af053e26944798919122d0f6e25383db12491dee257842a87b70f6c257892a8cfb026c1f943db923e104c3bd816d07b6231c3bf84e10a76216440088a9033619f2454c16d0046005c454477b82da008c00b877b11531464047477b8efe247c9ce8859100206640b6867d8af2009c00e8023002e023c048819d01d219f41a682f90e8e498c0b19265026601c416782fd2816246a33ec77f142e19d43a2833706c9197620d88bc8c3b4d0432644078a32121a1edc50d292d06161b3836b0d52263a0b6c93512da15e401381490eea129c25789251256247ca5c8905291e24840cd84070a86214441e930d123605b417c82ff128a237a0b6d48f12420dd40cd8775080e150c426882510a220f493e816d07b64c3448d94af0a5a52dc430861d16e621644008889115209841b3877b142e2a9432e833d0cfa173c48e818511be09241819050a9730a7c45b54b786d20dac37e86fb123a05ac49454af86ce0dac35486ab295d214e310885292db008c00b8090927f0d9c1b586a90d5624fa49cc36706d624e415f896ca9370d9c1b5949a8cbb197433b86cc931f1aac4c754b586ce0dac48382bf121d261e4c382bf127927e64fc884ea9671bf437d894c9d7b07dc75e54b182d614820c0c1810ee152be48d82bf1249449e2c99126a95b04cc1964d458a5a14ac2234c9f8d86327a53aca751a8952ae1ea84309bff1de46ff54a991d60dd447341d98b560762a53c6f5294b1d7c39f517185fa05224d3c5c10c99246648c853912d3523c215494583b62fbc93f8249059d24660cc87850836150c4288889103225a403089190c560eac9ab94a5134e170494f894506061fd48ec491986ce0a7c8b889191a321e242f28c4d813619424b4c29f12d21e249ab8651189a026a4b4d4a306ce0dac48c897912d218ac1d589a7294a170494f92d1131f251415f898ea94b18ac1d589a712d20d9c68c865302421d5c3218b9105fa2512617c36906d630baa51c36706d2521aa50c36706d218a421383f2a93f0ba40f8495b8a5214b4297895b12e55276471816b11d925761b4836b128e05ac4ae49898286148249fc93f057e2622395d48f0e55526e45c82bf118952663bf853a8f0752644ce8783134952663be877f133544be1e4912ea92f0da41b58cb49baf4c246eb54958046005c0a1808ea927142c9ac548f8c6a523aa48c3750e9a4c32a47c36706d202a41fd548da91a0abc14e88b0a91b22b414f88dca9171d0c3b0864ca0e70d9c1b4862907f53efe8398fbf201d41ce134827520e5522627984e71325521e31483f2a90b1d7c6774c21924630840118017011d30869ac8c2106da25524adc4ab12d925561b4836b12aa257427383a9226e10dc255895aa6b304d49ac48f789fe139c4cb429791ee22bc14b88b091ef0aa447b4e0b83360cf47055173815245caa41c5630ade176461c42f18d6a)))) (q (q (ReplayFast.packedGroup 6 0x1bcc0118ee480cb002447088ad11ca049425683ab11d623bca48836311cd00360048125095a12cc258806711e2238447588e9001a23ba031c621013d003607886ad0a5a2394453809d06d20dac456949100ca018c0cc816d11ce523c83988dd013205f4279853d10a22134427883d0fd21e7443c8491091e17ec16f82e1017616ac21c88ed02d6136c61788e30dee23d4188812b0ef24edc00691f50c361ef2033c12509620074004857103e2019c1d281250ad2005c1b586eb0de604640e58d7e80cf256403388c2874b0e9415788bc874b080404e8367072e408a1b1d48f29190d86a478976852f0c9c167428384f20c8a081cee5072a3bba013c397074242da011c3931dd100261b0891f0206049466f8023252218ac25886b5060e4a3c0e7809d0af2009c1b582cf001231544914103824a0c1c08b828319be008c948862b09621ad494781cf06ce02742bc8027059e002408184651245002609285790ad21b9c0048cd30d3d008e09284b1251e0c1c35a80230aee17949d2836f052e045c1b1823d04ee096a14bc91f06ce049418386b501ee4e9414b84b306d60afc5ae819b0f0a0e94a07933102ea41cc490890510a624921d2c09d06ce04942f2830717220ff435a928f19be12cc9d28b5d16560cdc0e7836f00121e3411e811d04fa049435a835b003a008c2bb825f064e0bac4f9877086c715e40138569002e03b471c8b230d3d0d864b28363024a0c1c1b3836b057e0d8404e812506ce0dac2588117130247cc62a90b50dce0e548684361824a4a3c2bc802706d20dac1b04363824a4a3c183836706d60afc2bc802706d212c44b2828323e60d860b582ce850702741b3836b216a0e5c77542198d5a17ea0c2c33d0e3105a62598432813b086448f8283030a523c4ad836306c20be4092835f06d20dac15788e7095a12cc258840b013a52a447588ef11d21d34a48854311c2213435a882507be1d443a78491091a05a421b92c929390866092891f05060614a47836306c222b446084ad0966086410b88c511960dd439583a485070a0c1d5c4b302490a0e0c2948f06c60d8448f81250506100c1d582b312ee12b49d283da8757523c48f8403024a230446588cf095a4e9493988c5075a22e2141c185291e0a0c0924185824a247c48a948d09be22c425684b3121e2d740b6939f109a20941d5890d013a0dd41ef861703090eae1d5812489bf523448a836306c2049448f829f095a12cc46288cb10a60eac46043db9286266c9aa898c875b283c98643ab8c524ec218ac33d06290dbe3c685e50de90aae3b0874085430e8483242838c56061621583aa82db108432e41678ef24aea096c48f02d24b02092c12d06d20dac092816707fa528c0b684b702d625241ff895c82db1bfc09281670af215a40b682830d2e0614150836906d6148c1b782ab06d20dac232891686df0f0c0b342a187fa008c00b8bd3011d0a0e0b383fd0046005c46f818582ce04941fe94a3262d059e37f816d0506061414181670dfe04b41ed816d0af215a41b4836b05421a5c1b7851b0a4a05ac4a9867f055744f4233815d1f1d0a862b4857902da1a74092812d054213a448e42a18dfe059c2b4857902da1a741b782a106da0aaa150c26106d20dac1d6913d08e20a847c343ad84c20da4232846705423e3a1b7c36906d644dc23291428557009c00e8023002e23ea150c15d16f50a0e0b386ff02da15e42b4828305561a7415042ab86d20dac155854508ca44da155c36906d6119489642a186d244d42a2914282cf008c00b816711e6059c141812529421bfc1ed816d0af215a41508697055619fc1e48a388557265c1d48978854304b4092816729420dbc4a683a912910a0e092816d09ba30820b3c6ff02da059c0c2c4dd2912525c150416782ce06141b58d550e0a2dec2b4857902da049413082ab12cd06161b5816702da0d9c4c141678dfe04b40b3836d12b9059e37f816706da25820b3c52b024a0eb4839817d06ce523c37f812d07b605b42bc8569004615dc00b836b0efe14ec42681670d2e146c67784b50d461d7c15f896d011e06144a994b304be242433f8861050641d20c2c579004e0d1c85c4167824a41cc0be8367291e05b42bc8027004615dc1b5816709be1c1c274825b066a061416644e98e0e0d2493744dfa91e04b445d829f12110eb649083a912510496092892e85431e0c27f88c711b5061615f84b482cf05b42bc85690d39049637f812d07b605b42bc856906d20dac09286a90d56059c0b582a111ee1a5c0c2867f0c1a13a48a387db0a350a86092836b0d4605b41b384df19dd059e1b3836b12960afc49b412587b61df437f812d06d20dac1d681670e4e106415084f30a7612dc0b58d55185e214442788d7024a22243dc81950c1e0d7c0a3460f825a0f6c3be86d10b922572155c12d0d490a86096816705561a9415582b3115e0eb40b3872707b61df420c86ff291214ec428888905660a8430786ff29120f6c0b686a70c7643fc33a835f0d991a9e28e86cb0d4d1c9e15988ca8c1f05b42bc85690d3a183c0b383ad025a05b435287450a3a0acc15086a711f21b2e44189048d4f04b445d46a5923a0d2447c4167875a0f6c3be86ff02da15e42b4836906d61a5c0b3816b11ee146c27489a1083214ec42888890c7618fca1b86ca8c770dac46844e98cfe) (q (ReplayFast.packedGroup 6 0x1f0c3cc86088baf36146e245cd8ace17a2103c179030e081c0698122840f010c67c8c7712122fcc2988535197e120410384b485bb00bc0fd8b8a840f24245f98cbf1cd6370c01786c305ba1b9c5fb8dd51b6e19641cb820685bb00bc6f082dd042a0e8499c418b8b1e4fea04bccd11c9e41647214043808617344848bf30902499a021c5d70b9a1db40c587690ec6025c02189230b2e072c149928506de2e3a3b1c5cd24cd175e2eb89111bc11d6e3d680da8baf17342e0809724cd17362e685d706124a122ebc5cd045a37842c2821f183a175c01a82dd08c224c43b6890917e61d6c2398c930ec637a473847638172161493a45cd9266175c6f0890917e61d8c3ad85310a6614dc01a8041258a4eec39f894108c211cc90085210286173406e87b11012226449d8ca28b9b02dc05c85cd0792397a4a1c277245d25064848d9b17e5073632c81cc927f15bc34e493d95760abc500493b87923222498c203126124e610a91d2926f00bc02381fb00d524d611689338b2e31aa498c3a118e22262497c1610a4124ae2cb9236922324244888bf292531b9c3dd491188fe2442492c22909624a0a491c59704464852490c2011d91247e2d985ea923b36941e0491b806a49c248bcb1d163e138c59249158b22374a2e6c5350a66364c6798e268b9317242e68a66922712c418549118dce4a12487c6570cb2196c92e8d9c921b00e4048890b803201c2180c04700920c0215ac00f056924266ae83d1078e38da483c7672761241644f86509207229c46c48ff8d5a4afa47dc4f9251123e614f82af155d1f7e32d85890e4217e4343887d0fae1f7c63f44438172119c22148f78b2a1ba444948f589f213b45ee48f38f2218a4213865091e3143c1df412989e204a245ac8b5053e103222ac70908aa356a477c05b1a7d23b609f87112746116c198425b810e181412d48eb877e18043a148e985f22c2a473c0a70051239615489c28847143c21147fb811602243ed412982524b043fd8b548003000400380da91c715cc2d985b100be00a2470c7050e7d1bee8fb816a82cf1bec2718861109a059a46fc7670eb21bd246ec57d112e179a370c1a324a916d62d981ad0b2a1b8436a94270c0615f2247c5b526cd0866247821880130024a2848db8012520a46cc00926b5235e004920291ab002462545278012149a469c00918ad1ade00486b691a3002461c413d801204f2467c0092051233600492a69197002499448c9801249b2463c00925391abe00486ae918b00249a748c380124c4a460c009288122fe0049174917b00244d54673801219ca45dc0091a9d22e600493aa916f002470f48b18012386a457c009264922b60049370915700248f648a7801248f201dc0090075227e0049280913b00248da489b801238ca44ac0092439219600491fc90a700248f141c98012072241dc009231d1fa6004918c8fb700248c84029801200a22bec0090af91ee6004835d1b1a2c3c9b7479da3423d7c8bd8d828f07469c1a946538ec2194a0c0c17f03011df60ca8dfe8ea700e4702475186924cda0d4c03703511d3e0528b088ae3165491f41fd8ae207f22bdc0611a65096673382588aef15ec2bb41b5806e06d23a6c0a712611d2e3158d2a8e83161ca27472b8a6230ea0e8c42703a10a0e03d82828e4f009466746ff804a322a37bc0251c911b2e0128e448d4f00946a046a5804a365a34fc0251b7919760128d708c7700946854621804a392a30cc0251c41185e0128e408c1f009472645fb804a38022dbc00904fe103494945798a8a24ca058c199016109662ff82588aef1ae468042bb8cca0aea2b8c211206515a62db874a8a872f9c4ea4015a14e005227ec42725d9137e3c58bca8923049c27d895e891b00946f14423826a06749b5440f8ef2150a206c903091a12442068423081e10944664491916a123448184df05660c340d581af0846109427e833704fa124227ed3b30ece38f44a08b2b05fa268c25689632922262a26fc903056606c40d681af2766485c1468761263a2542211c423035a06bc90b8974891b1234481842513320acc4644425835a06bc90b4411824e1d4a206c48d1206108c208840d119110462468903084610942088970881b103445f449191fe0ce44a84423815218d4211448f90762272246c1af035a240c14693b302ea485c99f941d0eb210b40d581af0aaa506400a443784c64d421efd0571fc50f6e27e8d68875b18bc14a43ab8efe2cea1d2c63527290dae2d9822924bd0da62498cd886cf1b5c371877086c705741b0c07d26010c4601a92b085bf2edc2108a0482db18a43c686f30ca504ae31480f18de603c2092c0090e161c3c8ba40f18f1a193205dc9f7144d027e26d84d50e0a149204ecbd5068a29e2033cae914be4a84577401d947e0acc15889c6802f0e5c1ca8efe8013002415988b6801b163c1b84009802e02741b38067024a00342f28d19001200742b884b3061225a459f409d80ce00240928943119e12b4259898d133652441b08914802f24bc09284b30242019c006809d06ce17945c8896916ba049425688b7053e019c0048907121e524400b86291219019e30c8965024a4f5c00640658f1a4a92011d2fd02fa227a00bc00d27620492006c00d00ca0d8c45e8017003a01c401183ab0855019615780648047027409283671a32) (ReplayFast.packedGroup 6 0x292c82e48e5854a2392559d0e307423bd2557c19d10650b1e163857c942f43741cb8ef8941f1abc1e249e18fd2252247ec53f052510de4ed84a30865095e5578273141e23f421b826104ca3f0c9ba856d0aca278468f8603079617b41188eb300f6095c55986930ada0e5c1cf8fef200a192450b82d8956723f4507843704c22c2413282731f86347c5594b09941e23f421b826119f63f8c1338fb9156727849ba856d0aca180c1e585e6953b24242be48fd941e098454e8aaf04ca09cc7e189e124562dfc326878911f92abe50782611fc6099c7dc825b154b0f247ee4a9d941e2a7413282731f8609845254a9d941e09847f1826714963ee2537c26504e63f0a112c22525e10f5e7ee83d71fb528fe24d838a94733f841d08ea48237046c085890e944f046c08581868533011c2d2821b0062161414c4a0f941e09c4131826f086e098482e8df113c24dd403d856d0aca180c12b83cb0bda179c1188f010d2615b41cf90f50c920b641cb90e5142f12641c7800f22b1283e138826304de4174881807b04c21a4c4fcc3a11b723c024d5c30327d90a663e685d305322a724d2c2e327d910de1308437134a27e44d5823d0466285c03d825726ea3a943e78693073e3f7c32482d9072e283c7ed4a1784e23c04130807b04ae4dd43e78693073e43d432482d9072e4394507c49919b127e61308a4b086f269421b83de93ef38641994437934a10da4fac53103e527ce08689ed921e02424eac11d021a061a4d5c261153126961af89a504de09cc7eb49a79196061a4d2cfcd04e242ba4d1c1c90e79268650982fd14592676036819d1196058a4cdd1711621170e2e193ac933304f426b44d391a6134a4cbc7570ece1942392c7250e46456a4cac29d13e9264e2c88df8931f16342c88faa931b4e8c657498b93da0a744e149898ec60b324c3c4d10c020f02267c4cf0301261646984d893070cac12f412586b204940c64979a4124b8c679413b827604dc01441118c5237b2082c03f020a04444878979011e052c304498182ea4c124bfc35b01ee061a4becdc9065d1c362d891dc8a930ed4386854907f525ee12a813b264e467a4bcc8b5121e25de01f88af011d25d60c6804323f125ce2448493279643924b8c05900aa061a4b7c17d23fe45fc31683f892db033c33885f092d70e8410a8c4692d309dc9fc44438cb2110a4b3d10708e2311a4b2d27f20f2116a4b1c58f25652586238882b244e00323d6c7ad12bf052c0c34485890a4f4a4aec95d08c611ac7d0495d97063e9a4adc083030d25661de83bb0c02135a4aac69712a6198433186470c9206324a9cb430d2d23be8b88ab68087010c47745b5808616d2247c043091d237602188dc86cf010c1b34951808650ea3dcc0430f71253e0219388929b010c559494b808651e24a4c04328f90bae02182ea928f010c8d1494580862e7a4a0c04312f924ee0218bfe924b010c5c2492380863422488c0432175231602188c4921f010c8e04669808619a2484c043284d22ae021936c9137010c758489780864b3a44ac043287d1eb60218daa8ee3010c8dc476d8086367a3b4c04319a51d8e021933c8ddf010c9bf46d5808622aa064c043019100ee021803a8d13010c5e046098086493229bc04323c114d602191c28a67010c44b45318086496a23ec04311350f2e02186ee878b010c44a436b80861b5216cc04323d502fe02180be831b010c3b84187808606320bcc2f913c9025e02188ef0719010e30483cb08fa010c0bc8cd08087025c23e804305b209846af8d0d0242082c6df417992122fcc0c3847308fa390c05c8461006a010c04b82d904c2357c68689111c9e292438a8178830f025c23e8186812f025c6f08df71ce10b6623e83cb19a224245f9818708e6390c05c80431222393c32c84710b1e00d429985370962224406d8d0d0f56165c117882d124a50f42f68a431a860ee42ce81a52646388a0c3c3cb19a2010c09089111c9e11c42c780351b7e061c3b492850d860b647218d771b320bcc48787dd06d60b546a141798b2624245f985310a6626242fb4097808624245f985310a6a05e423e84b5022e118423f8473012d05e602183c5022e05e43b18fb50b16163c742417980860f1408b84b10d8614d4299817908ae195c344876388fa3342344cbd708fa393a0bcc90917e614c42998e6519ae163c344803508e21c540bc9270878b010c3738de10b0a045c1e28df70ed9175e028822925dd0c062b785670bd505e60a1851e8087010c17c818702f20f2c091420796162c7a021c04312122fcc2988533040e31942c980370796317c180876308fe11cc6548c9301721eb43e487c70f6621dc2eb80dc8f5b081c4848bf30796317c3b18473192602e423f8ca90cb20c040218c65006e164c6818d7312122fcc0218c650a6214cc38a852102c209bc63e476392122fcc1e58c5f0602010c63285310a6614740a1816118fa1d8c3e4826f1a051d8e3d980d8860324245f9847108ce32a490d8c92840f18243b1820700861eb46f0830108fa343401b83a1042a507a1e5c90907962fca3d6c7ad0792348a3d6c6f302322fdc4848bf30a6214d43d68397096a331c2398e09041a037a3d6c593023211f4668876d92122fcc7da8e43243635dc727818b1b311d8e6ae85310a6e10ac7114609878635741e78e368bd3))) (q (ReplayFast.packedGroup 6 0x1a4130835706a201bc4f09192886f26d451e92a1148109ce15092db086e01a4130835706a209cc5c2823a84e70a8495287910c9e087c139443785424b6c1308069046e0a1411e835d086e0d422dac669090d0a862da8b8304c214fc8cf80a104c2010404842678542099c42b4b9f8012237a5c5c35d091e482a5c2c04113c12e0e13085b516ff01048ac4b7b88ea1b1a5b9c66916bb032492943558e720632190c32102a20d525aac46d08e2435a5a9c46b1ec12d0e5a18e99072e3dfa5a1c3a1072a3a3a559cf7d072e3a5a35ec6bd0d7215f2552c7e9030d29be09e84d88db31e1c13f840d0db225040044a2d8c0206322dac2610a7e16d411b823d06ba01a4130946702a2275c5168be726ca278a529cb0104e2215a51cc5750d811b9636c86e50319278613f840d050a09544f04a2d850a251250bc95101a11e8620c8a0a8dab03442db443786422512156c6df0de20632060c64f22c24a92034c06904c203049174299942e0e7c1c98ef484e74cfc215426593024b32060c06904c248b49fc85650b2e030451693750532413c14d82650daa4b5c364910704ce417a132c26504e6294c83b429ba7621f3a14cc26100d248b42b28a2d26ea165c10f822b055a1b5421b87a105320a6a156c26504e647bc1564a2d84c201a491680c1008236340484a2391921d0a509cee3072e42924b9c07f0155259e3ae876f0c991e8614d88cf07421e8247ed11921e60e5486e40dd9ada037242bc85707420e5478542a191fa0a8476748fd872a0e5c76a48cf8742440a3e9c109022a061a00bc01715651ee640e93651a311e86133905a8dab416c1339102855b0994139901d20ee0a6476b429b9e02099c7664299855a0a6c14c4437a032099c81843df91be4ec21ebc5bb293d0aee3c482a78a7e193204fc09f0a39098e0e78073030e20ec44d42578f0e1cfa034c26104c60f7c03d82bb04e601a46dc8ea480d3098412b826307be01ec1538069057609cc1eb933f072e3f6c2d88e5111f90f5e6dc8a38857709841ef807b04c64104130825704c60f7c03d82bb054e01a41eb933f072e3fbca1785b1249610c472891dd001e4aa42a886ef01190f5e6dc922a80d3095c153933f07be098c0348273079246847ee406984c2095c153933f13ae23941ef807b1b7208dca1782a504c609fc7db8eb30062011c7f78cbd0fa61e941548068854f098415d83df00f6098c12b8015050a0a1c1eb82a71fc61e8475283971fb6440455242a787ae098412b835d07be0a1436a8967050e0aec03d8263002a09cc3dc85b30f423acc1cb8fef06d2477466c900b0932119c21b8649031a024c3018cb302661a24377857d02b217842ca82a68f73098c13083df07ae095c1438285002a48ac01c8051023a1ee21ebc26307ae098412b83df050e233c88a82bb0c9216cc7f188e50bc2024c1e48fdd0c0a49148bf868924d5233e88a826104ae0f7c13183d71fc601ec95287890f22239430983d1183636e4474823c87af09cc1318261002a095c1ef8285050e0d7436a8967222a233c1eb88e4919f09cc1ae8261254a1e343c48791054a29bc467803900a225ca467c14320263acc467846108da12d48078b97155d233e01a8899101a50943da8fef01ba0da405c900a8e3707c4465883b030d0f5e113871a85770f7c03d82611b720aea1e0c01b119d0aee51683df00f6098c12b826114264cfc5a9862b0c9e38643288b4311ca50bc3c493810bb60aec1e08ea507ae02bc5114b5384c609844eb8b5304e60e7c7524b5384c60e7c7594a2d84c63f7c139900494270f7c1318257050e2d4c327865127d61e245a182a505763a947ef80af145a270c0ed822714260bf47e642bb84e63acc80280af05752d0e1318b4296a7098c88a8b43a3d209cc752839f1fbd2cfe0be8b3b82ea058a587c75f0eaa1bd2537c34306822a1a49bc15902a6061a1e0c605078224dc2668605248a24dc583833087bf098c53783de96131da48f3851a854f098c79d8487140a0a9c55f49f9844e49e24b3c2631e8209cc79946d580f61b54975493780f6181492286fb078116d66c68db885770d0c517426f894e3362131c2bb04e209bc131905d04ae09842da8937267e292c7808397073e439487a85b1071a50bc8ee8e51001e4aa421891a50aa21bba49bc07b06ba005414282870f423c049cb85b300f6164c1cb90e506d2477487d85351eea119c05c8093028617da2dac2bb04e209bc131905d04ae09fc13085b5267e40c40fb8a4b1e02275ca1790e5197a1f4c3d289368b6b01ec1ae8015050a0a1c2d987a1272e27e462384610126008436a8f7512ce11b423385b50b2a255487f90fb0bce1e24288894a93f3005403d8285050e1e849cb835d21ea01ec1e183cd012643b487f86d50c0a47c4922917f098a33d44b3850f066216d42ca8cea8f4300e4028897326dd0aee13782712206098c82e807b04c227e4138826f057640c412b910304fe2c2478082ad85320ab43d04973833a1ee215dc27104de098c82e8257050a440c03d835d002a098415d839507424394780805d19b200e49b788cb155d0aee138826f04c2098c82e8257050a440c107835d16123c0488180930daa3dd44b3802f10f6311c3e0846d08ce1e5c87f90fb02b225cc15d496792ce3dd236ac07b0a6a055402c86d496130984138826f04c6) (q (ReplayFast.packedGroup 6 0x334e66985ec9b873ba41068fd29b7b0f346de4dbfa6323f4a461cb05118536f686583d1218d36de89283971e5136ae6188a9509fe2a2a6d2cfcd041a3b8a6cfc3c9217d367685783cf21510b1e00a82c70665366e86a83cf218d366606581869b2f28fc81e4d938cce500a572ca5b068a2b9256bc78d0de92b3656682fd15ad30c628085031861360e16480fd059535fe3a288e10a390b1e12882c7066135e60f2823691771dbc45d4d778aea180c152818c8d27227c3494d73802a231c374926e9ae31bcc1854d6d8106097a6b4ca77068a2f0a6afd2cb0a413576106900c96733c5c1d09150964f2ce417e8b269a9f23240c64d43913e0632139c2730319236e3c688da94db29b45924d419a663a8c1008fac9a7f19940684d3383ee08341058eb89a6325c40f74d2b8e423c7266bccd71d8a07dc7574d23863e248a68fc4c10a3534361a28b2a9a1724249ea4a6d868a29b2684c70724dd34063b0874293c71d7c4f14cfb92fe39d493f4cf9872206f267ad3a308b625f2298c0730a6132262298c88966b2cac59a4cf38ada15d436082d899d7123c6254c899f924e841c44c7f8f1a4ad2621c13d09a930be1a18a8094c3138427d8a6094c713e45314c2d8e222e125f9c2cd1ba12f5e27d84f314bd1a5e484869694c7140c53146bb8d7616fa5c2c4d909b611cc92948bd8c56444245dc8bd0052032445d46af8d5e049257dc359030d2bae00a80090e7d2b4e25693be95830db406c4a6788da2f5a52cca6705fa296255ec75d0ede192a55bcc2d073e0e747774aa78ac615bc34b4a4b80fa131c1dd4a3f879240d2514c6030319018e5608ab7154e2b140318abc93c3010c51f8186919f233c78049a191c214924aed3650712114c9d048ef91de0c8e17f814886432b4c17e8afa854b16bc36042718bc248b2133c6bd05e5070e08b8b848183060c32a829280d301a41528bf280d3070c19080c100d208a41308a4b242d01a6190835d01821794034826104e21e448ec842712ba089c8d4921701424684191830304c214fc0c680690126310c289802116ca12bc2558c3b12961cf4133495d81820c84138879123b2109c1ae82610bca14fc2f085db116a01a46c680931886144c048815702a2010411981db0956260425792cd23420a0c4c2818d124a1b04484927704cf2784133861312ba13fc5eb4271864203042f285db191209c41138303267e10ac99f91a91ca230bc9f88a2884e30304190826100d2179429f8d8d188632242ed82331302076c96680690506098429f8d8d18860d74060946702ae058492c8b2923ba09c43248c5f031909c69bb93f115d609c415489a098bf129c36085b5921216d2617d3f104e10c86190826100d20304086946702b6055c01c8d5f02de27b2349c6070af90c86060806904c20c8464486930342109c049815b02a205bc67a8077270e0242349cc8901820c84130806918be1a4c039816f039e2e1608c82328d270ff419b809302ae056c0a88c2f19e90c86060869304c214fc2f086510f22317c63f8ceb01821784130853f0ca21e443c48c7f0eba01a403d8321188633cc67a898105f201a462f8693066e104c1548b8499eb25fc4a28c8b991608ca679c19d06ad33ae20989ba84bb020c12e4cd7841a08047d94cd3a5064e82668cedf072e4222667c58f0b26162c80b4cc78b2a242434c4cbf80fa0fea654c5972675328e03c87d2812b042404a4c939b2a48dc1194c8b8b66226a644c0c10bc231fe91b806898fb0a1c1194c779f020e5c74d4ba58e161c3c46a4a4186b2063416c8a4084e347441388f0493c7181c35b49a58e160cd23ffc75f13490306060806904c21ffc4b380391fce275403b8090934b181c35e497d8e22477a472cd3125460e4c7f642bb8f121932133c2a9140902564878094818309843ff82bb11ca1ffc4b3864f018201a4130853f0c9a1d5454c869313c608ec1ab8351026626944be8267174a4d941f48157030d269613089a493c703043ff82610a7e19343c886930c9e259c034835706a204cc63b89e304cd31de13088e5134b01a406089a493c710ac1f48944934b4dd42b2923691cb1ffc4b380c100d2098454c8237047a26941ab835102660c0c47249a5818209843ff853f153208dc11e86930c9a1d5403489e3134a3742638c151121e253c007809098cb19a49294c5f85524c7a62bc78906ad194e3aa86529897010c1c74c3b92121a742b186c08fff03043ff4bff8a62226a1aac73306a923964a2831ba7ce05d49b1856d11350306060831b17fe18ac1e08802863703045ff88e50636485c18d8be726ca099a61cc6bd031930863af831f05e5294e02a81f0878300641e0431b97fe4a943c4875700d2098403d83211b72294c07b9431033a25fc1a882850635294e130806917fe4a9403d87910c9e0ff431580c1066e4b146218a5305263f044c08c2128fd294e03480c114a530be4c08c2185f22caa60ecae51fa22b7a529d2c52312294c4724bff84c203048bb4bf78f0e22525f9c2a9137d0a86174818c81830a8495280c10f22193c5f3842a97af11c48b44bcb88da25725e0c95d08e2457a5c2cb2b14152e0e228851a94831c2c2be49e185522842060c2a125b603021e0c00f078109ce25e86bb0af9030613982a113c2088499f80c0945301a419b82a913422cac51449e184e6) (ReplayFast.packedGroup 6 0x31cc60188b50bc2176c5c0827124d21a2425e8951031626048d4851f936626c20c5ca7520f63d5c509818b216112f64fb86490c8e09c463985e10bb6355c60191dd0246068445a86490c8e49a43448b811aae173c2be86490c8e19a445a902d094e12f435b870916aa147a2e7c6490c8e22d45c0902d094e1264249818d145a234c28fc51f1782173c3bb46898d123cec7424c7384e20f746549035021204549438d3320aa0d24718927f11de416c639835d1d9d31ce8298db318e60e5c4c5505f89064f5282dd45b267e50ba03fc07f0fa5415681a8ca906a60d64829c11502123b3a654c271206a4a1c6545035930246a44998d3328b540b69f293c49d9f243c9804ca9a5e64c02138c09304e203840738ca91dde08cc54c4271930209c45e546138c261a1a664c427071131360d093309807331c484903527a92e060e4873e96c7010c0c38097014600a24ecc06913b127de82d85db20aa22d4626905f20a609ec82089f716c60674044815d01d2052c5e988af096a1d349a086510eba025c1af829896c727dc82d8c4d20be414c82a904104ee485c4d8827b268219443c88c0326c20d7c5b18b81205a332483f4c0384f645e498049f7a0b6313482f905320aa410413b8e19132e09ec02085db0b2e22d4934898120a227dc9a0935f06be0a6469a8ece96c702bc2108c0316c62e041408eba9d9f1a4c5fe8ecf094e124c6c1934a9daf1e245114aff85fa2bfa626d05520b6417c13d82771b3a31343c48ed7116a49a482889f714e9417e82a80410b2e465a82ec7e900bd416e4999054a0b329d410b81ff1d754156119905311de3b5c82a50578d7a46fa82ac2331a6626048d4945aa0a7265c8df505181160224827c7e924b1256e03f895aa083052417e8b989d0b1a24742503588fe288a753c393073e3a9a819cf6d1fbe037c877502b8186248a55ec97d04b605aa15cc65324762af44558d1882070e241c5856d0571009e0138102944722d45114c4da42e3132814c8c92395253624a894c84e309c41194e8f87263a3a812c78d20474df4326501d973e1da280cc3e5030d404e230925318a940363988366973f22d43128627173d3f467e88a9a8e270c9c3894fed97b2146a7f1c60325b93c365658ab9158a37a452b4b55945a47c2080c10116a9245e1c98f0c840f45b448b8206894b12942da935c997f01dc65f4a83810e2a0a738cfe321b240ac77890551ce23f727f1cd2f1ce20f24860902520a63f7614082089a5f0f247734b939392518c4e74b55814e2e4a5a9cb5516a63d9a514cd2f145232ca7ebc417082627227e9c50f23e13f461a18aca9f9b4dec67192f49f73149426b4d9f9f720f446cf4fb9a1aa0f1c8614fb3889a356a7d6c8b514821d7c9bd4f87a4322d8252ec68d0d2a15f252aca5d243e2952461c08b0112230a7c0c90f011d262e4c58aaa9eff19a422b4e018c563802129c253011d3df61e890ae9e7709442be4aab9556270a129c07d04a6181a785c20b042e3aaa783c97d0a413b5e76b815d15593bbe31588d69dcb0c8c55d4ed786c20b1a767d31b03a93b263908dfa87230e440dc47138c061c4a2dcd3650b7114d60d7803f00f634bc3f485349d7316c46254de9a61237a26a0c3f9014e4bba699cd411a6648e2758c76d0af90bd635e82f48b7341e41c484530b720bd274bc6351d2d2b7e4e1841b15bd3a5e05482949d0b4c0c2be4e778b6639da73ac18d091e1b025a3cb47249139c62c2858b21b139ae01880351d15399e8648ee9042a3f4a732c97125dd314e977801b18a5397e06382ce9c9f28b41de84cd07e2061a3d0c41d0f41393623f8524975b2eb419e8be89c9339241c74e4ba76a2f0a5fcc471200d173e2e7834506762fe2325c64b24764e52724d225091d391662d83f69c8704f426d4e4182ae05440c347ff8ece1ffa6ccc5632555031e0638d98979745dc8d48a9897832f2c5e04e3d96562b1257dc069041e4c621dcca2d0771032e06580c715f60b2a71bca2d077d1bd63c386f4945b17f45164d6da72a35b2719c5fd0c020ab2713c4bf08b125063759228883f250420f85369c471a3c1e24e2187ea0fcc9bb8175030627a270fc6030bfe1b9256acad504b52a1e27d8a869a534724694846d22cd386e1f093ff1cf930e61ad8c38950732145414d6d9096063256ad37723412a5e0998d6c9507316c5ec8cae8b9b15bc2e64a6595aa0cf457745cf95060cf454645c98b922a5c2e78a649c1319cc1fc4e05a14a0e548564e01a6e622da214cbe7085137fe35e88c29bef3f242de8542824b1e3409243df8bca0f7a490c047124130c607b934c918b0674462496189f630c218dc2850635236601a896091af4ecc46c48cd8aca235a212c42511992ac62388ab0916322d4458489d916a22726f8c27723f52dfe13b8b7e9bd306549104a7f84ee29fa2a4c62d0a9125ee050897a8f9b00dc9c841a980d206a23a7c0f50e9d14c60e7853085d70d6c175420984121f326dec47527812a2e9c18c311515366e0558186858f0b1c1e790bc858f430c1e190ca826f04dc1634aad9b7a366a349c8b50d25271e4f889c7053e2ab26f1cf5d08e243324c5c2af1315378601c808f121700444854d3f8cce34fa6eac35304f9374e5f4834514f53726323864903012c1678b820d20010bbe1798b051075099e13381ad05dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41561819330963b0c0c1664b139c62461c07b894884332c4c58d8b19163a08645884dc583b641e26dfc5b7114e467a55bc4651b890c866df8321219911f60e7807308f9053e1ae814e95171d5c55b42c997362a2a063c0c7059131062818c40a08706243b7881c8efb05d43be4f1794ea43c216ed155200240e48a88f170b060b7281fc81d07ea18c41c75035a9620d4a816cd8d233e2cfc0474ae3a31245cc5715019935a13ec50548b783ba22da35ec6bd06153f5644e828d02fa26924f4c9e907f5307e870839521f928be51782b3183d34ee20a8d3a9fa30b9418f818c981b239c1fc4c0b86b20b22102c13d04092e761258f3a8b97302c2e58c0c8d071a0c0db49fb87464fb2355c6ab173926de4db89fa87472f9c1d14fada6a60294054838a9f3b227497f8f3a9a673c941009042874734cc9b2856307453e1e251935c988313bc6204f7d840207dc7554b3b87f225bc59d4f77a0ba00a27a3d41b195d3cee2db828c9d97080c10d8eca9457086c1078eae8eff34cc7e446cd8efe1b320f3c1e70615270e2a28bc08563270c15782b114553cb65f38c5b22e53b3e01880351d0d3a160d781df050e283a738c2b317c9211e4238bd09bef0224570c08b0051270e4e182b315c127765df82b31401150e2de805d1bee150c4ee4ba997520cec53b49ab935608da35ec6bd18a136ce5e18bbd254229da6cdcb2b179d355e4b882e71b3534ce5f39365113a4cb4146432f813a29d41978bc099db11b47bb46d5851a05f40c186d4860b08dc182889a995316dc8cf4c8999c6093c1df432986b60e2464488ab08a60e2c2b7805706512b8e7e481eb15c601541fd48e78146239a639c05507f107ee78e81fb207d0aae3ac82aa98a349ec1854c03999a40624e5c415082e272a194c1870652397a53cca7909de2f32273c70529010866273821897bb0b244a882cb018e0fac31b4bcb9dfa0e8487e4b9b8a0213fc5344a9189fe14042738a90971b13845e6432f99c6122c197832d0cda4832599cced1ee12b9647a8be895a304d426a4acd89e6139c5ee4ab78ebe1d9c3b582728197032c16647a18f42511a555c1cf00e605640a989711365180630091f694b322bc92c49c782aa27b24d9c15902a6253a138cab90676295a074c27101d220963c687ad8966408a26dd0d308e211947ce42b99e8e3cb2138c0e90bca1b9c36d84b104e2177c2ec878d19be22d415c84db118e1cfc55d834d04f2485c3d68647078a395c8b78d568f5b12cc256878d2356018a26dc2b901d2179426d835d28b5136e07486db116a136c32382b9096612c41388825033a022c044905101c21fa4014842b014e1eb2412c8b5024a179478644db857203a42f2878d23b2516a15cc0e90bca24cc699420591a6136a076c36d138d03a6076823b136603a20c5d2ad24dd03a615c818b01da493c0ad815d01d208ec412869b040a1a266288148840b436c1e890d6831708140c582b8840b03b415c82050d121e240ae815b29150816076823b040a03b44d9420581da0ae434480e901ce03845c6823b038a08147e88f868d130ae40ce933114b203b43444a598572067452c8d5724d2260441980ed004e312c2b180ed245a08e45e54a5981da296411d922e94b3081411c8aba94ab2ccc1548a24943b0f3c873414f81c2039c0a785b70fa520963c4948a8efb05f40c48cea8d1308ec477432188ca431215cc0ed0d1203b411d89b301da0c843c482b90c9e19345f88d9e8643355c4c09269012603b411d82b9104a37c413d864f23524ab441f8333237e295482c832114b229d45668aab024e005c3be8a1d15a1295653a89cd9efa42aa412c0ed047620944d9c83f1365209607682051aae260411d82b90c9e46a4956898b139a009c4128a1d89561e4421388aa904b0dcc1fe8b931faa2adc50e884d104a295414f92a115692ade1f08d9e857303b415c8689a60201dc03c89670fa5192e03b87d2857303b415c823b107e46fc477864f012609ec4f2883f255a26048d4823b28624f946ab92690c72192c55593af07c2009a325c5451abe39c41aa91f9004d0ae6076823b0c961a2415c807d011e01043278bf1057622d472685210b3623bc9d791bf13ef0ed435e468981da08ec32592690d120ae625581a10f22151415c933105f51a263448cb9136746fc477464b81da08ec92789b300fa192c9d783e1004e2aea325cab70c961e245728d9c936749a41638545058e1a269d781d58c524ab432687891abd03b645a827101da41440ad89b313ee03b445a82710d12414407380e11dde0424255842703aa19243238089115e017c0c48b9b0b2e24cc13b85db1f5a248c93f851e973734cc119945a936703b445a827120a2056c4fb80ed0d12151493280e1021212ac21381d50c9212bc1388647116a02240a588af00be062463289591b3d1a26076827113ee1a2407484b5116a022445786b7820210aa344c0ed04e2062e45a905081db062c1388c73046606fc34484af1cae03b2344c18b18e61adc6498689096a12041b0835f0eed1c260a482fd17411ade0c586b7096a12041b08d9e8d6f062c344c4a71cae45ba2e7c4a7054912f60a482fd1735062e6398c9313ee09c432486471aae31cc60188b50bc2176c0c590792662068425a91bf0d7249a4344927f059e48246b38486831727dc32486471aae) (ReplayFast.packedGroup 6 0x145c976855105de06f40418745069a1e2c39e8701004213f43b292770e0a2d5464c8903056a05444a78f8712962f0407b8219897a367a041c2190106240c54c421981064bb4177855104d2415410c4269a5da41ac4f94219837a13f497685510106240c3c582b520d60864398815121b508660de851709fa020c01084af09560b5c6aa920120d6240c7df93d1116a1e2c3a18d010eee1c0c51482690431020e97681bd12060bbc2a8878b0a2e0d3469281630e861d1c04192ad1446165454ecc6b04f9240e0de88b525da0bbc2a8878b0a2e2a741a6808b254a058c3a28a230b2a303c1ee85b3025e240a54ec1bd0c561e2c1ae8a9d1212193425793d4872316341c84fbf8f16145c3eac7070fa92b0601082ce953b145c3c5873d05de1c14380802109563e1c22f8bc114ed0aa61548a00945324fc2cc8a9c852b0a548b941bda5da438445a82ef0aa21e2c28b8143145241ac7df826114360d34692808b02c61d0c475817d11960fec1c381c90afe16647838a6b006606f43e487b315822772835c51721c62a027dfc5171f7e340487082ef25da1e2c2a881630e8e42ac5f387ce9f7f14fc2578a290f1612ac976855121c222d483f89f305de42947c6d05522ed28a687082ef0f16145c3a28c9924ee1cf41a6834b21c628a4382870100423e1c4a58cdd97823372783cf071f1909a65358fbf04d209d41e3906a93e7154401c89f2a1cb00e444b48d58e7a2c3c381870111a9438e177878b0a2e1d940b78ddd0e79285e7bf8a16a1c310b497650db97fe253c08780e899bb2f9c50f44df892e061a177c2ef0f16145c0ad84df11d50bbe97690db0112052c01f84b302320d3400a85510f16145c6928a810e8a1d0c3a38483127e342c4848707039238c42cc82ef022e43844b88cdca1c308e486ec8ef1b3d0406080842c961f2c3c39e50db82b6145c54090d98212271a7dcc01101163ee41df50d38b2a06344648696a1a300f4117930e9d7b38541cf83931d7a3a9a864c3dd256d0a6e29f829a9c47073c03981ad1c45196e11383d681bb196c05b80dca14b1a6c39890a4848f17e412346838b221a0a863c3d1225d254e2ca8952a18b0f3c1e491089a031d6468050c38c8e43061b58d0a9cdf16c473750bf831a0b944a84f2b844608bc07441af805e503203fc0e701c206bc01488cb00fd2556373895498e74fb463981f281db03b44c54bbb8026006c03840ab809a02aa35dc4930d752b8e2438cee89434624571894d09412c664b883d685434cfc31a82a087b30f647954a3d947a086c1018eba9513063417489f494ef01a458c49f789da2c0c54444e5977a29dc2728bba92f3121c2498978892f125c5ae47138ec61c4c0c647ff93ee1ffa4d0c5451342147285ec6e7130542ee2e693d4a173087c9174fed959e3fb285bcbc30c1a2efa7bec7590ec21cfa70acf7d1c2942d6383878b0e7d123e247838ea163335c55f49839ea64f52268c21f04ee0a32042c3fb010a13440c0408381060604301898298673cbc1cb912a95db4104163468586921a122e5caed1866172a627cc4f2375322e645823c812b00fc04a50aba1560602857c7350e5e0602855c32b1451429e2d391b2a14b30ec0c64f259e4a0b32844c1cf00e64cc4934889a89a313441df493f8ac624fa83fc8c1201941ee382929a95172a2c25050779f5a3cb27bdc23b19b2005a795cf2b040241225f0c3971ef52a063ae8be094f729ec5405075a2e22e8a611c99b1845182e018860a94db4f147d689aa86830d045364f258c6e262274bc3b50af92fa62ba8c30852b336414a8e97277d2a563908856923b033404284cd12391e0e9d1878282ff252454a816302fe397a54ac15112fe0b2a515ca2b15292a0654084fb17d1018e0318aba9e17060c06888e6937f41d44df4d57916a20ec6ab82f69dbf09dc1474ec599e615f2699cd330436080c7624edd9dbe0f4476e4f0787a20f247c449df80d2277a07dc45b24a603eca054f05812605644f64c2f83b64cfa1a0c341185d302e45a80291e0a02324c4cc0b13112e1628d8b9714e6124c5c24dc380d24cba4e3c093007e271a6aec95909a931069668a53051d2e2e5c58292984f416c2434c2396562c7a572cf0706a523d647a8ae497c714a4296852f184d2aa67858dc2952b35747924a8f8a6207ca534c01f026e097a498c585126123d647a84e117c5298e531907714d128f677f8201205d28c66209385152a13b45474405853e2aa2200c401147a101461144018802106c5184a7b89f2140c53d507789f62bda83ac2af28b526fe4df829d13cd41ce070847ca0cb0a7c5b44f199e322f3c27f8be89e3313cc27c8bd492e70a144b94e679cce419478c82131d55419610e82112005417e55c833d15953c1646580d08d5f177c3574931806224c20ebc20303ad3a9e7538f04988313ec620505d8dce417a7e6d1a11f99348e3aa8d228fbf09b43ef4fb38a1e3eca18dc17d0635236e2b988da919b22d44664b8d8bfe2e324c3c085130d317e3ab8c5e8e3706b438d4c3b8eae30ea0b3c52b02cd278e3b389e29aef17fc6bb46af8f1a1aba131c1ad04c525562ca89549263169449848eb80fa23aa691c7611a452bae3c38aea985b04fc616505b82c604bc09a845e9c8b391474b50598a7e0a3c3e74aa380d22a8a5c6c28926c52b365668b8d179d)) (q (ReplayFast.packedGroup 6 0x2bfe07487ce953f1e341ac8d090e5e1a2c34786d71a85241e0ce81330f1a0d6425884b3116a02240458b090fd2241c44b92588efb1df41f94a81a01a3162133c60323ba0f14469871304cd2996512841b181128ce15a89b30125258e66c937718e5247e2ed823c914704540848f808f6311c44b145e98446247a2c8c21101bd111e1ce8b4e8543165464d424581721ec406d42098bde4a0c07441bb8b2200bc10881ba8047008c84a83cf214507e60fc8df88047008c81082091f9609143e081a8848b0a8484885e904123f2c851858d004640840fb80690fae46644168cbd21164f841f0904d006e17e41228005001648040e984b70206157424484470926426a2f4c02320420a04826827f05424244541827904b50a861e490a284e316940d487c30f321f048cc859303ee01a41d08e811cc2228a011c02321422a0485182091f96008c850820f0b0e01a40da87c30f320f24a0a909121160f3c880909480472e040118271214608247e5820d00d24c641e483d108c2424484f816106c6395c5198e2b0aea4f72138c0231b5a0e5c845936504e219541138fc9231226441cc919f1c820a0c13c83cb0542315c2f74271872e422c02e85b3071e4d9401180691b5a41f48dd93ed13f618d414182792376251c4cd4023a1062a7c57f8b3b1dc20e5c845805d041229947aa8fcb00d208348418a9b1f9226441cc802325fa022c138402384123f2c106806915364eb43e487b30066420c977942d06be41f4923862b1c02008c05985e915712bfe57f8b819dc22cee1148b1380a2200a57fd08304123f2c1068abb153f089c54f4a6594ca428a2f4c33b01a9025608a80948737161c10a8cc3073617a2555c5870bd22d02552c587042a0e6c02481ae946f1ad437a4209946e420c1048a9f86be41f2540c63f2145288e66c91bb13f5277e57f89de841304847708209150242841cb8a229503082409083a11dc10826851820914cb0f441e4909f06c64242104c209210628de851827b07a2144c84f4209808228a410490a0945308b49284209a146162c0908ee11452087c810863f04122dfc140904c9453010419b8c6b128648bc2b2821b07a20f2484f909100fa4f7464491f1011e28cc2878d5514c9288e4f9908a943712fc62d49f38b2e08b4963499da35a036249dc34514ad240e7658a9e91c71e248bb488992e250b2175c5950dce11fc1758bc690a706341b38b6710a511ee38193148757199c58940ff81fe020c3d0834d11c61d1423d890306060be42ee84dd01fe170404181490756282c3fe89fc87571e0473881990a82214444483ab05662e8a481c34d11c61d140ac815d08f6005404580890fd2240c2ee85d725ce03fc041925900c208a4117806d118605bc3d084b510ca052404c88471bc641043848a371361240e1a688e30e8a03fc92145dd802a1e1c2ee85e3170123ae0708e3e91c71b9c07f88e30a32260a471c0ff0112022c2ca85e71ea611ec1a688e30462067482e926305de058a471c34d01fe238c932834d002a03fc23d88e301162672471cf5320b91fee59d91f68baf1d5ca52447b81fe0c92175c7350e5e242475840ff8106175c21580ff0bca06f69a0935e81ff020c2eb842b26ae03fc28c893308f503fe07f80830bae10ac9ab87fb1a2606f207fc0830bae10ac9ab834d0b66492497780ff001e0bac555874485d70d3400a85950bda072492882eb17ed1fee1a680e91ae60f749ea85d7069a020c21587019c3249ba2ebc5d70d73165c28b8c6a8baf175c35c85190c521e241a6816f0e02430493747018bae1ae40b7815902a60224314834d002a1c1c38184c50e02061c1fd87fb1d711c0605494348d7318a43c48a1b069a00543a287430b2a072447585b1167e0fea2ebc78914360d3400a86b90b2a057468087431446231c0e485b10bae022c47583fb0916039447345d78bae0574041842b26ae11ea35cc34d02ba1d122ebd2870a2f08b4795448b8b2a24fc2f6447b833a0d3400a87890e861d142ca81c9118e288c94181bd01d20464087808902c6022c177c17d025e238a0dec5d70f120d340de8d7304620c2c175835b033a03dc04480ab030e24ec3af87470d7249bc28c93d485d706f43c48a1b069a005404187670ede18ac6808f7d0c521894313851900120c2c07b819d02a6022c04489b31aae010c2458cee837b0d3400a81bd0ede18ac68086290c4e0bac0ac81530116022469880e901562a92175c34d002a3df431286270012340428c86290c5609f4979825f02b2054c567866727aa08f411a80ab05d615a20dec789069a00540de935f0c9a288c464815d02de1464861926e837b06f428c82bb0f12286c1a68083033a0bbc2b385df0b2a3424937875f0eca11ec98380f720560b3c5dd812288f7159c28b80e91652462423d8cee8a2f159c5dd845d28ee33ba177c1bd0a320aec3c48a1b069a020c17785170f120d3400a808314360aec0de851905de2e043738b668a2f1e2400a8b81001217b2177c56f0bb216bc2d985b101d22eec22e8cee837b0aec3c48a1b069a00543a28a810e8e1d0c2ca8533118e4a0c074890b20ae0efc86e40838f1606f445a808305de1b9c34784fd8d162342177c1bd0a2e1e2c39e8083116a09a646392ac81074bb40de84fd0aa21e2c28b890301061d1439e834d0eca09a40878c7084d3) (q (ReplayFast.packedGroup 6 0xe44e38fa70ba60e747cc93af023a04341f489371f01174e0118f43006e074c7d48053116a18e4674803910f61f0c3cc85d30b3a0e341c780f914aa3e6408e83e9121e21947c047e380463d0c0e98fa90c721afe01b858700d2083c73d933528290f7e2c2821b0fc64674a0a40c780fa22d401c94570fd224da011c9d903a63ea41ca8f830242008ca3b80c71f323eac1ef861d08560f8454040c78046074c51a402393b2074c7d4839d007a276455e822b1f322a1c0e98fa906fe2b347b3806d1e9606ac674810d023a0e547c186bf07d219040c382d50276031c0114a8783a63ea421884ab19e22a1a566d33f086212ac7d68a86957b27640e98fa928ee2a1e1ca8f8293b32a1c4ec9232953f0f0403849d9950e08ac7b3853f00d2074c54f8b3707be19344ec87f5164d2a7e0e98fa90c7e3eaa543ca8703ea08847a58fab03a63ea42d285810c7e174c43387d72332075c13b8f4e950f262c01e837f17762a1a477c3d511dd2a1e77782b083a7074c542cf9914ab0f3c7d548efa3423d3a0e9cfab03a61abea0383d11f4d074e59d8fab150219243238fab150a3e0c7a58a871776162c0e98f43007a3bbc52a41d3921616ac0258069116a07dc01b81b503a61f0413f828123323d3c0ec860504be0b4c35788ef02423d9a543c5ab009601a467481f5045e08c42ed85e11e863d9c0da83c90f823e3c8cc81d91a360b547a780230ec649aa542cfab182a2a061e48f8e94ab3eac48580ed07920f442588f8f1f4e50f401c8fd3011d294e01c921893a709c47a549c787a23eaa2b5cb7d142a0fec3af856a8c3b1e4430e499f933e140c27c8a84933f2a1c60d491f867a247a4b1d0651421247e5ac829f13fd241e0e7807327ca015402c893691db05f48bf903e904f08d4298882690a729d414c449d893a043482a82a48efb060c1798a528c970ce486c4291a59a0a4448f81f28c5f3c9c1cb912289c3418c1cb8ed2820b046408b84ed02aa052c082933b245e22d419c8d9512e2192c457447b8c5e11ea082c33909c222d43698105171e4c0419c814b02aa022445780430e9d1cfe373869a8da70c94082c119067200fc08280e920e6228a31bd3e525dd17f619c810489db0ce482944e180ee328a22dc7570ebe1d9c42943f582ba0fc62408e5727a50d0e0ae803f23290ce619c835d171d0c3e1878b58867301cc0e78117023203a2198c07d1c350b760a482fd174d0b6e0f1905684af0f548fb416ba7861654332889e82bf2c5458b89d316222c843698b1a826f04dc5928339176504de38a834322d904ae1a38136824b22d4044808b0fd101fe27084ed15ed018e0998359116a12cc25684b1024a038407387d30b6e239c031815f1fda3f3422d816b0a361e1c5918a9f00fe015466f8f2480c704941ac8109138e12cc45a812501c204cc1ac87d301ce239c9f8842b0b6e04640848117095a06741a3847d129e337c07480570256018c3b08637230e0cc2031c347026626246248062825712b425888ed09661d5437186ed0666346413b8acd05b9018e1a3835913120634a568fe3186a08cc031412589660494219842b02560d640998125096610ac12b89d5014636e42598125085610cc3148133033a0d1c483816284af0494259843301d2496407a84b3024a10cc0ce84b12662095c84493d703e1095e3c685d90d624a6480e8c58824b12c425684b3033a095c09283f105b60fd4567851b157a149e7d6937687eb12c425982db033a095c09283f50a4e146c38884ad07e205ac56a816126f5149e099834b0a222c8c9f9825887eb0b6c25884ad096604cc1ac819d07ea146c3c3870719d50fd609284ad026606741ac8c4b0ade336466f84b30962095c1f88711133e032a16dc19d096612b42588257024a0fc4099835902c600849d1834b05b60fd466c8c4b19be36a21fac2b5033a008425688b526ee0fd48f885270ada38cc2fe933112c62bfa1fac53f07e50b6e9d182db07ea316c12c43f59ba249843b091f107e50b6e9d1835919b2312c722863115022f0416d43f182660d6422d8acf07e2008422c92530e2225f4974856f18962b521f8c45b06b2347c28d84bf066a0fdc12c8c4b008615b49b1903e84b30fcc5c683f4824b095c25884ad09660fc422d8259024a3fb212cc45b00420ad422c838b0e2225f456a92e8824b049412b83f10e7e060c25684b108b62b3c259813306b2067468f833512b609641569259015631fc551473f895a12c422d813306b2067445a89e1124a2d745ec897d0ade159c56a816113090fc612b812502660d640ce83f113aa0d6409989e11a320aa61548b1487e3095c09284b1095a0d640ce818307e20ad44f6838b0072260468c86eb178229521f8c25702c2060c25884b302660d640ce81631f9a3c14519816b0072146c4c0870716460a241564257896212b42598133033a22d41a3808902c63fb4045845b0fd225241f88fcd02d6146c38388830156095c375898087e322d40ce83470112022c3f48949095a12c4099816309663fb422d835901520fc439f851b0e220ab44838b8e8e7f04cc3c385110e0e4fcc3be43f18eb21d841f88a7311821cfa092c4b1095a12cc099819d116a1bb436d8125068e03fc04481631fda022c28d845b0fd2338c0b591e7129209441f891f6824b0d6436d88b50a7e251c0928ba522ed) (ReplayFast.packedGroup 6 0x12a4218425780e6165c4f985b10446074c1cc8cd913224a0c8c48fc90c9212649668267128d078e4148f331eea162c4b38f730c7e0f441e48b7f1ee23dac7a681e31fba3d14483821f15f9078e7ba896707923dac03e806103c608ec4e041e380e6005403088291e663dd41e88f7107923dac1e78f6d00822fc403e808f02a605645bf890715fa2c5c12b81e31076098c1f289b284af3dd44b38f7307a23dc448383c91ed618fc9f681f31ed215b412b83de962f26048cf4afd98d6158c2b28b1703dd259e4148f331eea0f244b38f6a9383321407480ba92cf01f44998223125732144e948299eea0f3c7b68069041a06d43e487a507923dac414887387a23dc2414c031087232547b4478f844649e23b7d1cf15091d761cb89d28dc701b4091468184923e72202c78f0aa90d761a490b4827701b4037813a86b7077479d43598dd24f0a19cd2f316190c3e06a916a82df0e848ab40ada62210ca039c0730b821dbc3ae835d0c9a2e3a039ce4700e60ce41ac80ad02de1a04187840480e71b8c039835b06ba37bc19c8359015a05bc6b28d8b0d020a0460c8db086b30ce4414430f80e60a041ac835d06be0c3c6c444058d0235842028d628c8301b40378028880b01cc1ad835d03fe0b543208517080a2702371c33910e61b8a340c22d0d0121ce495816e8dc701a403983391a2a05bc6bd827b05022bf2340c35b1ae111de33284768b8b151423f93af07ce171425a86e70dc619340b445c588fe151421c8493275e0f9c24c85c5013e0fa42198aaf27de1a04074811902de27cc4b346818eba045c0b790d10c9917168578b968b071d9c2a293af07ce33ba0e6c87310ee21bc2c18659039a17143404b378e5e1cd42984b278b662d1a58dc49305ad2c663248647198d19162498644962f2f9c8fb4b0980fa0f84047842b108a0eea56dc0490b56080468d4ad588e60202322c4731c4e007c3224acd8172429a512cadb055e289255ecabd073e2f8255ece8f1d252a1e11693489017202c79c802d1d551ebe0a4873b89661e82309c54502c21cea2c4c1c90e85152e23284bc898721dc45044c182860362136c08f25e6024a06ac3c901a907562a587350a4903561e7913107a244fc3098f8b006a15140ea814302c243ac1368ff904ea340c3e087c90f2e1ecca2f80d901aa4514230836d08ce001c059913928a6199416b919b09822e14244910d06f60f549d7426d828622d40208b7f20d2130c8a2847f16fe41a413685f90a8a184c7c580350b164ebc21986390c52162489c84670172035c3d788710c2a1c549568a728b13166423f866502ee1932261c16121d6050c3098f8b006a162c71684710e421f7c6fd908d22724ebc067867108e6239c2c441d587a244fc1e791310c263e2c2c580931cae2a1c13085451c5a07548a2847110fe22443e49139275e10cc3d984730c52339c29280b70f1213a4491908c83ab151423f8e4d0a3a1cd43978d030f921ecc55e8fb52272130c0ea4abd88fe1514716836d275e10cc673862901720d9c0c69139092a12d2543cff90082023c03c81d58a8a4ebc0ea84328e771cec726461382ba00fc71688a28b13056424b893688d3162432c8469148a20dc41687cb10fa184c43f426d84c209b428990ea8ef31d9c3bc409586720252542c58528290a56054829491d70f3c863476b8ed62c620b2c78b02c90ede07988ea8147028c1db497380aa25ca3b2c7651a45257e01f808d02aa0ce44af4305860a08f2197c337065d2a062588c5e94ab1d9c727425384a6024a51acc53249127661ae8e84929b253463247798ed630ea0b3c77902cd0fce45a8dbe8313109c314879107e60fe40e88189014619a471b8473092a4ff20b2c70502c9274e5b68a00938f03fc4c7c7892045262e95688b50f121cf434688d09277332425a48bb815622ea477c3cf079a0f0c8a0487b89323eb2435c93b1595202e01780331d251f8e2c9858520051b767ef8cab1ed91abe318881d02ea05f41f985b10b7a410c11a90e48bd318c440e817502fa410c09090e50c620fcc2de85b10469174e31883f30b62193c1fb8b8e81034f7425f8575010211746b380c880472a147d580230d5d10e61f093ae873718fca5583de83a7165c2f441b387c239f2011c0231f1e0f247d540239f5606cc7a181d30c9e2dfc7a785f9034e2fc4326879100fa3ea42c080231d3a086c31c803107420f447d3837d1f0650541ef85a310ce21ac1ea885b0f2e202c1dd93cb06e212fc21c8fa086fb0f8421541d380fa06cc7a18fab004633a42cb8517240a0f3c7cc864903a616c41f0877f0bda35b436e80e883a706cc7a185970a2e01f47d580231d3a0f3c7cc864917e248146748f83072e0f447d384c50eda17b44c58895188106ce0118e9d03663eac67483cf07923e647c781d307420e5c7d48f830b6239bc9f091dd00ae0ad49f28e4104f9074e7d580231d3a0f3c7cc8069131e083401781b907923e3c5f8807d0f8246643cb8ce907a23e9c26281d31f5219240c6839b1e96011c1be8f831cde2ec402b893727c90df62d5837d1a3623ba1cdc069131e3eac0118e9d041a00bc0dc83c91f1e0f3c7cc83d11f4e074c7d487c90f4a241c73791d31f05074e03480231d3a18e41cd89d322023e0a011c7e300463e0c0fa94768047074c7d480231e86161c67487e31f06)))) (q (q (ReplayFast.packedGroup 6 0x269e0398d7684e701cc139469780e61a5a4c8c07319d525de03989e086ab01cc1aa497580e6312a2dac0730b6925c60398a808fa701cc3e9495180e627524a7c07317fd1b9603986e4929701cc557494780e6283a4a2c07312e1249603989748e3701cc38d409780e6025a021c0730085237603988dc86cf01cc1b3492380e62542488c073129d243e039894a921301cc4a2490380e6249245fc073124522f60398910915701cc487466980e619a244dc0731211225e03988aa912b01cc44d486580e6225a419c07310651dc603987708edb01cc3b6476380e61d8a064c073019100ee039803a8c1301cc304453380e614ca1e5c07307950f1603983c490c701cc432436b80e60daa0c6c0730319061e03981868aa701cc5b941d183a23d4c97b84cd0aa6074426f870f81521ad226fc07309bd1ad64e9836d143d07462138d8f03a21a469f293c686df01cc3c487050ed90bd609085951b460bd218fc073116a472c2998a5c8603060c43141eb80e6256c12f41e583ca1bd4184917683cb1bac34781e5038a2d3435a41e580e61a2c3478787060222d40f28761114e0ad44fa41e580e622d418087870d1e1a2c1b784ad0d22388c0c684e703ca077c8bb41e583ca07ac387806f063d1c3e0399197047a047408b810d121e302a0f2c00f03ca01440e589e50d6b01a454d436f80e60b2c9fb87070036063445389f486030c04481431fa7f208f2180c301060e0c7c3c38b9f0c990c7e03988b506020c7c66f86b50b66240c463853315d50c0644a83070d6a264418386b506020dbc4814301920601cc9478cdf0e1e1bb418083070d6a22d42ef88bd1c6222fc44f8981146a251c301919e917b01cc29f8762860301cc1148bbb059e248c45e83008e1f25dc18386b50e1e264656b89028e1f4a3c16188b50e1e22fc481470f80e61c3c29f894692ef4a3c1618c8f0a7e16540398367255a240a18fc31f112b4a3c3338ac100c6024a18fc31f060e28dc1ab806306a10c7e376853f00e64a3c44a831f0042248a4b3c073033a243a481d177274a1f3a475c2b9152a005a46bc073128d046e039811b16191ba637490c8916f004400f83d88c0300443004873868e092428a827c90d330bc2154829843e09f228ac21f038206fc34042ad80e60ab20cfc19f0a2a02245648ae08fbf22d4050897713011f0e2a28c1e8e1701cc0ce89a68da712cc2154601803e2e722dcd36503a634622a5d0732601121628c819d01122b24931808b0dc600a2223c22305190f6645b88d6873b20fc1ccc0730f12353c326418180e62fc41f08103085618044f084990a9e0602081c3e102050e4e21580ad07f50c9e039811d112d080e039811d021a225c0998f80840332bc4f441cd80e627b20e2c1c502422ed40fa81c5007a22d44858bbb00e21fa4026811d039a3cec4df41cd94fe37c413b86ef255107167e081f5039a080410181c508e201049dd8902840708040e68fc103ea01049dd8903020a11c474c4201839a3f040fa821b040201049dd8903020a11c47a441cd864e073451e41c59f8207d410181c51d110c9e7e081f52589073619380691f8207d41c982030082250c63583d927763adc2b2863f07920f4448185f928863afc6998721039a01f46d78ec287270c9c7e081f51d8e01041ec93bb01aa0f44481894318d601f469987211daa1594642828123e22da42868b5e864f01cc7e081f50436080402092c5205e41240e593bb128615942b3890320361f7c80f83cf207603541e891f723e234cc1f28ce31cbe359c167429b8cca2dea12cc0412775071636981c4817f01cc0aa8caf1e8e0a1405f847c83ff11cc71541d7818612120d9c8eb22660f1c8a941a9a6ee096c12c41778c524ddc6a0404b9eea012c1e78f6c8097078c746804b06fe3ccc0bb8f730096078c7468f750c7e1afc7b485bd036620a20bbc1e31d1a2cec025cf451eea07fc7b985a500963da40bb8f3303520f243e087c31ed61f5c8cc879903ae111c7a693e11ed905de7ba81ff1ee618fc7a282030b162dfc7a681771826219c131c7d72332075a0bbcf751e8a07fc7b983c91ed6012c7b4839d02ee0f847b6417783c63a347a281ff1ee6012c7b4947704563d5c1ce8e7d0b7244a46788f6d0ac615bc25684ab0d76129c2188f6f0c9a152c0bb802280973dd431f8203072a012c3b78a850502219c7a6879710d20f241ea826283ff078c746812103fd098e8d08f6a83ff3d140f18e8d1eae07fc1318f3303521f048cc839905363da40ec82d305aa3d4419383930ace259c5dd82cc864f01cc7ba8f3303521f047b4804b0b563d5c0ff83cf1eda466468d8f4d03b20b547a8856d28420c9c3b686490a9e10ca1c9cf330e163d5c0ff81a90f8246640ec82d51ea2012c2d58d1b1e9a01cc7ba89d307263db4a0393af0c5219241e4876324d63daa385c8731ee90a6e0f18e8d1e8a3d5c0ff82631e6606a43e0919907323dd424f94770b6241e414d82811e9a259c385825b10510a6e0f18e8d28ee0a6c4b3c5e1171d0a6e2d88f5703c63a34a3b80690e160a6c4ef470b83c63a347ba827d25e64ea4385860510530f247b5470b802a15f412f870b14d10e667a2827f267e32f472a8f6884c7078c6898e8c83c7005403088291e66078c1cb83a1073e3da47b98f6d0b6227cc2cb825701d2179c5c7933f1f5a) (ReplayFast.packedGroup 6 0x12cc25e92a5044e367a0bfc4af02fe03b40a881330a8a03ec5d2819d240212ac2a781d10966020c34d89c304331ddc5d5833d17a905fe14180ed0a8a03ec5d2819d240210b425784ab0a9e0744259808312a224244bf817f154e270c10c428381da151407d8ba5033a480425784ab0a9e074425980830286060c59f8283169e098413d869b1386333c4f88f0714d626745a04283974a03b40ce84af085a12ac2a780fb03a212cc04182830d36270c53b4283814a18ac5d280ed0a8a06740be818311562cfc25784ab0a9e03ec0e888b501160d1c13c8029142e4a9490b83b7058a2cec5bb87de83a3240c53f83eb085a18ac14140fb81da153c2a28ba5095612cc2578083033a050c09a8845061e03ec0878909115607444fa80b300360084130827b04f21a6c1f1842d12222e0490b82270cb6107c26583e7999e0a521f1c4270e1d074626a83e51ab903ee0768ba5108a020c0e885450a9e12ac25780fa861f1d845f88b6483a312bc04184b30d3603b42a2819d026a2e94422854f0956050c45a82610116022413d8279209e1fa46678b4d12a2182401480b308aa0a541f281d11ab90a567838b8d14d507461f28bf1099610b4488818d1702485c0ed82a481f700841a88cf527464b8c1f189f481db12ac25984af033a22d40e8810d024203b428581351bb618243ab8755007222ac401802909ae115407d8aad20820db425e40ed895e12cc041869b010612bc25984ab174a03d407681d1033a04344558295187a3d4c2f783bf08ae125c42383e717810a5604184af096612ac07a81d102420674086803911560a5422c8457177615d42bb83bf058e410425e8d2d28660b7214ac4af09662e9407a80ed03a2048414a8b7f06fe07141878d2d1722052442386c909b50c3e55d89d31e5a1e745f78aec852b12bc0e8808309662e9407a80ed024206740868039039a09840a189dd1a5a2e440a48b2f0d92105c5ce92350172452a0e8c1d101da12cc14a8c3d23e217bc07a830f092f3cb433e430f895e0a540418ba501da12cc187895307cf211c204857906da42da187c1d101da12cc14a84af1ea612ac22b8ba50106254c22941d1895e0a5407684b3187a142c09a8ddb0eaa2d9426b81d123ed0a5607680f5174a12ac25984af010622d414a88451bb60cdc3aa8d1916ca01f44eb808b209e0be40a48bc317722edc85b872c852b03d468c80ed13ae12cc4e980f51e5a1e7404184af01da0ac4a1c8ba5033a4154820874f145e0a5403488b507ce022c18788cb02c62edc13d84ff15490f9e163816110e6392c50e9106852b12cc2578b6285072e1c96f845881db1e4425984af16ba4764076417fa11203a207ac08301ea1514255819d050625d4285854702fe0a541f785d2852b0674255828301ea151c041850b008628b42a28cd902fe39144a4890912a2049457f428382a603d20bfcb690712225c099922481eb12ac0ce80f502fe05f41f48b6882ff12ac07a81030a9e2e9425984af010606740bf818712ee25d40b1899101e6109c1f38aa7050627d45e08295143d05fe07a854f0956020c099813502fe0e24912889682ff03d42a78083026a0f9c21384af096605fc34b84af095606744818ba508a72f04423417f81ea0f9c2138ba502f606742a784ab010604cc09a8a2d00a6048c25789030966159c911818d141e0c0c34d87d91782172c43d8b7c81eb05fc5d284ab033a03d4086805327b233c42b688ed030e058c1f780390d5e09ec0e6417f833a15543ac8bd3095633645d284b3095e020c229804300ae04d4481817f103a39148bf88751782287a0bfc4af08a6015c255819d008604d448182b5021e15543ab8cd9174a12cc04183890ac615bc553817f178231444588b9e88a712ac1c5838f0ada23b425784ab0716043c0ce8bd30e1e061a07ac19d0aaa1d545d284ab095e048c4c0926901ea4774229856d0ade40fc24b84d723e12e960a5815d095e038407387d30b6e2e945e986b4974b22d407080e70fa616dc4738119022e04240ce842d01d225144884aa59e5240445529124973f2d7c14f8a04973b3e548ab90030b1a2e360198c6696db22d42db824b16d908068b98200970b00e40a9886497031e443264b7d8d3634a450f4b7b916a01bc036870a96e722d41f480530e152db63f4818696d3010c1c54b6381061a6a28ac51516dd26d64da82af14bd2d769a086508773063438283b896b342ec5aac78914a916fe3a385bf0b1118ce319919e94970fbc4a8408182fa292c66685751c1101ce0398080963301cc58c4ad580e62b52513c073144d099e039826688b701cc22d429180e60a42063c073018d228e03988a2936701cc4d94a3380e628ca4adc07312b5285e0398a16969f01cc6384b4d80e64392175c07305d52d1e03990d2911301cc444495580e62552570c073217d123e039848e894301cc2504a8980e62a2224bc073092d1c4e039871295af01cc6454ac980e63f42560c0731f012abe0398bdc929b01cc4a64a9b80e6300a182c07306092a56039902a950301cc8064a7f80e63dfa252c073094929a60398b5494ab01cc685493780e624da51ec07316c528de0398a54946b01cc7324a2d80e63922507c0731ce927d60398c6493db01cc72f49e980e638da4f0c0731c3d277e0398e4093ab01cc6b649c180e628b21dcc0730771)) (q (ReplayFast.packedGroup 6 0x7b4295852924320d84130814302b637cc3918505083e340a12bc343001a07e40828241007e07b473683c91c5248641b0826102b637ac8eb87c1032220b41cb825683f30d0c00681ed01ca07e4285882d04af12f4a2c81ff04ae0f44318425783fe39b472983c9092e38a20fcc343001a00c40f6858f00c222d40ff87ab0f82201444c8371072e07e412084bd0a1239b473483c904ae27cc26a8e288a13003403088b503fe0f441e38e79126a38d412b84d581d2384225ece0d093f0f4470b42419a2e0f4469041f990fe0984a3080d881cb17ac66d400d868607b4006846b097a0faa006c8b5068607b40fc8e6d192e003466d83c91c5201f41b0815b029605543a28deb00761c840728bd4801b0d0c73681ff03da00d41e48e2900fa294c70d82611c1a00347348b3b1a9a0e2c40b87cb10fe344c68b41f98b960f4465081ed07a2135473c8b3b1ab200e4069858f0242373c1208e170716205c3e581f91a263482120c1ff116a0d0c2958529182a0904029849f090e310c28444d583da00d41e881ff001a385c0908dcf09aa18c672e80430a8d183e0218cca8bd70f4467245cb87a233942fe8ca08a8f0f1c71a450b872e01248e387b089d738a40218e0c87db325c1e88ca086870fd40ff83ed0a16172c03e8439098a0d0c62e839719890d0e0ff8bf10a8a07b42958471068613ac1ca8397193a328464888d7148a11a44178c631022165c1c5934718d113ae0ff843903da14ac70b8547148a11a44168cff10fa01048de8dd902c213aa2e5c50b07da07fc2a281ed0a56172c1e48c8719960e5c1d084711bfa38bc2d8860f1c4a2914234882d1a0a21f40d5859704ae27cc8de80e91bbe324c2f5460f8a5a14a423984931851172e28581ff07da4ebc6728e3519420e5c1d08e171cf20fa42d891dd126e07b429593e501264f1c1308e5d148a20dc41887cb104221fc03a8d2116fe3602285c1ff0072031c090810d023a2b040b084db0792373c1af8df289b736ec1af8dde87db07fc2a281ed0a5a14a41f680c71822129c60484710b3d0fb60ff854503da14b4294850b07da172c2a384391822136c24985d3879239722e5c1ed0a160fb40ff85450ba6172c56a8cd48b9711c43d883430b9620122e9c1ed0a160fb40ff85450b3e11c43d89473100a11cc2e5c797009232422cfcce50792332a2a3c1ff0a8a07b46628e071c2e11c41a183c91bf9142e018803518b9031ea2b80c700be0f9421543438a5614a423984bf185507fe0f6850b03fe119430b847106861c9a0ffc50b03da18842a3863b0b96185c2cf83c90c324f742ba8e5703fd172e29583c908d218641b187268a8f142c31081ed0082172c30b85470e4e057445145cb8b3e01041e48d350c31167e0a1815d02c21c9c246872115621a9423992c3079218622bcc3c928ae18622a3c04128b220b41e4887d0c3246f403e848d04f64732285c62107a21b2a284c4ab18550e2e297852d1081010e24983e107162f8c48e85510085136e296852907da51b460844d5a8b21964416887d1b81132e1ca83a11c1a0cc464b44bd822e325a24bc493020500361ca800d08ab471c9ef441f8f962122109c21318c6087468e42138426084464e43eb88d611c466d43e3872a4f7a0f6c1ed1d050b161f2895084bb16040e2941283db097469383c903da38ea024c52f0a5a01241cb837a84bb183c1e48e3b04ba16341018e1d07a210e4739426b80d208340dc425d994e00e4307825d079238ec03e83d11ce6515456a80231cc6340c23387c1105a512a12ec26104d645646c3420380d200dc297852d041a01241cb81b90b3e0dea100c63f0d7d07b603e860f07a239cc0f68ca71c363874082802315aa398c233944b0f3620245ba8d131cfd07b61e88e730082162c03e808f0062183c0ae802315aa398c233944b0f36202421c8371072e38720e8c15902a618244d9417f838a344c0fa819d02fe00e40a8886482ff07140fa819d121a09f404588650266206c54b943d0c06235a07dc6ef13d903d609a805f033a1424677838f07de20ca076c0d522ad017e076819d095e12ac2a780fb03a22e94259808300be1a6c4e1405f84ba03b425784ab01f605fc213805f0fd6287a02fc25d01062e94076819d095e12ac2a780fb03a205fc213805f01ea313404583271006080c02888c324fe1d9c68740f5896612bc181869b1386007202fc25d01da05fc213819d095e12ac2a780fb03a2151407a8ba5096622d4045808905061fa48b9805f03da2cfc5bd80ba83db022c4ef8151068e2abc785405f82fe03b445a825d0112022c3f484af00be0f8c4ef405f974a022404588b5209e03d40bf84b3095603b42a780fb050645cc3f48545033a058c59f813311960fec100805f0c6220a40f64283a3e215b4141425d81da05fc213819d174a097407b88ab1b723e3212ec0ed02fe109c25984ab01ea153c07d825d0f9d0a0e8f88a3914d10976054917318b647c45348633147105fe45a828301da10b40bf862b033a12cc255854f01f60b148cf91a907d64dcc07b870b129225fc952943d011609721f5c42d0c56020c952888925060f740999223054a0632162c0ed085a05fc2a792a5095603b42a7819d095e03ec0e88ba5010625544e182c4861f15942ba89a711a10b1625780ed0a9e10b40bf828323521d2c2a280fb2402) (q (ReplayFast.packedGroup 6 0x1049a18969232e09840008c9d18f604046378ca1053604643d5886f0b0217e431f8c9118ba185423380b9006a0d1406b406b88ce513444c4001800207b40068467031201ac14d8e5883130104006843b0536351a035c3a10b0a119c230802d001a25a402093bb03ea16640d280470b4a01ac3d387a310da062432b866510ba291c2fc8d7483db00344b48041087604146708cb1196e33942c283a10c7e3f72000c041001a10ec000810519c224c46584001801a01044b493bb087607d400180010742384c37b8d531afa39e41d1828107922d7c71783e10206128c2154001805a0004406889906e2162c73c4001805a1ed43d3800100d504060068041087625a46348c6f04c63282061c8b500721fa4586805f16e610aa003c00d0a5614b444c8805233220b422080bd016632ec9fb82d305c6001a024c05b003600fc0a5815514790016062803f000a00a40748100800b00fc062930108fa0242001c00d018600140018475009216543738955072e01d41f6800d007206ec04881ed011d01d600684750cca151430993af0e5e1cd425a801500e901260028049077906c6059920f195501260028049072a0352024c003000a01240d88395072e32720d8c00d08ea1e52024c0c300fa00340018475000a515c6dc81ed00920ef2072c0b317190126061807d1b720034001847528ae07b41d38005072a0f440724003800a030c0018397192239741e48e25018e0f4472940058006001402485d31c4901260028003009234442c982031922030c0638e5307a23972024c003000a01a40618373001a06ac02085990482389403e8bf11cba0f447298545098a0d9c0d882771aea031c6488049102e1e5c3cf886715b64fa46a38e590876082428b878e836314bc295852d0a524b645a48b3d03622d12120c003000a174a03ac67307d500160068475018601d401c81bb1b72023c130800503db03fc4aa41bb80ee01e44a8400583da01d406181f90376347400684750a5e14ac29681b526321f043cb880f06f60de4a2e80050ab611b41d980e4837714b41bf8b7f1aa620546be407583da01d400684750cca1a7437586e71b9606ec64e881700621e9c8e981f518d6084a0f6c075001a11d433285c10b0a168c1f1879710ce07b434e81890d861bac2ea821319ee396c63a41ed87c61e5c43385a30b8201d400684750cca030c1b9803903f222d454292410c721b0c219842d2782020c3398cbf011d0626006869d18d61b0c0fa85d481cb03947174075801a11d4061818907c6207c03a4189801a165473c80d507a203960398e6880eb00342cc856508ea199406183e3102e1e5c3e58805031234843e680751c6a01f48f891f701ca13341f2846d09be33940aa930080eb01d46c0807b1a0609842ab8db9194106261f188170f9600342cc80c307920f440728e291a0a184c6ef82751a0503961f188170f4e00342cc856508ea030c03991f123ee345c26683e5006e254449c83ec8187000c30b80c30aca18841e4861907a24f7436540c38006185c0c486ff01860e540f686f68187062437f80e50f2e219c001861703da1bdc2d181f924821b0c06141f983ea2c4c0e240c3801a11d49e08621001a11d433283c9018507b600684750dce4f0431083c90af2186407f8a5283130034001861708ea0dcc2958529072e07b437b86e7278218841e4861907a201f4365872f0e6a12fc45e8c1703120eea0f6c0490f2e219c1cb800d0006185c23a86650b4622940068215043a18ec14d869e81cb00341c583e308c9030e30c83d100fa1b2c25f81f927f9001e31e8cb08007000c231846708c210d400380bd106e20bc3e5881108a9001e1b98007072e039406180490f2e168c4338397198233920d8c54902b215ac54d807d0fb5030e006852f0a5614b401f83f51b4206c48c080c31c72090415f93a311ce30920ebc00d0d4a075c36540e581ca0fd40068e691b42165449440e5801a14ac294872719c232ec66d89550b2a1b9c0d88545275e1cbc39a858304ae305c2a48272800f001c62e83f5192d001e08b872719b6031c2cf4003800620144068797105a1f2ca25845480070034297852b0a5a07b4a258441087e002c00180070abe15642ae865706e20e041ca8397102620841d980e518ba417464e40e5822e1c9c66580c701c907b641b882f0f9620440f6845587c60e2c006845528ba368c08b8cb088ab0e2c0248c6918ba115464e83950375115600685950dce4d149418ca118c607d401b8bc483db20bc408838b009220dc3e5800d03da115464e8c690b2a1b9c2d992831942179c0fa85170b1637e4631445583da20bc408838b001a1154232c6a71b461bda22ac1ed105e20441c588370f9611546a9837f00a23474401859303ea37e222ac38b167635641e483d11a7a031c00680490716325c6d18d4c883f119ca2543eb892a06321dec3951cf10eae43a83bc868714bc295852d0a5230dc2138c2484af14b42948c110a5a14a41b68c2884830eac5ef41ff8b2a19241b5876d0bd906ee9ef81bb193902f632f80bd1a8907e624a873513d107b61ca845516e9044e2e2800c820f023c0838113115506ee297852d289100360fc800d068607fc0f6846b08ca0fac7368e53020a345c0dd87c10f2e01241e484ea837706ec08c8dc683f30d0c0fc81050482095c1e88547007e) (ReplayFast.packedGroup 6 0x8e40a7819d248a466c659856d0aca15d4916814d043a129c2f3845f046a4614064421d804211720a6c0fd0e8a0534203821c829b053407080e70b6e1f4a11cc19d01fa22d40998b230696095411c81631bea22ba12bc06f0399094e07e818924ee190a11cc7071919053e3c388d481fb08e49ab8aa3029e062410180ff14a2058428c8511116a4144044810d16f601b47af80290152220c10180ff031222d40418f7d0bae223c23d8de50dea12d46c180fd076e15f40ef86ba8473058411c818884834a545c54239a4861094937421d9782276a101c203069a08561098aa284071d14101810f126d080e10a8213040606245518b8f01fe0a145a842158426080c13e8aa284271e240c488b5042640a44648dcc84070624116820304271e240c590610c99080e0418433043a062410f822d0456084c04182151a32080c1a692e7096a0c0c5c78515267e360a101c2030f9d08760c4821f045a08ac10a8d19154606241098083069a06fc9738f7d096a2e3c24983b707b108564e989d7069a3df476f421386120622102d2830d7907f6142871a83db34e471e41d784d2235a0c4c189036301a45634189869a03fc0c58324828b21944c0411381ee1c2a067c3e9030d03362358cec818b2994209946e817b135c0bd92690dc601bc4cc40758f1a1a3c45a84fc80d701dc03c8908808706ec6dc402591a6477449b8520801b24dc9f24007892624ea002c595113615f2001c49902050006001800102260012000c0070002000c00685950b621b9c2f38c0f0d962d743c49228800f137400283d10c4100160008003001a16542d886e70bce22d402186490c8e226c2be800509a6234c7378d5b001e094a002c001000600342ca85b10dce179c60786470c9222d41a18499094e2d1a001c00d0002165400185fb0dce385c0028cff03560f44706847f0a8a255424582570a2e01d407c8c3d1515001600180010bf600343738595000a383423f83f512aa122c662807503ea037c70340058006127a000c003000e000400281191989001600180071c2605140358e07097a000c003800d08ea07b42fd40018006001c70985fb028a00340008e0d08fe0fd410240018006001c6da8e13028a0e840008cff000a331423684b8800b000c003800d004a05142fd80610cf222d41e38dfd00fa0012012c003000e384c0a283a1000233fc10a8e07031201ac2318cc5263200fc1309218800f05140008007018a18ec37b869f004a02f430b846312d502f60068477019a1c9c059846d1c05009606286f7028a000431d8587000e01840128e67001a02f430b8477019a06c439340bd80d61c9c0eb912727ea02f2062c0c5000e05140308001001a14bc08980cf03fa39a46e58e59042616442318ce109060f1c71783e1220208e457341fd819e044c0628007028a0184000852f074208540fe81891c520f247364189842a0e84018852b0a5a06242318899100a203441687a7110211020fec3e1220208e456c4189878e3892067c113018a0514000800d0a5e14ac2968d1d1a22345c1d0806b08c632b401f848317f6255c6028c07070a0f8462140c5800e051403080010a5a031468e8cf709260da41d0821d019d0316000814500c2001c0fe80c50a5a044c2498369031239a20fec36903f90316003814500c2000429680c51b96124c1b481898742033e11c8adc818b003406280cd88ea2c6a062c145018a033c89380cd0f8e0e843f68da706d2010c64f8d52819b311c23683c70c1d010e089800d0cca11d42498b1b0086115c00d80cd25aa2a9c1c74007828a0004003863b0dee08541d081190e4e01ac30b8c4708da1b2c322825c800f044c0c4800d0232044c37581450482098c0358cdb08c6001a131c1450742000466a8d111ca611b457d4241801a11d42498b1b096a004c00f81a580be023a0a2c145024206920a2c003028a31d434f81011b6905160a281a58dfe000c640811307d905160d28001000600340a285fb0c76045c39387410f8220b420f861708ea4f6c2498b1b19e2033452585e8828b000c0808c45034a0004001810119fe06ec3a087c90f6609042368e0d018e0512120c0390982023a0d2c0010006384c37b8c9d1a3a044c02980390b264c3c7348117116a06ec0fa8ce1005211b406bc0b32791000606b8003001a0694082800108fe09042fd872700d6185c332849327fa097630c83c90c410906006847f0006044c102ccc500d6381c0f6c073028b37f41e48e168003035c0308105034a0e84000800d1bba000c296814503da336c706821b00d6394c249836904762b720a2c48d0d961c9c1d08585028907b606b81a5074216140068ddd000604140f68cc51bb205162368145123507b60f6820396fe0e8a0f6c0d700c206941d08001001a16640f6823b18d507b600685991bba01040d5852b0a520da42de8cd900ba44040f982052376305c333854f0952162434c41a58006384c37b8113031339a41e88e7881af000c06b8e130dee040464e40d78006035c0c48c810dfe31a48808c87079232820c4c0d706fe000c69b86a71ab20cc41e48d3c81af00344b4800301ae19746b58d8118de0cc41e48d6e81af000c06b8e1719421884080c1bb0185035e14081cf0b4a00040068ddd04c60f24433825d09b60db41e8807d190a2d7c23f84cb0d95000600685991bba))))) (q (q (q (ReplayFast.packedGroup 6 0x22d482b88cd023a09f434981bb015633ea065c8b50bb6178432487630afa262449180cb003e0b6412889e301570f940554239896a125433488dd1a3e0632112cf21072e447210ec3970b22446a08acfef072e3aca04ac115021222ac2a58109022a22ac45a809512be015445742158856152428e421380860854090821d042611fc117848325e60574586421d842a084c23a86e70b2a06ec5868039116a055c0a880210c12224c1db8028842b1b9c2ca83dd0d32047460785af0c4e0dbc3b480451776242c0a08b4c84271b9c2458215042622d42ca845b0f2222d43738b470c8e1ea210ac2130f221b9c2a28b5c84271cfc10985db116a1b9c2ca878911ba2d1c332946519dd084e45a859508b5080e52994571e8e50620fec5e50d3507865aa869a83bb1b9c2b88c3d1ea60baa0e8c2b308dd07365c782491545072617282ed0465062e022818b0692024a0c5c667008a505a0c4c53103dd05ae8a6900521963e5c2c88f1a828b23946559234817f22d444f40a184fe10344534045814202fc34a85190042011429f917711c619444c581ff017e1464022802111c61f54050869522ee262c54c88b50e6207242d98144817f008402280a1116a14fc8bb88e3054e2d6446380be82bf02e45c6415da4ca498c59f8b7a828b2d2c9548183118a2cfa000c001276d042e000886081931cdc398818c8077403c2368f408043008402281450ece00ec1a580a101920c0c6a5815102b61cc439b93f9033a22d40ae815f0216048411b810f0a6d057e18186350ad208dc0378f0b144d0576010814501920c0c01d8151014201149fc819d02be18d42b4815d046d057e0508665004201140a280c9007605449fc819d116a042c45c84df02420a2c11b410b860615a411b806d02162442010c145019202841ac88b5014200ec0a880c9061205140af85ad0ece1cc40108083063e12d20afc5ad0ece252c1ac816b0c520c020a2c0c906120c0c01d80a10e621cdc44d818d028a173c05f4145833a00ec0a880a1008a4fe4064873711361cc40c68145030e0d2c17c833701060aec0af8189046e12644a29185151202a421784031a3226ec59a4189833a095a0afc19d01421cdc44d8731031a051445583030612011436085bb18c105161848303021603e415286c10b7608da064c03b02a2056c05087310e6e01149fc819d116a03240c6814513be25fc419815f00f601f46c68607104e16bc002415f8e621cdc0c6889b0fd200e454082a50479051603b898100de0242064c0450a7d00ee050804500424fe40ce88b51a021d1c0a2814b02be00ec29a897f0ee2467c56b403b8296039c070819d00ee16dc457803b0191057e08c814580421d1c68080a1008a4fe40ce808302c62cfc9318135026604bc5bd92650612057ca298b671966467c1848cef028a26aa0afc0210e8e01140af85331545057e0ce8021167e498c5bd84a720aa49940b180a1026204d4680804527f222d40418a5d00d206240078a6d03160efc3c483fb02bd062e3a38d010e8602142158e1902bd062609888cb05de35e20a2ced71305008601080a10e5e1cd428c80450a7e02fe1b58a548043146405080450042054c3978735033a020c05f830306122d9c9fc93f7159e32cc0a2815d80de042c0e6414580d208dc4a792db17ce10bc4fd8d19162902fe05f8039271d02fe02280a127f2011404881bb0479011645a8083069a03fc0c4818b017e294411a89c725e609f402287e90a3224dc14286b4817f062c07f834d028a340402282bb017e02ea0a2c8b503160d34045818925e61fa40ce893702ba054c0a2418b8312028445a818b25724ef4828418b831203fc528834d014222d40c58735011205343f48b7b03a1062e0c480a1116a062c2d081d1820a41420c5c18901fe29440508599033a0d3445a823b00da232c08b810d12ce12140b1802908b609dc3978d3f031a227434e88c103a1062605081890a32062c363818b03ba06fc0c480a10e6a1994333868b1136026c1db85b709a107760c582590141062e0c580ff03ba4b6c19241dd8312062c07f80a10e6a020c81180ba83170d3413e80a103121cbc39a84dd05f203fc33a808303ba062c0f0809b057606345268a4f0d461b3494b888c83c32784575418b83ba0d3497988b5011606240a9815901fe062c11b8609005209f4050872f0a32158c2b6856f04be2b3c160918b0f76074446086e483bb03fc0c58237031202841a6827d0e5e220c97988b50116054c0ac86090052057439a85190a22289c0c18289031a2b84068849514fd062e0c4834d02b2054c045827d25e6028439787350a3203fc45a8b37120e062c1268285050e1b640fe8863031a076c3bc418b83de08945448305013506260508189190601161a6808b04fa03fc80a80891a020aec13088b50106067483987e9167e058c3858135008a014402e8c5b07f629ac21984030f724a2c0d78f0e83130d3407f8d01057602fc5c7414d820a2cfa05fc0ff069a340415d808311060a3c99f8293167e02fc07ec42f080606ca050c215069a03fc0c580a1171d03260f08ad68143032410980a08193067407e820303120d3407f8a5105560f6409792fa8143094c07e8203031222d404187451932053c19b80c917ce0a3c8cf81dd0306028452c82210862100c4dd8c22819322d40c4820301fa) (ReplayFast.packedGroup 6 0x3c2475a8ff106e220343d383b0821702e401a842b199e19645218443096e122483b8c5b13a60454085839706ee3a840d385f918f21efa085ca6905060b4c0e487dd1f8903d601a854508560f9421c8ccf116a18e4418879b105a20d4438880910fa0dc478481150cb246f407a8fdb0a2609e40b0807d17ce3eec9f284c50bf2063430a87150a421ffc2638a8f121203a207ac8b50c720e5c752807d0a2609e40b084c51d422f9c9f2818d034e17e43de86150b561c5474f85210ffe2a3a016c0810a8a10ac28b86470c92008423f8ccf08e6120423080ab0bc2176c07a83c91d523fd47fe8f37005a00347d191730eb900362a2800d085500b60168545085622d424484430f3620241b883971fca0fa4012c499031a0e6401240f58a2e0084239848108c23d0480580350172169c01084810a2e3d04239900b017211fc80b80810a8a10ac23080ab0bb6290c22184b7091241dc4e98115001b47741f4800d278902062ed808123ba17945ae87910f1201a4010847f08e6120423080ab03ea04ac0da87c10f8e20b409d818f0792042c0dc81a31e1e3a4c07a84b7148906e62309135004603d405c84b70a1e11049f281a8834721dc32c88a103463e140f180f502c212dc9f2843f035312249e241a3806e0912085c473021644b20c7c037229a09147cb413b80d24c641e7839f1d363c844488f2e8257176c04091dd0bca2d743c887890042145c095810b1ff504ae2ed808123ba17945ae87910f12145c010900507923fcc085c0f50a1e4f9409540f580fa14841dd83ef126d02062f28b5d0f221e249a08997004211fc239848108c2145c05585e10bb607d445a85c101ea042c1c1948726ee0fe4040817513020c0c44a82f90276063c2099428831f3a9c0348ccf0c72202c4d791d11da206e42fc87c107221f5c41687210532058472b852115ca0d4c25b82cd061a195c12182470502002c2229036827706a462d82790a1e0a640a48dd328561aac3fb410b8a2e02ac07a8ea70bca2d743c8878900d2008423f8ccf090207d49f8880b23a206e43e09199021609fc09d8227242e468451f8cbd218904ee70c904b06be0a640b089810275042e0348517015603d475381f5004211fc66784810bca2d743c893f1101606e43e288710f8247444d781a30f121dcc2f085db0c7206f4a1182031da217e41c89443053242240c7819d0e2e17e49f884dd0fae01a4a14814906a614f433b830d11f6213442d82430d8a187c08542038bca1784a118b5d0f221e2470c8021090202ac2ed91a1211249a40ce8d5e837b01a428b80ab01ea3a9c0fa802108fe333c24085e516ba1e449f8880b03721f1443891d1135e1e2423980e9023e043c0de8a3304f240cc3908962837b474403486391da217e4a21829902c2148481a93e5098e244207ac5e516ba1e440348517004211fc66780ab03ea274c9bb93f101ea17945ae879127e2274c034802108fe11cc28b85e103ea508c0ed9041064104ee93492cd2342357a07ad377242e46847878f3f172a06ba04bc8f31f5d008601085450bca04ea010c517015617842f285db03ea080c010842b037a10ac4cb93f1096a22d431c85250a362e5c0ce894b012e0c0425f844f1b7a1a4c7878f3f0afa333c0b0897300d200bc5ca81af0be6439c8e889af0e420e42010c2030bca12d42f085db116a18a407a8649047206341398499042a1524010851a840717842ed88b511a6232428d40f58c5212d44cb8e1923561d343c485250a3603d424984bf290d00ce019820284631ea425a422f929a27d44878985092a133a101c9930f921ecc3e0882d1492291427891b68257129c9e240c586824dec09b40ab823a01b403780ab042617840dd812b0ca21e44062412b916a18a431588ba818b0944055935f00de01b445a81bb005202cc1148997067e043408b82611c32084c118822f0bc217942ed8ccf1cae050c0958b7b0132094c25a80c51e32080c7c98b8d2001080e101851b08a229ca062c0c504aa2d4c5c18c5484ab41044d884210e11094e1188e570bc2176c70c812b045e333c328877326be02cc1148997067e01842f281f5094e3ecc9ec825302ba0cdc13c921704aa23d4a148b0b208210844d842558bca23d4a148aad016226c2129c14300c21374a0c8161040608fc710814927e21b7412b8bac84a302ac4cb8229067e02ac11485e504a201a45ae8dc30f224cfc5984251815617942e08149027601a44cd8b1f0ffa2c4209dc79116b902ae0558042819701344ef40ab80de047405580cb021a045c0368261042608bc66786470c9217842f285db116a06ec01480b3027619a424a857d11ba063452089c10c0609546ea81430529032e114823120f2191c32485e112461a04065413b876e2b02055c13b0bca02ac25a413b821a0474037805f158102ae08e811700da01bc3238649042608a4118822f0bc217942ed88b5095e04ec2be8253119a0cfc93f875f015649ac128920913da121c721809909ba08fc1fe80610b8e00840a487812852095ea4c80b1109a284450489ff0fde0c6209dc10d023a045c036806f116a15d433487630b6a09544ad802901a205f409d91a904bd095613e81bb0ea5094e08b806d00de0984109822f199e19242f085e50bb622d42be82a519e60c3c46e89c104fa37540dd8753028600a405982948157)) (q (ReplayFast.packedGroup 6 0x145c0068003005b0f441e790008007008405585170032089c003800d0bb622d43248647000a0f445358eaf00fa27040018feb072e24aa010c019044e001c0068517015617942ed88b5201e3edc9a083cd14d6401403e8c850c9200144e086051f860a04001811516b5006600c80250a2e00847a080ab1d66003401d900f1d9e17949a080e9000e17842ed81f5079a29ac8028649220200b47f781152016474c05c875a804300642f28025268202ac0748007001a145c2f085db0b160f447578f3d079e29ac8008649220200b47f59009072e3ed200cc01907a200642f2802500d24d04003800d0bc2176c01080311f3e36f43c4802c806300940fa846326320f340814021803202ac0748025001a145c1e683c700420da49b2816b07c2367c78985912275008600c8069079a07d423693190bca4d040558007001a17842ed91d10c9200b406f82248033009403481f5036a1f243d28037015603a400680191f4a3c9c86a859122ba0da431791d322450066012806903ea06d43e288710b2617949a080ab01d2001c00685db0792002c0fe846126320f3c00c8ab31f2644047c4401983ea009403485e52682001c2ed8593036a1f14438800b03fa1184055800d01d20f242f08dbd2632037c89b8f9b1e3e433c1e7914922020872005c8b50c721c543c480050be61852003c069001a145c003800b003200841e883cd14d63fbc1be900480430dcc0558517000e002c66781f5004100660558517000e002c66781f500320dcc010c3d1202e3acc08a846b006231b200cc8f30f22003428b85e10bb60f4453580191fdd002e003800d0a2e17842ed800b0f2223cc53580211fd6006600c8388804323cc2f28517001a29ac8fb857526821e442ed85e110960634900807d16ba15440558eaf116a0e5c4959423012a26049348c4d017a25c426f400b8a2e02ac003800d1d5e00c480881f500163fac1cb80251e7a50443d8400b8a2e001c006900f079e29ac1be9000800f003405585e10bca176c0fa81b50f921ecc00383c9004a0f4401083cf0256002c05a80331f120df47c940b5a2860df48aa4033a8be22440a193e5278e492c89b83e12291002e0da87c926320f443e2887107921ecc3e087d7006e22d45598db71476517c01980db0326002c05a813b0afa2c1c3358ae28277050c31c85f30722510c0a387b70fde0c5c12384e128621814874412b83ea4c6400680ab0bc217942ed88b50f2223cc02f87a9095606841c4864720aa2acc51d8e5700661d8c76282d080331264925801913a900ce76e8397210d00862f280ab001a001c012836d079e2f0423081f507a206d41e487c90f4a00dc45a902928723ca48a1915523a6125c89240078a2e0034003803300423e92019c00703ea00cc2359319079a0094081c00d015617842ed8f0718ee3e5c03e810307c219240d14033800e145c0108022800f07d40da87c710ee1f243d9800d0156176c5339319000e04ec1e683c7006630cc8ad914707c2125c03e895902e204aa019c3c7079a00cc0c7908f2126426424b8cd0831f20ac2818914827728ec84e412b9866451c7288180800f04ec0fa800d14ce4c640da87c90f66145c66788b5205202ac2f085e50bb6001c1e683c70256063c619915b228e24ec1f0864900fa068e24c89d4831f00cca2f8f21028625841cb93e511e60e3488e412b960e189409540078c5e3c9c8b4839f1122454c003915c827707d40da87c90f66118406c8143263200340698487116a40a4055813b0d2218ba09dc143095e29ea095c8b52792036405989610f2208ba085c045012503d600688f703163b5a040c5e503c100b645a8dbd08ea011472b822e804b145c010c095038500360558021090200940fa802d08c2145c04080692632003421c8c770a8a10ac1f281b50f8e21dc23f8023006e191c32485e10bca176c45a863900fa13140c680f527ca04ac1da810b0afa30e4074865705222284a18804a81eb01f4240850f126e05641df857509390036010846103ea00b4240802500d202ac006931901ea0f2463b40f59d220e5c7bc4025805a008423f8461015607d40349319004a03d40068c330792443c1cb8f1481eb02ac010846108e611fc040802d006e07d4240854500d24c6421581b5004a03d43e0882d0c8e19242f085e50bb622d431c843907ca30cc03e84c5031a04ac25b83b52362195c2be412b80fa07d41df85f30aea0e4438a8521126e056424e410b898e242207acf2322c60e5c1e4911f07c244f2012c02d03ea02ac010846108e602042a280690856191c32485e10bb603d4006c0810a8a10ac1f485db0c8e19242f088b5004a003207ac037036a1f0441687c90f6603d498c810b02560e5c78883c91e4104ae88e83c92215042e01b81b50f8220b43e487b301ea1f144389319116a18e40858397223a04ac1da857d0ec628ec842412ba3e217cc1c894430e2a24bc86f410b806e06d43e0882d0f921ecc07a87c510e222d431c8f21021617cc2a4839128861c544978efa821715f43b18a3b1db503d632c91b1149246dc25b8d84805b020428b802108fe333c2408461015607d4016843901ea3cd47438031021503d62f285e10156145c01080810c92191c016843908fe333c239846103ea00d409580f51fd23ab4085c39718d903d621c80690a8a03d4085412b806a) (q (ReplayFast.packedGroup 6 0x13e4a0041fd952227dc54641ef9266193a0f1c351008a0d3a0e7d03d20de4844899419984fe4bba078c64701e1065e2ff86030795061e001823c82f70a4c173818682e70f2c3148d4882231d7c6108a9505e504268ee89de806f03a40758ef1021209e41308ee304ee3a8c0cb80370b1618e4779872123aa1f1c3e2887710e20f24a2183d11dce157c776836114363a54343410981d216cc00183cf07a24f947748eed03de040e5f393ae81d7000c0d840e3916a03ac45680e30205014e001861c8043014c01040f98b62124c9e383890036494c2b3866d07ba044446b40f38b2e16c40c740598b66016492b80ef80062a8a02cc1970caa16cc92b822302f605cc11480f715ae060c0d680ef0bc622c42ba8059128e03cc02cc5b324ae000c07786c30f5e08a432a822302f605cc07b8ad70966016407c93c50c6a10c482589dc81e716cc92b800301de1b0c3d78229035a1954111817b02e603dc56b81090dda12c40fa80f301f201640c192fd233e154c6fb827914ea05a481940ef8caa16cc92b80f701e6042400180f901de073c2e08f532026052442386ab095e1e04368888d110a21543f282e117422e649ce89fc832f16cc0834127908a4802065c56d0aca063a004c0cb135d000600084ad17b50006590800117da011453e8a0d032e06645d181fd039e00249cd81e30fce1f9431a8be70fe21fe43a8823f175e4e64093874906c900260ef848903322e8c59088b503fe02a45f3824d05fa05240008bed0f0e00244ec8cd90382178c8b9823d161e33344a841ff83322e8c50681ff179107f6506933f179207f40ffc2fd029212cc5f29491177d07f699f81e3941a2f242448bbf1f5a102c1ba842d2165066659081f5116a076c6e280f70c8606643fa8bef185e49fc4668bdb0ebe1d9c1248bc90482415c90488bf152a07046ca80b301b64abc17a8bbf1d820dd42e18fce833330bc0f1805f080606620f1cc2f17922fbc1248baf1b8a2f6c11f81db119a22d453e939924fe415c15b81c11b2a0c4c95780610fe617045df88191a764b42000c00109662f92000c715274a2e8c506800114fa12b45df8bdb154652440f1824917ce2f22000c5390f4200020ccc2f9141a017c5f28199008a2fb45c7800102920bf45d181db17de49fc11f8249056e103c18a8bae800309fc0228bed00be2f943c28a0d0332018c9d28baf17461bf419e84f90a824af4428884d109e184441e88790e5212c45e8867b141a24b42568bbf17b61ab4a48930b06ee00042fa862310bd078e5f68de9175d07863b6818e839306ec04741bd916a390c50a93e480ff01ac047403b80fe00ec57941b981aa45920dad0071e7240147ef8ec91ffd068ea388af709fe2ba20c9cfd715bd063e2f680030bcd06069038e1482e3456482c4155a1ea1c7c8784147935608f2081c95b195103d658f88fb1649036e7b2810301b6063c7358e8b1ec60e8407a88070f3205540a38f5d27d205c206dc18f1d16036c1e48f5b03263cc42cb81471eba06040e98223001a08220c0c18f1d160f247ad818100fa24aa0c0c155028e06047ae419380d205540a38f5d041a060498c418f828e3d740aa83c9018e3d6a0c0c39702e310e47ac41559ec20f447b24147879e3d9209dc5b1020d04ae3008c84822b22d42b1856d05b5041e1508003181d040e1e48f5a81eb162c1b880db81b6118401183c907a20f3c7ad8f611eba01f42628bf10b8a0d9c2a280c70c263d64745801501ea3d8c31f839b07be0aec1ea83aa81eb0774078c00303fd036e33a846118aa2d4c1e483cf1eb601cc7ae40d1894e41da05ec461017a2f02042c17d0109033e593801b059d032e1cf891680bb16f402e871a817b4f1c249801b13ea1bb425a40b5a2a61c848aa40ab8e5e1cd40c640978006193a04ac8f9132a2722040c20b2759016e001823680af4adc2ca8789120901261aa814e807713e4578400d8f1a003400187ac80634f9402780ca801b2094379800d0da500963799024803f10ac485805f1619003600f8647197e177c46d878d116a235c36d88d3001a3cb41fd817d02ea2d3451a80e8803f1e3400f85fd004a00c40aa814b124a1d8407880e919b24d9424d80ce806313b400f4025916a1ac4012804927c9007e2588031003e006c72b80c323f24ec43c6801b004a063445a80131196236c022864d23ba177c37993c711a603a406887130efd00c6018878d116a47e4012818d020200ec00185d90bbe492c37993c523ba03a425082670efd00ee3c6803123f21932018c78d00b6015c029803127c900ce02e80530d6d00c64ef89370966067492c80630dd612b40c080ad0e8a27d45e08218804b1d7c359848e804301341fd4019919a37fa006c18d11a627a2005c3fd082e104c5ae87911415001e01f81068007002c0018593000e006407a8227004a01a400680ab03ea00840408461263200c401983cd020628ec8494033a08a454c4908f26806307d42309319000e11d40da87c1105a00dc012800d0156176c1fe81030066025c21583e10062411484e91411e4e457402380b70ba20ebc37040318b260f1c8478031227500ce2c9862f19a20894018c0b70ba213bc2fb400b804a01a40fa8003036a1f144388593000e00342f285db07a20f3c0108081001611d458c914901be3e4a010c5e50eb2191c5ae40038042) (ReplayFast.packedGroup 6 0x49bc21941ad9efa4d7c19240a18b2e2dbc4e9835d09d210cc0044087810e0d24a038744810f482471894071782121c50f40498ace1e1c2f192ef24920bc400d8685059d00260eb800900924d941fb83a3010e09e43a28f5f0a1a0db44234009801201260eb8b8e8013075c0ee8229044e4ddc00482991a760d7c825400983ba08a411380ff001222dc047803f04f22c5a004c1dd03ea075c0e982291d4e333c1308227001206dc3e087d701964ddc13f8c7d23ee34ec768888b204e0e5c884400983ba075c0e9822900123a9c11381f5035a098438a86c30bba178c36d80490142195c34141dd864a075e001800526ae26fa0e8c21301d1020e45a88c706d5001600280450c8e000c9f2880301d2020ca18828f137d020e041801e800b011404985b3020e13a400180450c8e1e249f28e5703e24bbc45f800523760744a1888e10e8a41dc9d741d1a33e2f9c3be93af24ed0016022808300064f94977801f04f22f9c2158005095e28141578abe8107191c45a81d6800b000c25780830f1612ac25980050f52122c9f283f110064f1400484711579001632384ab0a8a12cc06588b5095e020c3c58e5709da27d45e0893f000907260709258835f3fdc1e4900e834b00e401880708303077c99f4171a2fa26920a2c2b908e22d0a09cc7870bba529a095c0a9121103960be93328183000c03140bd88da0362031c06300f700e40dd81a480c700e43d0843300c615fc2cb80c1045205c405e85fd007205c40fa88b500f62c340a18b8f02563cfc7078641016632aa060c4330f4201a403185970aca15fc01c930f036202ec9bb85fd23ee383c0d98f3f1bc2050ca0c819d02a603945b64063967610cc3d0803902e2018c68980bd839250640d980a582562e3a031c03908661e840b888b500f62dfc13c8b0d028601140318793019617bc2fe818f120207840fa85b1017a13143208f3f1c1e02cc0ee80a4817b1fec0d940638072018c03880bb1bda0f02031c4330f4201ec0fa85fd161a050c5bf88b50c82018c0598f470dce3cfc70780a5a42632aa042c43517e9002e68c81bb0072002c048405783a226e2027c9eb16f20a7c510400b9a32002c02b8121009d015e68c804d00a22dfc146864f00da02ea005cd19007206ec04781430bfa07e445a88030052048402f80b31722002c02b827b06be23f2005c7a1104a002a02bc7e30289013e68c80390376023c026804f126e01440fc823512a2017c4b781930365007e04280030616015c07580a504fa4bcc1ee88f300be068407b8cd30b2a007c4b984ab12fe02f470c832b130e395c0a084af0a8a41ec53a8776817b000c185805701d602941ee80f719a6165400f82e900be1e440c6872b27ca3ec200fc0f700be23cc3c8827d25e64b4c17b875f0ece265c541801f2602395c257854513ea4a6c5e08a792161029602b80cb116a000c2cb820480af000c18586b905ca000c1ee80cb01d64bcc13e80850f2223cc02f80a500ae19443d491d9095e12ac9e691f71712148a052c7910c8e063472b8296810b017400189be80bb000c499811900ba10ac05280eb00ba09f412492f30de6032c324822f0c56034417c8003267e02a472b93e512120f5c0a08dc9010a133c26480bc814b03ac02e862b01821bcc45a8003011610ac99f80a903ce1c2a02ec22f0c56034407582f90006476499580a50a4e4cfc0bb80a917ce092c2498119023e129c09c808b00b904e629280bd817a121c53a8bcf05be366a052d42f014a0344379862b018203ac8ec932b0b662a1c13e82850272000c09082f9116a0c2c9b98df710a636ca09cc12105f222d4009801b12121c2c09c8a7505321392052d1a9014a05f407586010c560a3c090942f23b24cac70c8003045e034413088b5190a4fc411c81431bee2dfc0c080e10166333c7878f3f172a32ac55e81ae8473357c26c8a311e2d08be11780d181d635cc00183dd00ae10ac0658789008a08e42748d7f11c224cc13e80d1284108e60758d7300061e242ca8933047209f202bc8b500ae1c0211cc0cb03c2508c383933f2841065e0cb80ca845f000c374401997de092c00c41fd960607f210dd3831b55068e87383cf078643b20adc15b008a068a0e3c0e1033a058a0d1c15b038e017c0d141c7838e13e4562805f02b5071e0ad805f02b600ec4e78af70836071c57c8af7139e22d40708423066e0a7c55a862b165606c417c8d8d011609e48278bbb1951071e15989ce82b7071c0ad8b9b14be140c57741c782b612bc531415b838e056c56241c794ae14042578abe82b7137429c8a6117ae12c4382815b0f12472c34a81e12045056e27d8a5b09f614e45eb89a9083612c42e485ef08660f448ab415585f20326070905081631b9c0838d990b5e16b40644099813202c20a5c21b041e3aca09bc98d18b5039e0aa90f681c3038408281c702b609f2070c1c701c2039c0ce813702962db209bc137137d071e09b81b083870cf45d7413781c2192c082847d0385044e020809100ee22d404982b5119645640228069045e486400681c7255a044c4848d9f02c24dec09b8b608227044c4cd422f8c9e071e00181c682ef000c0bb422591de06ca007c00f06b502060348080805f00bc13541158606045210ec1f5036108669bd81330cde0cb210ac759146d082603489d084074f6466c80e883ff)))) (q (q (ReplayFast.packedGroup 6 0xc69f8842b00450086023807b116a00e42fe804300ca00c401d8097085602b408092ad22e60084537815d04f6017425a82130a3d00ee01c930f00e2090c02683928063019401c80d3261e01c45898243009a00c421580ad064e04d407280a1020e05fc01d835f183d034e04b842b07ca04345bd405d815a10ac65f8039202a118445a8021100600a40fa8f0701ae29aa023c07b204900b6011923b27e1008e04b8023005a3782011c047005a034c011864f012e38644cb8aa91c2a017431b4047812e07ba016c64f016203ac04b81ef011200b402380dd22aa456c0a98159079244d42628b8501a6008c3278097028207ec3b5805d1469037607580e1004609840238d030f921ecc0a180df01ba517c02540df81d6038413080471a061f243d9814328be3e5a06ec0eb012e03840f78261008e340c3e3887724262bd4044802d0c72040c39082390be62adc238818d1f21011e075809701c207bc011921315ea193c07f8143005a400480390051fbe3ce40da804702a61c841e480dd17aa3fcc7e3850f27e64822069c9971c32008c32780eb01be24d413e80d300ba065ca10405d8e560172069c0eb0046193c06f893504fa092406940df9c32037c011864f01d6039c0b58b7101a505ae06980eb0c9e008c06f80e70116025c45a862b153e055482f90a881cf265c70c809727ca200c07492ef0e5647649958f0c81bf193c01180b10e01034e04b89be808f2fe479c402d89ba008c32780eb012e22d411283d100fa00b4802893500822ab40478155038e4c3c4b7402d87a213740694023804605ac19b864f01d6025c12082791c3206cc016859301a60f4483680df019e2c1401787c1233201941cb91130b621c341d1946b1f92277c074903927ca0be40b980470502346c2d481491bce26f206fc0970349034e04b915302b608340fb8f1b162640f2016c02302d600b4802402381d6265c0b080e701be034c32782610b260664106802f0f8220b41f88f97079202c47c28023048e4f9425b84bf1f22246432c9319087e06a455e419981be034c7498363204d039e069816b1e720d8c073416b84f603aa073c0eb04f63cfa06fc09701bd034e04b80d301bf05846f040d381ce3c6c069864f01d609ec0b0900527ca083406f80b122b605ac11793c7222d037e07380eb04f640140b093e504f241bc19b864f012e0984058915b10fe1f0406f87d7074e2b0c0cc81ce81cf0cdc075827b04f205849f280d30c9e025c07380e904ca4bba073c3c90c9e02c4073858d132e034c40584dd01d60984120863905f21bcc06f90711e3a44d42fc820d005e091c1c881490f8212dc25f87750d9e20b48a7888708ce46c443c86f90e51037e32786f305f24f9407582612462032c0d39027041a0e5c88480df278e44b20d3c4dd012e47dc4798be725120252073d3e5132e034c405864f1f7a069c2fc80b1200e3cfc03e80e7048e12fc1228ffe848f48048f888f30a661482122c65908e202c466784b7098e29143cd88090ac20dc42ce8ea728d62422073d00708e2034c405809701d2329425b84bf159a3ffa05ac0b501cd090e01c930f001503ae075864e848317043274239a3aa040c3e3855f098508be238858f072e182c1d8422980061fd49524213894e313a108c8a907424482102c003047507e65088a0b09c628220f8c00b00c9079e1bf85b880cb2774032893c83c3149486b41dd84924f8c5b841d38c02023a00cc1bf0382076c00c40658552274c00180650c9e014c43489d3000601940298bbd13a618ac00188b5073a0194956864f07fa41040e98b711ad22caa0e9d0411c962caa0e8d2fd049205f40c183a325f106de49b8092820709d43908102835b3f6406d418d9c1e36bc7c9414b82964e4a05ac725016905ee78d8d2b1df105068038f1d0422433209dc3a3171d04de07084ec81df03bc0d84111885a1012083c6050759040e2c68cf8816302c40838103095e42f2081c6e70205041e37381070866040e00f8102820f044408385ad0ae61b9c065856f05d616cc09d859502821e840d980931cae034499f8c0d008209f409b8a8308ea1eea0a0c22f0205044608386e7008a3662081c1070b660742068c40323ee06ca067d1831e3502863a3853280e711e4039408787a23bb2024c5b3031e001607f8005044e18dc0438049000a089c06887d917ce0ba4113878903ae18ac8ec818d06aa1dec21581190956139c5e08a24810f09e40684049800a089c6b8400581a2159400280490006021c0ed827917ce47dc6cf8141058d021e0248003171d012619281d70f12001402c80d10142159c07f82790092191c73b8087239649dc08882f316a648242438a24810f4f9408192ee80934d5c4cb80cf25dd001600280090092021c2ef82b0810f3b94024c5e32082076c4e9400582f600140ed80030ace501c0439277260d00160688279000a00349b48048800b17bc0028ee482f705ec00180050bbe0bea0bdc0d104f216cc07f93e5085a2f9c0f941418e721ccc483842d17ce2a3a068c74501a2050400194068283165c05080d1044e159413e942103b6178c07f8009175241046ce40d1835a028407f80d10e8a175c2b385b3120e395c0f882cf260d03462cb874504fa03fc2b280a128420a1497985b3120e07c472b81410a9a034421941419efa05ec0a0870502ca) (q (ReplayFast.packedGroup 6 0x7b2033cc990e7a030c45f81e90175001602780570126395c1a9830b009249dc2e68c31000a27e2027c057000e046c049827b04c250c472b93e50692013c08f810f1156039418580e701d6019c5e080f901e24b8c4be8215129a25b43ec80650c923af47eb802281e30f7422e406784360be40338cd705c64bbc4be8be71ebe100421581b281d7395ca18809304c209ec08d800700ae0d2402780e501ce4f9417c84ab19ea4f14065845923e22f0403281fd1e0e29ac6db89b511222f540948bcc81cf039c2558cf508b22f040fe8a2b157d039e2cd82f9043628ac03386891a5240447948aa504e21dfc82340e5823e043c45584b3095a1bcc36f86f1104a33d40b487a113d206ca025c8b50095006645a801881bf22d40aa40dd916a3dda06cc8b51bed035e45a85be819322d406440d5916a053a069c8b5033d031e45a904e818722d44d140bd916a390a05cc8b5181902de45a88e6814722d413940a1916a232a04cc8b50ce5024645a88b8811b22d41e24081916a1fa2014c8b5005101de45a857c809f024c0038057090e0d2408d827b1cae0cdc17c84a7096212bc03b83dd0fb2117c018804f027e30b41f2890880ef01dc53d8a2a80ef064c71e40578236024c13d93e505f202c4375805706921a6c6cc8475094e12bc9d18a31071e28ac1088c1c80af1baca1880570d362d9c024811f00ee2f9c05d4077809247dc08880fc80af395c6c8805706a602c40248913095e129c4ae842f00160ac202bd43117ce02441a9404f80ee013c0708487089a11242258045026a015c0f18c2d0e22149c12d8bf3060606c202bc8b51bee029c484404f80ee0204a18808d009e25f418191e4809f023404b807728622f9c19b83530e0a059439e877300ae2934248804e811b50c45f3808d0123012405d408d823601dc040809304f650c45f393e5011a4f1c97784af0fb2008c0c98ebd133e335a046d43117ce193c05d4081800e121a03bc0b10dd611d46ee93a300ee4f9472b94311b222f9c3c18079161a02041a988b50e0a1cdc65a869503120ed435e4081916a4e8c11b83530e0a1cdc65a86950d1a14c474b407788ea02c4375804515a23664032800b07de0422025c78d11a100f6021804b007a501c68981f104ee04ec025c04b00e3048402e403d808606ec0258121022e00f413d815d011d01360dd808c809700f4038804d06fe0c948d489be802b51dc037815d04d9004e009802f012200547528f0100963bf410083c91dea10e477b404b87a23c0200acf01002a0f2477b40158096010400a921900fa0324047404b80962dfc766404b80ee3aec048804b1e02004c017863f05021dbc1e483d11dea3bdc21c8efc80ef087c4a180811d99012e00980770389004e0098099001a0242009c0910132004c00181b125e63c040658ea507a20f2477e8ef7098a4f74a2a91f101e23bec02584b708d23c0a04ccf0101220f4405040138b2e24cc111822d00063aec771809901623c0c0798f531dea041402580b701460b5476c82cd0596004c8cb8681171d028e7718ebb03ea076405187d11db21f8415e40b78b2e063c2d78003120208b46f28b8e814701a45889075059627f40df868105462d5a050d4071df90266499800302d2024677c83cf1e0101de03b81f5043a020413b8ecc81033c0411f83d11dfa0f244838afd1ded01de017820f1d49012602481d700c90126327898f00924e349d7404980921d1468080b1057501d65358f0719fa057c5c687c9016e1ecc05e909680930124001807526820aea024c8b500ee011472b93e50126012404091cb24ee09a43b28c50810301149f28093009201dc0c580b100ea020203bc1a5008a4f9404980e900931e24024873100ee0622024c8b523964ab41348048810320fc628407781624a9203ac00d00ea194c9bc406d8006408a01acb7f04f6044c01a90b920b100d613d803500823f9c048807712a100d60d5804104f6044c082803506ae413c29f80691642363438e403584f6042a017c02f22060f3c879402fa20603541e890fd005e10e403d402fa2060f4487e80d500fa515402580350b1601a4036910500e6028c87c90ad08ce0dc440687cb010200bc7f0804501320034050406d80da48c47f040a3a2060f4487e80d500fa51540258035098a2fc42c580730dca43e42338371101a1f2c0178045014100be586808f1dfe01040178fe081431a6c53888f0813343f403e9455008210cc58487c300c901b68818b7f020a010406a83d100fa43f404784c526f601f40478143009611c42c7801500da0f841f28937107601ec46c8311210202e46a890f880f7031c00b406d824e10aa02ec05d116a000c41f809700f602b41cc8031255a011c037806d0042148409e80a300520b145b540478202025a010c0610006193c03080430112030c023802080c32c4c03d8031267e26fa02ec06f012e043408e8ac100430434001807b00622dec01083e51b3d011e03d80310c5232fc586800320461dcc15d883f008e0ff42fe8039007622d403084dd0ea6031c3f4864116f645cc02e8461094e11fc2878c3f028650a44b18149013214ec45989e7140e2824428884d0d52066c0b3883d1086187c30d812d087a216c3d580d901b60d7c025405d99de2e0c25a4047807218a404b9320807701ec0188629008e000c00680392641) (ReplayFast.packedGroup 6 0xd68d78015807a045c05483670e061c1c34786d7011a2a0437580b101061e1c0f280b9002a00d205cc03d04fa2c4c0c0942081531a3c34580a881071a2c3478083015302fc04c80b109662b4c21781f081071cbc1b3404b8d161a3c05f80830095017e0ce805f1651006e7388a0a800f0384003400f8036003a04dc09b137d0006184800080eb10640ff405b81c2031a023c05b00de00cc02f819d01c201d406584330f4206cc8bf804680eb016c090803300be01d42198b3907a205bc067407580be1e82037c3090039016e019805f0f420c940199407021e05840ce88ab061204845c7836d24520344423817b0a1e129c1cb8f5f1f5a431488b4033805a0584019800d0066017c0b680308067043c019805f006200b449b83e900a3007c327403380be00c401680330616000c032804902a604844a0890911d602a44b14033860603dc02f8031005a24dc05489be805b017c00881c7009204bc09a806f005a0c1c00f8043011603647008065006601447e488f5042100ce02d8011038e038459f806f005a067402f8307003e0124021808b006204bc70080b90c5203641309263018a0fec1c38033096a035c0f580750ace2a7203ac0d724c62cfc0a180fb20b6309c03b82590afe01d206bc57514e2309a062c05b0022071c0708b3f00de00b402f8307003e010c0458031025e380405c813107c2031205cc629025e32e405c8bfd1f922fa48bf402d81ae1bcc3c6800d00be00b206bc06f0615031609080dc80df00440e38135025e03840249263167e016c02f800300ca2dec021808b012e02b41ec88f51796247c4b1405b81c2067409980478022058a021c069036214fc02382f906122a8c0298003057601bc0218093038e04d409982068087011c087804300de011c0d88aa30006193c956853f05760c24029830305f20ff40d88069022606dc02d831b018a03d2037c011008f011c0d8804d8a7e4ec45514047954606c407780d7154601a40d8804d0452266c07792db06820d5c032806f008e3812037c06f0361013607781b10f9e013406bc02100df044c11e404d836203bc06b823d00de013206bc1130f9d03465f680cd85662842061c0cd166502de11a803d0475007600e832481672ae45658a571bae2b1200ec00d0f1a008c8ec91ab00ca007414e82af07fe27ba00ec023003a0192057c02300c5029e0018037015e10dc5c9820d0359025655c8ac5159613d455f404f99b205dc01840359a02035a012c09306720046008805f009e0cdc17c80c307fa00c401281b104f22f9c5958094804b013c018801102a204ac06183fd066e0be40128b2b041100961818011009e00940618035006201a40b080e10116022404089df014e0f9405b80b3024201140a1805b03e636641f340c3809e193c0118003036209e4032803108262f9c04a406b89ea27fa027c3250022013c022806b00be1e4a035c6f1009f0c240088aa304f205840ab804f044e01ac2aa8b8f17ce2334068404f954609e402780c300222a8c0b081570aaa0044022827902c22e3c5388be701a101ae219805f0021013e0088aa3011209e40a88161171e2f9c204842d111e06cc8fb8959190a15b44e081db092a03aa008c0110092013ca18811b01e6089c032806b171e02945f383a3190a10b407240f380ca00440249431018604ec00540c381e210b2052c417082a2832008c07f00720044027809304f650c49f280f3018603e49e28065044e000c0528545171e2f9c642840901cb409c07291d0814b01941b680fd014a089207ec42d17ce12bc50f40f9846e02ec66c80651a32215ca0383d1042103ae4ea8a3923ed030e079807f0072013c003809304f650c472b835301862b94075823712fa28c42a180f881d725f40588003044e03ac22f848708a503ae2b38fd5171d030e1a9807f0072013c049827b2862395c9f280c30a4203f402d80eb046d03f618e85f112da15d40b88be70df503ae18182cd0de63d4a061c353063a01fc01c804f000e024c13d94311cae4f9406180fd046e02c458e82c30ce203ac2438cdc81fb17c4171817117ce03aa061c353063a395c3b280f300fe00e402781f5000e024c13d8261286218e4001805b0a86249c2f8896d0aea1e0c2438fb9146206bc0dc8f070422030a079c07f0072013c049827b2862395c9f28303061212ac1a9947501e6000c956883f2682016c07e9067059a07440b840fd800625f419a8a3102fa4b340a380f984220192079ce572862013c255947506a60c0c07580f197ce2e3a075c403085e03440d9857524020b344be40e780ca27ec8e240e5872e4312061caab2462449205dc82500a5019e9668428809f013c02b87d9012609ec02b80670176001602b8647001a192400294310a8a0c2c1a98ac915c902ee08d86f3004601940658ea7003a083475e902702ee47da033c057000a4f9492593c50fb223cc024947480af0194a1880570746019c00e8005066e030c01180ba818713742a288e90129015e00280652862015c0054067812609ec08d814b000a50c41e7928b00af4ebc5f389be809f0124192401d8326272c1ff841711e62712002c00700ae013c00286f30de2209472b835319324de438284a5121e2f0400e4005809e015c08d809304f650c472b8337000a166c1a9830b0092019c0a583d11455019e17c80670f16))) (q (ReplayFast.packedGroup 6 0x108c0e989b6802b004400a821f00490056001800f04f626dc16e801516c10096007801104f6009c1158024804f009c16e8b60804f000c03e8c85136d0096001800d08c209dc0208a29136e007e5f384af003d008e4989030803f000c201842f2402409c07689311b2d003e001801f011200440068277008209ec011802117ce003c069802901422eb4201802511ea009c0e1833d056627fa013c00306be0334a3d40258a1e11346ae4023803e00440e0827704f604cc0128020803f000c020827b011e29d44bd93b8801b09dc0208105001a007c04493bb000601146c994030cca008c2bb802117ce00b436a402386121a6a00fc003001a166413b804104f6023c72b801f004600d4013869d0cc2198c01580ab01362f9c79d81db005b088411180e68057000c3a186a1171d009e12c800c8047364c1278a74803f010469a800d0b3209dc13d81a30eee151400185250a3a0754397842f1cae4f9405e803b05ae199404c80a2801b0034008c003064900360118041001a087c0e98020801b000c01e8011020a49a44c08b8f0046003413b827b051a467c11187590ec228641998a75005e009c4d0801e804f43dc9e790a88023000c011827704f6041400e80350022148c184803d00ca338c4c09407095a2e3c53a828d19b20a62011c0410112008c00e8081061200f40e440258432077498181df00ed008e022810500ca00f4023805e8043000c5c7400d800609dc078800c803f005c001827b0e8a09dc020810501860cbc044814d171e40b4268835f074a367a00bc003108d0046001801104f61d1413b810500ca00f400b832f01860c242568981143e111c7bd40178006019413d874504ee053400b89b702d202d200bc00317ce0a3421681e68023000c39d400d80061022003c00300c500161a680348007000c03080070022005c0028007001a007a00bc017000e00143798050802f0044003400b826a071a002c023000e000c327800d0616047c0878119000a18e402b8ac1005601040058791084e12ac952832900ca215c5808017028a08e415c400b800e008c00180570c9e003408c80050092019401284a700160082012c21b0a4a12d41088bcb09262f0404e40238066001a002c049104a1a6c00380031282129c016864f00ca002c0028021802e3eb44df400b90d60abca154007800e003425980230f1a002c3284007800626fc021862b1b1a001c0108025008618ac0748031233e09e40248065006e09bc01340378c5603a401892fd0b66129c1018a75142500c60ba818300aa038c4c04025808600dc07480210092000c01286470b66495c0e493e525de12bc09b898125fa0c8c7864025806e03a403280210006129c257813719b200c40568981197e0fec4df804d25fa467c13c802501162794024800302b6084453a807a806f193c01080e9094e12bc027402180921a6c00189bf0c5636340d88007006e000c0d889bf01d216cc31592570072008413b8105162d00e60d0804a804301242928021009200e410582171d5e0bfc5494039800626fc3158d8d02924c0400181b1137e18ac024898125fa025201bc021000626fc3158d8d036201243278b8107fa00940bc804d007e022c4c092fd0165009600189bf0c5636340d8804100dd008600189bf0c5636340109469004200dc00189bf0c5601240128b810af60b2434481e0804b008400189bf0c5636349808003036226fc07480590c5601244c08123259a4bf40d0827914ea029c6d280b28043000c4df862b1b1a06c4003c08b00b5000e0018025004201ca001c003000e09ec0894007804a01740c34003804a000c0c3803904d9000e032803d0082044c13b8097000e00340248003255a023c03c80530666086c2928a75179500960128041006601fa012c033000e0124001802501761492012c093012e001c032802500220034024800300a600c410d8bcb010e2fac53a400780da04140388007030d01c62fe806d80e201b2012c033004901ce0c380c9022501b604b800d2682000c029804900ca01b40398083197e0234108803314f5023603280030022005c42b863908c201244a082b90066023c015804104722c02041c0730066020a043c049274e0a7ca15408380064ab40248097001a014c9a0864d00ca01b4039804307c2020c020826f046d020e008808f00f245e453a88cf1abe341a039c09700da0194006934100a6012400192ad040a061c0898b7f008207045f3807307c24fb42de8a23007601dc5968b070aee25e40de80890a4101ce0c380410226000c0138cbf00df037c047406d812e00340298030806f3bc4043803706c634ba01bc03700820f24773807d009b016c047403780d2036c02680871d4601b4779923107920f3c7738ee92202009c02c93af280e0f9449b803680db3a8c05883c9079e3b9c77480731dd6119c88080270321013607483d1079e3bb4a038ee8809704dc091403b8c5a181a00ac07d1ebd002e31493f0801300740268065002a002418480d48013002401d80350e660d5446b82ad0d6602dc66c84330015002600a803b0866002418488de801300d400a86f301820024649403b8f0e01b201ac06f003a04e400ac0b1006a0054375823d003900d6347868b0dd6041402081cb232e012c00a898111622e3a00ac03b006a02a436b80830f0e00541dc84090365) (q (ReplayFast.packedGroup 5 0xbe44d8801903b6001c9574005800a00542588a048017011400d8009033600540008a1100160cdc1a389ff0dfa01d2005c0151422006c004819b033a00840028a050002000c0058423288a2824427860d1046382c1e989ff075204cc09288391405001e0038232801301a45508000800b00040348aa1004200240028347002500160048045000a052400d801500d62842002c009000a0054508801f00360004001819b288a213c43c800d066e0d1c38c89fe801b003c00a89e700120014508801f00360004001819b288a213c43c800d049206144ff40098012000415989ac803f13cc00d40098012003e13f80208013002400082b313cd002600082b3001e052400f80091421007e00d81950002000c27b9445109e21e438a83450e3200444ff800f02924e944fe84ad1422006c0ca8001000613dca22884d1086214441e814308c2281c25d88ff010a2822009c2490019003e00d81950002000c27b944510b22004009801f001e502200fc0110d86118401082f9028600544d88643185e076c6e28bef0fea1d9c21591a105262594118817d013d005615980008027006c000802f0cfe0d141ed400f8566010c00e833b13fd000601280690056004c00d87850002003c022801f003a008c2088014803b0d24018400180d200ac000801f003a0cdc018802c800300440108001003634346eb82f9005200540138bee803b0044010800100d200ac00d80e1033a13e494482f9005200649988c2f255e10ac057400180d2007400080208063009c006400b89ba002c0fc4003883a000c5004017895e005c1b68064805f0334007400380060292016c003038500ae0018b208053000c83a400180060002013c0030399006e001801a804b000c3d0402380064e6200fc00314f900560018bae8027000c506400f80062fb2006c27d001e011472b8015137e09ec02082770026003200ac00f001a09dc0208ca901222862009c1c100420fcc60083d8801f00440068461008209ec007801507fa068c69a8013007a0322009ca29043e08ac0178013079e008a00ac0150962003200ac00f00220704006827b002a0c0c01e8115094e01940c78f7a802b00440068277008209ec00a821f003e00842118e571e75007e00a801104560104514821f001a118413b801f004100560018015001e003413b827b020a0094013860d20ea2d8403e8f5f171d009e00190f5171e00f44c084af00cd00960018015001e0034020827b004e41d430690f50846000c13d8041001a003c13b8d350eee141c078842a802b003c006804104f6005401282dd004f2d844e6850f1a690096001801500220034020827b043e) (ReplayFast.packedGroup 1 0x17002a002400080030036002c4d680051a1a284400e89ff0676406494440058042004400280150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37054 : (runProg 6 (evenMask 217) (s37054,get4 s37054 0) p37054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h34 h38 h70 h72 h76 h88 h90 h96 h98 h100 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37054 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7274,(R u1 Z3 1)⟩,⟨(R u24 Z976 24),(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z2032 38),(R Z5766 u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2743 113),Z6575,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,Z7585,(R u65 Z233 65)⟩,⟨(R u24 Z1130 24),(R (R Z5114 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2175 108),Z5995,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2986,(R Z6710 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z556 79),Z4304,Z7729,(R u79 Z556 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5317 u100 100),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u38 Z2366 38),Z6200,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3151 127),(R Z6837 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4664,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1791 u33 33),(R Z5471 u100 100),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2542 49),(R Z6343 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7143 u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,Z7331,(R u65 Z29 65)⟩,⟨Z999,(R Z4846 u72 72),Z999,Z999⟩,⟨Z2048,Z5817,Z2048,Z2048⟩,⟨(R u63 Z2826 63),Z6603,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,Z7631,(R u79 Z340 79)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5205,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2241,(R Z6023 u118 118),Z2241,Z2241⟩,⟨(R Z3017 u90 90),Z6749,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4392 u26 26) u90 90),Z7791,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1481,(R (R Z5337 u26 26) u90 90),Z1481,Z1481⟩,⟨(R Z2398 u102 102),(R Z6227 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3195,(R Z6872 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4720,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u34 Z1834 34),(R (R Z5517 u26 26) u90 90),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2596 49),Z6435,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,Z7162,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3722,Z7387,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1038,(R Z4888 u72 72),Z1038,Z1038⟩,⟨(R Z2105 u33 33),Z5865,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u24 Z2874 24),Z6631,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4020 u72 72),Z7664,(R u65 Z437 65)⟩,⟨Z1273,(R (R Z5229 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2327,Z6126,Z2327,Z2327⟩,⟨Z3068,Z6772,Z3068,Z3068⟩⟩,⟨⟨Z669,Z4458,(R Z7813 u118 118),Z669⟩,⟨(R u32 Z1514 32),Z5396,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2478,Z6267,Z2478,Z2478⟩,⟨Z3226,(R Z7051 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z903,(R Z4771 u72 72),Z903,Z903⟩,⟨Z1923,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1923,Z1923⟩,⟨Z2647,Z6470,Z2647,Z2647⟩,⟨Z3488,Z7199,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3771,Z7454,Z141⟩,⟨Z1076,Z5068,Z1076,Z1076⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨(R u113 Z2940 113),Z6670,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4204,Z7701,(R u76 Z486 76)⟩,⟨(R Z1366 u31 31),(R Z5274 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u38 Z2350 38),Z6159,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3108,Z6817,Z3108,Z3108⟩⟩,⟨⟨(R u70 Z717 70),(R Z4576 u100 100),Z7841,(R u70 Z717 70)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R (R Z5425 u26 26) u90 90),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6298,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3254 127),Z7114,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z951,(R Z4796 u72 72),Z951,Z951⟩,⟨Z2004,(R (R Z5579 u26 26) u90 90),Z2004,Z2004⟩,⟨Z2686,Z6506,Z2686,Z2686⟩,⟨Z3559,Z7245,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3637,Z7279,(R u1 Z10 1)⟩,⟨Z980,(R (R (R Z4821 u26 26) u72 72) u90 90),Z980,Z980⟩,⟨Z2036,(R Z5770 u100 100),Z2036,Z2036⟩,⟨(R u38 Z2756 38),Z6580,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u70 Z281 70),Z3860,(R Z7603 u118 118),(R u70 Z281 70)⟩,⟨Z1171,Z5173,Z1171,Z1171⟩,⟨Z2189,Z6000,Z2189,Z2189⟩,⟨(R Z2991 u26 26),Z6732,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4324,Z7769,(R u108 (R u76 Z595 76) 108)⟩,⟨(R u76 Z1440 76),Z5323,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2377,Z6206,Z2377,Z2377⟩,⟨(R u127 Z3162 127),Z6853,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4680,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),Z5499,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2546 49),Z6402,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),Z7148,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7340,(R u65 Z34 65)⟩,⟨Z1006,(R (R Z4864 u72 72) u100 100),Z1006,Z1006⟩,⟨(R (R Z2077 u100 100) u102 102),Z5839,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),Z6615,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3918 u26 26) u90 90),Z7636,(R u79 Z346 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5209,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u108 Z2274 108),Z6028,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3024 63),Z6756,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4404 u26 26) u90 90),Z7795,(R u15 Z622 15)⟩,⟨Z1492,Z5349,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6232,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,Z6880,Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4751 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2609 49),(R Z6442 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3395,Z7171,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R Z7395 u118 118),(R u1 Z92 1)⟩,⟨Z1051,(R Z4893 u72 72),Z1051,Z1051⟩,⟨Z2110,Z5875,Z2110,Z2110⟩,⟨Z2902,Z6643,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z447 65),(R Z4034 u72 72),Z7670,(R u65 Z447 65)⟩,⟨(R Z1282 u90 90),(R (R Z5233 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2331,Z6138,Z2331,Z2331⟩,⟨Z3086,(R Z6777 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z697 u6 6),Z4484,Z7819,(R Z697 u6 6)⟩,⟨Z1535,Z5408,Z1535,Z1535⟩,⟨(R u108 Z2493 108),Z6272,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3232 63),Z7065,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z913,(R Z4780 u72 72),Z913,Z913⟩,⟨(R u38 (R u34 Z1930 34) 38),(R (R Z5563 u26 26) u90 90),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨Z2664,Z6480,Z2664,Z2664⟩,⟨Z3495,(R Z7225 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3794,Z7465,Z164⟩,⟨Z1081,Z5072,Z1081,Z1081⟩,⟨Z2146,Z5967,Z2146,Z2146⟩,⟨(R u113 Z2952 113),Z6691,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4228,Z7708,(R u76 Z498 76)⟩,⟨Z1376,Z5294,Z1376,Z1376⟩,⟨Z2354,Z6166,Z2354,Z2354⟩,⟨Z3112,Z6822,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z731 15),(R Z4588 u100 100),(R Z7851 u118 118),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5430 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),Z6314,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),Z7119,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z961,(R Z4800 u72 72),Z961,Z961⟩,⟨Z2010,(R (R Z5583 u26 26) u90 90),Z2010,Z2010⟩,⟨Z2695,Z6518,Z2695,Z2695⟩,⟨Z3575,Z7259,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7289,(R u65 Z20 65)⟩,⟨Z984,(R (R (R Z4825 u26 26) u72 72) u90 90),Z984,Z984⟩,⟨Z2040,(R Z5775 u100 100),Z2040,Z2040⟩,⟨(R u38 Z2770 38),Z6590,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z3866,Z7611,(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R Z1179 u88 88),Z5186,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2214 u44 44),Z6007,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3003,Z6740,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z602 76),Z4352,Z7776,(R u76 Z602 76)⟩,⟨Z1453,(R (R Z5327 u26 26) u90 90),Z1453,Z1453⟩,⟨Z2384,Z6211,Z2384,Z2384⟩,⟨(R u127 Z3166 127),Z6857,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4694,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z5504,Z1817,Z1817⟩,⟨(R u49 Z2550 49),Z6418,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z7152,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3701,(R Z7351 u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1016,(R Z4876 u72 72),Z1016,Z1016⟩,⟨(R (R Z2081 u72 72) u100 100),Z5849,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u127 Z2849 127),Z6620,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z375 u6 6),(R Z3992 u72 72),Z7642,(R Z375 u6 6)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5219,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6107,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3049 127),Z6761,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4414 u26 26) u90 90),Z7800,(R u79 Z646 79)⟩,⟨Z1496,(R Z5374 u100 100),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6248,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3210,Z7041,Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4758 u72 72) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R (R Z5530 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2623 113),Z6450,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,Z7181,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,Z7425,(R u65 Z117 65)⟩,⟨Z1058,(R Z4902 u72 72),Z1058,Z1058⟩,⟨Z2122,Z5907,Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u118 118),Z6658,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z455,(R Z4044 u72 72),Z7675,Z455⟩,⟨Z1287,Z5243,Z1287,Z1287⟩,⟨Z2341,Z6144,Z2341,Z2341⟩,⟨(R Z3096 u44 44),Z6786,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u70 Z705 70),Z4502,Z7827,(R u70 Z705 70)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5415,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u108 Z2498 108),Z6282,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3241 63),Z7096,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z935,(R Z4784 u72 72),Z935,Z935⟩,⟨(R u38 (R u34 Z1941 34) 38),(R (R Z5569 u26 26) u90 90),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2669,(R Z6488 u118 118),Z2669,Z2669⟩,⟨Z3503,Z7230,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3813,Z7473,(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1089 24),Z5099,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u34 Z2156 34),Z5978,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u113 Z2958 113),Z6698,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4244,Z7714,(R u15 Z531 15)⟩,⟨Z1389,Z5303,Z1389,Z1389⟩,⟨Z2358,Z6174,Z2358,Z2358⟩,⟨(R u108 Z3116 108),(R Z6827 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4634,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5441,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2532 113),Z6323,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),Z7124,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z967,(R Z4806 u72 72),Z967,Z967⟩,⟨Z2019,(R Z5615 u100 100),Z2019,Z2019⟩,⟨(R Z2699 u100 100),(R Z6526 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3591,Z7264,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,Z7296,(R u65 Z24 65)⟩,⟨(R u24 Z988 24),(R Z4833 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z2044 38),(R Z5783 u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2814 63),(R Z6596 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3875,(R Z7621 u118 118),Z300⟩,⟨(R u24 Z1185 24),Z5193,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2223 108),Z6016,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3013 u90 90),Z6745,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4368,Z7781,(R u108 (R u76 Z607 76) 108)⟩,⟨(R Z1471 u31 31),(R (R Z5333 u26 26) u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2393,Z6220,Z2393,Z2393⟩,⟨Z3187,Z6866,Z3187,Z3187⟩⟩,⟨⟨(R u15 Z767 15),Z4710,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1824,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1824,Z1824⟩,⟨(R u113 Z2576 113),Z6424,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3320,Z7157,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,Z7379,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1020,(R Z4881 u72 72),Z1020,Z1020⟩,⟨Z2086,Z5854,Z2086,Z2086⟩,⟨Z2859,Z6626,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),(R Z4000 u72 72),(R Z7658 u118 118),(R u1 Z415 1)⟩,⟨Z1248,(R (R Z5223 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2300,Z6118,Z2300,Z2300⟩,⟨(R u127 Z3057 127),Z6767,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4440,Z7805,(R u79 Z657 79)⟩,⟨(R u32 Z1502 32),(R Z5380 u100 100),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨Z3219,Z7046,Z3219,Z3219⟩⟩,⟨⟨Z887,(R Z4765 u72 72),Z887,Z887⟩,⟨(R Z1918 u102 102),(R (R (R Z5545 u26 26) u90 90) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2634 113),Z6462,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7191,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7437,(R u65 Z128 65)⟩,⟨Z1071,Z5060,Z1071,Z1071⟩,⟨Z2131,(R Z5947 u118 118),Z2131,Z2131⟩,⟨(R u49 Z2920 49),Z6663,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4152 u100 100),(R Z7685 u118 118),(R (R Z482 u12 12) u26 26)⟩,⟨Z1345,(R Z5269 u100 100),Z1345,Z1345⟩,⟨Z2345,Z6154,Z2345,Z2345⟩,⟨Z3101,Z6807,Z3101,Z3101⟩⟩,⟨⟨(R u70 Z712 70),(R Z4564 u100 100),Z7831,(R u70 Z712 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5419 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6287 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z7109,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z941,(R Z4791 u72 72),Z941,Z941⟩,⟨Z1998,(R (R Z5573 u26 26) u90 90),Z1998,Z1998⟩,⟨Z2678,Z6499,Z2678,Z2678⟩,⟨Z3521,Z7237,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3823,(R Z7488 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1110 70),(R (R Z5108 u26 26) u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2168,Z5986,Z2168,Z2168⟩,⟨Z2968,(R Z6703 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4260 u26 26) u90 90),Z7720,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1394,Z5311,Z1394,Z1394⟩,⟨(R u38 Z2362 38),Z6188,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3125 63),Z6832,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4648,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1786 u33 33),Z5451,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2537 113),Z6336,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),Z7137,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z972,(R Z4811 u72 72),Z972,Z972⟩,⟨Z2028,Z5692,Z2028,Z2028⟩,⟨(R u49 Z2707 49),Z6532,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,Z7269,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7275,(R u1 Z5 1)⟩,⟨(R u24 Z977 24),(R (R (R Z4818 u26 26) u72 72) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z2033 38),(R Z5767 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2744 113),Z6576,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7587,(R u65 Z237 65)⟩,⟨(R u24 Z1133 24),Z5131,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 Z2178 108),Z5996,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2987 u26 26),(R Z6711 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4314 u26 26) u90 90),(R Z7730 u118 118),(R u79 Z557 79)⟩,⟨(R u76 Z1428 76),Z5319,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u38 Z2368 38),Z6202,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3152 127),Z6838,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4668,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,Z5486,Z1808,Z1808⟩,⟨(R u49 Z2543 49),(R Z6344 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z7144,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,Z7334,(R u65 Z30 65)⟩,⟨Z1000,(R (R Z4860 u72 72) u100 100),Z1000,Z1000⟩,⟨Z2049,Z5819,Z2049,Z2049⟩,⟨Z2829,Z6604,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z341 79),Z3883,(R Z7632 u118 118),(R u79 Z341 79)⟩,⟨(R u24 Z1192 24),Z5206,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 Z2269 108),(R Z6024 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3018,Z6752,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4396 u26 26) u90 90),(R Z7792 u118 118),(R u76 Z612 76)⟩,⟨Z1482,(R (R Z5338 u26 26) u90 90),Z1482,Z1482⟩,⟨(R Z2399 u102 102),(R Z6228 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3196,Z6873,Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4722,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1837,(R (R Z5518 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2597 49),Z6436,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,Z7167,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,Z7392,(R u65 Z69 65)⟩,⟨Z1045,(R Z4889 u72 72),Z1045,Z1045⟩,⟨(R Z2107 u33 33),Z5867,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u24 Z2875 24),Z6632,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4024 u72 72),(R Z7665 u118 118),(R u65 Z440 65)⟩,⟨Z1274,(R (R Z5230 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2328,Z6134,Z2328,Z2328⟩,⟨Z3071,Z6773,Z3071,Z3071⟩⟩,⟨⟨Z671,Z4460,Z7814,Z671⟩,⟨(R u32 Z1515 32),Z5400,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2479 u44 44),Z6268,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3227 u118 118),Z7052,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z906,(R (R Z4774 u72 72) u100 100),Z906,Z906⟩,⟨(R u38 (R u34 Z1925 34) 38),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨Z2655,Z6472,Z2655,Z2655⟩,⟨Z3489,(R Z7200 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z148,Z3773,Z7457,Z148⟩,⟨(R u24 Z1077 24),Z5069,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u34 Z2141 34),Z5963,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2943 113),Z6671,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4208,Z7702,(R u76 Z489 76)⟩,⟨Z1369,(R Z5275 u100 100),Z1369,Z1369⟩,⟨Z2351,(R Z6162 u118 118),Z2351,Z2351⟩,⟨(R u108 Z3109 108),Z6818,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z720,(R Z4578 u100 100),(R Z7842 u118 118),Z720⟩,⟨(R u32 (R u24 Z1624 24) 32),(R (R Z5427 u26 26) u90 90),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u113 Z2525 113),Z6302,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z7115,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z952,(R Z4797 u72 72),Z952,Z952⟩,⟨Z2006,(R (R Z5580 u26 26) u90 90),Z2006,Z2006⟩,⟨Z2688,Z6507,Z2688,Z2688⟩,⟨Z3560,(R Z7246 u118 118),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7281 u118 118),(R u1 Z12 1)⟩,⟨(R u24 Z981 24),(R (R (R Z4822 u26 26) u72 72) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2037,(R Z5771 u100 100),Z2037,Z2037⟩,⟨(R u38 Z2761 38),Z6586,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u70 Z290 70),Z3861,Z7604,(R u70 Z290 70)⟩,⟨Z1174,Z5174,Z1174,Z1174⟩,⟨Z2205,Z6003,Z2205,Z2205⟩,⟨Z2992,Z6736,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z599 76),(R Z4332 u100 100),Z7770,(R u76 Z599 76)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5324,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2378,Z6207,Z2378,Z2378⟩,⟨(R u127 Z3163 127),(R Z6854 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4682,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),Z5500,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6406,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3293 127),Z7149,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R Z7341 u118 118),Z35⟩,⟨Z1010,(R (R Z4865 u72 72) u100 100),Z1010,Z1010⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5843,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2841 127),Z6616,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z349 u72 72),Z3922,Z7639,(R Z349 u72 72)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5212 u100 100),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6102,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3025 63),Z6757,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4408 u26 26) u90 90),(R Z7796 u118 118),(R u15 Z632 15)⟩,⟨Z1493,Z5351,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6242,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,(R Z6881 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4753 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1874 38),(R (R Z5525 u26 26) u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2610 49),(R Z6444 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z7172 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z7396,(R u1 Z104 1)⟩,⟨Z1052,(R Z4894 u72 72),Z1052,Z1052⟩,⟨Z2115,Z5883,Z2115,Z2115⟩,⟨(R Z2906 u118 118),(R Z6647 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4036 u72 72),(R Z7671 u118 118),(R u65 Z449 65)⟩,⟨(R Z1283 u90 90),(R (R Z5234 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2338,Z6139,Z2338,Z2338⟩,⟨(R Z3092 u44 44),Z6778,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u70 Z702 70),Z4492,Z7820,(R u70 Z702 70)⟩,⟨Z1536,Z5411,Z1536,Z1536⟩,⟨Z2494,Z6278,Z2494,Z2494⟩,⟨(R u63 Z3233 63),Z7067,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4781 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1932 38),(R (R Z5564 u26 26) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2665,Z6483,Z2665,Z2665⟩,⟨Z3496,Z7226,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3799,(R Z7466 u118 118),(R Z165 u12 12)⟩,⟨Z1083,Z5073,Z1083,Z1083⟩,⟨(R u34 Z2153 34),Z5968,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u113 Z2953 113),(R Z6694 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4232,Z7709,(R u76 Z500 76)⟩,⟨Z1381,Z5295,Z1381,Z1381⟩,⟨Z2355,Z6168,Z2355,Z2355⟩,⟨(R u108 Z3113 108),Z6823,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z732 15),Z4624,(R Z7852 u118 118),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),Z6315,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),Z7120,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z964,(R Z4801 u72 72),Z964,Z964⟩,⟨Z2013,(R (R Z5584 u26 26) u90 90),Z2013,Z2013⟩,⟨(R Z2696 u100 100),Z6519,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3578,Z7261,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z7290 u118 118),(R u65 Z21 65)⟩,⟨Z985,(R (R Z4828 u72 72) u100 100),Z985,Z985⟩,⟨(R u38 Z2041 38),(R Z5777 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u38 Z2773 38),Z6591,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),Z3868,(R Z7616 u118 118),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨(R Z1180 u88 88),Z5188,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2217 108),Z6008,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3005,Z6741,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z603 76),Z4356,Z7778,(R u76 Z603 76)⟩,⟨(R Z1468 u31 31),(R (R Z5328 u26 26) u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2386,Z6212,Z2386,Z2386⟩,⟨Z3175,(R Z6861 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4696,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u34 Z1819 34),Z5506,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6420,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R Z3316 u96 96),Z7154,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,Z7363,(R u1 Z43 1)⟩,⟨(R Z1017 u88 88),(R Z4877 u72 72),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5850,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2850 127),(R Z6622 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,(R (R (R Z3993 u26 26) u72 72) u90 90),Z7653,Z406⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5220,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6108,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3050 127),(R Z6762 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4416 u26 26) u90 90),(R Z7801 u118 118),(R u79 Z647 79)⟩,⟨Z1497,(R Z5375 u100 100),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6252,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3213,Z7042,Z3213,Z3213⟩⟩,⟨⟨Z864,(R Z4760 u72 72),Z864,Z864⟩,⟨(R Z1897 u33 33),(R (R Z5531 u26 26) u90 90),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2624 113),Z6458,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z7184,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,Z7426,(R u65 Z118 65)⟩,⟨Z1059,Z5057,Z1059,Z1059⟩,⟨Z2125,Z5911,Z2125,Z2125⟩,⟨(R Z2910 u88 88),Z6659,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z459,(R Z4048 u72 72),Z7677,Z459⟩,⟨Z1341,Z5246,Z1341,Z1341⟩,⟨Z2342,Z6146,Z2342,Z2342⟩,⟨(R Z3097 u44 44),Z6789,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u70 Z706 70),Z4512,(R Z7828 u118 118),(R u70 Z706 70)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5416,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u108 Z2499 108),Z6283,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7101,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z938,(R (R (R Z4785 u26 26) u72 72) u90 90),Z938,Z938⟩,⟨(R u38 (R Z1948 u6 6) 38),(R (R Z5570 u26 26) u90 90),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨Z2670,Z6490,Z2670,Z2670⟩,⟨Z3505,Z7231,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3814,(R Z7484 u118 118),Z194⟩,⟨(R u24 Z1091 24),(R (R Z5102 u26 26) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 Z2163 108),Z5982,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2961,Z6699,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4248,Z7715,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1390,Z5306,Z1390,Z1390⟩,⟨(R u38 Z2359 38),Z6182,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u108 Z3117 108),Z6828,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z743 79),Z4636,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨(R u113 Z2533 113),Z6326,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z7125,Z3264,Z3264⟩⟩,⟨⟨Z969,(R Z4807 u72 72),Z969,Z969⟩,⟨Z2024,Z5634,Z2024,Z2024⟩,⟨Z2700,(R Z6527 u118 118),Z2700,Z2700⟩,⟨Z3593,Z7265,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7304,(R u65 Z25 65)⟩,⟨(R u24 Z989 24),(R Z4835 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z2045 38),(R Z5785 u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z2821 63),Z6598,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3876,Z7622,(R u15 Z308 15)⟩,⟨(R u24 Z1186 24),(R (R Z5194 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2224 108),Z6018,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3014 u90 90),(R Z6746 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4372 u26 26) u90 90),Z7783,(R u76 Z608 76)⟩,⟨Z1478,(R (R Z5334 u26 26) u90 90),Z1478,Z1478⟩,⟨(R Z2395 u102 102),Z6222,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3188,(R Z6867 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4712,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1828,(R (R Z5514 u26 26) u90 90),Z1828,Z1828⟩,⟨(R (R Z2593 u98 98) u118 118),Z6426,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3324,Z7159,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z7380,(R u65 Z63 65)⟩,⟨(R Z1021 u88 88),(R Z4883 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2089,Z5857,Z2089,Z2089⟩,⟨(R u24 Z2866 24),Z6627,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4004 u72 72),Z7659,(R u1 Z424 1)⟩,⟨Z1254,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1254,Z1254⟩,⟨Z2318,Z6119,Z2318,Z2318⟩,⟨(R u127 Z3061 127),Z6768,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4448,(R Z7806 u118 118),(R u79 Z658 79)⟩,⟨(R u32 Z1503 32),(R Z5381 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2475 u44 44),Z6262,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3222,Z7047,Z3222,Z3222⟩⟩,⟨⟨(R Z888 u26 26),(R Z4768 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1919 u102 102),(R (R (R Z5546 u26 26) u90 90) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2635 113),Z6463,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,Z7193,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,Z7441,(R u65 Z129 65)⟩,⟨Z1072,(R Z5063 u100 100),Z1072,Z1072⟩,⟨Z2133,Z5958,Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R Z6666 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4188,(R Z7687 u118 118),(R (R Z483 u12 12) u26 26)⟩,⟨Z1356,(R Z5270 u100 100),Z1356,Z1356⟩,⟨Z2347,Z6155,Z2347,Z2347⟩,⟨(R u108 Z3105 108),Z6812,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4568 u100 100),(R Z7832 u118 118),(R u70 Z714 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6288 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),Z7110,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z948,(R Z4792 u72 72),Z948,Z948⟩,⟨Z1999,(R (R Z5574 u26 26) u90 90),Z1999,Z1999⟩,⟨Z2680,Z6500,Z2680,Z2680⟩,⟨Z3525,Z7239,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3830,Z7567,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1119 70),(R (R Z5111 u26 26) u90 90),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2169,Z5987,Z2169,Z2169⟩,⟨Z2971,(R Z6704 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z550 79),(R Z4274 u100 100),(R Z7721 u118 118),(R u79 Z550 79)⟩,⟨(R u32 Z1399 32),Z5312,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u38 Z2363 38),Z6190,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3127 63),Z6833,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4656,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u33 33),(R Z5465 u100 100),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2538 113),Z6338,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7138,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z973,(R Z4812 u72 72),Z973,Z973⟩,⟨Z2029,(R Z5761 u100 100),Z2029,Z2029⟩,⟨(R u49 Z2719 49),Z6570,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R Z7270 u118 118),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R Z7276 u118 118),(R u1 Z8 1)⟩,⟨Z978,(R (R (R Z4819 u26 26) u72 72) u90 90),Z978,Z978⟩,⟨(R u38 Z2034 38),(R Z5768 u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2745 113),Z6578,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,Z7599,(R u65 Z238 65)⟩,⟨Z1167,(R Z5153 u100 100),Z1167,Z1167⟩,⟨Z2181,Z5998,Z2181,Z2181⟩,⟨(R Z2989 u26 26),(R Z6712 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4316 u26 26) u90 90),Z7731,(R u76 Z593 76)⟩,⟨Z1429,Z5320,Z1429,Z1429⟩,⟨Z2371,Z6203,Z2371,Z2371⟩,⟨(R u127 Z3153 127),Z6849,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4672,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,Z5491,Z1809,Z1809⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6346,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7145,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,Z7335,(R u65 Z31 65)⟩,⟨Z1004,(R (R Z4861 u72 72) u100 100),Z1004,Z1004⟩,⟨Z2050,Z5823,Z2050,Z2050⟩,⟨(R u127 Z2834 127),Z6607,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7634,(R u79 Z343 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5207,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u108 Z2271 108),Z6026,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3019 63),Z6753,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z618,(R (R Z4400 u26 26) u90 90),Z7793,Z618⟩,⟨Z1490,(R (R Z5339 u26 26) u90 90),Z1490,Z1490⟩,⟨(R Z2400 u102 102),Z6230,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3197,Z6878,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4724,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1843 u44 44),(R (R Z5519 u26 26) u90 90),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2598 49),Z6438,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R Z7168 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7393 u118 118),Z88⟩,⟨Z1046,(R Z4890 u72 72),Z1046,Z1046⟩,⟨(R Z2108 u33 33),Z5870,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u24 Z2878 24),Z6639,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4028 u72 72),Z7667,(R u65 Z441 65)⟩,⟨Z1277,(R (R Z5231 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2329,Z6135,Z2329,Z2329⟩,⟨Z3075,Z6775,Z3075,Z3075⟩⟩,⟨⟨Z690,Z4468,Z7816,Z690⟩,⟨(R u32 Z1516 32),Z5404,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u108 Z2491 108),Z6270,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R Z3228 u118 118),Z7057,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4776 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1927 38),(R (R Z5561 u26 26) u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2656,Z6478,Z2656,Z2656⟩,⟨Z3491,Z7218,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z154,Z3774,Z7458,Z154⟩,⟨(R u24 Z1078 24),Z5070,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u34 Z2144 34),Z5964,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2946 113),Z6672,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z492,(R Z4216 u100 100),(R Z7703 u118 118),Z492⟩,⟨Z1371,(R Z5276 u100 100),Z1371,Z1371⟩,⟨Z2352,(R Z6163 u118 118),Z2352,Z2352⟩,⟨Z3110,Z6820,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z727 15),(R Z4580 u100 100),(R Z7849 u118 118),(R u15 Z727 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5428 u26 26) u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2526 113),Z6306,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z7116 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z953,(R Z4798 u72 72),Z953,Z953⟩,⟨Z2007,(R (R Z5581 u26 26) u90 90),Z2007,Z2007⟩,⟨Z2691,Z6508,Z2691,Z2691⟩,⟨Z3572,Z7257,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3641,Z7287,(R (R u1 Z18 1) u33 33)⟩,⟨(R u24 Z982 24),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2038,(R Z5772 u100 100),Z2038,Z2038⟩,⟨(R u38 Z2767 38),Z6587,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z3863,Z7609,(R (R u70 Z294 70) u72 72)⟩,⟨(R Z1176 u88 88),Z5177,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2210 u44 44),Z6004,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2997,Z6737,Z2997,Z2997⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4340,Z7773,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1447,Z5325,Z1447,Z1447⟩,⟨Z2380,Z6208,Z2380,Z2380⟩,⟨(R u127 Z3164 127),Z6855,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4684,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),Z5502,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2548 49),Z6414,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R Z7150 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,Z7346,(R u1 Z37 1)⟩,⟨Z1011,(R (R Z4866 u72 72) u100 100),Z1011,Z1011⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5846,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2846 127),Z6618,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z359 24),(R Z3984 u72 72),Z7640,(R u24 Z359 24)⟩,⟨(R u24 Z1198 24),Z5215,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6103,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3037 63),Z6758,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4409 u26 26) u90 90),Z7797,(R u15 Z634 15)⟩,⟨Z1494,Z5360,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6244,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,Z6882,Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1879 38),(R (R Z5528 u26 26) u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2621 113),Z6446,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3413,Z7176,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,Z7422,(R u65 Z115 65)⟩,⟨Z1053,(R Z4898 u72 72),Z1053,Z1053⟩,⟨Z2116,Z5895,Z2116,Z2116⟩,⟨(R (R Z2907 u88 88) u118 118),Z6651,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4038 u72 72),Z7672,(R u65 Z450 65)⟩,⟨(R Z1285 u90 90),Z5235,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2339,Z6140,Z2339,Z2339⟩,⟨(R Z3094 u44 44),Z6782,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z703,Z4496,(R Z7821 u118 118),Z703⟩,⟨Z1546,Z5412,Z1546,Z1546⟩,⟨Z2495,Z6279,Z2495,Z2495⟩,⟨(R u63 Z3234 63),Z7071,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4782 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 (R u34 Z1935 34) 38),(R (R Z5567 u26 26) u90 90),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨Z2666,(R Z6486 u118 118),Z2666,Z2666⟩,⟨Z3498,Z7227,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3800,Z7470,(R u76 Z175 76)⟩,⟨Z1085,(R (R Z5074 u26 26) u90 90),Z1085,Z1085⟩,⟨(R u34 Z2154 34),Z5970,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u113 Z2955 113),(R Z6695 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4236,(R Z7710 u118 118),(R Z510 u90 90)⟩,⟨Z1382,Z5296,Z1382,Z1382⟩,⟨(R u38 Z2356 38),Z6170,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u108 Z3114 108),Z6825,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4628,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5439,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u113 Z2530 113),Z6318,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),Z7121,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z965,(R (R Z4803 u72 72) u100 100),Z965,Z965⟩,⟨Z2015,(R (R Z5585 u26 26) u90 90),Z2015,Z2015⟩,⟨(R Z2697 u100 100),Z6520,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3585,Z7262,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z7291,(R u65 Z22 65)⟩,⟨Z986,(R Z4831 u72 72),Z986,Z986⟩,⟨(R u38 Z2042 38),(R Z5778 u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2775,(R Z6594 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3873,Z7617,(R (R u70 Z298 70) u102 102)⟩,⟨Z1181,Z5189,Z1181,Z1181⟩,⟨(R u108 Z2218 108),Z6014,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3008,Z6742,Z3008,Z3008⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4360,Z7779,(R u108 (R u76 Z604 76) 108)⟩,⟨(R Z1469 u31 31),(R (R (R Z5330 u26 26) u90 90) u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2387,Z6218,Z2387,Z2387⟩,⟨Z3177,Z6862,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z762 15),Z4700,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u34 Z1821 34),Z5507,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2569 113),Z6422,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,Z7155,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3704,Z7370,(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1018 u88 88),(R Z4879 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R Z6623 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z3994 u26 26) u72 72) u90 90),Z7654,(R u1 Z411 1)⟩,⟨(R u24 Z1205 24),Z5221,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6110,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3051 127),Z6763,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4420 u26 26) u90 90),Z7802,(R u79 Z648 79)⟩,⟨Z1499,(R Z5378 u100 100),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6258,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,Z7044,Z3215,Z3215⟩⟩,⟨⟨(R Z885 u26 26),(R Z4761 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1911,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2632 113),Z6459,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z7185,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R Z7432 u118 118),(R u65 Z126 65)⟩,⟨Z1063,Z5058,Z1063,Z1063⟩,⟨Z2128,Z5931,Z2128,Z2128⟩,⟨(R (R Z2911 u88 88) u118 118),Z6660,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4136 u26 26) u90 90),(R Z7683 u118 118),(R (R Z480 u12 12) u26 26)⟩,⟨Z1343,Z5251,Z1343,Z1343⟩,⟨Z2343,Z6147,Z2343,Z2343⟩,⟨Z3099,Z6790,Z3099,Z3099⟩⟩,⟨⟨(R u70 Z708 70),(R Z4560 u100 100),Z7829,(R u70 Z708 70)⟩,⟨(R Z1550 u96 96),Z5417,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2504,Z6284,Z2504,Z2504⟩,⟨(R u127 Z3248 127),Z7106,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z939,(R Z4787 u72 72),Z939,Z939⟩,⟨Z1977,(R (R Z5571 u26 26) u90 90),Z1977,Z1977⟩,⟨Z2671,Z6492,Z2671,Z2671⟩,⟨Z3506,Z7235,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3816,Z7485,(R u1 Z213 1)⟩,⟨Z1094,(R (R Z5103 u26 26) u90 90),Z1094,Z1094⟩,⟨(R u108 Z2165 108),Z5983,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,Z6700,Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4252,(R Z7716 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1392,Z5308,Z1392,Z1392⟩,⟨Z2360,Z6186,Z2360,Z2360⟩,⟨Z3119,Z6830,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z744 79),Z4638,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,Z5449,Z1770,Z1770⟩,⟨(R u113 Z2534 113),Z6327,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z7126 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z970,(R Z4809 u72 72),Z970,Z970⟩,⟨Z2025,Z5643,Z2025,Z2025⟩,⟨(R u49 Z2701 49),(R Z6528 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,Z7266,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7305 u118 118),(R u65 Z27 65)⟩,⟨Z990,(R Z4836 u72 72),Z990,Z990⟩,⟨(R u38 Z2046 38),(R Z5786 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2823 63),Z6599,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R Z7628 u118 118),(R u15 Z309 15)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5196,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 Z2225 108),Z6019,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3015 u90 90),Z6747,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4376 u26 26) u90 90),(R Z7785 u118 118),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1479,(R (R Z5335 u26 26) u90 90),Z1479,Z1479⟩,⟨(R Z2396 u102 102),Z6223,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3192,Z6868,Z3192,Z3192⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4716,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u34 Z1830 34),(R (R Z5515 u26 26) u90 90),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2594,Z6428,Z2594,Z2594⟩,⟨Z3325,Z7160,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7381 u118 118),(R u65 Z64 65)⟩,⟨(R Z1022 u88 88),(R Z4885 u72 72),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2095,Z5859,Z2095,Z2095⟩,⟨Z2871,Z6628,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4012 u72 72) u100 100),Z7660,(R u1 Z426 1)⟩,⟨(R Z1259 u26 26),(R (R Z5227 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2319,Z6122,Z2319,Z2319⟩,⟨(R u127 Z3062 127),Z6770,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,Z7807,(R u79 Z659 79)⟩,⟨(R u32 Z1504 32),Z5393,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2476 u44 44),Z6263,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R Z3224 u118 118),Z7049,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z889 u26 26),(R Z4769 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1920 u102 102),(R (R (R Z5547 u26 26) u90 90) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2636 113),Z6467,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z7195,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R Z7442 u118 118),(R u65 Z130 65)⟩,⟨Z1074,Z5065,Z1074,Z1074⟩,⟨Z2134,Z5959,Z2134,Z2134⟩,⟨(R u49 Z2926 49),(R Z6667 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4196,Z7698,(R Z484 u26 26)⟩,⟨(R Z1363 u31 31),(R Z5271 u100 100),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2348,Z6156,Z2348,Z2348⟩,⟨Z3106,Z6814,Z3106,Z3106⟩⟩,⟨⟨(R u70 Z715 70),(R Z4572 u100 100),(R Z7838 u118 118),(R u70 Z715 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5423 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z6290,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),Z7111,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z949,(R Z4793 u72 72),Z949,Z949⟩,⟨Z2001,(R (R Z5577 u26 26) u90 90),Z2001,Z2001⟩,⟨Z2682,Z6502,Z2682,Z2682⟩,⟨Z3547,Z7240,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3842,Z7577,(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5112 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2172,Z5988,Z2172,Z2172⟩,⟨Z2976,Z6706,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z551 79),(R Z4276 u100 100),Z7727,(R u79 Z551 79)⟩,⟨(R u32 Z1401 32),(R (R Z5313 u26 26) u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2364,Z6198,Z2364,Z2364⟩,⟨(R u63 Z3128 63),Z6835,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4658,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u33 33),(R Z5469 u100 100),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2540 113),Z6339,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z7141,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z974,(R (R (R Z4813 u26 26) u72 72) u90 90),Z974,Z974⟩,⟨Z2030,(R Z5762 u100 100),Z2030,Z2030⟩,⟨(R u113 Z2738 113),Z6571,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,Z7271,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7277,(R u1 Z9 1)⟩,⟨Z979,(R (R (R Z4820 u26 26) u72 72) u90 90),Z979,Z979⟩,⟨Z2035,(R Z5769 u100 100),Z2035,Z2035⟩,⟨(R Z2750 u118 118),Z6579,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,Z7601,(R u65 Z239 65)⟩,⟨Z1168,(R Z5156 u100 100),Z1168,Z1168⟩,⟨(R Z2187 u98 98),Z5999,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2990 u26 26),Z6731,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u76 Z594 76),Z4320,(R Z7732 u118 118),(R u76 Z594 76)⟩,⟨(R u76 Z1430 76),Z5321,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2375,Z6204,Z2375,Z2375⟩,⟨(R u127 Z3154 127),Z6852,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4676,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1810,Z5497,Z1810,Z1810⟩,⟨(R u49 Z2545 49),Z6347,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),Z7146,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z7336,(R u65 Z32 65)⟩,⟨Z1005,(R (R Z4862 u72 72) u100 100),Z1005,Z1005⟩,⟨Z2064,Z5824,Z2064,Z2064⟩,⟨(R u127 Z2837 127),Z6608,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3906,Z7635,(R u79 Z344 79)⟩,⟨(R u24 Z1194 24),(R (R Z5208 u26 26) u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6027,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u63 Z3023 63),Z6755,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4401 u26 26) u90 90),(R Z7794 u118 118),(R u15 Z621 15)⟩,⟨Z1491,(R Z5342 u100 100),Z1491,Z1491⟩,⟨Z2401,Z6231,Z2401,Z2401⟩,⟨Z3198,(R Z6879 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4732,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R Z5520 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u49 Z2607 49),Z6439,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3359,Z7169,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,Z7394,(R u1 Z91 1)⟩,⟨Z1048,(R Z4892 u72 72),Z1048,Z1048⟩,⟨(R Z2109 u33 33),Z5872,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2891,Z6642,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z446 65),(R Z4032 u72 72),Z7669,(R u65 Z446 65)⟩,⟨Z1280,(R (R Z5232 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2330,Z6136,Z2330,Z2330⟩,⟨Z3082,Z6776,Z3082,Z3082⟩⟩,⟨⟨(R Z695 u6 6),(R Z4476 u100 100),(R Z7817 u118 118),(R Z695 u6 6)⟩,⟨Z1534,Z5405,Z1534,Z1534⟩,⟨(R u108 Z2492 108),Z6271,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R Z3229 u118 118),Z7062,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4777 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R (R Z5562 u26 26) u90 90),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2657,Z6479,Z2657,Z2657⟩,⟨Z3493,Z7220,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z160,Z3793,(R Z7459 u118 118),Z160⟩,⟨(R u24 Z1080 24),Z5071,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u34 Z2145 34),Z5966,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2947 113),Z6690,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4224,Z7705,(R u76 Z496 76)⟩,⟨Z1375,Z5285,Z1375,Z1375⟩,⟨(R u38 Z2353 38),(R Z6164 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u108 Z3111 108),Z6821,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4584 u100 100),Z7850,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5429 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),Z6308,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),Z7117,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z960,(R (R (R Z4799 u26 26) u72 72) u90 90),Z960,Z960⟩,⟨Z2009,(R (R Z5582 u26 26) u90 90),Z2009,Z2009⟩,⟨(R Z2694 u100 100),Z6510,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3574,Z7258,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7288 u118 118),(R u65 Z19 65)⟩,⟨(R u24 Z983 24),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2039,(R Z5774 u100 100),Z2039,Z2039⟩,⟨(R u38 Z2769 38),Z6588,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z3864,(R Z7610 u118 118),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨(R Z1177 u88 88),Z5183,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2212 u44 44),Z6006,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3002,Z6739,Z3002,Z3002⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4348,Z7775,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1452,Z5326,Z1452,Z1452⟩,⟨Z2381,Z6210,Z2381,Z2381⟩,⟨(R u127 Z3165 127),Z6856,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨(R Z1815 u100 100),Z5503,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6416,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3296 127),Z7151,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,Z7350,(R u1 Z38 1)⟩,⟨Z1012,(R (R Z4867 u72 72) u100 100),Z1012,Z1012⟩,⟨(R (R Z2080 u72 72) u102 102),Z5847,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z2847 127),Z6619,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z372 24),(R Z3988 u72 72),(R Z7641 u118 118),(R u24 Z372 24)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5218,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6106,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3045 127),Z6760,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4412 u26 26) u90 90),Z7799,(R u79 Z645 79)⟩,⟨Z1495,Z5361,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6246,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3209,(R Z6883 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4755 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1880 38),(R (R Z5529 u26 26) u90 90),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2622 113),Z6448,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3415,Z7177,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,Z7423,(R u65 Z116 65)⟩,⟨Z1057,(R Z4901 u72 72),Z1057,Z1057⟩,⟨Z2121,Z5903,Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u118 118),Z6652,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4040 u72 72),Z7674,(R u65 Z452 65)⟩,⟨(R Z1286 u90 90),(R Z5237 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2340,Z6143,Z2340,Z2340⟩,⟨(R Z3095 u44 44),Z6784,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z704,Z4500,Z7822,Z704⟩,⟨(R (R Z1547 u90 90) u96 96),Z5414,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u108 Z2497 108),Z6280,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3238 63),Z7081,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z917,(R Z4783 u72 72),Z917,Z917⟩,⟨(R u38 (R u34 Z1936 34) 38),(R (R Z5568 u26 26) u90 90),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨Z2667,(R Z6487 u118 118),Z2667,Z2667⟩,⟨Z3501,Z7229,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3810,(R Z7472 u118 118),(R u76 Z181 76)⟩,⟨(R u24 Z1087 24),(R (R Z5088 u26 26) u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2155,Z5971,Z2155,Z2155⟩,⟨(R u113 Z2956 113),(R Z6696 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,Z4240,Z7712,Z512⟩,⟨Z1388,Z5297,Z1388,Z1388⟩,⟨(R u38 Z2357 38),Z6172,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3115,Z6826,Z3115,Z3115⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4632,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 (R u34 Z1729 34) 38),Z5440,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u113 Z2531 113),Z6319,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z7122,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z966,(R Z4805 u72 72),Z966,Z966⟩,⟨Z2016,(R (R Z5586 u26 26) u90 90),Z2016,Z2016⟩,⟨(R Z2698 u100 100),Z6522,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3589,(R Z7263 u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R Z7292 u118 118),(R u65 Z23 65)⟩,⟨(R u24 Z987 24),(R Z4832 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z2043 38),(R Z5779 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2806,(R Z6595 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),Z3874,Z7619,(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5190,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 Z2219 108),Z6015,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3012,Z6744,Z3012,Z3012⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4364,(R Z7780 u118 118),(R u108 (R u76 Z606 76) 108)⟩,⟨(R Z1470 u31 31),(R (R Z5332 u26 26) u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2390,Z6219,Z2390,Z2390⟩,⟨Z3182,Z6865,Z3182,Z3182⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4708,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u34 Z1822 34),(R (R Z5509 u26 26) u90 90),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2571 113),Z6423,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3318,(R Z7156 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3706,Z7377,(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1019 u88 88),(R Z4880 u72 72),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2084,Z5853,Z2084,Z2084⟩,⟨Z2855,(R Z6624 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z3996 u26 26) u72 72) u90 90),Z7657,(R u1 Z414 1)⟩,⟨Z1235,(R (R Z5222 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2295,Z6111,Z2295,Z2295⟩,⟨(R u127 Z3056 127),Z6764,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4424,Z7804,(R u79 Z656 79)⟩,⟨Z1500,(R Z5379 u100 100),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6259,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3216,Z7045,Z3216,Z3216⟩⟩,⟨⟨(R Z886 u26 26),(R Z4762 u72 72),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1912,(R (R (R Z5544 u26 26) u90 90) u100 100),Z1912,Z1912⟩,⟨(R u113 Z2633 113),Z6460,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R Z7186 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7436,(R u65 Z127 65)⟩,⟨Z1070,(R (R Z5059 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2130,Z5943,Z2130,Z2130⟩,⟨Z2912,Z6662,Z2912,Z2912⟩⟩,⟨⟨(R Z481 u12 12),Z4144,Z7684,(R Z481 u12 12)⟩,⟨Z1344,Z5256,Z1344,Z1344⟩,⟨Z2344,Z6148,Z2344,Z2344⟩,⟨(R u108 Z3100 108),(R Z6791 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4562 u100 100),(R Z7830 u118 118),(R u70 Z711 70)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5418 u26 26) u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R Z6286 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),Z7107,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z940,(R (R Z4789 u72 72) u100 100),Z940,Z940⟩,⟨Z1978,(R (R Z5572 u26 26) u90 90),Z1978,Z1978⟩,⟨Z2673,Z6498,Z2673,Z2673⟩,⟨Z3517,(R Z7236 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3821,(R Z7486 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1108 70),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u108 Z2166 108),Z5984,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2966,(R Z6702 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4256,Z7717,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1393,Z5309,Z1393,Z1393⟩,⟨Z2361,Z6187,Z2361,Z2361⟩,⟨Z3124,Z6831,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z745 79),Z4640,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1773,Z5450,Z1773,Z1773⟩,⟨(R u113 Z2535 113),Z6334,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z7127,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u24 Z971 24),(R Z4810 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2027,Z5689,Z2027,Z2027⟩,⟨(R u49 Z2706 49),Z6530,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,Z7268,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,Z7329,(R u65 Z28 65)⟩,⟨Z998,(R Z4837 u72 72),Z998,Z998⟩,⟨Z2047,(R Z5787 u100 100),Z2047,Z2047⟩,⟨(R u63 Z2824 63),Z6600,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,Z7629,(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5198 u100 100),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2229,(R Z6022 u118 118),Z2229,Z2229⟩,⟨(R Z3016 u90 90),Z6748,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R (R Z4384 u26 26) u90 90) u100 100),Z7786,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1480,(R (R Z5336 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2397,(R Z6226 u118 118),Z2397,Z2397⟩,⟨Z3194,Z6870,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z788 79),Z4718,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u34 Z1831 34),(R (R Z5516 u26 26) u90 90),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2595 49),Z6434,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3328,(R Z7161 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3721,Z7382,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1023,(R Z4886 u72 72),Z1023,Z1023⟩,⟨(R Z2104 u33 33),Z5863,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u24 Z2872 24),Z6630,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4018 u72 72),Z7663,(R u65 Z434 65)⟩,⟨(R Z1260 u26 26),(R (R Z5228 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,Z6124,Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z6771,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4456,Z7812,(R u79 Z660 79)⟩,⟨Z1510,Z5394,Z1510,Z1510⟩,⟨(R Z2477 u44 44),Z6264,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3225 u118 118),Z7050,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z902,(R (R (R Z4770 u26 26) u72 72) u90 90),Z902,Z902⟩,⟨(R Z1922 u102 102),(R (R (R Z5548 u26 26) u90 90) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2645,Z6468,Z2645,Z2645⟩,⟨Z3465,Z7198,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3769,Z7443,Z139⟩,⟨Z1075,Z5066,Z1075,Z1075⟩,⟨Z2135,Z5960,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R Z6668 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4200 u26 26) u90 90),Z7699,(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1364 u31 31),(R Z5273 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2349,Z6158,Z2349,Z2349⟩,⟨(R u108 Z3107 108),(R Z6816 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z716,(R Z4574 u100 100),Z7839,Z716⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z5424 u26 26) u90 90),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2518 49),Z6292,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z7112,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z950,(R Z4795 u72 72),Z950,Z950⟩,⟨Z2002,(R (R Z5578 u26 26) u90 90),Z2002,Z2002⟩,⟨Z2684,Z6503,Z2684,Z2684⟩,⟨Z3553,Z7241,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3847,Z7581,(R u65 Z232 65)⟩,⟨Z1129,(R (R Z5113 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 Z2174 108),Z5994,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2977,Z6707,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),Z4302,(R Z7728 u118 118),(R u79 Z555 79)⟩,⟨(R u32 Z1412 32),Z5314,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u38 Z2365 38),Z6199,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3140 63),Z6836,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4660,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u33 33),(R Z5470 u100 100),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2541,(R Z6342 u118 118),Z2541,Z2541⟩,⟨(R u63 Z3270 63),Z7142,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u24 Z975 24),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z2031 38),(R Z5764 u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2739 113),Z6572,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,Z7272,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37054 ok37054)
