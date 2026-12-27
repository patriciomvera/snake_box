import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s13093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 882782498147827724) (lf 57349) (lf 57349)) (lf 105565801365660) (lf 2007157) (lf 702640715028725776)) (node (node (lf 87970662170764) (lf 720976) (lf 87970662170764) (lf 87970662170764)) (lf 127556839325892) (lf 9445859000902036996286) (lf 8855337961075482624028)) (node (node (lf 1564833) (lf 8707809069770579001418) (lf 1564833) (lf 1564833)) (lf 14832804037) (lf 3178821) (lf 1080983764853276724)) (node (lf 1466419) (lf 7852564549) (lf 107214866432052) (lf 123159127752782))) (node (node (node (lf 11208351879) (lf 103365233573926) (lf 11208351879) (lf 11208351879)) (lf 1153027620231151776) (lf 16712130791) (lf 123154966413328)) (node (node (lf 1237139) (lf 9002857885863061717048) (lf 1237139) (lf 1237139)) (lf 7315480645) (lf 3219847) (lf 8855301942174068244526)) (node (lf 1581217) (lf 1794139) (lf 3514795) (lf 1080987068085960758)) (node (lf 1387172460931514421) (lf 16712081641) (lf 963877535123947578) (lf 12819152934))) (node (node (node (lf 7453250302387237781643) (lf 107764488110136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 47834058006599) (lf 1121531563521933496) (lf 9150485859658302554128)) (node (node (lf 10537361547) (lf 990895278289190972) (lf 10537361547) (lf 10537361547)) (lf 100949364644900102929465358) (lf 3522847) (lf 1080959576402952238)) (node (lf 1515687) (lf 123709890978005) (lf 3342709) (lf 9150485886046581620800)) (node (lf 12953526455) (lf 16108069098) (lf 123158725681224) (lf 9395339272))) (node (node (node (lf 11745239183) (lf 111063828348996) (lf 11745239183) (lf 11745239183)) (lf 57729796874311) (lf 68726792364093) (lf 900805692213329948)) (node (node (lf 14832345243) (lf 107758045757508) (lf 14832345243) (lf 14832345243)) (lf 120410819158163) (lf 3506487) (lf 1080969471201902644)) (node (lf 1941675) (lf 1153045214564941984) (lf 878307490117713936) (lf 8855392028460266979400)) (node (lf 9224227824150619963546) (lf 13577380161132323242064) (lf 123159665205334) (lf 5906235400)))) (node (node (node (node (lf 548869) (lf 8707745985290935238668) (lf 548869) (lf 548869)) (lf 516143) (lf 68727329169461) (lf 1008901983706660880)) (node (node (lf 1237139) (lf 16375513168) (lf 1237139) (lf 1237139)) (lf 129207314800843) (lf 8658034801) (lf 1008926173768138780)) (node (node (lf 1237135) (lf 1062970465587003472) (lf 1237135) (lf 1237135)) (lf 1761367) (lf 3342661) (lf 15033401396)) (node (lf 102816619585683) (lf 16040927463) (lf 117660831105076) (lf 123159530405972))) (node (node (node (lf 13356032135) (lf 103365502009386) (lf 13356032135) (lf 13356032135)) (lf 581699) (lf 16577880247) (lf 7084369458605781860368)) (node (node (lf 12282159251) (lf 7305793462074738245692) (lf 12282159251) (lf 12282159251)) (lf 7315480589) (lf 3293449) (lf 1008922876441165870)) (node (lf 15101075617) (lf 8191345281055680184474) (lf 3309929) (lf 7379562422871689527354)) (node (lf 135802102669491) (lf 1925227) (lf 900827140743299136) (lf 13154902084))) (node (node (node (lf 9731940491) (lf 129754720993336) (lf 9731940491) (lf 9731940491)) (lf 127007486189767) (lf 8389615707) (lf 1117015862554853392)) (node (node (lf 14698111123) (lf 9003002003250161090620) (lf 14698111123) (lf 14698111123)) (lf 1071978770998018190) (lf 3326247) (lf 123157516566580)) (node (lf 15570763942) (lf 1008927827197329564) (lf 3187075) (lf 8855392024062220468288)) (node (lf 1581241) (lf 7449731119) (lf 954876383787122766) (lf 13288128520))) (node (node (node (lf 11745222791) (lf 120959433146436) (lf 11745222791) (lf 11745222791)) (lf 57729259986953) (lf 1007727) (lf 123155771719708)) (node (node (lf 14832345229) (lf 8707809066472044118084) (lf 14832345229) (lf 14832345229)) (lf 64327403610195) (lf 3359035) (lf 963880277192015924)) (node (lf 1548429) (lf 106994141370981130044981282) (lf 900827138327379996) (lf 1008923977697640520)) (node (lf 35738222026781) (lf 140753663541484) (lf 123159933640794) (lf 103363488743436)))) (node (node (node (node (lf 1597579) (lf 7748542315054057996300) (lf 1597579) (lf 1597579)) (lf 1564847) (lf 16645005554) (lf 819734300642934800)) (node (node (lf 14161436819) (lf 15570108504) (lf 14161436819) (lf 14161436819)) (lf 981897982089117834) (lf 17249018081) (lf 900815587817979950)) (node (node (lf 2214830097) (lf 9003074078436385194076) (lf 2214830097) (lf 2214830097)) (lf 999917328870719638) (lf 3490127) (lf 7379562420672666271798)) (node (lf 102266796662930) (lf 16577781959) (lf 878304194132918326) (lf 123159664623702))) (node (node (node (lf 1138699) (lf 120957688315946) (lf 1138699) (lf 1138699)) (lf 1663171) (lf 66528306077753) (lf 7379562399781945344016)) (node (node (lf 1515681) (lf 882808886963765308) (lf 1515681) (lf 1515681)) (lf 7315628113) (lf 3522833) (lf 8855401021365870575662)) (node (lf 10847144907794593103878) (lf 1810525) (lf 3457393) (lf 8855337977568157040698)) (node (lf 9076653869361651925142) (lf 16846266603) (lf 981891934036115520) (lf 1826896))) (node (node (node (lf 1171471) (lf 12617121852) (lf 1171471) (lf 1171471)) (lf 8486430125394151096454) (lf 16846315707) (lf 8043564128240474112028)) (node (node (lf 1286173) (lf 891820484265033796) (lf 1286173) (lf 1286173)) (lf 5436465169) (lf 3309867) (lf 900822184887795764)) (node (lf 12550791339) (lf 778327) (lf 3416479) (lf 1117015865776078912)) (node (lf 1531963) (lf 16175194287) (lf 113262784905294) (lf 15570108424))) (node (node (node (lf 1187857) (lf 13288210502) (lf 1187857) (lf 1187857)) (lf 57730333745221) (lf 2105591) (lf 1008906382558543900)) (node (node (lf 270363) (lf 9003074065242245660740) (lf 270363) (lf 270363)) (lf 51133264076869) (lf 3350935) (lf 123159127375924)) (node (lf 129754989936780) (lf 1990891) (lf 878307492130979886) (lf 1080987069293920328)) (node (lf 68723570860061) (lf 7852679219) (lf 136354475827320) (lf 9395961868)))) (node (node (node (node (lf 4630585349) (lf 1062926485121794060) (lf 4630585349) (lf 4630585349)) (lf 11806492703664705601568) (lf 8121147479) (lf 927820693310439440)) (node (node (lf 1745053) (lf 134155183489116) (lf 1745053) (lf 1745053)) (lf 6241787979) (lf 17248821441) (lf 95665833541678)) (node (lf 10805813393) (lf 66526426882133) (lf 3391835) (lf 7822320307239519846454)) (node (lf 64325255864371) (lf 13282196222757368004680) (lf 107214598537270) (lf 136354475245688))) (node (node (node (lf 9597722763) (lf 11946033202) (lf 9597722763) (lf 9597722763)) (lf 116561655931074) (lf 113643749955258445950812216) (lf 7822320286348798918672)) (node (node (lf 3959660571) (lf 909830484191166524) (lf 3959660571) (lf 3959660571)) (lf 6241689613) (lf 3490077) (lf 1080987067549089838)) (node (lf 15503581351) (lf 68725718605853) (lf 3178869) (lf 7822320312737077985344)) (node (lf 66524279136309) (lf 15772246187) (lf 107215269625920) (lf 16376127604))) (node (node (node (lf 5301739535) (lf 127555966140476) (lf 5301739535) (lf 5301739535)) (lf 44535120453701) (lf 1130536563082215610) (lf 783712105391308828)) (node (node (lf 10478164998020038606860) (lf 909834882237677636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 7583965201) (lf 3375413) (lf 102262903357492)) (node (lf 15772115115) (lf 1827031) (lf 3383707) (lf 8855365006862502707272)) (node (lf 94905178124558541550600218) (lf 16040911023) (lf 1080980471888609364) (lf 1044942872669356040))) (node (node (node (lf 10035389081661512728588) (lf 120959835799626) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 57729796874249) (lf 2056431) (lf 7379562406379015110684)) (node (node (lf 86441664369572614215221262) (lf 8707854103567829532742) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 134705007206611) (lf 3473729) (lf 1080980466318344244)) (node (lf 855780147877691534) (lf 7315726437) (lf 123158389964846) (lf 1080973870054113352)) (node (lf 68723570810909) (lf 16577880243) (lf 6420169578360718196752) (lf 7305757406889440149516))))) (node (node (node (node (node (lf 90117) (lf 7748515293456293724172) (lf 90117) (lf 90117)) (lf 532543) (lf 68727597867093) (lf 6715398548333900709904)) (node (node (lf 10738606222) (lf 14764703824) (lf 10738606222) (lf 10738606222)) (lf 15570903238) (lf 8658067577) (lf 900805695703154716)) (node (node (lf 1269911) (lf 1098989367538155594) (lf 1269911) (lf 1269911)) (lf 16443482325) (lf 3195205) (lf 1117012562409111604)) (node (lf 32439284441139) (lf 7047274567) (lf 109964249595956) (lf 1008923978502946900))) (node (node (node (lf 13355835527) (lf 11140726822) (lf 13355835527) (lf 13355835527)) (lf 1153027620231119008) (lf 16712130775) (lf 1080943082922737680)) (node (node (lf 1237127) (lf 891813886658396216) (lf 1237127) (lf 1237127)) (lf 5033730061) (lf 3350935) (lf 864786794288775214)) (node (lf 1843361) (lf 104576584825608357357961242) (lf 3342691) (lf 1117015865104990262)) (node (lf 1499191) (lf 16175145161) (lf 981891933633462330) (lf 12819185706))) (node (node (node (lf 1155085) (lf 12348686392) (lf 1155085) (lf 1155085)) (lf 98531217785703672605851654) (lf 1153058410315186360) (lf 1008919575892967440)) (node (node (lf 12550643867) (lf 990895278289256508) (lf 12550643867) (lf 12550643867)) (lf 1071978770998051014) (lf 3162407) (lf 1116988373421981742)) (node (lf 1908903) (lf 123709890977949) (lf 3424633) (lf 900825486912454720)) (node (lf 1515703) (lf 7584211023) (lf 1080973874818842696) (lf 12348489736))) (node (node (node (lf 13892722831) (lf 13153992772) (lf 13892722831) (lf 13892722831)) (lf 44535120453641) (lf 114852675792889672658288700) (lf 927827290380206108)) (node (node (lf 10805813389) (lf 990899676335702084) (lf 10805813389) (lf 10805813389)) (lf 8929206032956583854226) (lf 3178809) (lf 1116998268757737524)) (node (lf 12684976269) (lf 140752589668512) (lf 954870333050617872) (lf 9150539933640156676168)) (node (lf 9224227823600260169882) (lf 13577380161132323209296) (lf 1080981571400237142) (lf 127550328799240)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7453376395475658784780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1581247) (lf 112434676557187077582389332) (lf 8855220860888101011472)) (node (node (lf 1269907) (lf 14093582418) (lf 1269907) (lf 1269907)) (lf 120410416439435) (lf 8658034753) (lf 1117015863360159772)) (node (node (lf 1564823) (lf 1062964968028831826) (lf 1564823) (lf 1564823)) (lf 48934106587207) (lf 3162439) (lf 1117024657037197364)) (node (lf 133603213631667) (lf 16577798375) (lf 15033983028) (lf 9150666041026793046100))) (node (node (node (lf 891803995751956615) (lf 111062083518506) (lf 891803995751956615) (lf 891803995751956615)) (lf 680003) (lf 16577781943) (lf 1008906381753237520)) (node (node (lf 12282159239) (lf 7453367414664683094076) (lf 12282159239) (lf 12282159239)) (lf 6241787973) (lf 3326217) (lf 8855392014166615818286)) (node (lf 319523) (lf 9224371956933029675162) (lf 3285391) (lf 1008911882130030650)) (node (lf 135801968418983) (lf 7315742763) (lf 927848738507571264) (lf 13557555274))) (node (node (node (lf 10537246859) (lf 134152767569976) (lf 10537246859) (lf 10537246859)) (lf 113812943986823) (lf 8389615675) (lf 123154967003152)) (node (node (lf 12550627467) (lf 9003056046445689634876) (lf 12550627467) (lf 12550627467)) (lf 8781650092016033906830) (lf 3162411) (lf 1080963973643681844)) (node (lf 1400875) (lf 123160135155868) (lf 3219847) (lf 9150539929242110165056)) (node (lf 16711688377) (lf 16175194347) (lf 963883583041880142) (lf 655368))) (node (node (node (lf 13892706439) (lf 127556503011396) (lf 13892706439) (lf 13892706439)) (lf 48933703852101) (lf 974959) (lf 1080949679992504348)) (node (node (lf 14832607389) (lf 1062957271447437380) (lf 14832607389) (lf 14832607389)) (lf 51132995625029) (lf 3391803) (lf 1080973869248479284)) (node (lf 1941693) (lf 1925351) (lf 954870333855924252) (lf 963880279742267464)) (node (lf 68723839311931) (lf 140753663541480) (lf 1117012567442522202) (lf 107761535320076)))) (node (node (node (node (lf 1597587) (lf 8117477196528920117260) (lf 1597587) (lf 1597587)) (lf 1581121) (lf 16443654356) (lf 837748699420852240)) (node (node (lf 1286291) (lf 15838576728) (lf 1286291) (lf 1286291)) (lf 1053955576127045770) (lf 17249018049) (lf 954858784151732270)) (node (lf 4362346525) (lf 1108007568553951382) (lf 3162451) (lf 7822284278442500816950)) (node (lf 133053122240658) (lf 15503777959) (lf 900827140072210486) (lf 123159933059162))) (node (node (node (lf 2885787659) (lf 134151828045866) (lf 2885787659) (lf 2885787659)) (lf 1728707) (lf 66528305946681) (lf 1008911879311458320)) (node (node (lf 12349341846) (lf 8117450201319434911804) (lf 12349341846) (lf 12349341846)) (lf 6241787917) (lf 3375389) (lf 963865986091106350)) (node (lf 10847144912192639614982) (lf 6241869909) (lf 3482023) (lf 900822188377571386)) (node (lf 9076653869361651826838) (lf 15906726091) (lf 123158390112320) (lf 14765514844))) (node (node (node (lf 1140973579) (lf 115461338054716) (lf 1140973579) (lf 1140973579)) (lf 8486466154191170060422) (lf 16846250203) (lf 1008901984511967260)) (node (node (lf 10478020867438799962124) (lf 8560181070686570725444) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 62127843434513) (lf 3326251) (lf 954865381221548084)) (node (lf 11745452171) (lf 778319) (lf 3506557) (lf 123158188228672)) (node (lf 33539064487979) (lf 16040943823) (lf 963886881576763476) (lf 891820483057057800))) (node (node (node (lf 44531361898505) (lf 13288276038) (lf 44531361898505) (lf 44531361898505)) (lf 48933166948361) (lf 2105583) (lf 7084387479601361141788)) (node (node (lf 270351) (lf 8707773038774536716358) (lf 270351) (lf 270351)) (lf 64327672078421) (lf 3375425) (lf 1080977167783411764)) (node (lf 1433647) (lf 1925315) (lf 954870335063883822) (lf 1117015866312949832)) (node (lf 35738221977629) (lf 7718199347) (lf 15033983100) (lf 120955675049996)))) (node (node (node (node (lf 2617319431) (lf 8707809035685718540300) (lf 2617319431) (lf 2617319431)) (lf 11806492703664705568800) (lf 8121147447) (lf 954842291477315600)) (node (node (lf 14228357266) (lf 134155988795496) (lf 14228357266) (lf 14228357266)) (lf 7315529803) (lf 1157561459784024256) (lf 8855256906177794457646)) (node (lf 12953329821) (lf 66526426882121) (lf 3473755) (lf 8855337975369133785142)) (node (lf 64325524299827) (lf 16175145191) (lf 878307492936286266) (lf 12818939916))) (node (node (node (lf 10403029131) (lf 11946098738) (lf 10403029131) (lf 10403029131)) (lf 13423386818) (lf 113643749955258445145505848) (lf 7896107262643771342864)) (node (node (lf 6107144219) (lf 7748542341442337062972) (lf 6107144219) (lf 6107144219)) (lf 7315431437) (lf 3522845) (lf 1117015864568119342)) (node (lf 12282290311) (lf 8389369941) (lf 3195253) (lf 7896107289032050409536)) (node (lf 66524816023607) (lf 1941613) (lf 954873085252239432) (lf 16376389748))) (node (node (node (lf 5301985295) (lf 129754989428796) (lf 5301985295) (lf 5301985295)) (lf 48933166964805) (lf 68727329366109) (lf 819740897712701468)) (node (node (lf 10478164998020239958028) (lf 7748542345840383574084) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 62127843385361) (lf 3424565) (lf 900825483422728244)) (node (lf 102816082649227) (lf 1827023) (lf 3408255) (lf 7896161336625625464904)) (node (lf 7010609527555859234970) (lf 16040714415) (lf 1117009268907638868) (lf 108857020432392))) (node (node (node (lf 10035389081661512712200) (lf 129755928952906) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 57730333745161) (lf 2056383) (lf 1008911880116764700)) (node (node (lf 1319067) (lf 8707908146763358076998) (lf 1319067) (lf 1319067)) (lf 14832804051) (lf 3506497) (lf 116556554731572)) (node (lf 1071961176664260774) (lf 7852597349) (lf 95665833492515) (lf 1117002667073142856)) (node (lf 12953559227) (lf 16846315699) (lf 702640710196887568) (lf 7748479264659274694668))))) (node (node (node (node (node (lf 155653) (lf 882782498684698636) (lf 155653) (lf 155653)) (lf 516155) (lf 68727597867061) (lf 7084333429808762830864)) (node (node (lf 10738606220) (lf 15570108496) (lf 10738606220) (lf 10738606220)) (lf 15570903236) (lf 8658067569) (lf 1008922875233206300)) (node (node (lf 1269903) (lf 8707854105766852788298) (lf 1269903) (lf 1269903)) (lf 16443416773) (lf 3260741) (lf 131956428636212)) (node (lf 63225878470707) (lf 7047274535) (lf 113262784528436) (lf 1080987070099226708))) (node (node (node (lf 11208417415) (lf 11140792358) (lf 11208417415) (lf 11208417415)) (lf 1597507) (lf 16712130743) (lf 1116971880478572560)) (node (node (lf 1499287) (lf 945857082321141816) (lf 1499287) (lf 1499287)) (lf 7315628107) (lf 3178761) (lf 7822320302841473335342)) (node (lf 12953329809) (lf 104576584825608357357895706) (lf 3178857) (lf 123157517140022)) (node (lf 31339772796967) (lf 16712016073) (lf 123158390063162) (lf 12819251250))) (node (node (node (lf 1946296333) (lf 12348751928) (lf 1946296333) (lf 1946296333)) (lf 98531217821732469624815622) (lf 1153058410180968632) (lf 1008926172962832400)) (node (node (lf 14698127515) (lf 1044938474623008828) (lf 14698127515) (lf 14698127515)) (lf 999912930287337614) (lf 3211559) (lf 900819985864507444)) (node (lf 15637880999) (lf 123709890928797) (lf 3449251) (lf 1008919579114192960)) (node (lf 16711622839) (lf 7584210991) (lf 1117002671837872200) (lf 12616957960))) (node (node (node (lf 11745222795) (lf 115461874925636) (lf 11745222795) (lf 11745222795)) (lf 57730333745223) (lf 114852675792889672121417788) (lf 954848888547082268)) (node (node (lf 12684894365) (lf 1044942872669454404) (lf 12684894365) (lf 12684894365)) (lf 1744981) (lf 3309881) (lf 105561438289972)) (node (lf 15906349227) (lf 942181) (lf 123158389719056) (lf 954873080487510088)) (node (lf 1548349) (lf 1153054011731837160) (lf 1117010368419266646) (lf 91268860657676)))) (node (node (node (node (lf 1204359) (lf 8707754992490189996044) (lf 1204359) (lf 1204359)) (lf 1564859) (lf 112434528969722038816768052) (lf 9150368766067990708240)) (node (node (lf 1466515) (lf 134154512400466) (lf 1466515) (lf 1466515)) (lf 129206509461643) (lf 8657969217) (lf 123155772309532)) (node (node (lf 1564815) (lf 9003074072938827055186) (lf 1564815) (lf 1564815)) (lf 65426915254355) (lf 3293511) (lf 131949717749812)) (node (lf 133602945163411) (lf 15638257863) (lf 136352529055796) (lf 1080980467123880020))) (node (node (node (lf 40133315338245) (lf 11409162282) (lf 40133315338245) (lf 40133315338245)) (lf 1614019) (lf 2039929) (lf 9150404794865009737744)) (node (node (lf 14429905047) (lf 882808886426894396) (lf 14429905047) (lf 14429905047)) (lf 7315529797) (lf 3457297) (lf 9150539919346505515054)) (node (lf 352291) (lf 9224371956933029609626) (lf 3375473) (lf 864793391358541882)) (node (lf 7010591510958326464662) (lf 7181262891) (lf 954870336271843392) (lf 14966931530))) (node (node (node (lf 10537279629) (lf 107764756545596) (lf 10537279629) (lf 10537279629)) (lf 127007083520135) (lf 8255135803) (lf 783712100559470620)) (node (node (lf 14698111115) (lf 7453376426261984362564) (lf 14698111115) (lf 14698111115)) (lf 5436465225) (lf 3195179) (lf 100063880069172)) (node (lf 10994736874783047434250) (lf 123160135106716) (lf 3375485) (lf 9150548936441364922432)) (node (lf 16711688377) (lf 16175194343) (lf 123159128334414) (lf 720904))) (node (node (node (lf 13892968591) (lf 129755526299716) (lf 13892968591) (lf 13892968591)) (lf 57729796874309) (lf 115457138689183988937637950) (lf 1116978477548339228)) (node (node (lf 121508719730829) (lf 1098986069003272260) (lf 121508719730829) (lf 121508719730829)) (lf 64327672045651) (lf 3440955) (lf 1117002666804314164)) (node (lf 1941645) (lf 1990887) (lf 963877533110681628) (lf 1008926176720928840)) (node (lf 33539064504349) (lf 140753663525096) (lf 119859854671962) (lf 111060070252556)))) (node (node (node (node (lf 106662426919046) (lf 8707773006888699510796) (lf 106662426919046) (lf 106662426919046)) (lf 11806492703664705601592) (lf 16645005524) (lf 864770297587728400)) (node (node (lf 1745043) (lf 16375513176) (lf 1745043) (lf 1745043)) (lf 1053962173196812426) (lf 17248952545) (lf 123156979679278)) (node (lf 4362346513) (lf 1108007568553853078) (lf 3424599) (lf 1008911881861595190)) (node (lf 133053390676114) (lf 1908841) (lf 123158390030390) (lf 1117024664016584816))) (node (node (node (lf 5033271307) (lf 101167015591986) (lf 5033271307) (lf 5033271307)) (lf 1613893) (lf 66527500640313) (lf 9150449830861283524624)) (node (node (lf 1269787) (lf 9002893916859104002108) (lf 1269787) (lf 1269787)) (lf 7315529741) (lf 3440925) (lf 8855419035764380090414)) (node (lf 12282355879) (lf 8389369947) (lf 3506545) (lf 1080987068354396218)) (node (lf 1515577) (lf 15906726059) (lf 1080971125838446656) (lf 14967079004))) (node (node (node (lf 1140973575) (lf 12617187388) (lf 1140973575) (lf 1140973575)) (lf 8486466157489704943750) (lf 16846250171) (lf 8855220867485170778140)) (node (node (lf 10478164998020239958042) (lf 8707755023276515573828) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 7583965257) (lf 3359023) (lf 123157785034804)) (node (lf 15772016811) (lf 1843423) (lf 3539325) (lf 1116998269026631744)) (node (lf 32439015923739) (lf 16040943791) (lf 981901280086278228) (lf 107757508788232))) (node (node (node (lf 44531361882121) (lf 13556645962) (lf 44531361882121) (lf 44531361882121)) (lf 57729259970569) (lf 2105535) (lf 1008908581581832220)) (node (node (lf 221207) (lf 108857557385286) (lf 221207) (lf 221207)) (lf 64327403610181) (lf 3408193) (lf 1117005965339246644)) (node (lf 11142328850567594852366) (lf 1990851) (lf 123156979630115) (lf 123158725099592)) (node (lf 68723839311925) (lf 16443662547) (lf 1117024662070427760) (lf 129751768203276)))) (node (node (node (node (lf 4764803079) (lf 1098955282677694476) (lf 4764803079) (lf 4764803079)) (lf 869299194305118368) (lf 7986667575) (lf 963849490866274320)) (node (node (lf 1237015) (lf 846777890921480248) (lf 1237015) (lf 1237015)) (lf 5436432397) (lf 3162371) (lf 8855274920576303972398)) (node (lf 15100813469) (lf 66526426865737) (lf 3490139) (lf 9150485880549023481910)) (node (lf 64325524332597) (lf 16712016103) (lf 927848738104918074) (lf 122604942393356))) (node (node (node (lf 13624254603) (lf 134152364916786) (lf 13624254603) (lf 13624254603)) (lf 14228693186) (lf 1153058410315284712) (lf 1008916277358034960)) (node (node (lf 6107389979) (lf 8117477222917199183932) (lf 6107389979) (lf 6107389979)) (lf 7315628045) (lf 3359007) (lf 123156980269102)) (node (lf 15503646887) (lf 6241820701) (lf 3277173) (lf 1008916280579260480)) (node (lf 66524816023605) (lf 8389533805) (lf 963880284506996808) (lf 120959097602128))) (node (node (node (lf 9731956875) (lf 134153036005436) (lf 9731956875) (lf 9731956875)) (lf 57729259987013) (lf 68727329366077) (lf 837755296490618908)) (node (node (lf 10537361549) (lf 8117477227315245695044) (lf 10537361549) (lf 10537361549)) (lf 102158438002440724053245970) (lf 3359031) (lf 954868679756480564)) (node (lf 1548459) (lf 140752589668572) (lf 3539327) (lf 8043735289215570313288)) (node (lf 9224227824150620029098) (lf 62129722695761) (lf 116561319788628) (lf 108857557303304))) (node (node (node (lf 87970662170764) (lf 134153975529546) (lf 87970662170764) (lf 87970662170764)) (lf 128106595147973) (lf 2023663) (lf 864776898684125212)) (node (node (lf 1319063) (lf 990902974870585418) (lf 1319063) (lf 1319063)) (lf 14295916741) (lf 3522881) (lf 1080981565829988404)) (node (lf 1071961176664260750) (lf 7047258181) (lf 95665833664558) (lf 1080987069696573518)) (node (lf 12685107357) (lf 16309182643) (lf 7084252365015470014480) (lf 7305793435686459179020))))) (node (node (node (node (node (lf 286725) (lf 8117450174931155845132) (lf 286725) (lf 286725)) (lf 516151) (lf 66528305913909) (lf 7822203192758487072784)) (node (node (lf 5570453523) (lf 15838576720) (lf 5570453523) (lf 5570453523)) (lf 6107553867) (lf 8658067521) (lf 8855392004271011168284)) (node (node (lf 1564827) (lf 134148203937872) (lf 1564827) (lf 1564827)) (lf 1098999269653364932) (lf 3293509) (lf 136354475212852)) (node (lf 92487031301390908245950482) (lf 6912794663) (lf 116561319460916) (lf 1117015867118256212))) (node (node (node (lf 13355901063) (lf 134151559610406) (lf 13355901063) (lf 13355901063)) (lf 565315) (lf 16577880279) (lf 79173159125008)) (node (node (lf 1761431) (lf 1098979471933505592) (lf 1761431) (lf 1761431)) (lf 6241738765) (lf 3211529) (lf 7896161322331974303790)) (node (lf 15100813457) (lf 9224371956933029675210) (lf 3211625) (lf 1116992771468492854)) (node (lf 93696104730989123407855638) (lf 1117024664621465800) (lf 107214866972730) (lf 12819333180))) (node (node (node (lf 86321394720907) (lf 127555697705016) (lf 86321394720907) (lf 86321394720907)) (lf 118211393167559) (lf 2056315) (lf 1080987065535823888)) (node (node (lf 12550627475) (lf 1098981670956761148) (lf 12550627475) (lf 12550627475)) (lf 1071978770998050958) (lf 3309863) (lf 954863182198259764)) (node (lf 1908921) (lf 123160135155924) (lf 3539321) (lf 7896161332227578953792)) (node (lf 16711622839) (lf 7449927759) (lf 109964250021960) (lf 13153894408))) (node (node (node (lf 13892706443) (lf 13154058308) (lf 13892706443) (lf 13892706443)) (lf 48933166964745) (lf 114852675792886373586534460) (lf 963856087936040988)) (node (node (lf 14832378013) (lf 1062957271447371844) (lf 14832378013) (lf 14832378013)) (lf 48933972369477) (lf 3326265) (lf 954873077803057204)) (node (lf 15906201741) (lf 942183) (lf 878307490923020316) (lf 8043744296414825070664)) (node (lf 35738222026805) (lf 132507124990184) (lf 117660831416406) (lf 101164465455116)))) (node (node (node (node (lf 1204363) (lf 909804095912099852) (lf 1204363) (lf 1204363)) (lf 1564855) (lf 136355885498580) (lf 783705508321542160)) (node (node (lf 1728659) (lf 14764703832) (lf 1728659) (lf 1728659)) (lf 1053962173398212802) (lf 17249018097) (lf 864786790262145070)) (node (node (lf 8191210140627507527822) (lf 1099008059235991640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 103367511432038939215052822) (lf 3457359) (lf 136347764326452)) (node (lf 133603213598867) (lf 16040911047) (lf 13087244340) (lf 1117015867252473942))) (node (node (node (lf 1188989884648439812) (lf 11409227818) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1630403) (lf 66528306077785) (lf 1008908580776525840)) (node (node (lf 1515671) (lf 7748515319844572790844) (lf 1515671) (lf 1515671)) (lf 5436383245) (lf 3490065) (lf 954858786836348974)) (node (lf 1368103) (lf 9224371956382669815962) (lf 3408241) (lf 7822320309438543102010)) (node (lf 9076653869361651925158) (lf 16040960235) (lf 963877535526600768) (lf 1564752))) (node (node (node (lf 85771571798154) (lf 111063291478076) (lf 85771571798154) (lf 85771571798154)) (lf 7896134315035445444742) (lf 16846315739) (lf 7084333436405832597532)) (node (node (lf 14698373275) (lf 891820483728162884) (lf 14698373275) (lf 14698373275)) (lf 7583965263) (lf 3260715) (lf 864793387331960884)) (node (lf 10994736881380117200906) (lf 778331) (lf 3391869) (lf 1080987068757049408)) (node (lf 2039993) (lf 16175194319) (lf 1117005970372755534) (lf 14764703752))) (node (node (node (lf 7600842263877932630150) (lf 134153572876356) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 44535120437257) (lf 2105595) (lf 85770228891676)) (node (node (lf 8117414157133615939724) (lf 8707854102468317904964) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 64327135158341) (lf 3506491) (lf 109959484866612)) (node (lf 15906349197) (lf 1892547) (lf 123158389817372) (lf 9150566955237920948296)) (node (lf 68723570860085) (lf 7852679251) (lf 131956429316208) (lf 9395896332)))) (node (node (node (node (lf 872488965) (lf 76971720179724) (lf 872488965) (lf 872488965)) (lf 96718788228421268288241696) (lf 2023543) (lf 900799095143563280)) (node (node (lf 14295474323) (lf 129757136912476) (lf 14295474323) (lf 14295474323)) (lf 5436432453) (lf 17248952513) (lf 1116988373152989230)) (node (lf 1319069) (lf 48934106603593) (lf 3277145) (lf 864791192335286326)) (node (lf 33538930286643) (lf 66528037642313) (lf 1116999922186387510) (lf 131956428734576))) (node (node (node (lf 5033517067) (lf 103366038880306) (lf 5033517067) (lf 5033517067)) (lf 97926681115941660810297348) (lf 113643749955258445950943288) (lf 864770301614358544)) (node (node (lf 1946378259) (lf 7453376421863937851452) (lf 1946378259) (lf 1946378259)) (lf 7315628101) (lf 3473693) (lf 981880384600621102)) (node (lf 11745419399) (lf 6241869853) (lf 3539313) (lf 123157785575482)) (node (lf 35737953558581) (lf 16846250187) (lf 1116999922857476160) (lf 15839256684))) (node (node (node (lf 3154255887) (lf 120958896275516) (lf 3154255887) (lf 3154255887)) (lf 1646665) (lf 16846119099) (lf 9150368772665060474908)) (node (node (lf 85837127663781805736280076) (lf 9002902928456405270596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5436416017) (lf 3162419) (lf 1116994970222805044)) (node (lf 12550758539) (lf 1827035) (lf 3359103) (lf 1008919579651063880)) (node (lf 94905178124558541550665754) (lf 16040911055) (lf 123159530987604) (lf 107758045659144))) (node (node (node (lf 10035389073414974177288) (lf 13556711498) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 48933703852041) (lf 2056439) (lf 837755300919853084)) (node (node (lf 221199) (lf 1044943972181082182) (lf 221199) (lf 221199)) (lf 64327672045637) (lf 3440961) (lf 113258019799092)) (node (lf 131403384938639) (lf 133056612319426) (lf 123156979802158) (lf 9150666034429723279432)) (node (lf 68723839311901) (lf 16443662515) (lf 136352529088632) (lf 134149814779916)))) (node (node (node (node (lf 4765048839) (lf 8707854071681992327180) (lf 4765048839) (lf 4765048839)) (lf 1153027620231151800) (lf 16712130803) (lf 981863889644191760)) (node (node (lf 5838921751) (lf 8560136028093227171896) (lf 5838921751) (lf 5838921751)) (lf 6241738821) (lf 3187075) (lf 7822284274044454305838)) (node (lf 1319057) (lf 12691900403601495457864) (lf 3318163) (lf 9150539923744552026166)) (node (lf 11363716799950966136882) (lf 136905372803273) (lf 954870335869190202) (lf 1062972117002059788))) (node (node (node (lf 13624500363) (lf 103366441533496) (lf 13624500363) (lf 13624500363)) (lf 1630279) (lf 1153058410315284664) (lf 8855337954478412857360)) (node (node (lf 10537361555) (lf 9002920938456868274236) (lf 10537361555) (lf 10537361555)) (lf 44535523139655) (lf 3490079) (lf 9150666020136072118318)) (node (lf 1035927981531652230) (lf 8389369885) (lf 3309941) (lf 8855337980866691924032)) (node (lf 1405189058262908980) (lf 16175177963) (lf 981894683016511560) (lf 129757338239056))) (node (node (node (lf 9731956871) (lf 108864805060676) (lf 9731956871) (lf 9731956871)) (lf 40136939708425) (lf 68727329235005) (lf 864776894657495068)) (node (node (lf 12684861595) (lf 8707773037675025088580) (lf 12684861595) (lf 12684861595)) (lf 120410953392339) (lf 3424567) (lf 123158187737140)) (node (lf 1400973) (lf 123709958095008) (lf 109964249595939) (lf 1008922878185996360)) (node (lf 9224227824150620029082) (lf 13577380161132323242088) (lf 981902379597906006) (lf 1044943972181000200))) (node (node (node (lf 9731948684) (lf 14093533264) (lf 9731948684) (lf 9731948684)) (lf 13490503876) (lf 1958079) (lf 1008916278163341340)) (node (node (lf 1319055) (lf 1062960569982255178) (lf 1319055) (lf 1319055)) (lf 16443416787) (lf 3547567) (lf 117656066375732)) (node (lf 1071961176664227982) (lf 7852630117) (lf 107214597963828) (lf 1117015866715603022)) (node (lf 12953559197) (lf 9224480056519836713138) (lf 1008892088101863440) (lf 7453367388276404027404))))))
set_option maxRecDepth 524288 in
private def p13093 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf8240cc4af09f51eee030817c8abb14c41f1455b855a1faa29bc4fd0a6d1566093808a8aaf04741b04551822e022a25bc3db02f912b625684b68a9f14f423242238416088a2a4c12301151516424884105761f9a258c07907c212c429b453f879e0b22299c3810a7d14a6123831485bb112416e4467879e0faa048c09107fa0652006c00d0135084629e846682ef118c1bf8464825b08440bb4033825a00ca0c6c20f03191486107881e87b308441ec451f84d2147a28ec20d125913fe1548818893f006441943ed842214a21a7c2030f750b761a7849e843712541f6414f8406086a0a6c12d029d04ce096814c825704ac09942178406085a10ac203042908ae11582dc864b0d3c19242c186a60b0225ec4ff097913f627f84fc896313fc25840f98a4203e225cc52109711446290851089e3148428e44af8a4212ba255c4f1095514c629985308a1f14cc28744db8a8a136a28ac5450a2914f62a8854e8a33154428c44eb8aa213aa25fc559097d12762ac849c89d3156427444dd8ab21372295c52b0a79145e29585168017152400545138a92144a236c55d08d913062ad846c897f155c23640f9897e03e225ec4c101f1127625e80f88017127400543ad860208f20ebc20503ad076610281d886470d3c191430f86a20c3a1b1c35506c5088e094822285c70d64412429384660b8a01bc3ad006d0a461188290848b08c4149422984520912003c20d000d05ee108817a85970d6c165423b845a08ea193c357064d08f6116823c847308b411c428f84620a3a162c35b05890b0e1ad82c285930d6c16441af841e06ba0d9c20f0365078e10681e283bb08340ee41db841a076a129c22f04a50c561ac831486270d6418941ad841e06b20d8c20f0361248e032892284ab08bc12a4251845e0942127c22f049d0a56118829486230d64188421f8416087a10ec20b04390cbe1ab832e86570d5c195432986ae0ca2196c35706590d7e1aa835e86bb0d541ae436186aa0d8246cc22f11b1148e0e3852289bf151426f493187a20f92496c15103b524a608f808291ff0e54142453f881a08dc283853e91df048411048e7824602ca0bbc48102ee043a46cc029072609522a1c06900ca005211bc227046d148e1078425014a06c225dc4ff0975134e10780a503590da62a2854283bf08340ef4033875600cc1b4814d0a4613c426942e3811e0b8a294c15103b9147e1c1801d073200bc29484a98a3e12a240fc0a50365078610681e09027030c077411989061014231408182320134040417f842205fa403c20b02360872381c37d07310f660bd83d587b20f541bb4363892a0d8a111c499044514be38587030a5e1c3a152c813054a201c150881e854b204c152829f101120ce13a837d046d0a961528813902a204c15b87fe905711dc2378442904f12142314825814e0c4a40cc2a7054623ba01bc12d006e053a283c51f0a0d205e07d8103016511661b5836d08b1203e24c8129044105d61e2820900ae05d2297c48508920ef419a846507c2153c2a8852e9003018404047bb890e085a010c1250441000e026804b0006008400a454b8fd605a442644c5824e131226bc4990a4902162a484d680ff021407f807e8a4b0d540948362834f081c0d342c7858e140a0c6c015015206340d844d591c20aec40b4291807a0a42265c55909a9132605380b2898b01840414293807a0a4a261c887094f0a8443a4445894e239c22288d8894f129c15182a11031129e47f82bb101d128e1058222894303dc03c449f81760c92222c2a905422002220c0a50242070405943ed8252088a1f3c3fd0122064a122c387003e09121bcc11f01650b1e2a584a6848711142388440830f0fec22b819481170d541b1405184620142044c0b100e702bc087407187ce11cc1f64051877200fc149400788aa0772002c007000a061a016c08b0112043a000c073000224b40b688868003015c039802d00b201c40288001126d05f6108817c804b0d6c1ed82ca80070374071804b021e0224027801501ba038c0124001800224ec0b4815f10a208b41dd887d047a0b94121882b01ba038c0258097002a000c24f82c7104e1ee43dd8024858f0de422e88248007132c001882c84870de41c289290986131424f84a10a4a13341cc8003106610bc417418787e2061a098c35b058d0006000893a8013128c2644001845a08ec49989310012001c00083870262090c263850d8a3e1432499c88504fa21c2285c49f0a1524a60038001070a04c243ec22d125120c62a484ca9057221c428882b045a013c11e803d06020c1444c82a510f920ae22e8379045a013c11e803d05ca0c04415849f104b2094499482b8996000c41582a51061000e003800307560532412c42f086221140a08824927700644314939814e043a273c4a309cd24ce2928539126524de039892c926b0e64293c4a10a4d24ce1cc8367081524c6442892f8286208a496c0170fdd24ae3f4816b0fe924a6182823c82f308440bc4927870a0e62256c533095902a605580a90029028605180a10029088610582208433080c10c4925811a064a491c47508e6054c0be4921811a247e1fb8192923b045c48dc0a5016524661b6818b027d22fe118822d116a22fc14f88c887bb216c1ee8858922f0b5c1668642922b0b54167875692270084012c025021d) (q (ReplayFast.packedGroup 6 0x69a131c36f074d096612c826f04c6234212cc7dd04b21f5a134c023021d098616b82d50c8d06ce09d81b284bb1f4c12e87df04d21f6a12ec7d304ba1f5413087d88fa71f4c3ef87e30fb51f4e12e87d28fc71f7c13c88ce8fb71f6c47247df84de09d412f88f68fb709e413188d284bb1f7c3f1825d0fb51f7e13682590fbd26260bf8194930f0d6c031810e930b079c0f48668833f060c0cf493b87a60dda381c49312751a5e34b87029307023404d440b88b6102a4c0c4070f1925be13a896e92ff0fdc4bec08d03290d561aa8357068d25ee1aa8357069515760a7855d09f111761ab835b07660a3a07bc33f05b20114088848503ee03dc22e487988ae033c0f0452f890e1124297483390f220ca49dc121039a128a49cc02912750ee61dc829487330e1449c4383870609a41cc4979814e0c424bbc1570196076a4bac48b042e13f421c4973822611722a3c1a5037d13f627e8546801300242844971801e013a4b4c20d041e06423d0c43507310b1e4b482c7046d042e3d08141021525be00c896692db0dac1e0496b86e20f02122c3b3048925a600e802e894b007425249678a1212ac017491780161296252802e8eaf245c3ab82d10c7910f61c98029027d0e7e1cf843c8db30ecc1e0466f83d21b6232fc0e901350fd61fa84128cbb197c32e81eb0cdd0fce1c6825284570fcc043822a8217042c08080b28e5307d41a74205840a112c25f44f389e61b6c0f586d089e707bc0fa872887f307ac04f841d030606dc0d3834f09ba13ca0c7c48d022a063a0bfc3fb07f10556225846482a700542a18152827305f40bf815502720dda396c1f90e590876090821c8e0709c43814965819e115c1954963892210fa02ec05d00be00524b0c3450aaf12442ab48199032053a376c0b90896075a094c1290dd9257e248808a92bb04940e5c1cb0926128a46ec2a509fe237415d890492b7121c22483350a5d255e06181e08eff1e5432482d30efd1bd604f86f48c5b06dc316494d82221214022894c8943044425784b90941254e04f841d01f213840d34951812a00524a3c2df062524e600d812a92631124232468b867e1a2a0c3c477030e06c2387c1fd10251c2e0d684290329064604681908e0f150c0bf4329846608c419446f5883a069a376c49906c105ee25d80d682a7054c0be4135826a05ec0bc847d021206ca371c1fb12611b5e0a884b780da12da34bc5270a0519b608e86f48c4b11540ac81e08b1b08344ab44cb820a020a076c58d01da132c38540ed8b1a03b416789470e0d1636312870701da0b6449f870a8a5b03141a180ee81db19b437680ec8a3b028405944c38986218a265c9430e0d06260ab818888bb08640ecc0d702eb12e427d414b80b201e2076c1d90c4a19b437180ed0b1a21440a587070e1e07ac36b81750a3a1a5a0bac70f090e04740218953129a1c2c24a80e906c1052e3718707023a03b4428858d0e1e121c0f586d7018614744098697068a1054444845d06c6221c076870b078a0f8429684cb02ea052c0f08455078119b633681d90dc603b449c8850926324c40a8822101f603fc400454f88f2153a0ecc0ed12a106260c480148043125c01040c18172076205fc0bf018200524acc0a7062907660f881d890671fcc3f5829f0fd91476061851d106602342a143c9850e0f24160495788a2077c1fcc3f90901255624b82209067030c419495381da04543718951901e1c1a43cc87905720a9c430487990d20a8c43c494f88aa07824a6c3bd1293015c1e284b0928307dc4a0493983ee1c3a477c49711dd24c60a8846f08e60784082854e90670544400c54f08f207820ecc44b03b11bd624a83608ddb013403f435986b224e2093c4870a5d03b607681270e0e12542a8452f84321194292c53d09e91136049801481db1c2c3838949024e1c1c08e835f089a18940938707023a1c2c0f280ed068614bc1e288010d2d113609387070e1607943878485077a11343718115104a13d427c853d0a620f8423484650662119e08e835e889b07fc09340f781ee063a192c44d050e0c921e8c0a90365049e0938706879b125c10d430f88ae0cba10dc1210dd901260248014825b107404f830e80fb047c03e41278a4a1254336870f08ce0d540f2858d04361b8c10084870226049c3128045025a0f2e02b818e825b1a5c1e8854f01fe0f442a78109020a05440bd813907960efc1bb8451025a0fe40f143cb87a205ec0a18930831f086440c8078824f1254093894d07d211e41e583cd06ee01fc0248163031e005402f8082831f031c0c781e28437082c0e4821a8a4b119c387866d03ca1c2c24283bd0a4a11cc24c86e3040220cc34b815102fa01b437a4833878a253a2a7c15102f91496385870f077a1214336833f08ce079429286e31066253c27a84690a9d1bd637a83c3129f20cc29b83e092970ef4242833f017611241438465125a0c92376c1c9094512ee25d855488cf252438584951296189416b82d10dda1bd41d18466929725243858495129625360b7807e92970fa403883cf07461bd416686ec92930b641678625128f1bd40938944895b12b403c494580c6020a250c4a101ad250e24a85589283121c10c493f892a152249ec3c3058124ee1c98252926f02ec19c893388920c92496c4f10aa520ce0898825891a086240fc46508d2) (ReplayFast.packedGroup 6 0x16420383e10a6a144449e8287053e0a8c2d884b102220dcc2b383431211101e11884a682ab07c40aa42cb882e10644ac85ae80db0f6c117823100da0b2a199c22f046625e2171c233063a0c5c2f882e30bc10ca61e782c2858b0314194418f86760ccc2f64025845a08c42b58025106504161168231054900962eb804d080e010c061859f020a158c40785ad004a08bc118866d058a17742ec85c903d6063a012c22f0462015c02c8024880f101c2c340258b9200942b9440786ea104c2ee83290baa1f840fa85ad0236255419a83730bb2087c1de840712211f861ba84130bae04744048407117d19de0fb80f28cdf03cc33b866e894711c4251477d892215423b8c1ff100d1cd60f7873484bf097c1a5467388e211f41f5402f9112220417a88628037006c017465d86da0e9a298c301047114a6212852888770c6421d44f988320c6c3be421d83920872249c111008a2522229c0b903e2035a10fc493043d03ce32e86770cfa19ca03dc11b08a501de03b80f300f513a624484f709f20da429888250875137624380bb067225ca26cc485129907be0f780f4852b0ecc14a44d589aa0ad4156880486e70dcc1e040f58372060c225840501ea13640cf40f589ba13a407a417b808a05ea229c1ff12a909861b8841282f705ec231424784c2091a227c4630a4a1f821a7c1bb069d077e067845703bd087e0e6821e848f113c31e40cd88e611c412340c9819a032400a444f85b21dc2187c0cf061d0e26227845306ed02061c483a7071a0b22031c0630101237601e804e85f70bec1494423892a0d72171c42305c5233e00d896e8de30b4c37843b9877e0dda01fc03f0771226601488989137048c1af413f922604fa44cc39304a121be0e682228bb7233c20486e7080a1d8a203c5db0bba17dc203858e8bb710242ed84050b0d1026201840890d7108420f837687c30f0c16983e08a53071c2904247848e14a408482c8904b11ac1f1481989220d7240ac89511320bc4437448187221202399c4f30e65202624883608fff070c48e4219822a0862399c74303ce1cca3e8c81900f11df61cb843a8e9b0c5c2ed43b786da1d320c7c2d3031d0a3e1db828e87bb0f74428477388f211bc1f4472b8246257a36ac6d50e5515663ba873d03ee19fa1e4c01907911116248855884df09bc3b9429b888a1df415682b505361ffa3afc891086610d444d426f84de1d7a3bec77d053a0abc46f477d90120a5c40a42cd85aa0b343be453782060caa1efc3df029d09e613c814e87bf14dc1ef4769904a09e629b88dc8497092c13f426b84d6096213bc27904d71da413b826b0f8d1da63e5827310c509e6478888084df0c643b4426d84da1f2c442827510c509b6137826d04f21f1a137c7d104de21aa486c8d30996020c4c3874c921707a448d48f18f9a09bc43348eb921623ac47882e911d1242e48582e705ea2432485c90f05de242a496c29b055a218248dc0b912e5245648a8770829f12340a748dd891a0f82448c845112210c444a43df891a0f7a45ec537104922ae45e82ab053222aa45ec8bd052e22ca31bc22f045a0a02286c22f045a09fa05ec335017913fe0b482a484bf032412f421183ea084425d44fd847a0a120ebc1030212010405041a78246070c48d40f5834e03d40eb42a5854a237427f82bd0572237a05ec48703d602f4496815484230cfc10844eb89fa1432260c63703f21852095c183098213ac376401f803e04aa4a6c3bd02a919f60f681ef0cf904660fc81188e2f0b443be43af875e0f0231ac6e503721c5a316c0a511cd18a631686290c6918b631681bd03761842316c62d01d9180630081f503ee17ea300c60103e6189a015c24b0055036e0fb80da8fc3122c10b472b8cf61cac0f887528d171a2c3cc432d871e095212fc25f065d0b8603182c484bf0cb4170834c84b3096412f87e0831b02ac0c6467783ce07cc0fa867691a703f446946d5930a1cdc33a81f90da91d1e4a685f08e3b06f438e473b8e761d1c18d83190e7125362f0831b0b8124ee046893b00b925060ba80d283b3044c0f981d9097524ee1ba81928c9b19340fb8698926307cc0fa865891ef078c10045a98b5215a40f9858291eb00ec01c810e8e9b008c12847478e820c5c3a5473b8e9a1cec18e874686f324a40848378899703ec265411988920ce405d8118896b02e4203819f096a034a472c415121d238605281c306f112ee08981f3042d0d3e08981f7069e13f421c411981aa12ec08c48d38212020a1c4c389074d0f5e1eb893a8873120c201843891a304dc01543fd84660ff41bb4443874a110a467c77b0eca101c3774409881203b23f1c0fb0655099613288d48423084427a425f91ea097c4704519822607dc1a740f18a3213d206dc0bb02f624c206cc0d901e2036a314c629037218523efc0cf03c51f762028980896b136c25a47db8306069a3ecc47308fa110a286c483080a10e2263c4c70a1a08a2160c2a905811f5e00d8966824b0494251413987aa04e23e9c35112a506361ba818c88170dfc205449785b225321e5c11507950f2617a87d2864b016c1e440bd817a0c9217cc2f907e906ce24b84a2815702ac0d946ed83e21bb23eac113128114b608e852c893f048c2644227844e127a29fc0630a7d1f4e1c08273046d0dbe075809a805b00b404d41a78836))) (q (ReplayFast.packedGroup 6 0x3d406a805b022207340928564802700440688819003a17bc05a85f300f615bc2c581f9046608b4183840106ea004c118830f064e16940ca85230b2a060c37684ed09b6067c0da83a11055007600880d1103217cc2c5802500f615bc00e835106ea004c118823300da1214030830f064e16940ca84470a46165420e812a80c300440688819016a17cc242806d00f615bc2c581f9046608b41838401004a00741a880330bd202ec22488270aa615342788061097d034603d801301b6026a00ec0d10ba600742f040db84660044116830706ea104200ec233002208b418383750039034617280b5825201ee03d80990022155c05a850d020902d600885570132175c18b84170b8101ee04c807b0a1a05ea008c0d101d20344008804f01b614342e08333016a08bc07c853f0b9a0904116885f04e61f2207cc0db0bde036c199850d0e8e073c2e0858b016a034400882d5023a101c4ae88e101f2016a08ec22f0466228c18588a481b7036c4a1849501a200442a8804e81b70ccc05a822f023a1434131837301b60c6c2fa85f7077a07040c7825b11f5036e19980b5023a14340bd82e501a2055402183310b86171c0c283bd01b6058a0aac11d0a1a0ccc05a8155068205ee0bd85c5063216ea0bdc31b0e9905562f5831b0b7d036e089848d01b504760688011088a1df402740b58bc2058c2f0858901a202d40748011088a013a05ac5e501a2010c19885e7016a15b41a2807a816b07d420281bd091608c4119811303b2113c05a80bb088e0cbc2ef41058ba60b8c2de40f9836e1652068c11d02aa0b940bd815506661784082816b01a203e208ec155023a0ccc2f0411d86ea104c2eb822d0466047444682f510c900961018209004a15e20bbc48d07c501b61e183c50b9a01b42bc4105845a08bc1198177030e041415481c7100505de1178233038205dc151881b061620320e3c30b0ff90416116822f046208cc082418785760a840c341c1845a08bc11988e9061623520c7c22d045e09c41324187845e08c4119880b061620420c2c5bb068a15a203dc5d30bce0dd41168233081e178449f85e306e601ea0bdc56f0132175a0bbc22f046208cc480830b11e505561168231127e05520b1c4d700b503e607c8321069505561b9829a8253004c04d411d845a08bc17382e90616235a082c8db0616233207cc22d045e08c411985e9061e16942f981f101f2041415188af061622a208dc2d90925041611782330ff20c2c3fd40f9845e08c411988b7061622ea07ac11301760352060c449090e118a04fc24301d9021e06181da806f19dc33740358e06016a00ec8190821002e286837500260894116822f046208cc3e68867111609644398877003a00642af809f0b26160c0c9883b010e060c2528831001600dc01a882f02be1fc204fc7cd045a08bc12c8867003221cc119888b013e0e0417782c6813f1434116822f04b2004c118889508821ffc2d4809b10aa0c0c0b584fe80fb02940e388e6803f0e1c00f405b80b616e2030c30d0645016e2d9805b0ace04741b1805b0ace01841a285b506e60ef42d68375045a08cc20988ea80c3016c2b384a70b620cd408e822f04620d8433684730b6a0dcc16183bd11f216ac48482bf1209016e03083730b66016c4a1856080b708cc11885b300c20dcc03e85ab013e0c3c2cd80250ae2016c19f8111008a0b4425684b080c316cc0128571045e08c4119806103e2166c187809f0b5601f42da849705c2158204fc5b1067e00942b8828705ba146c287832505a20b3c2b089430b6901860688011045a08c403085b50536250c027407d845e08c41944061804a15c41178231092e158403082e10b5501860128571092e15841e28485067e08c41198353129616c4187859b09b2153410282cb088a16da012c02500c216cc262802480c3018410d821d00fa11cc0b187ba8067158c2f9402587c20094019809d83fe087203dc3bd11d500ce0e482230add00961f080250dc60414036803300b217442ce870300f616140f785ce80671b8c0828331006601ee088833106ea004c381819500f602742cb85990afe16442418405089607c40bd409d8242070405284a3036101ee0098231046602d405d80b90b46164419781c1014a061a019c06d00f61b8c1188233006602d405d80b90b460cbc237821a80f708bc119835106a625e42e540338dc6044403d87030066027404f80c102521c0c08d81f10be203d42c540c1845e08cc18885a08067081c24e80f90966138427780330b4e16040fc80d4806700cc2c785f703721f6a019c555040e01b40b98225089607c422980c10dda060c0c2858501da120c20d815502ee11b41e3803280f7081c3718111097a027404f81290e0601ec2c485a103de1792094c3330bcd046e381809f013a203c0f2807b0b12168407a85e480f708bc1198310804b0f84012807a820b135c2b2407b82521592012c3e1020a046c0e5802506ea08b41198411060d009606881ff004a203c03d82c500da08b411883730ad6063c48488e3054223f2082c3e10022013c082456b85a21732082c105079a0dca2b1c56f067217a21f0c5b3127e0f82258c04508a50b2e11782ca880f03a402743e18ac201b42d585b505a616cc20383e1090a16e2253c3430589105e1d28636880f08b443143e180da16ac2da83c305a6) (q (ReplayFast.packedGroup 6 0x1c1408d8620801b0034016806f01350bce025818e85c304bc0858093000507a636886db03d21982131c4b7113205ec1db8178801300241cc4037806e1e9a0bac6d904c503ce1a6803505e605d442b40b582f2019417040378416083401ac03501e600dc05a4035806e00d407942d385a61d1218bc3730c860b3c32340a1865a10143bf406780ce0282087c31d062e1e3a073c0e701c2043a17ac6eb05b2185a179c2f305e90bde0c8892507f6255a179c2f705e20bcc45a42f7918e0bdc45842f59186232417a88b2841308241374077808a01da14ac295069220ca193c3750e0906ce0a483a103660522129c32704a606f40db871e86ef18d43aa432784a61c4c0dc874a84d309a407686df03761b22132c9710135094e07686dd03761b1a114c229071e0c9a0d9c26504a60e8c0d98377048908960f8810f044a019c00a426984d206dc0de8722870f1fa442880750f89094e0d983a304a609941bbc2770589094e1d181b302da05a40af825284cb1484214838b038e0992165c2cb0a410b1616280ed0d8a06ec36d432784520dda117c08d045d094e3b98387107e0c2c4ab8252864b180426085fc84a720fc0e5c253064d06b623b81ca821306bc0d682cb02120ecc192428f92ae21e4147422d845a013a1c7c15902ed0e2643e8242870f1f0c420827310890dee090818486f30e341744377929e05da1bac2d90c41094e129874303f219e2129c1f503e61a0a0f2c1e504a50c2e27987330ddd007e185801e86e70b6438b432d8f2e192c169878083cb11640f242b987b60cb20ffc2b90fd607fc43442b986e60adc15c87f486e7225c15d87f286c70d8c16c82cf0c310d8e31182d10de50d6e38286f10c41098613083c086af0f141ef412788d2049a08dc4890235067e164847d08f20ffc0cf4297902a0a5c43382f7111d0a5e17a82f310d1036e06d8891108e10bc42541ed8596072a0adc06502b504a60518128820b07b4082417582ea1a12131c29704c621d415187ee86a71354449435186a20d4c0fa81f70cd106c615b8882815302a40d8435586aa1fd42ad87ee86ab0d5443182bb110d0d5615a82af10d90cce199884286a71b7c0fc867a86a31a343a981f30e110d3e241844e858b0b140db871c86672124156884084bf057447b402180420de2104c2090f0d09661fb8412848b210c42082af0fcd05d619e833f0f110136346867103de19d2010c943036a00841d1839b00fe010c026823b023e07240ba82c304b105d63ba867f0ab21cf428c833f01b305d406c40498906101421b402180e201fc199804d023e250c0b38945048a00840b184cb0092078404a825f0daa08f414e433382de01c201ac0350d9d02d605a872c8653106421d43278cc21b6c0fb86ee864b040c02080a884ab122c4854027804e029c12a430f861e2592191c84d04e61f1214bc263055e0a5c3f64321859606c20d9c12103650c3e1f382ea861b11f4239843e85d7115c3ef4013839a004a0d4c7430db610143a0417f835205fa0b1c46f02c50ba60f8825283571e5439a872080df003c03741a9835606a40a442e388360d3a170c06903190b761d8845102ed09a61348750859b042407f80b2859710ac2148176858f0ed40bb42c58e2206e43a042c38202043404142bf857e0b0c465843311890b0e2188435118d0afe450889f085e227214fc14705090a7645588ad1156230414f88b8853302fc0874291811a0052143c45b08c22172134c1b90e290326064832a84cb11c423e83e882ff05fc0c940cb8196031e063801484c71fac431829d10c1096e261892d10f60a5c4364259921a09aa120c20f014a043a0adc15b01962002119c37b124d08c601680dd021d081e181865e83e3081c0f841e5840e0792117c207131108b610388f4827f081c09f402d840e00b20bfc20702fd08a6103858c8007081c0014089840e0222039c20700e5043e103810e844b081c0f88250840f089410383550f69089604c820712f61ed2108c30b0451082618d8782840f081c3d682990f61081e22e835706b60a4410382b1057a1e72103c79f05661efa102c1bd080a03e61de80f880d7019c035818c84070bf411e41ff857a21b20f8c02704d1079e02284a0814301ac00a4047808e028207ec34106c203f44a3401f898e007a0f2c38f090107660de84eb0e51002e005870683af002c1c440c98016032205fc00b017d0736005886a8397002c1e841c780160ee20e0c00b03ad06260058188833f002c1eb41538016054a02ec00b00b904e60058138831f002c226418d801625420c3c00b07a90616005851c82f7002c1ec40038016000a054c00b0151028600580a0802b002c00a417780160dda066c0cd0a91058e23c83ea80db07dc0364155878a05da01bc213006d053e0fb84dc8257122427c412980d22342092c115029d04760058542820b06e425a40f9890e084207ac2cd1229036e0da875e81ab10a40c640d1840e1f4a05ac1e70cf900ae035802a80f7214c175884c80db0ce40604049801601fc494805f0091018607488dc80b71dd433f83390ed900d60f886e48067044c0888632804b12342ae401d870208da009c48f073d004624884428017002c1998011045a08cc03d80d1103215bc05a83070802162c2f981f9003a17bc00980330bd2009425c8553018200d2012c0bb091e) (ReplayFast.packedGroup 6 0x11c00140918032047a047c23504b5022e23e80f280c70b64168875880c30d04404404f86820d72025c449069d010e0e78242807724640bb813d032500e6189831107220942009c83710ba066441f400382d2087401c81070026000c0a3816d006e02bc058823100760bcc11e802305020d7c03188870362218a01dc01304c900e60be8013800600dc0c3400f84ae083a001c013000605a401c800f007a026c103887d053a00d406e89768073013c009c0e300960612001c013020e05b40b48043012e20fc42d885d000620dc0cc803901d2215c14386270e1a1b9434c82d9091a0f2a01cc16902be025c001812910ba20fc41b81991052041c02180390136023c429803b05de0bb42a583ad10ad00ee369861b0dba1be433281d5091a086408a8940807305a442e816d10b60dfc172885d07e220fc0cc8855086603b420682430a82050c27385471041000e04b815f02d2022c01c8003012e03ec01cc08d02d20644048819506da0dc406a804b007200ec120806105962154091814306ea090c345834b10ad022e046808a812f057c0b48097011a040c045c98300960bdc0b7808a8207025c06ec08d01ba06440ca80350096035206ec15f02d203ec001c0dd00960bdc001894f03d903ee0af8169006e022407d81030459025e0af8169012e04a640b81da812f025c05ac0990069025e0b4810d012e1b4c36e81eb0df5025e01a80e9047a0a5a009c13302d2057c0948097026a02d409b815b002600d20adc29102b6064204fc19d013d04ce0b4815f025205cc0b6883f10b620a41d580b5028604dc42c87c502f221740c58133006206320c5c43102d205b442d82e50086134426784cd0a0e14ac29382270a960eb442b8855045e102a0bcc303060a215c15b884c825304a4132406183ae0cbc030832a825300dc06e80e30096063c0f88128812f000c04b8178830f02c40578099045905be025895705c206b2086c19b032e067441e4013802601a40c3410782da04060398070811703540ca408983c2062c22889248083022401bc0410f5200dc023806102da095201bc08b008e010401b810102de1ea40308254806f04040748036820325a4126815f02d208343dc87a50f661e8c3d3845f03a61cda045c4750699010611e810108ea022c12e847b020e0bf4180809906560b0c23f810d11ba04c418b804084bb11fc23a807302da0f9212ac7ab05421eda126c04702da1edc43e87a905420adc3d580610f6509261828238845f09ec1b383650f4108a607686cd03761b920c5c1db0c4a062c0bb813d0595082602383268187073c06141fd847a0a02061c209123a07f40614209822e055c0c240c381860bdc0ed41878a9e0fb20aac23b060d01ce1d1823b00e502b60568262825b09f411d411f84e6006a087c047000d0416023806080c703d4031824680e7051c03940fd825a0492008c425002101e613c84fb095e1444160807881bf22f40aa4095890e1192041c047009d01fe1a082df01fa0d8423b87e280f70824087826e80e7050c0d940478586011a026c0df00e5011e0268095023e011a02ec36d0451011e049807f008e0174118404d823e061c0a3804c80bf0c74171404d823e061c04a811f004223840e481cf00fe020c02f893b0136023c026823902ea09b4021816902be072c009807b07ba1d84340873f0e361cc43bb8113020908a6209824283d30d2414a81fe80f703b437386db0cc207a4368807b04a9087e39c871903761d8a107c26b07e609b20e3c32310a9070649c825c808301043de418791a602ca097c4350a3d025608f809500ba020a096c39709d10466155886c819318cc169874e817b1b3409686fe80eb1f1c03a87ea800f05ac05e8007018f05d41828260817b001c43e81c0809b08f414f4041865a1a3419a86888027076c4bb80c6800f004c477816d041e0104180801308460bf4003821f030e01344b286210bfe1914325864900660462026c00700260e8c020820f05fa0c040b18423043e061c192812f0506070c33983bb03220ffc0e3824d0492032405e804d10ad02f605e8626825f04bc3458856843f0264020420f802607061d182848007025c001418786a20e1a0bfc2a71105010600983a309f9004e020800780260e94121821f000d004e1df801282fb03a4132412f86a20afa08ec3a504850146028828e82170c0c20a40f388e205fa037c11d030e05f2020c38f008205b40b086d9022e0e62001c12f0216000a020c21d00810136026868a80830704003881700de0b340b6816101e6083c4b6849b075e1b64114822f0082134c09d818c81e7058411e809b011a076c079413985ba0782037c1c1000e0b3409c806f0442066c0e08268844325ac492406f877601ba09cc96b0271070609181c1093208820e0c123000e02cc0b681610db207021ccc1c10165066e41f884b033620d2026c04d065b0cfc1964089809e00ec01c8088871f072400340bd8c2a187c30980bd0c310a9e3e780750fe501ae03582c882a704dc0a9400782d605d411e83ad07761b641e0896b076a02540e18099032605b400380351256215c153884e803f007c43f437590b210bc42e40a181420d6a131c26308790dce0758466869b04041b0432d866e1e4a08dc649023618820bcc11d02f105d60b681748237192c31581ef0c5d01be07686950cd2)))) (q (q (ReplayFast.packedGroup 6 0x11c03c8063030a08f40018007053601bc0ff406380b202bc0a2806280f301641d28073028e026420a8023008e001403f80a11095018e049806700c501be145834680b301cc0118049808e091c002403b839e0472018c2cf00b1006622a8018805f0ef419d81270ed1007e1e782cd0591006e08981150bf500660ac81dc802f043c11d400980320f22002c009047a002400f801710460014443801b11121f2c44082e505fa0c0443f888307de102c29c853b0a16149c0608871005e04b4442402f84f608ca00fc01b11122204219842f1086051c44240178012006c4448005110e22040a088430866050c12180ed0332067441c885102d21fbc00f8301002d007e046898306de1ffc04d4009803622243e5888110c600bc1e480090a1222142558091125d006e002801b10c6007600e807c8037007c44281431046051c4218881010e0924182883904ae09f400d401f803e21f4431401f910208d4018401b87ea21c40d2801e802f0af444140058036001411d8276800b220400b814710861f2c0a1882302d6214401d8889033a10cc002883902c203b41ce8529102e04e40c840058866001200dc16b10a200ec4448017028e210c0ce888108660e940764005834a06fc27184e5010a12a4002801a802f220401d8889110a10bc0b58851002e027c421401782da1fbc087803b1112050441187cb070a005c11d804880772204087824910c600ec44280318062002201dc16d021e09240b0816b10a2051c0a18277108602244118109107206940cb86c480630b9c43f82f105f2220a00ec08f020a0d5200cc50909560242004c7cb10c60e5447f82270a0220c400e8839011a002442188cf1046006444483f7124225fc05a808b00de04ec03c81d1007620b401883a90299006611388cf1046140c29385050a2e09d41be80dd0862220443880d51271002604688630032050441183850012068c48f80491111007643187cb003a210c1138275003205043eb8822803b218c3e582270a02144c13a88ff06fa00644678823020e1b9c00e888905fe220443f812f045621c41848938820f065c428816b02d20d5200ec431003901262008863110200bc024842f0d2d0026004822681d30e34064405b81d201cc44d80b1015e011c0878163079a073c0e1810700b602642ed841502d62174185895702ce204a02dc1cb0c7a04d40bf838700b608040b2830e820f01cc075c23b04d903a6087823b02e90396039828281c300cc33d40ad815a24e2025c3410095037e1b580c881b3045406f40c980e60e9a060c267042102a61fe8320814f0cfc06c87d4810f0c1412c407f86b61dfc0de80c880fb01f44438119112d01f603e8863056221a203ec2ad036101e614880a880c700ac079403781ca00da028c30b010e072a026c0470bfd012e03f847108de01e2024c27106fa08da00ec381003a14cc28183671269008e1b980470046001c04c80030a5a05c411e80470006001c01f829a807304543e8402388ce0d141a180a700721cac024804d00460d0c1a28331008e1ffc10985db058a014418c876b0c761ba43b3811503ea012a028c0ed0ede19043bd81f5022a121c10b852501810126011821306860d1419880470eca1d6c31c875d022a112402887630ffe087c2ed80490dcd01460118345008e18e408a8765018601f4397871907f21b9a026c0390046084c1a2809301d203ac11c804d015e039c033872b0bb61054476881d118e0a8c1858051120501360118213068a247439585db082a0b144534039868a045c070823900720d1411c826a8073047c13640238046135c1a2811701d2038411c8039009a2474031877d04d603f6162884480c724e408681b312da0d4a01cc34300c600e407e40638126011c05780e700ce0d1411c802309ae1df449f826b082a06a43188063120d008e26b802281fb045c057809301c2039c0338107049d029e01c813680470d0c01180fd014e0c544bc842705f503f61a280fc80470d0c1a281330e76124406181290146008c0734133868600e6053811701ce024c070802300ce04cc01c836d05f504de0538311062a109c14940fd8e561cea026c11709910096012872b0d510096012893f0d51009635786ab077a011c30382d9004a001c443404983ea0d3a012c6ad0d4a013418d86a70d52011c30380fd0d3e045449f86ab072e0b6c24f81b5024a009434984f708d60da402486ae81fb135c354404d8d52013449f86aa809b013426b869e809b011c30386a505b61ab407e81bd0d2500de01b804c805b00dc0164135806e08b2073c03701cd003601b800c826700dc1124129806e079208fc03706f1043601b82e8811700dc0454107806e07c2081c037027d03ee01b835880f3251c16f853680b304541e1805900f20492010c0f500421d5a079c037022e0a6206bc1230309002e0a9800a819707ec10e40bb8c9a1a3a038c071062d02ae00980ec802b055c00a408987ee248404480ab084a1042044c3f712fa032c04440b5831204ec05a40958672112405d811309f613d425c84f10a7a035c49982a9012902d60ac815703d9026e0c8808d0136045c3874013821a004a01bc037047a02d40b581690f6e1e6c07982bd0f6503ce1808036816b083410580b50f4d00de01b87a90f360abc3d740e3808e18a206ec43107050356184831e812f) (q (ReplayFast.packedGroup 6 0x14400d872b01d9006e06f80330036014401a80310156030406e80cd0faa035427d84af005900c601a842d0062037c019801b00a203dc0218667019a198a018c0330036014437f806f019a00c437b4035806a02c401b404381be006c02880310376069c32d403781be014405580dd006e010c033403581be014401a80ab00ba037418c82e3034e036a01ac0df003600d409284f706d2011c02980f70cc9014e20c83190871011e00d8035024a13dc1b485150612122c01980510df60c641948395034e016c05e4035885a0144023803500dd011e1098051034e094a01ac42d082a102418c8019077a243a019c02900a1006e01980af00a2006c4378023016a00d4073808b008e00bc0544033803601444378023010e048c01a80a900c203aa00dc0510152006c011833f010d006e02884d7006a03b402880a901be021c05a801b006602bc20480ef038606d404f8053069e0b8c04e844908960c7402a80ad001a0282077c0ed006a006c02880a9016a069c071849f00a60272019c0df006a01440438033036a18b4071403380a202a428c80330086015206fc02300a102c60238004802b005403b40518192014400e4047808e03b439580de808f0b64023809d01be02a400c83bd09ae00d4011889b010e02c4057834101d700dc02a40b1885a0b94204831911c9011e06f82d9008e02c406680a081d3135c01a406f8426069c03740e78046006a03bc09702e100263f587f70fe21f0400487e48073005c1aa4001808a01dc000803880fb0ef400e404780fa011a040c07d0101002e03e800a80e701f4039405d80fa017203fc07d00fd039603e81aa81c301f432e40df80fa0822035c07d00d502c603e80b081bb01f433540db80fa1b2a06cc07d0d41035603e86f2818f01f4358408b80fa022a060c07d0df902fe03e86be810b01f404240b380fa1a72055c07d0e19029e03e86b8814b01f432a409580fa1a6a038c07d0f2d01a603e86c080cf01f4380406580fa1ad202dc23f0505005e04b8017075a010600e80410fe60ac4002404180820072024c07d0091014603e8709077a1c1200ec01d012e0eb43fa80050566225a00ec01d10d90136001864e80830ad400240298082003c0148070808314c444d400f893e048c39580b30c5a006426b889b014614c400782c50665003602580cd019e048c01180fb001a0194034829100cd00d601a86e1014e0b640024035927e1b7a003c0a5000d003607f800c805b04440164011838a0042019c1f70129007e019804d0181006602d80c90446031c02d80410156007c087814301b60e5406a8963083e10840e682c702f608ec0b58019006a01cc36d8691014202fc02880d8806b071c00180348083043c0b580c9101e0584055801f0286036c1ca80d500b60eec32e80e9008205ec0d7823b04d601cc36d82c50d22028408a835681b7016c06380d502d6004a055c0c701aa016c0b5824301b602aa063c01f018d0356064805b0c5a007c11040c9821e007c0244081810203d2005c00b0501031609081c90991013608a804c808f0b5c16a808a8037011c00d407f808e01fa006c0470019030e023811a8183011c07040bf808e0bd205dc04711b902d602383248163011c1b14033808e00ca057c0470c3502b602386128153011c31340a7808e1852050c0470c2d027e0238610813b011c30e409b808e17e204cc0470c05024e023860e8123011c302408f808e1822045c0470c450226023860c810f011c2fd4085808e182a02ac0470c3d014e2018419063225d2000c00100a6015448b40738092008c34084d700e61cfa01bc3390226053c01b81f7055214ba03ec01f020101ce023863f008a1bac0f980a70ef101c602d8354805b0114038402181be050c165401f803e00b4072401f80b60014016893f003e0082016c07300b605240398673077e043c02d816112720e4c056826301520c4a005c23b10fa00b405883ad048609f4023881901fe0c34164800a80d7011c18b402d839e0e2411d800300d60eb440c82cd04fa011c101802d060a00140cf831680d7000c4c183ad060a0bf40aa81cf060a0c3412183ad1032011c13e806b001501ee49880ba80e30b440a5406782a20baa031c3d3026100a6023802880bb0174031874880bb019c038805c80f305740ef406780ce01c6395878480cf1e3437c80030d0e07dc3c5806709ee136c3ee81a080cf122c001868709761be2031c4d70f0901763c581bd0df1016e1c7810f00e603ac49f80b1008e000c0578135079a072c31e816b070d0166090839880870d0444d40418716032201fc33f03cd00de3ea80f1126d00a6001804080170c5c00240078e161482001c0030126002c05780470046016407380670086001c01080048007002c02d80370132045c023800301de05c4062803f005100de0238093001600dc0338059004605ac021c071000900a611e82a480171dc401480590086024c3ec800a808700a406180590132045c021805d12fe148c0a48817020500a6014809900b2045c26481fd00c501be1148377036e06f43934029822e132403c806f0126045c0528393005202fc08182b9001501be049802900de236203cc0590291018e0318099004601ec3ff80fc80c7095c04c8059022e052411c806280df019c079406384ae13240e04059813a016404c8023022e) (ReplayFast.packedGroup 4 0x1ec4ad402d804600a400582d9022a084c03d802e8053002c16c811512c20094016802e8047004401486bc8023000c00580110e561af407b86528023023c01180110132006c0db8093006203e40054023880200ea006c00b00fa1962005c069001602540e1862d014d002e0d18037001602fc0dd80a70046029428c84f50a7a13dc26f80370346006c202803300da019422b80cf001a031c37a818100f2078a01bc085022a01cc01c80bf014e06ec20d803700460094052851909ea14f400d840503b201b418d80650096031a01cc72b014d00de02f80a50046029a005c3a5039e002c21e81488063000c04d4027806e00c2010c0a7019200741de86bc8013205c1668003001203840108081124a135c2a4846f04bd002600b827f071a0b34001803909ae239c44d85490c5a0804013810b08e61b5c098810504fe10f4122801901c601d400e82bb001100e600b8019000600e405d825a8073005c0358039003215140ae80190006005c0a182cb04d20dec02c828b069607fa01cc2cd000601ac00b8063051a0a2405d803903d100f600b85448073092c0c64031890a0b641de833f006100d60248035005100de0fc801a806b008c0878039021e020c01e801704b500ce05f8069016607bc04a4031807e14d42a9881e805b07d400dc05101d2))) (q (ReplayFast.packedGroup 3 0x1e6439b81110015003638180cb0882032400e801b077a0394038400b8172060c0dc80d08003008426b80010122013406c80270d450006001800b02260002005c019001900060018213002201ec00d800f003e15ec2be8093001612340de821509ee0da427d82d903ce000419b833d02561adc012804b0d65007e005800300360814007c00f0016022432b80f70d85004600786bb0036000c00881bd0426007c005808f0aee15d43298001824a13ec257848d05b2000405b812509f612e40f9804501a5004612b8048801f0044011808f039e003a011c011009200b401280230052124400580f7022a0ef4109804f0ca2) (q (ReplayFast.packedGroup 2 0x340a1808d000a001c0c840058016003400183a50286043c03b8009011a00540ab80a30056035c03f8004801300340044003801600341d28002801b051c005c0170509002604b810f0079000e00480048003048410d800112460612000c4d70002000c38180cb018a006c22080c300ae003434687910e4a) (ReplayFast.packedGroup 1 0x35000600340004003801a002c001801b012e0e9408780050026042c02040058016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13093 : (runProg 6 (evenMask 217) (s13093,get4 s13093 0) p13093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h68 h74 h76 h82 h88 h90 h102 h104 h108 h114 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90) u114 114)
  have u86 := (R (R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have good : Claims4 f s13093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6994 u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1549 u90 90) u126 126),Z2965,(R Z4767 u126 126)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R (R Z1868 u68 68) u108 108),(R u127 Z3263 127),Z5154⟩,⟨⟨(R u79 Z745 79),Z7806,(R u79 Z745 79),(R u79 Z745 79)⟩,(R u74 Z2180 74),Z3632,(R Z5578 u90 90)⟩,⟨Z1235,(R u49 Z2549 49),(R Z4376 u90 90),(R (R Z5834 u48 48) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7309 u24 24) u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1656 u88 88),(R u127 Z3049 127),(R (R Z4822 u48 48) u90 90)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z7642,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u38 Z1930 38),Z3320,Z5461⟩,⟨(R u79 (R u76 Z790 76) 79),Z2295,Z3763,(R Z5647 u48 48)⟩,⟨(R (R Z1314 u10 10) u18 18),(R u84 Z2691 84),Z4492,(R (R Z6238 u24 24) u88 88)⟩⟩,⟨⟨⟨Z244,(R (R Z7502 u24 24) u88 88),Z244,Z244⟩,Z1770,(R Z3121 u108 108),Z4866⟩,⟨⟨(R u79 Z646 79),(R Z7714 u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2001,Z3467,(R Z5507 u126 126)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2375,Z3849,Z5715⟩,⟨(R u76 Z1426 76),(R (R (R Z2800 u102 102) u114 114) u126 126),(R Z4576 u48 48),(R (R (R Z6717 u24 24) u68 68) u88 88)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z7523 u24 24) u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1824,Z3197,(R Z5105 u90 90)⟩,⟨⟨(R u74 Z704 74),(R (R Z7749 u104 104) u108 108),(R u74 Z704 74),(R u74 Z704 74)⟩,Z2116,Z3578,(R Z5539 u90 90)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2504 u104 104),Z4008,Z5771⟩,⟨Z1497,(R Z2883 u24 24),(R Z4680 u48 48),(R (R (R Z6864 u68 68) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z6999,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u63 (R u15 Z1573 15) 63),Z2984,(R Z4809 u48 48)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1911,(R u63 Z3269 63),(R Z5183 u48 48)⟩,⟨⟨(R u79 Z751 79),(R Z7828 u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2189,Z3641,(R (R (R Z5583 u48 48) u90 90) u126 126)⟩,⟨Z1273,(R u113 Z2621 113),(R Z4400 u90 90),(R (R Z5849 u48 48) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7400 u24 24) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3057 127),Z4827⟩,⟨⟨(R u79 Z550 79),Z7688,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u38 Z1934 38),Z3357,(R Z5490 u48 48)⟩,⟨(R u79 Z794 79),Z2343,Z3799,Z5653⟩,⟨Z1371,Z2700,Z4516,(R (R Z6362 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u86 Z276 86),(R (R Z7510 u24 24) u88 88),(R u86 Z276 86),(R u86 Z276 86)⟩,Z1797,(R u63 Z3127 63),(R Z4899 u48 48)⟩,⟨⟨(R u79 Z657 79),Z7729,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z2028 u104 104),Z3506,(R (R Z5517 u48 48) u90 90)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u88 88),(R Z2396 u102 102),Z3866,Z5735⟩,⟨(R u84 (R u76 Z1437 76) 84),(R u63 Z2826 63),Z4624,(R (R (R Z6797 u24 24) u68 68) u88 88)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z7527 u24 24) u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1828,(R u63 Z3238 63),(R (R Z5111 u48 48) u90 90)⟩,⟨⟨(R u74 Z715 74),Z7757,(R u74 Z715 74),(R u74 Z715 74)⟩,Z2139,Z3589,(R Z5545 u90 90)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u49 Z2524 49),Z4152,(R Z5775 u48 48)⟩,⟨Z1503,(R (R Z2909 u88 88) u104 104),(R Z4696 u48 48),(R (R Z6948 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7010,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u127 (R u79 Z1599 79) 127),(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z4813 u90 90)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1919 u102 102),(R u127 Z3296 127),(R Z5421 u90 90)⟩,⟨⟨(R u15 Z760 15),Z7851,(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2237 u108 108),Z3686,Z5598⟩,⟨(R (R Z1282 u81 81) u90 90),(R u113 Z2634 113),Z4424,(R (R Z5859 u48 48) u126 126)⟩⟩,⟨⟨⟨Z194,(R (R Z7407 u24 24) u88 88),Z194,Z194⟩,(R u113 (R u65 Z1704 65) 113),Z3086,Z4849⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z7692 u108 108),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,(R u38 Z1938 38),Z3399,Z5496⟩,⟨(R Z940 u20 20),Z2348,Z3829,Z5669⟩,⟨Z1390,(R u113 Z2731 113),Z4536,(R (R (R Z6376 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7515 u24 24) u88 88) u104 104),Z300,Z300⟩,Z1814,(R u127 Z3163 127),Z5097⟩,⟨⟨Z671,(R Z7736 u108 108),Z671,Z671⟩,(R u38 Z2034 38),Z3524,(R Z5522 u90 90)⟩,⟨(R u86 Z1051 86),(R u63 (R u15 Z2420 15) 63),Z3875,(R Z5748 u48 48)⟩,⟨Z1447,(R u127 Z2841 127),(R Z4648 u126 126),(R (R (R Z6803 u24 24) u68 68) u88 88)⟩⟩,⟨⟨⟨Z353,(R (R (R Z7532 u24 24) u88 88) u104 104),Z353,Z353⟩,Z1832,(R u127 Z3249 127),(R Z5123 u48 48)⟩,⟨⟨(R u15 Z726 15),Z7768,(R u15 Z726 15),(R u15 Z726 15)⟩,Z2147,Z3613,(R (R Z5562 u48 48) u90 90)⟩,⟨(R (R u86 Z1126 86) u88 88),(R u113 Z2534 113),Z4328,(R Z5783 u48 48)⟩,⟨Z1510,(R u49 Z2921 49),(R Z4716 u48 48),(R (R (R Z6954 u24 24) u88 88) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7020 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1630 u24 24),(R u63 Z3024 63),(R Z4818 u90 90)⟩,⟨⟨(R u76 (R u74 Z498 74) 76),(R (R Z7563 u24 24) u88 88),(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,(R u38 Z1926 38),(R u127 Z3300 127),(R (R Z5430 u90 90) u126 126)⟩,⟨(R u79 Z786 79),Z2245,Z3735,Z5610⟩,⟨Z1292,(R Z2671 u20 20),(R Z4468 u126 126),(R (R Z5871 u48 48) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1759 u102 102) u114 114),Z3094,Z4861⟩,⟨⟨(R u15 Z621 15),(R Z7705 u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u38 Z1942 38),Z3456,(R Z5503 u48 48)⟩,⟨(R u84 Z950 84),Z2358,Z3842,Z5710⟩,⟨Z1398,(R u113 Z2745 113),(R Z4552 u126 126),(R (R Z6398 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z7519 u24 24) u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1819,(R Z3175 u126 126),(R Z5101 u126 126)⟩,⟨⟨(R Z696 u10 10),(R Z7741 u104 104),(R Z696 u10 10),(R Z696 u10 10)⟩,(R u38 Z2046 38),Z3563,(R (R Z5531 u90 90) u126 126)⟩,⟨(R u86 Z1058 86),(R u127 (R u79 Z2446 79) 127),Z3881,Z5765⟩,⟨Z1471,(R u127 Z2850 127),Z4664,(R Z6845 u68 68)⟩⟩,⟨⟨⟨(R Z377 u24 24),(R (R Z7542 u24 24) u88 88),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1837,(R u127 Z3254 127),Z5138⟩,⟨⟨(R u15 Z741 15),Z7792,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2168,Z3617,(R Z5569 u90 90)⟩,⟨(R Z1176 u88 88),(R u49 Z2542 49),(R Z4356 u48 48),(R Z5787 u126 126)⟩,⟨Z1519,(R u113 Z2953 113),Z4753,Z6983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6995,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u63 (R u15 Z1563 15) 63),Z2977,Z4800⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z7548 u24 24) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),(R u63 Z3265 63),(R Z5156 u126 126)⟩,⟨⟨(R u79 Z747 79),(R Z7811 u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u74 Z2181 74),Z3633,(R Z5579 u90 90)⟩,⟨Z1236,(R u49 Z2597 49),(R Z4384 u90 90),(R Z5839 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1657 u88 88),(R u127 Z3050 127),(R Z4823 u90 90)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z7653 u104 104),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u38 Z1931 38),Z3328,(R Z5463 u126 126)⟩,⟨(R u79 (R u76 Z791 76) 79),Z2318,Z3774,(R Z5648 u48 48)⟩,⟨Z1341,(R u84 Z2692 84),Z4496,(R (R Z6294 u24 24) u88 88)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7505 u24 24) u88 88) u104 104),Z247,Z247⟩,Z1788,(R Z3122 u108 108),(R Z4879 u48 48)⟩,⟨⟨(R u79 Z647 79),(R Z7723 u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2024 u104 104),Z3498,(R Z5508 u126 126)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2378,Z3860,(R Z5716 u126 126)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R u63 Z2814 63),Z4580,(R (R (R Z6794 u24 24) u68 68) u88 88)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1825,Z3200,(R Z5107 u90 90)⟩,⟨⟨(R u74 Z708 74),(R Z7750 u104 104),(R u74 Z708 74),(R u74 Z708 74)⟩,Z2134,Z3581,(R Z5540 u90 90)⟩,⟨(R u86 Z1110 86),(R (R Z2505 u104 104) u108 108),Z4024,Z5772⟩,⟨Z1499,(R Z2884 u24 24),Z4684,(R (R Z6866 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7001,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u127 (R u79 Z1589 79) 127),Z2986,Z4810⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1912,(R u63 Z3271 63),(R Z5188 u48 48)⟩,⟨⟨(R u79 Z752 79),(R Z7835 u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2191,Z3642,(R Z5584 u90 90)⟩,⟨Z1274,(R u113 Z2622 113),(R (R Z4408 u48 48) u90 90),Z5850⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z7403 u24 24) u88 88),(R Z139 u68 68),(R Z139 u68 68)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3062 127),(R Z4834 u48 48)⟩,⟨⟨(R u79 Z555 79),Z7689,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u38 Z1935 38),Z3359,Z5491⟩,⟨(R u49 (R u1 Z827 1) 49),Z2344,Z3823,(R Z5659 u48 48)⟩,⟨Z1382,(R u49 Z2707 49),Z4524,(R (R Z6370 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R Z7511 u24 24) u88 88),(R u86 Z281 86),(R u86 Z281 86)⟩,Z1798,(R u63 Z3128 63),(R (R Z4900 u48 48) u126 126)⟩,⟨⟨(R u79 Z658 79),Z7731,(R u79 Z658 79),(R u79 Z658 79)⟩,Z2029,Z3517,(R Z5518 u90 90)⟩,⟨Z1023,(R (R Z2398 u102 102) u126 126),Z3868,Z5736⟩,⟨(R u84 Z1438 84),(R u127 Z2834 127),Z4628,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z7528 u24 24) u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1829,(R u63 Z3241 63),(R Z5112 u90 90)⟩,⟨⟨(R u74 Z716 74),(R Z7761 u108 108),(R u74 Z716 74),(R u74 Z716 74)⟩,Z2141,Z3591,(R Z5548 u90 90)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u113 Z2530 113),Z4164,(R Z5778 u126 126)⟩,⟨Z1504,(R (R Z2910 u88 88) u104 104),Z4704,(R (R Z6949 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7012,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1606,(R (R (R Z3016 u90 90) u114 114) u126 126),(R Z4814 u90 90)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,(R Z1920 u102 102),(R u127 Z3297 127),(R Z5424 u90 90)⟩,⟨(R u15 Z761 15),(R Z2238 u108 108),Z3697,Z5601⟩,⟨(R (R Z1285 u81 81) u90 90),(R u113 Z2636 113),Z4432,(R (R Z5865 u48 48) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7410 u24 24) u88 88),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u113 (R u65 Z1705 65) 113),Z3087,(R Z4855 u48 48)⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z7693,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,(R u38 Z1939 38),Z3451,(R Z5498 u126 126)⟩,⟨(R Z941 u20 20),(R u38 Z2353 38),Z3830,(R Z5671 u126 126)⟩,⟨Z1392,(R u113 Z2732 113),(R Z4540 u48 48),(R (R Z6386 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z7516 u24 24) u88 88),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1815,(R u127 Z3164 127),(R Z5098 u48 48)⟩,⟨⟨(R Z692 u10 10),Z7738,(R Z692 u10 10),(R Z692 u10 10)⟩,Z2040,Z3525,(R Z5525 u90 90)⟩,⟨(R u86 Z1052 86),(R u63 (R u15 Z2421 15) 63),Z3878,(R (R Z5749 u48 48) u126 126)⟩,⟨Z1452,(R u127 Z2846 127),Z4652,(R Z6839 u68 68)⟩⟩,⟨⟨⟨Z360,(R (R (R Z7534 u24 24) u88 88) u108 108),Z360,Z360⟩,Z1833,(R u127 Z3250 127),Z5127⟩,⟨⟨(R u15 Z728 15),Z7774,(R u15 Z728 15),(R u15 Z728 15)⟩,Z2148,Z3614,(R Z5563 u90 90)⟩,⟨Z1129,(R u113 Z2535 113),Z4344,(R Z5784 u48 48)⟩,⟨Z1512,(R u49 Z2932 49),(R (R Z4720 u48 48) u126 126),(R (R Z6955 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z7025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1631 u24 24),(R u63 Z3025 63),(R Z4819 u90 90)⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u90 90),(R (R Z7565 u24 24) u88 88),(R (R u74 (R Z510 u66 66) 74) u90 90),(R (R u74 (R Z510 u66 66) 74) u90 90)⟩,(R u38 Z1927 38),(R Z3316 u126 126),Z5440⟩,⟨(R u79 Z787 79),Z2250,Z3738,Z5614⟩,⟨Z1295,(R u84 Z2680 84),Z4472,(R (R Z6046 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1761 u66 66) u102 102) u114 114),Z3096,Z4862⟩,⟨⟨(R u15 Z622 15),Z7706,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u38 Z1943 38),Z3458,(R Z5504 u48 48)⟩,⟨(R u84 Z951 84),(R u38 Z2365 38),Z3843,Z5711⟩,⟨Z1401,Z2753,Z4564,(R (R Z6400 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z7520 u24 24) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1820,Z3194,(R Z5102 u90 90)⟩,⟨⟨(R Z697 u10 10),Z7742,(R Z697 u10 10),(R Z697 u10 10)⟩,Z2049,Z3566,(R Z5532 u90 90)⟩,⟨Z1063,(R u127 (R u79 Z2447 79) 127),Z3882,Z5768⟩,⟨Z1494,(R u127 Z2852 127),Z4668,(R (R Z6849 u68 68) u104 104)⟩⟩,⟨⟨⟨(R Z379 u24 24),(R (R Z7544 u24 24) u88 88),(R Z379 u24 24),(R Z379 u24 24)⟩,Z1838,(R u127 Z3256 127),(R Z5144 u48 48)⟩,⟨⟨(R u79 Z742 79),Z7794,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u74 Z2169 74),Z3618,(R (R Z5571 u90 90) u126 126)⟩,⟨(R Z1177 u88 88),(R u49 Z2543 49),(R Z4365 u126 126),(R Z5788 u126 126)⟩,⟨(R u86 Z1528 86),(R u113 Z2956 113),(R Z4754 u90 90),Z6986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6996 u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u63 (R u15 Z1569 15) 63),Z2978,Z4802⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z7549 u24 24) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),(R u63 Z3266 63),(R Z5174 u48 48)⟩,⟨⟨(R u79 Z748 79),Z7813,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u74 Z2182 74),Z3637,(R (R Z5581 u48 48) u90 90)⟩,⟨Z1248,(R u49 Z2598 49),(R Z4392 u90 90),(R Z5847 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1659,(R u127 Z3051 127),(R Z4824 u90 90)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7667 u104 104),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u38 Z1932 38),Z3351,Z5466⟩,⟨(R u79 Z792 79),Z2319,Z3793,(R (R Z5649 u48 48) u126 126)⟩,⟨Z1343,(R u84 Z2693 84),(R Z4500 u48 48),(R (R Z6350 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u38 Z262 38),(R u38 Z262 38)⟩,Z1789,(R Z3123 u108 108),(R Z4894 u48 48)⟩,⟨⟨(R u79 Z648 79),(R Z7724 u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z2025 u104 104),Z3500,(R Z5511 u90 90)⟩,⟨(R u84 Z1005 84),Z2387,Z3861,(R Z5728 u48 48)⟩,⟨(R u84 Z1429 84),(R u63 Z2815 63),Z4584,(R (R (R Z6795 u24 24) u68 68) u88 88)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z7525 u24 24) u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1826,Z3201,(R Z5108 u90 90)⟩,⟨⟨(R u74 Z709 74),(R Z7751 u104 104),(R u74 Z709 74),(R u74 Z709 74)⟩,Z2136,Z3586,(R (R Z5541 u90 90) u126 126)⟩,⟨(R u86 Z1111 86),(R u49 Z2511 49),(R Z4036 u48 48),(R Z5773 u126 126)⟩,⟨Z1500,(R Z2907 u88 88),Z4688,(R (R Z6918 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7007,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u127 (R u79 Z1595 79) 127),Z2989,Z4811⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z7556 u24 24) u88 88),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1913,(R u63 Z3273 63),(R (R Z5189 u48 48) u126 126)⟩,⟨⟨(R u79 Z754 79),Z7842,(R u79 Z754 79),(R u79 Z754 79)⟩,Z2192,Z3649,(R (R Z5585 u90 90) u126 126)⟩,⟨Z1277,(R u113 Z2623 113),(R Z4416 u90 90),(R Z5851 u126 126)⟩⟩,⟨⟨⟨Z154,(R (R (R Z7404 u24 24) u88 88) u104 104),Z154,Z154⟩,(R u113 (R u65 Z1695 65) 113),Z3071,Z4836⟩,⟨⟨(R u79 Z557 79),(R Z7690 u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u38 Z1936 38),Z3395,Z5492⟩,⟨(R u49 (R u1 Z830 1) 49),Z2345,Z3826,(R Z5662 u126 126)⟩,⟨Z1388,(R u49 Z2719 49),Z4528,(R (R Z6372 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u86 Z287 86),(R (R Z7512 u24 24) u88 88),(R u86 Z287 86),(R u86 Z287 86)⟩,Z1801,(R u63 Z3140 63),(R Z5088 u90 90)⟩,⟨⟨(R u79 Z659 79),Z7733,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u38 Z2031 38),Z3519,(R (R Z5520 u90 90) u126 126)⟩,⟨(R Z1046 u22 22),(R (R Z2400 u102 102) u126 126),Z3873,Z5741⟩,⟨(R u76 Z1439 76),(R u127 Z2837 127),(R Z4636 u48 48),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z7529 u24 24) u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1830,(R u63 Z3247 63),(R Z5113 u90 90)⟩,⟨⟨Z717,(R Z7762 u108 108),Z717,Z717⟩,Z2142,Z3593,(R Z5549 u90 90)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u113 Z2531 113),Z4168,(R Z5779 u48 48)⟩,⟨Z1506,(R (R Z2911 u88 88) u104 104),(R Z4708 u126 126),(R (R Z6951 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z7014,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R Z1628 u24 24),(R (R (R Z3017 u90 90) u114 114) u126 126),(R Z4815 u90 90)⟩,⟨⟨(R u76 (R u74 Z489 74) 76),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,(R Z1922 u102 102),(R u127 Z3298 127),(R (R Z5427 u48 48) u90 90)⟩,⟨(R u15 Z766 15),(R Z2240 u108 108),Z3719,(R Z5604 u48 48)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2647,(R Z4456 u48 48),(R Z5869 u48 48)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7489 u24 24) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1712,Z3091,Z4857⟩,⟨⟨Z618,Z7696,Z618,Z618⟩,(R u38 Z1940 38),Z3454,Z5500⟩,⟨(R u84 Z948 84),(R u38 Z2356 38),Z3831,(R Z5702 u48 48)⟩,⟨Z1394,(R u113 Z2733 113),Z4544,(R (R Z6388 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1817,(R u127 Z3165 127),Z5099⟩,⟨⟨(R Z694 u10 10),Z7739,(R Z694 u10 10),(R Z694 u10 10)⟩,(R u38 Z2042 38),Z3536,(R (R Z5528 u48 48) u90 90)⟩,⟨(R u86 Z1053 86),(R u127 (R u79 Z2437 79) 127),Z3879,(R Z5752 u126 126)⟩,⟨Z1464,(R u127 Z2847 127),Z4656,(R (R Z6841 u68 68) u104 104)⟩⟩,⟨⟨⟨Z366,(R (R (R Z7539 u24 24) u88 88) u104 104),Z366,Z366⟩,Z1834,(R u127 Z3252 127),(R Z5134 u48 48)⟩,⟨⟨(R u15 Z731 15),(R (R Z7777 u104 104) u108 108),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2150,Z3615,(R Z5564 u90 90)⟩,⟨(R Z1153 u24 24),(R u113 Z2537 113),(R Z4353 u48 48),(R (R Z5785 u48 48) u126 126)⟩,⟨Z1513,(R u113 Z2946 113),Z4724,(R (R Z6957 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z7030 u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1653 u88 88),(R u63 Z3037 63),(R Z4820 u90 90)⟩,⟨⟨Z512,(R Z7638 u108 108),Z512,Z512⟩,(R u38 Z1928 38),Z3317,Z5451⟩,⟨(R u79 Z788 79),Z2256,Z3739,Z5615⟩,⟨Z1301,(R u84 Z2682 84),Z4484,(R Z6076 u104 104)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7500 u24 24) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z3118 u108 108),(R Z4864 u48 48)⟩,⟨⟨(R u15 Z634 15),Z7708,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u38 Z1944 38),Z3460,(R (R Z5505 u48 48) u126 126)⟩,⟨(R u84 Z952 84),(R u38 Z2366 38),Z3847,(R Z5713 u48 48)⟩,⟨Z1407,(R u38 Z2767 38),Z4568,(R Z6638 u104 104)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R Z7521 u24 24) u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1821,Z3195,(R Z5103 u90 90)⟩,⟨⟨(R u74 Z702 74),Z7744,(R u74 Z702 74),(R u74 Z702 74)⟩,Z2107,Z3572,(R Z5535 u90 90)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2501 u104 104) u108 108),Z3886,Z5769⟩,⟨Z1495,Z2871,(R Z4672 u126 126),(R (R Z6851 u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z7545 u24 24) u88 88),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,Z1847,(R u127 Z3257 127),(R Z5147 u126 126)⟩,⟨⟨(R u79 Z743 79),(R Z7799 u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u74 Z2171 74),Z3619,(R Z5574 u90 90)⟩,⟨(R Z1179 u88 88),(R u49 Z2544 49),(R Z4367 u126 126),(R Z5832 u48 48)⟩,⟨(R u86 Z1534 86),(R u113 Z2958 113),Z4757,Z6992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6997,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u63 (R u15 Z1572 15) 63),Z2981,Z4806⟩,⟨⟨(R u1 Z426 1),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u38 Z1873 38),(R u63 Z3268 63),Z5175⟩,⟨⟨(R u79 Z749 79),(R (R Z7826 u104 104) u108 108),(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2183 u108 108),Z3639,(R (R Z5582 u48 48) u90 90)⟩,⟨Z1259,(R u49 Z2610 49),(R Z4396 u90 90),(R Z5848 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7319 u24 24) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3056 127),(R (R Z4825 u90 90) u126 126)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z7681 u108 108),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u38 Z1933 38),Z3352,Z5488⟩,⟨(R u79 Z793 79),Z2342,Z3794,(R Z5652 u126 126)⟩,⟨Z1364,(R Z2694 u114 114),(R Z4512 u126 126),(R (R Z6358 u24 24) u88 88)⟩⟩,⟨⟨⟨Z275,(R (R Z7509 u24 24) u88 88),Z275,Z275⟩,Z1796,Z3124,(R Z4898 u48 48)⟩,⟨⟨(R u79 Z656 79),(R Z7726 u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2027 u104 104),Z3505,(R Z5514 u90 90)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z2395 u102 102) u126 126),Z3864,Z5732⟩,⟨(R u76 Z1430 76),(R u63 Z2823 63),(R Z4588 u126 126),(R (R (R Z6796 u24 24) u68 68) u88 88)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1827,Z3203,(R Z5109 u90 90)⟩,⟨⟨(R u74 Z710 74),(R Z7752 u104 104),(R u74 Z710 74),(R u74 Z710 74)⟩,Z2138,Z3587,(R Z5544 u90 90)⟩,⟨(R u86 Z1112 86),(R u49 Z2515 49),Z4148,Z5774⟩,⟨Z1501,(R (R Z2908 u88 88) u104 104),(R Z4692 u126 126),(R (R Z6947 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7009 u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u127 (R u79 Z1598 79) 127),(R (R Z3012 u114 114) u126 126),(R Z4812 u126 126)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R Z1918 u102 102),(R u127 Z3295 127),(R Z5420 u90 90)⟩,⟨⟨(R u79 Z757 79),(R Z7848 u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2214,Z3684,(R (R Z5586 u90 90) u126 126)⟩,⟨Z1280,(R u113 Z2632 113),(R (R Z4420 u90 90) u126 126),(R Z5858 u48 48)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z7406 u24 24) u88 88) u108 108),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u113 (R u65 Z1701 65) 113),Z3085,(R Z4845 u48 48)⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z7691,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,(R u38 Z1937 38),Z3397,(R Z5493 u126 126)⟩,⟨Z917,Z2347,Z3827,Z5665⟩,⟨Z1389,(R u113 Z2727 113),Z4532,(R (R (R Z6374 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z7514 u24 24) u88 88),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,Z1813,(R u127 Z3162 127),Z5091⟩,⟨⟨(R u79 Z660 79),(R Z7734 u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u38 Z2033 38),Z3522,(R Z5521 u90 90)⟩,⟨(R Z1048 u22 22),(R u63 (R u15 Z2417 15) 63),Z3874,(R Z5747 u48 48)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R u127 Z2840 127),Z4644,(R (R (R Z6802 u24 24) u68 68) u88 88)⟩⟩,⟨⟨⟨Z349,(R (R Z7530 u24 24) u88 88),Z349,Z349⟩,Z1831,(R u127 Z3248 127),(R (R Z5114 u90 90) u126 126)⟩,⟨⟨Z721,Z7764,Z721,Z721⟩,Z2144,Z3595,(R (R Z5550 u90 90) u126 126)⟩,⟨(R u86 Z1122 86),(R u113 Z2532 113),(R Z4176 u48 48),Z5781⟩,⟨Z1507,(R u49 Z2920 49),(R Z4712 u48 48),(R (R (R Z6952 u24 24) u88 88) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7017 u104 104) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1629,Z3018,(R Z4816 u90 90)⟩,⟨⟨(R u74 Z492 74),(R (R Z7562 u24 24) u88 88),(R u74 Z492 74),(R u74 Z492 74)⟩,(R u38 Z1925 38),(R u127 Z3299 127),(R Z5429 u90 90)⟩,⟨(R u79 (R u76 Z785 76) 79),Z2244,Z3729,(R Z5607 u126 126)⟩,⟨Z1289,Z2664,Z4464,(R (R Z5870 u48 48) u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7490 u24 24) u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1736,Z3093,(R Z4858 u126 126)⟩,⟨⟨(R u15 Z619 15),Z7697,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u38 Z1941 38),Z3455,(R Z5502 u126 126)⟩,⟨(R u84 Z949 84),(R u38 Z2357 38),Z3832,(R (R Z5704 u48 48) u126 126)⟩,⟨Z1395,(R u113 Z2743 113),Z4548,(R (R Z6394 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z7518 u24 24) u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1818,(R u127 Z3166 127),Z5100⟩,⟨⟨Z695,Z7740,Z695,Z695⟩,(R u38 Z2043 38),Z3553,(R Z5530 u90 90)⟩,⟨(R u86 Z1057 86),(R u127 (R u79 Z2443 79) 127),Z3880,(R Z5764 u48 48)⟩,⟨Z1470,(R u127 Z2849 127),(R Z4660 u48 48),(R (R Z6843 u68 68) u108 108)⟩⟩,⟨⟨⟨(R Z376 u24 24),(R (R (R Z7541 u24 24) u88 88) u108 108),(R Z376 u24 24),(R Z376 u24 24)⟩,Z1836,(R u127 Z3253 127),(R Z5137 u126 126)⟩,⟨⟨(R u15 Z732 15),(R Z7779 u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2153,Z3616,(R (R Z5565 u90 90) u126 126)⟩,⟨Z1174,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z4355 u48 48),Z5786⟩,⟨Z1516,(R u113 Z2947 113),(R Z4732 u126 126),(R (R Z6958 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z7032,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1654 u88 88),(R u127 Z3045 127),(R Z4821 u90 90)⟩,⟨⟨(R u15 Z531 15),Z7640,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u38 Z1929 38),Z3318,Z5457⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z2266 u12 12),Z3756,Z5636⟩,⟨(R Z1311 u10 10),Z2690,Z4488,Z6096⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7501 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1765,(R Z3120 u108 108),Z4865⟩,⟨⟨(R u79 Z645 79),Z7711,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1978,Z3465,Z5506⟩,⟨(R Z969 u81 81),(R u38 Z2368 38),Z3848,Z5714⟩,⟨(R (R Z1418 u12 12) u20 20),(R u86 Z2783 86),Z4572,(R Z6648 u104 104)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z7522 u24 24) u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1822,Z3196,(R Z5104 u90 90)⟩,⟨⟨(R u74 Z703 74),Z7746,(R u74 Z703 74),(R u74 Z703 74)⟩,Z2110,Z3575,(R (R Z5538 u48 48) u90 90)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2502 u104 104) u108 108),Z3934,(R Z5770 u48 48)⟩,⟨Z1496,(R Z2881 u24 24),Z4676,(R Z6853 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z7546 u24 24) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),(R u127 Z3261 127),(R Z5153 u48 48)⟩,⟨⟨(R u79 Z744 79),(R Z7801 u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u74 Z2172 74),Z3620,(R (R Z5576 u90 90) u126 126)⟩,⟨(R Z1180 u88 88),(R u49 Z2546 49),(R Z4372 u90 90),(R Z5833 u48 48)⟩,⟨(R u86 Z1540 86),Z2961,(R Z4764 u48 48),Z6993⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13093 ok13093)
