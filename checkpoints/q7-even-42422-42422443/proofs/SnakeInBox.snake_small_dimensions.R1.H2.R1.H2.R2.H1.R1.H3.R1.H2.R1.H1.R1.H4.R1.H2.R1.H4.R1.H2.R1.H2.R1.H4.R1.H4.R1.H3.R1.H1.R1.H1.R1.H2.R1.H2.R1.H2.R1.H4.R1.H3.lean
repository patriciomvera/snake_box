import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s30936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 12953313433) (lf 864783495485456424) (lf 12953313433) (lf 12953313433)) (node (lf 95507501207548606221221916) (lf 1112519962998456388) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1892579) (lf 7231916395095520575514) (lf 1892579) (lf 1892579))) (node (node (lf 9740205143286557491204) (lf 3252619) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26940786663433) (lf 1144052852273938504) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 96766150443016) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129722499121) (lf 8707709976285125509168) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 783713206245113886) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410598) (lf 806225706689396750) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1513271053890756680) (lf 107761535320076) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 206716307161204)) (node (node (lf 1515673) (lf 6641584557038233780252) (lf 1515673) (lf 1515673)) (node (lf 516135) (lf 1112510064575086618) (lf 516135) (lf 516135)) (node (lf 68725987057749) (lf 8781496933888400261134) (lf 68725987057749) (lf 68725987057749)) (lf 3383707))) (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8855247897879028072492) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697948) (lf 1112519965682810988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7449976939) (lf 96768029491236) (lf 7449976939) (lf 7449976939))) (node (node (lf 122891) (lf 85771570872331) (lf 122891) (lf 122891)) (node (lf 11342749833) (lf 806225706286743560) (lf 11342749833) (lf 11342749833)) (node (lf 180325276262468) (lf 8117450172732132589576) (lf 180325276262468) (lf 180325276262468)) (node (lf 16174948529) (lf 8117504248913009967172) (lf 16174948529) (lf 16174948529))) (node (node (lf 46731190509587) (lf 1135001673762045996) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215908654132681343016) (lf 1112496869630050318) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 46734814781461) (lf 8707745985290935238668) (lf 46734814781461) (lf 46734814781461)) (lf 9372081034554964132026)) (node (node (lf 1286173) (lf 783712101901647900) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 990890335318802468) (lf 1368215) (lf 1368215)) (node (lf 8523620443) (lf 8707556838504631844884) (lf 8523620443) (lf 8523620443)) (lf 3326223))) (node (node (node (lf 4630618117) (lf 3293533) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1080958476085887020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 78074452492296) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314407980) (lf 8781496945983028166692) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7527046286980976582794) (lf 864776894858919964) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59927477723149) (lf 882780301741817864) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925339) (lf 7674485122781442850828) (lf 1925339) (lf 1925339)) (lf 2023651)) (node (node (lf 7822230220957885309074) (lf 102264245846074) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8855301943827497287824) (lf 792714906264010772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16443416725) (lf 8781316789903305113614) (lf 16443416725) (lf 16443416725)) (lf 16980549821)) (node (node (lf 14832345243) (lf 9297915704756752678942) (lf 14832345243) (lf 14832345243)) (node (lf 12953526441) (lf 16577593424) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 7231916391796985692180) (lf 15504007331) (lf 15504007331)) (lf 3277083))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 2751782947) (lf 1144013269854912564) (lf 2751782947) (lf 2751782947)) (node (lf 12953575601) (lf 6051225685288554807304) (lf 12953575601) (lf 12953575601)) (node (lf 110620845065368920025317422) (lf 107764756545596) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114908697059469) (lf 1080962874132160564) (lf 114908697059469) (lf 114908697059469)) (node (lf 1062952877763625100) (lf 1112470481216372748) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465167) (lf 6936669403027247153164) (lf 5436465167) (lf 5436465167)) (lf 8389566517)) (node (node (lf 13745439023113) (lf 138548129792096) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447589) (lf 806234503587856410) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869851) (lf 8781388847497343172622) (lf 6241869851) (lf 6241869851)) (lf 17114833089)) (node (node (lf 8117414155484147122316) (lf 6862972514117985091624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 33539064504365) (lf 990888683031461936) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497681061) (lf 90170288537626) (lf 130307497681061) (lf 130307497681061)) (lf 3391789)))) (node (node (node (node (lf 548869) (lf 3506497) (lf 548869) (lf 548869)) (node (lf 12953297041) (lf 92367030583336) (lf 12953297041) (lf 12953297041)) (node (lf 103916399599773) (lf 1112510068198965328) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911015) (lf 8781442897289941483546) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920724719606218145828) (lf 1135039055815114848) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125908377182341) (lf 120955406614536) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192107185) (lf 8781532981377116962864) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 82814444134824463330082835) (lf 774711504548495400) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1071961176664227982) (lf 738668407637180430) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1080978823360118928) (lf 130851279847436) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8389615707)) (node (node (lf 50031738724379) (lf 8855193845887406506012) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123072213014) (lf 11006271524) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 8117504219226196017166) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3326217))) (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (node (lf 24741763391523) (lf 8855274919476792344620) (lf 24741763391523) (lf 24741763391523)) (node (lf 4362592315) (lf 6051162634893771505672) (lf 4362592315) (lf 4362592315)) (node (lf 15906726115) (lf 120957285662756) (lf 15906726115) (lf 15906726115))) (node (node (lf 1269899) (lf 95667175841838) (lf 1269899) (lf 1269899)) (node (lf 12416524425) (lf 806229004821676040) (lf 12416524425) (lf 12416524425)) (node (lf 876623) (lf 8707800026287440527368) (lf 876623) (lf 876623)) (node (lf 974947) (lf 8781641078763290329156) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 1080959577745129518) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333661736) (lf 1062947927880466446) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12544308438262509879316) (lf 8781587004781436207116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68727329366077)) (node (node (lf 33537051025421) (lf 810733702887145500) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 1071955128611618852) (lf 4362543157) (lf 4362543157)) (node (lf 8523571231) (lf 7231862348601457147924) (lf 8523571231) (lf 8523571231)) (lf 3227925))) (node (node (node (lf 9463472261) (lf 3277151) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 1080958476622889004) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 8117206978352254140424) (lf 17114325167) (lf 17114325167)) (node (lf 139104396091565) (lf 8117504231320823922724) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593097067773902854) (lf 864783491928686632) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130304007577765) (lf 1112503466297262088) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832771277) (lf 5682263784414951669772) (lf 14832771277) (lf 14832771277)) (lf 2056371)) (node (node (lf 1677910035) (lf 102264246042682) (lf 1677910035) (lf 1677910035)) (node (lf 483379) (lf 882803943187972116) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 6936669404126758780942) (lf 1761367) (lf 1761367)) (lf 139104664527069)) (node (node (lf 121506572230797) (lf 8855220868584682405918) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 15838576691) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930162520133) (lf 8781442893991406600212) (lf 59930162520133) (lf 59930162520133)) (lf 3359011))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 11342766243) (lf 1144016568389795898) (lf 11342766243) (lf 11342766243)) (node (lf 12953559225) (lf 7674539163777948139528) (lf 12953559225) (lf 12953559225)) (node (lf 140203907735727) (lf 130854501072956) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456911) (lf 83572548173848) (lf 11879456911) (lf 11879456911)) (node (lf 61027123601455) (lf 12013633548) (lf 61027123601455) (lf 61027123601455)) (node (lf 1712335) (lf 8707556834106585333772) (lf 1712335) (lf 1712335)) (lf 16980549861)) (node (node (lf 1261038683667218440) (lf 1135039057157390448) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 134702322458773) (lf 806241100657721370) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853203) (lf 114358739402766) (lf 14832853203) (lf 14832853203)) (lf 139654890127552)) (node (node (lf 4228112399) (lf 7084360464600666636328) (lf 4228112399) (lf 4228112399)) (node (lf 68723570860077) (lf 1062946277069520944) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547845) (lf 7674584209669826576410) (lf 16443547845) (lf 16443547845)) (lf 3391797)))) (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 105563720745112) (lf 9372080988917983051816) (lf 105563720745112) (lf 105563720745112)) (node (lf 139101174472885) (lf 1112518864292118608) (lf 139101174472885) (lf 139101174472885)) (node (lf 16175112361) (lf 8707745992987516633114) (lf 16175112361) (lf 16175112361))) (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766245) (lf 135804450734131) (lf 11342766245) (lf 11342766245)) (node (lf 125358554259588) (lf 7674638242969750470664) (lf 125358554259588) (lf 125358554259588)) (node (lf 1974509) (lf 8707854091473201627184) (lf 1974509) (lf 1974509))) (node (node (lf 10403111059) (lf 783720902826508332) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688749) (lf 12013649934) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 8707655913298387664908) (lf 14430150867) (lf 14430150867)) (lf 16980599019)) (node (node (lf 87421711769747) (lf 6641602571436743295004) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515671) (lf 846775147242684452) (lf 1515671) (lf 1515671)) (node (lf 139103053717709) (lf 8781641049076476379150) (lf 139103053717709) (lf 139103053717709)) (lf 3260685))) (node (node (node (lf 729663413244969092) (lf 3244369) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 29140078370853) (lf 9298023798844391161900) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 7231754255613330292744) (lf 4228341791) (lf 4228341791)) (node (lf 1126030764565946594) (lf 7231916400593078714404) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1206988891270258698) (lf 116557897359444) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26941055082509) (lf 9127223304) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328519692063621130) (lf 8781713103371979554824) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 811091) (lf 8781713142954398154832) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371656237060) (lf 954862086713409588) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524493969) (lf 806229005626982420) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916693) (lf 5682263785514463297550) (lf 14295916693) (lf 14295916693)) (lf 16980599021)) (node (node (lf 51129237020685) (lf 8412580074508629049372) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543129) (lf 12617932860) (lf 4362543129) (lf 4362543129)) (node (lf 12913288354633530064926) (lf 8781388850795878055956) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 8855274920576303972398) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738222010417) (lf 81372987424776) (lf 35738222010417) (lf 35738222010417)) (node (lf 8855504637150434525356) (lf 8781641061171104284708) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6420178585566483398790) (lf 1134999473396146216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 1112510063367127048) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 6936642381429482881036) (lf 15906480325) (lf 15906480325)) (lf 9224480056518695862450)) (node (node (lf 10671562903) (lf 9664462920) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 990873288056397844) (lf 1532083) (lf 1532083)) (node (lf 14430150809) (lf 8781343811501069385742) (lf 14430150809) (lf 14430150809)) (lf 9335178535360133824700)) (node (node (lf 14832345237) (lf 6420241649148895789096) (lf 14832345237) (lf 14832345237)) (node (lf 1126004373065261234) (lf 15972810803) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 13134604257418382426148) (lf 7674728321559367811092) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309861))) (node (node (node (lf 1171591) (lf 3285391) (lf 1171591) (lf 1171591)) (node (lf 15503515811) (lf 1026937269984591944) (lf 15503515811) (lf 15503515811)) (node (lf 12953526449) (lf 90169080578056) (lf 12953526449) (lf 12953526449)) (node (lf 8855513644349823500462) (lf 130855037943876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11879456909) (lf 85771571232796) (lf 11879456909) (lf 11879456909)) (node (lf 97318524477583) (lf 846775145632071692) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695887) (lf 6936714439023520940044) (lf 1695887) (lf 1695887)) (lf 16443547829)) (node (node (lf 1253527) (lf 774702703623634968) (lf 1253527) (lf 1253527)) (node (lf 9002839869819446395028) (lf 846775146571595802) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846119067) (lf 7231916388498450808846) (lf 16846119067) (lf 16846119067)) (lf 16913400000)) (node (node (lf 10671546511) (lf 9297969753449839362088) (lf 10671546511) (lf 10671546511)) (node (lf 68723839311925) (lf 882808893070671932) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079461) (lf 96767358402586) (lf 134706081079461) (lf 134706081079461)) (lf 3408183)))) (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 6862999537914772619308) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 1071977664975962163) (lf 139100905971869) (lf 139100905971869)) (node (lf 15436906664) (lf 8781587012478017601562) (lf 15436906664) (lf 15436906664))) (node (node (lf 756688309476966532) (lf 3416479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716705222821) (lf 806222407751811080) (lf 101716705222821) (lf 101716705222821)) (node (lf 15436726406) (lf 8117414143935113560072) (lf 15436726406) (lf 15436726406)) (node (lf 16175177905) (lf 8707746011679214305340) (lf 16175177905) (lf 16175177905))) (node (node (lf 1220629) (lf 94567664255020) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 846754799298174990) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 8707709956493916209164) (lf 14430134419) (lf 14430134419)) (lf 17114816731)) (node (node (lf 8043492070650799079562) (lf 8855211860285916020764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466519) (lf 936847139790258212) (lf 1466519) (lf 1466519)) (node (lf 1135028616763703452) (lf 6936669407425293664276) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3211535))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 94566053642284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 8781280757807751200776) (lf 12953575611) (lf 12953575611)) (node (lf 68726792478821) (lf 8781442902787499622436) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 95118293082253) (lf 131951060148336) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416781) (lf 1112485874110955528) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679499) (lf 78074720927756) (lf 1679499) (lf 1679499)) (lf 2056437)) (node (node (lf 99516071190661) (lf 98965711159348) (lf 99516071190661) (lf 99516071190661)) (node (lf 7084346957107568115856) (lf 9932529684) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16443482325) (lf 6936642382528994508814) (lf 16443482325) (lf 16443482325)) (lf 139105067180221)) (node (node (lf 10478164998020038557708) (lf 1134992876326813724) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8120639513) (lf 16577495108) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 114359142055956) (lf 6913040483) (lf 6913040483)) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 7084387492795500675124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187618913452080) (lf 7674512142180183867400) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1957999) (lf 114361021104176) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574514024582) (lf 1080958477897957420) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 846773498580074636) (lf 639588116323221516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906480269) (lf 8781316788803793485836) (lf 15906480269) (lf 15906480269)) (lf 8121131093)) (node (node (lf 10671546503) (lf 116557897007188) (lf 10671546503) (lf 10671546503)) (node (lf 33538661720085) (lf 1062930883906732052) (lf 33538661720085) (lf 33538661720085)) (node (lf 1753240) (lf 7231862345302922264590) (lf 1753240) (lf 1753240)) (lf 17114718399)) (node (node (lf 103914386137229) (lf 774711501327269928) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026805) (lf 1112496871911751728) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676963) (lf 8781587009179482718228) (lf 15906676963) (lf 15906676963)) (lf 3424553))) (node (node (node (lf 40134925950983) (lf 3482023) (lf 40134925950983) (lf 40134925950983)) (node (lf 8486285992611741450374) (lf 139646433230920) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 7674584199774221926408) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 129757136912476) (lf 1974385) (lf 1974385))) (node (node (lf 14026940553) (lf 85771571626012) (lf 14026940553) (lf 14026940553)) (node (lf 131403519221903) (lf 990890333708189708) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716473473078771784) (lf 8707601870102859120652) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 974951)) (node (node (lf 101715094446217) (lf 1080947480969609240) (lf 101715094446217) (lf 101715094446217)) (node (lf 466967) (lf 936833390257528858) (lf 466967) (lf 466967)) (node (lf 68725987057755) (lf 8781442890692871716878) (lf 68725987057755) (lf 68725987057755)) (lf 3252619)) (node (node (lf 10671595673) (lf 837761896110571560) (lf 10671595673) (lf 10671595673)) (node (lf 33538661785629) (lf 1071960077420576828) (lf 33538661785629) (lf 33538661785629)) (node (lf 1612353545167495266) (lf 120956614574106) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3440955))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 90117) (lf 90117)) (node (lf 12953313425) (lf 9298023796645367906344) (lf 12953313425) (lf 12953313425)) (node (lf 95509714816837451367415836) (lf 990906273405468723) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1958119) (lf 7674638252865355120666) (lf 1958119) (lf 1958119))) (node (node (lf 9740205152082650513412) (lf 3375481) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339370061861) (lf 1080980466318442580) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953868501719538221060) (lf 103363220307976) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1657386792662171696) (lf 7674728336952530599984) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1543675923) (lf 837756401773658142) (lf 1543675923) (lf 1543675923)) (node (lf 1071953480082833550) (lf 693632411363393550) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131955422773452) (lf 114358605185036) (lf 131955422773452) (lf 131955422773452)) (lf 1693419988264583224)) (node (node (lf 1269787) (lf 6862945485923151052828) (lf 1269787) (lf 1269787)) (node (lf 516119) (lf 1112518860668239898) (lf 516119) (lf 516119)) (node (lf 53332555767837) (lf 7674728318260832927758) (lf 53332555767837) (lf 53332555767837)) (lf 3178761))) (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 810742498980167724) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808194401632412) (lf 5239505895649074839560) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449960547) (lf 103365099356196) (lf 7449960547) (lf 7449960547))) (node (node (lf 221195) (lf 85771571781660) (lf 221195) (lf 221195)) (node (lf 101716705222793) (lf 666607519627640840) (lf 101716705222793) (lf 101716705222793)) (node (lf 180324806459400) (lf 8707745983091911983112) (lf 180324806459400) (lf 180324806459400)) (node (lf 958563) (lf 8707800059272789360708) (lf 958563) (lf 958563))) (node (node (lf 29139004497941) (lf 837765197866680366) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191848) (lf 936826793187762190) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 51132995510293) (lf 8781532961585907662860) (lf 51132995510293) (lf 51132995510293)) (lf 2072701)) (node (node (lf 15944730714125) (lf 8855220867485170778140) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023591) (lf 1062939679261089828) (lf 2023591) (lf 2023591)) (node (lf 6510305311) (lf 8781343814799604269076) (lf 6510305311) (lf 6510305311)) (lf 3358995))) (node (node (node (lf 2483200005) (lf 3342685) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044227608580) (lf 94566053838892) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325087) (lf 6493893499862860808200) (lf 12819325087) (lf 12819325087)) (node (lf 13429788191944845590572) (lf 7674728330355460833316) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7527046286980775231620) (lf 85768349966364) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068532865974057410596) (lf 936823494652878856) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1794187) (lf 8117206980551277395980) (lf 1794187) (lf 1794187)) (lf 2023635)) (node (node (lf 7822230218758660702340) (lf 1026922979286351930) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827363070096) (lf 846758097833058324) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134705007206597) (lf 6051225688587089690638) (lf 134705007206597) (lf 134705007206597)) (lf 16980484317)) (node (node (lf 86322065875085) (lf 6420241643651337650206) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416524441) (lf 14764703795) (lf 12416524441) (lf 12416524441)) (node (lf 15772442787) (lf 7674638249566820237332) (lf 15772442787) (lf 15772442787)) (lf 3326235))) (node (node (node (lf 1543626759) (lf 3195245) (lf 1543626759) (lf 1543626759)) (node (lf 3154452519) (lf 1035926877187604532) (lf 3154452519) (lf 3154452519)) (node (lf 1581247) (lf 84671522357256) (lf 1581247) (lf 1581247)) (node (lf 110621361578709332567638062) (lf 114361826410556) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9731956873) (lf 131948912312331) (lf 9731956873) (lf 9731956873)) (node (lf 8707709976289488437388) (lf 806229005090111500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 909391) (lf 7231817308207136849932) (lf 909391) (lf 909391)) (lf 7852564565)) (node (node (lf 31337759285257) (lf 1080989264559079524) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916265447573) (lf 10335182874) (lf 103916265447573) (lf 103916265447573)) (node (lf 745555) (lf 96766553096206) (lf 745555) (lf 745555)) (lf 17114734785)) (node (node (lf 1302559) (lf 7084333443002902364200) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 1112510066051481648) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443613413) (lf 6493992588950267789338) (lf 16443613413) (lf 16443613413)) (lf 3178801)))) (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 12953264273) (lf 1134999473396383784) (lf 12953264273) (lf 12953264273)) (node (lf 139100906021037) (lf 1062963868517138483) (lf 139100906021037) (lf 139100906021037)) (node (lf 16175128805) (lf 7231970438291049119770) (lf 16175128805) (lf 16175128805))) (node (node (lf 92919001325703) (lf 3473785) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920724715757726105608) (lf 135799215906830) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125358554316997) (lf 129751499767816) (lf 125358554316997) (lf 125358554316997)) (node (lf 1974511) (lf 8117504237917893689392) (lf 1974511) (lf 1974511))) (node (node (lf 10134659219) (lf 783718703803252776) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 806234502782550030) (lf 1450033) (lf 1450033)) (node (lf 131955422773392) (lf 7231916387398939181068) (lf 131955422773392) (lf 131955422773392)) (lf 8389615675)) (node (node (lf 85231410240267290920763402) (lf 756690507358601244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515699) (lf 12013830180) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 8707800029585975410702) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3178765))) (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 55528088969251) (lf 9297996777246626889772) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592303) (lf 76974940848136) (lf 4362592303) (lf 4362592303)) (node (lf 16846266603) (lf 129753378816036) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 102264246198330) (lf 1155085) (lf 1155085)) (node (lf 6789194545579406164104) (lf 738665109102297096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745539) (lf 8781587002582412951560) (lf 745539) (lf 745539)) (node (lf 974931) (lf 8781713136357328388164) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 95667176276014) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524526761) (lf 1112518859862933518) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308438262509764628) (lf 8707854071681992327180) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 68726792364093)) (node (node (lf 51129237069837) (lf 8855274910680699322396) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639449) (lf 11811577904) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932333449294) (lf 7674584206371291693076) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 9298239971626505338924) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 8707502788712033533960) (lf 17114325151) (lf 17114325151)) (node (lf 139104127590573) (lf 8707800041680603316260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105863866925062) (lf 92367030124555) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103915728511117) (lf 990866690986631176) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513101) (lf 6051198665889813790732) (lf 15906513101) (lf 15906513101)) (lf 1859795)) (node (node (lf 2080579607) (lf 1135009370343440442) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 936830091722645524) (lf 417827) (lf 417827)) (node (lf 1761491) (lf 7231817309306648477710) (lf 1761491) (lf 1761491)) (lf 139104664527037)) (node (node (lf 121508719730843) (lf 1144001175227007006) (lf 121508719730843) (lf 121508719730843)) (node (lf 105016045559963) (lf 15839158380) (lf 105016045559963) (lf 105016045559963)) (node (lf 64328745918533) (lf 7231970434992514236436) (lf 64328745918533) (lf 64328745918533)) (lf 3178789))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (node (lf 11745435815) (lf 954865383637680186) (lf 11745435815) (lf 11745435815)) (node (lf 12953559217) (lf 8117261021547782684680) (lf 12953559217) (lf 12953559217)) (node (lf 140203773452463) (lf 114362363281476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940559) (lf 711654512695427100) (lf 14026940559) (lf 14026940559)) (node (lf 61026184060943) (lf 16577036300) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730831) (lf 8781343810401557757964) (lf 16040730831) (lf 16040730831)) (lf 16980549845)) (node (node (lf 1261038683667202056) (lf 138548129792120) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 6936804533563976614036) (lf 792718204798894106) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846135515) (lf 120955809267726) (lf 16846135515) (lf 16846135515)) (lf 17047716032)) (node (node (lf 10671579287) (lf 810740296735686696) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860061) (lf 1112518862144634928) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 8117306067439661121562) (lf 16443547813) (lf 16443547813)) (lf 3424565)))) (node (node (node (node (lf 286731) (lf 3227973) (lf 286731) (lf 286731)) (node (lf 105563720745104) (lf 6641611587432091074604) (lf 105563720745104) (lf 105563720745104)) (node (lf 139101174472877) (lf 1071971072536854608) (lf 139101174472877) (lf 139101174472877)) (node (lf 16108011748) (lf 8781532969282489057306) (lf 16108011748) (lf 16108011748))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 806221308240166920) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276964839556) (lf 8117360100739585015816) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177937) (lf 8781641067768174051376) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161207443) (lf 810742500590780460) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 16577052686) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 8781442889593360089100) (lf 14698586323) (lf 14698586323)) (lf 16980599003)) (node (node (lf 102815008792731) (lf 6862963500321660567580) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 846766897885577252) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 8781713106670514438158) (lf 139103053717661) (lf 139103053717661)) (lf 3293453))) (node (node (node (lf 1089541) (lf 3260753) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 94564443029548) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 7674476113383164837896) (lf 8523341883) (lf 8523341883)) (node (lf 1941613) (lf 7674638258362913259556) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 9664815200) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416805) (lf 12013600776) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695949) (lf 5460875833932270125068) (lf 1695949) (lf 1695949)) (node (lf 811059) (lf 8781713149551467921500) (lf 811059) (lf 811059))) (node (node (lf 99516071190675) (lf 98965710962740) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390276241) (lf 738671706172063764) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510330785989) (lf 6051198666989325418510) (lf 121510330785989) (lf 121510330785989)) (lf 16980599005)) (node (node (lf 51131384569877) (lf 8855301932278463594524) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120705081) (lf 12617441340) (lf 8120705081) (lf 8120705081)) (node (lf 6510321745) (lf 96766955749396) (lf 6510321745) (lf 6510321745)) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 1144009971320029230) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 6493920521460625080328) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9298240007368015970476) (lf 8781713118765142343716) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7600770206283894702214) (lf 783720902490964012) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304812884133) (lf 1112518859460280328) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 7231790286609372577804) (lf 13758931085) (lf 13758931085)) (lf 2007157)) (node (node (lf 14429659287) (lf 131951059927112) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 990890334245060628) (lf 1466531) (lf 1466531)) (node (lf 1753300) (lf 90169483231246) (lf 1753300) (lf 1753300)) (lf 2089087)) (node (node (lf 12684861581) (lf 6641602578033813061672) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150620029082) (lf 15973376110) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134568224772871192612) (lf 8781532965983954173972) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3326245))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 11745419399) (lf 1144030862041055304) (lf 11745419399) (lf 11745419399)) (node (lf 12953526449) (lf 6493992579054663139336) (lf 12953526449) (lf 12953526449)) (node (lf 9372026984762365821102) (lf 120960238452816) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14026940557) (lf 954848892573876252) (lf 14026940557) (lf 14026940557)) (node (lf 131403519221927) (lf 882803942651101196) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 7231862344203410636812) (lf 16040714383) (lf 16040714383)) (lf 16443416757)) (node (node (lf 10268876937) (lf 8855211858086892765208) (lf 10268876937) (lf 10268876937)) (node (lf 9002857884217955877012) (lf 1112492472388780058) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020867820241050) (lf 7674638246268285353998) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3162371)) (node (node (lf 12819095695) (lf 9371756729744811786280) (lf 12819095695) (lf 12819095695)) (node (lf 35738221912093) (lf 990895278289027123) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307497435301) (lf 103364428267546) (lf 130307497435301) (lf 130307497435301)) (lf 3473719)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 7084360466799689891884) (lf 2617548835) (lf 2617548835)) (node (lf 139100905906333) (lf 1071977669606621276) (lf 139100905906333) (lf 139100905906333)) (node (lf 16108011688) (lf 8707854079378573721626) (lf 16108011688) (lf 16108011688))) (node (node (lf 756688309946753158) (lf 3441021) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318121808009) (lf 639585921863368712) (lf 97318121808009) (lf 97318121808009)) (node (lf 15436791942) (lf 8707709954294892953608) (lf 15436791942) (lf 15436791942)) (node (lf 1974481) (lf 8781532987974186729532) (lf 1974481) (lf 1974481))) (node (node (lf 15944596496403) (lf 94567664451628) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695672361) (lf 846775145766289422) (lf 62125695672361) (lf 62125695672361)) (node (lf 981902380739747986) (lf 8781496932788888633356) (lf 981902380739747986) (lf 981902380739747986)) (lf 17114816699)) (node (node (lf 8043618172539944263818) (lf 774704905868115996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564839) (lf 936838890433151012) (lf 1564839) (lf 1564839)) (node (lf 1135028616763637916) (lf 7231817312605183361044) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 1144008871808401452) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 5460875831733246869512) (lf 12953575599) (lf 12953575599)) (node (lf 62129722662957) (lf 7231970443788607258660) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 6346382602072256233604) (lf 131951059927107) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124849165) (lf 846775145363636232) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794255) (lf 6493893502061884063756) (lf 1794255) (lf 1794255)) (lf 2007267)) (node (node (lf 117110136316053) (lf 1135006071808557108) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497320616) (lf 12013699092) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832803989) (lf 7231790287708884205582) (lf 14832803989) (lf 14832803989)) (lf 139105067049149)) (node (node (lf 10537361557) (lf 6346436652957855711262) (lf 10537361557) (lf 10537361557)) (node (lf 12953526453) (lf 13959299123) (lf 12953526453) (lf 12953526453)) (node (lf 6778806307) (lf 120956211920916) (lf 6778806307) (lf 6778806307)) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 8855274923874838855732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575613) (lf 8117233999950018412552) (lf 12953575613) (lf 12953575613)) (node (lf 62129856929839) (lf 120958090969136) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 79724190736521) (lf 1080958476085649452) (lf 79724190736521) (lf 79724190736521)) (node (lf 1062952877965025444) (lf 806222408020246540) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695823) (lf 6051225687487578062860) (lf 1695823) (lf 1695823)) (lf 8121131061)) (node (node (lf 14429708439) (lf 1135023663994601556) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337380) (lf 1071938082557026324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1736856) (lf 7674584203072756809742) (lf 1736856) (lf 1736856)) (lf 140204578824383)) (node (node (lf 121506572181645) (lf 8855211866882985787432) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026797) (lf 936845487502917680) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789637) (lf 8707854076080038838292) (lf 15369789637) (lf 15369789637)) (lf 3457321))) (node (node (node (lf 22541666164741) (lf 3359091) (lf 22541666164741) (lf 22541666164741)) (node (lf 1384489) (lf 1144039658134208584) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 8117306057544056471560) (lf 680003) (lf 680003)) (node (lf 62129856946257) (lf 130856648556636) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114910844559497) (lf 1134992877669023772) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403384938639) (lf 1112510063635562508) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791076936) (lf 8781388846397831544844) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2089207)) (node (node (lf 10268876937) (lf 6420178592157042720796) (lf 10268876937) (lf 10268876937)) (node (lf 974905) (lf 936847139119169562) (lf 974905) (lf 974905)) (node (lf 68725718605909) (lf 7231970431693979353102) (lf 68725718605909) (lf 68725718605909)) (lf 3326211)) (node (node (lf 10671595665) (lf 837761897721184296) (lf 10671595665) (lf 10671595665)) (node (lf 68723570810925) (lf 936856486645727300) (lf 68723570810925) (lf 68723570810925)) (node (lf 13208400242012121219110) (lf 129752707727386) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 10537345169) (lf 9371810772940340330536) (lf 10537345169) (lf 10537345169)) (node (lf 95509714830349899516968988) (lf 990906279244038224) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892519) (lf 8117360110635189665818) (lf 1892519) (lf 1892519))) (node (node (lf 9740205152083657170950) (lf 3408249) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26940786647049) (lf 1080989262411497568) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940559313576148996) (lf 107761266884616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194349) (lf 8117450194722365145136) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812111379) (lf 86871083253790) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176731410574) (lf 806229005224329230) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912791199888) (lf 120955675049996) (lf 114912791199888) (lf 114912791199888)) (lf 206716307161144)) (node (node (lf 17044376608787) (lf 7084306414808068325404) (lf 17044376608787) (lf 17044376608787)) (node (lf 974887) (lf 1071955127940530202) (lf 974887) (lf 974887)) (node (lf 68725987057693) (lf 8117450176030667472910) (lf 68725987057693) (lf 68725987057693)) (lf 3211529))) (node (node (node (lf 1138823) (lf 3244363) (lf 1138823) (lf 1138823)) (node (lf 1017911383462019235) (lf 9297969755648862617644) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298010295745849426076) (lf 5460866824533992112136) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8255299691) (lf 107763145932836) (lf 8255299691) (lf 8255299691))) (node (node (lf 1155211) (lf 85771571191836) (lf 1155211) (lf 1155211)) (node (lf 12416589993) (lf 1112470480947937288) (lf 12416589993) (lf 12416589993)) (node (lf 180325276262408) (lf 8781532959386884407304) (lf 180325276262408) (lf 180325276262408)) (node (lf 958547) (lf 8781587035567761784900) (lf 958547) (lf 958547))) (node (node (lf 46731190542357) (lf 95667176079406) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126824) (lf 936847138313863182) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12544308438262509879364) (lf 8117504218126684389388) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 68727732019293)) (node (node (lf 33537051025429) (lf 810733701276532764) (lf 33537051025429) (lf 33537051025429)) (node (lf 9076653869361316282518) (lf 1062947929356861476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510207007) (lf 90169885884436) (lf 6510207007) (lf 6510207007)) (lf 3391763))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063587) (lf 8855464070661142249516) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 6936615357632695353352) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314358828) (lf 8117450188125295378468) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1171471) (lf 783718703467708456) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 936847137911209992) (lf 103915728511141) (lf 103915728511141)) (node (lf 1053962173398220938) (lf 8707502790911056789516) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 2056419)) (node (node (lf 7822230220957683957892) (lf 1035930178541109306) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 846775146168942612) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 84671925010446) (lf 121510330671253) (lf 121510330671253)) (lf 16980484285)) (node (node (lf 103914386186389) (lf 774706002158518302) (lf 103914386186389) (lf 103914386186389)) (node (lf 864792845361676440) (lf 14765416540) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1053968771944571042) (lf 8117360107336654782484) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 6912548903) (lf 1080962874132398132) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171377) (lf 6493947543058389352456) (lf 106115557171377) (lf 106115557171377)) (node (lf 110621361578709332299202606) (lf 120958896275516) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 97316511015049) (lf 131948912312387) (lf 97316511015049) (lf 97316511015049)) (node (lf 1433647) (lf 806234502648332300) (lf 1433647) (lf 1433647)) (node (lf 647183) (lf 7674539165976971395084) (lf 647183) (lf 647183)) (lf 7852564533)) (node (node (lf 1261021641035644936) (lf 1135032460087623780) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101716973625493) (lf 12013748250) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007707) (lf 103363622961166) (lf 1007707) (lf 1007707)) (lf 16980517057)) (node (node (lf 2080595983) (lf 9297942731852075089960) (lf 2080595983) (lf 2080595983)) (node (lf 68723570860085) (lf 1062946276330856496) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676933) (lf 6936714446720102334490) (lf 15906676933) (lf 15906676933)) (lf 3211569)))) (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 864778000343957648) (lf 1134999473396580392) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 139100906021021) (lf 1062963873282097232) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023721) (lf 8117414153830718210074) (lf 15504023721) (lf 15504023721))) (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920724719606218145800) (lf 135800021213210) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 116561924366468) (lf 130851011411976) (lf 116561924366468) (lf 116561924366468)) (node (lf 16175194321) (lf 8707800048277673082928) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403094675) (lf 837761899331797032) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 1112479277443743758) (lf 26941189365801) (lf 26941189365801)) (node (lf 131955422757008) (lf 7674638245168773726220) (lf 131955422757008) (lf 131955422757008)) (lf 8523833403)) (node (node (lf 85232590831888008332066826) (lf 9297915703657241051164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564857) (lf 11006828580) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 8781587005880947834894) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3195149))) (node (node (node (lf 1335435) (lf 3178833) (lf 1335435) (lf 1335435)) (node (lf 55528357404707) (lf 864785692898099244) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362592287) (lf 6493884492663606050824) (lf 4362592287) (lf 4362592287)) (node (lf 16040943843) (lf 130852890460196) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206980094170578948) (lf 9664266251) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1417261) (lf 806234502379896840) (lf 1417261) (lf 1417261)) (node (lf 876611) (lf 8707854069482969071624) (lf 876611) (lf 876611)) (node (lf 1007715) (lf 8707854109065387671632) (lf 1007715) (lf 1007715))) (node (node (lf 83418980840616371656237074) (lf 837768496401563700) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97318524526737) (lf 1071955127135223822) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832804051) (lf 8781641047976964751372) (lf 14832804051) (lf 14832804051)) (lf 14020088513050675347548)) (node (node (lf 51131384569883) (lf 864776895194464284) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639541) (lf 12013928496) (lf 8120639541) (lf 8120639541)) (node (lf 12913153246644708950046) (lf 8117306064141126238228) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3326229))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 9372026947921477763116) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 8781289765007005958152) (lf 1581121) (lf 1581121)) (node (lf 9298240007368016167116) (lf 8781587017975575740452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593105864873598986) (lf 92367030345768) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130304812916909) (lf 990890333439754248) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432077) (lf 81373255860236) (lf 14027432077) (lf 14027432077)) (lf 1859763)) (node (node (lf 1677910023) (lf 1144016569598197818) (lf 1677910023) (lf 1677910023)) (node (lf 417811) (lf 936847138716516372) (lf 417811) (lf 417811)) (node (lf 1761431) (lf 8117261024846317568014) (lf 1761431) (lf 1761431)) (lf 139104664395965)) (node (node (lf 10537312397) (lf 954849990474891294) (lf 10537312397) (lf 10537312397)) (node (lf 138001394393243) (lf 15838666860) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162274341) (lf 8117414150532183326740) (lf 59930162274341) (lf 59930162274341)) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 11342766215) (lf 1144019866924679232) (lf 11342766215) (lf 11342766215)) (node (lf 12953559217) (lf 8707556831907562078216) (lf 12953559217) (lf 12953559217)) (node (lf 9372026984762366017742) (lf 120959433146436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114910844559503) (lf 774704907478728732) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026049777679) (lf 806241099718197260) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448463) (lf 90169349013516) (lf 14027448463) (lf 14027448463)) (lf 16980549813)) (node (node (lf 10268893333) (lf 6346382606463792283672) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759972) (lf 1112485875318915098) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853147) (lf 129751902421006) (lf 14832853147) (lf 14832853147)) (lf 139654890127552)) (node (node (lf 10671579279) (lf 810740298346299432) (lf 10671579279) (lf 10671579279)) (node (lf 35738221977645) (lf 1071955129416925232) (lf 35738221977645) (lf 35738221977645)) (node (lf 15369543845) (lf 8707601877799440515098) (lf 15369543845) (lf 15369543845)) (lf 3506485)))) (node (node (node (node (lf 286739) (lf 3260741) (lf 286739) (lf 286739)) (node (lf 105563720712336) (lf 783720899605282860) (lf 105563720712336) (lf 105563720712336)) (node (lf 103915996946589) (lf 1112519963803762768) (lf 103915996946589) (lf 103915996946589)) (node (lf 131956832239784) (lf 8117504225823265783834) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 684626317392527492) (lf 3375485) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879653543) (lf 1112466082901360648) (lf 11879653543) (lf 11879653543)) (node (lf 15436792014) (lf 8707655911099364409352) (lf 15436792014) (lf 15436792014)) (node (lf 16175177905) (lf 8781713125362212110384) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161240211) (lf 837764098355052588) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 806241099852414990) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 7231970430594467725324) (lf 14295916691) (lf 14295916691)) (lf 16980598971)) (node (node (lf 120407194837147) (lf 774704902646890524) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564851) (lf 882803944261713956) (lf 1564851) (lf 1564851)) (node (lf 1135028616763703500) (lf 84672327663636) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3326221))) (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 1026915279751938092) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228243487) (lf 8117197971152999383048) (lf 4228243487) (lf 4228243487)) (node (lf 62129722712165) (lf 8117360116132747804708) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 86321394720901) (lf 9664462915) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538393350157) (lf 16577003528) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794253) (lf 5682236762817187397644) (lf 1794253) (lf 1794253)) (lf 111830139851395718072385586)) (node (node (lf 117108525670547) (lf 1026919680751468596) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 806234503185203220) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330785941) (lf 81373390077966) (lf 121510330785941) (lf 121510330785941)) (lf 16980598973)) (node (node (lf 51131384569869) (lf 1144000075715379228) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825541145) (lf 16577429564) (lf 3825541145) (lf 3825541145)) (node (lf 193520556802128) (lf 103364025614356) (lf 193520556802128) (lf 193520556802128)) (lf 3473689))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 1080959575597514798) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047702576) (lf 6936642379230459625480) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9298226494919463764140) (lf 103365904662576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7600842263877932630150) (lf 864785690951942188) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130303739076749) (lf 1071955126732570632) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611405) (lf 8117234002149041668108) (lf 15906611405) (lf 15906611405)) (lf 8389599349)) (node (node (lf 10671546515) (lf 9664659528) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 990873289868673044) (lf 1466515) (lf 1466515)) (node (lf 14363033752) (lf 6493992582353198022670) (lf 14363033752) (lf 14363033752)) (lf 17114816751)) (node (node (lf 14832345229) (lf 6862963506918730334248) (lf 14832345229) (lf 14832345229)) (node (lf 1126004372998078618) (lf 16577839214) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604253569890156580) (lf 8117504222524730900500) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375401))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 131948912312392) (lf 15503581351) (lf 15503581351)) (node (lf 1581241) (lf 6936714436824497684488) (lf 1581241) (lf 1581241)) (node (lf 9372026984762097385646) (lf 129756331606096) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 114910844559501) (lf 85771571429404) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015240155279) (lf 936847138179645452) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 7674584201973245181964) (lf 1712209) (lf 1712209)) (lf 991351)) (node (node (lf 12416393365) (lf 8855220865286147522584) (lf 12416393365) (lf 12416393365)) (node (lf 466995) (lf 882803943590625306) (lf 466995) (lf 466995)) (node (lf 1810525) (lf 8117360104038119899150) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 87421577519247) (lf 7084387486198430908456) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311917) (lf 990895284127760444) (lf 68723839311917) (lf 68723839311917)) (node (lf 9003074083391570215076) (lf 107762474844186) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 10699552943005363372067) (lf 810742495758942252) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 7084401006900703232156) (lf 1071986465699643500) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16107995304) (lf 8781641055673546145818) (lf 16107995304) (lf 16107995304))) (node (node (lf 756688309946753156) (lf 3539325) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879653541) (lf 1112467182413004808) (lf 11879653541) (lf 11879653541)) (node (lf 126458200178822) (lf 8781496930589865377800) (lf 126458200178822) (lf 126458200178822)) (node (lf 1974449) (lf 8707854098070271393852) (lf 1974449) (lf 1974449))) (node (node (lf 29138736029715) (lf 1080958478233501740) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446957) (lf 882783596854009870) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 7674728317161321299980) (lf 1744981) (lf 1744981)) (lf 16846250171)) (node (node (lf 8043618171440365453450) (lf 9297933718055750565916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564823) (lf 1112503468176310308) (lf 1564823) (lf 1564823)) (node (lf 9298154428528259072156) (lf 7674539170375017906196) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3260687))) (node (node (node (lf 1409392645) (lf 3195229) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 8855392013067104190508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 5682236760618164142088) (lf 12953575583) (lf 12953575583)) (node (lf 13429788193594314408036) (lf 8117414159328276348964) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7526974222789667537028) (lf 783709907374686232) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59927477723173) (lf 882780298319126536) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925327) (lf 6936615359831718608908) (lf 1925327) (lf 1925327)) (lf 2007219)) (node (node (lf 6641530511650192507012) (lf 864793392700719162) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855234388183685070992) (lf 792714901700608020) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443416773) (lf 8117234003248553295886) (lf 16443416773) (lf 16443416773)) (lf 16980549869)) (node (node (lf 10537361549) (lf 6641584558137745408030) (lf 10537361549) (lf 10537361549)) (node (lf 12416622761) (lf 13960110160) (lf 12416622761) (lf 12416622761)) (node (lf 15504023779) (lf 129752305074196) (lf 15504023779) (lf 15504023779)) (lf 3195163))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113757855876) (lf 9297996781644673400884) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575613) (lf 8707529810309797806088) (lf 12953575613) (lf 12953575613)) (node (lf 110621361578709332567834702) (lf 129754184122416) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9731956877) (lf 1135001672419401772) (lf 9731956877) (lf 9731956877)) (node (lf 1062946280693858444) (lf 639588120886624268) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 663631) (lf 84671790792716) (lf 663631) (lf 663631)) (lf 8389566565)) (node (node (lf 7895918115861830975622) (lf 131951059927136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 1071955127537877012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 8117306060842591354894) (lf 1794139) (lf 1794139)) (lf 1148555360443678910)) (node (node (lf 121508719730837) (lf 9371720700947792756776) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 990888681219186736) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369789605) (lf 8781641052375011262484) (lf 15369789605) (lf 15369789605)) (lf 3506473))) (node (node (node (lf 40134926082057) (lf 3391859) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 1144046255204073544) (lf 26940786663461) (lf 26940786663461)) (node (lf 811075) (lf 8707601867903835865096) (lf 811075) (lf 811075)) (node (lf 62129856946225) (lf 130857722298476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14027202705) (lf 1144000076923781148) (lf 14027202705) (lf 14027202705)) (node (lf 131404458745999) (lf 1071955127001006092) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271052884099144) (lf 96766418878476) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2023655)) (node (node (lf 12416393353) (lf 6346436651858344083484) (lf 12416393353) (lf 12416393353)) (node (lf 417831) (lf 990876586591281178) (lf 417831) (lf 417831)) (node (lf 51133398294557) (lf 8117414147233648443406) (lf 51133398294557) (lf 51133398294557)) (lf 3514795)) (node (node (lf 12953313437) (lf 9297996775047603634216) (lf 12953313437) (lf 12953313437)) (node (lf 68723570810909) (lf 990899682174271556) (lf 68723570810909) (lf 68723570810909)) (node (lf 1612353544697692198) (lf 130852219371546) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3277117))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 286725) (lf 286725)) (node (lf 12953297049) (lf 1144006672785145896) (lf 12953297049) (lf 12953297049)) (node (lf 139100906021045) (lf 990906275217506384) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911075) (lf 8707655920994969059354) (lf 16040911075) (lf 16040911075))) (node (node (lf 9740205152083657170948) (lf 3424633) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31338833158153) (lf 131949449314400) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940565910645915652) (lf 114358336749576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194349) (lf 8707746005082144538672) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812127763) (lf 1134993977180651550) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 1112473779885522958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823360118928) (lf 129751768203276) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8523849851)) (node (node (lf 32437673631771) (lf 756690504137375772) (lf 32437673631771) (lf 32437673631771)) (node (lf 974871) (lf 1112519960179884058) (lf 974871) (lf 974871)) (node (lf 68725718556701) (lf 8781532962685419290638) (lf 68725718556701) (lf 68725718556701)) (lf 3227913))) (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 7084387488397454164012) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 5682227753418909384712) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16040960235) (lf 114360215797796) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171595) (lf 94567664803884) (lf 1171595) (lf 1171595)) (node (lf 11879653513) (lf 693629112828510216) (lf 11879653513) (lf 11879653513)) (node (lf 745551) (lf 8117504215927661133832) (lf 745551) (lf 745551)) (node (lf 958515) (lf 8707854102468317904964) (lf 958515) (lf 958515))) (node (node (lf 46732801155093) (lf 1026916382216585262) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678124) (lf 990890333842407438) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544200348022960848916) (lf 8707800028486463782924) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 68727329366109)) (node (node (lf 51129237069845) (lf 8855247889082935050268) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515577) (lf 1062939679999754276) (lf 1515577) (lf 1515577)) (node (lf 8523620383) (lf 6493992585651732906004) (lf 8523620383) (lf 8523620383)) (lf 3195157))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 1035922480349102124) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819226783) (lf 7231763262812585050120) (lf 12819226783) (lf 12819226783)) (node (lf 130307900350637) (lf 8781532974780047196196) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 9961448981879698046982) (lf 864783491727163403) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318390243469) (lf 936823497270362120) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432133) (lf 8781289767206029213708) (lf 14027432133) (lf 14027432133)) (lf 2056403)) (node (node (lf 7822230220957885309060) (lf 1080966174814896186) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 434227) (lf 846758101792555028) (lf 434227) (lf 434227)) (node (lf 9003002017000365523092) (lf 6493947546356924235790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980353213)) (node (node (lf 121506572230805) (lf 8855211861385427648542) (lf 121506572230805) (lf 121506572230805)) (node (lf 11585104751533025091634) (lf 14764925020) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1876069) (lf 8707655917696434176020) (lf 1876069) (lf 1876069)) (lf 3391773))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 3154436131) (lf 9298023806540972556346) (lf 3154436131) (lf 3154436131)) (node (lf 12953559225) (lf 6936669400828223897608) (lf 12953559225) (lf 12953559225)) (node (lf 110621361574202983892762670) (lf 129754989428796) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 114908697059465) (lf 774702708455473176) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026184060967) (lf 1112479277309526028) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731087) (lf 8117261023746805940236) (lf 7449731087) (lf 7449731087)) (lf 7852433461)) (node (node (lf 1261038683667218452) (lf 131951059992688) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 103915996881045) (lf 792718200235491354) (lf 103915996881045) (lf 103915996881045)) (node (lf 745499) (lf 107761669537806) (lf 745499) (lf 745499)) (lf 17047716080)) (node (node (lf 2080563215) (lf 6862999535715749363752) (lf 2080563215) (lf 2080563215)) (node (lf 33539064438813) (lf 1062947930162167856) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676901) (lf 7231862351899992031258) (lf 15906676901) (lf 15906676901)) (lf 3309873)))) (node (node (node (node (lf 286727) (lf 3178821) (lf 286727) (lf 286727)) (node (lf 86871888822416) (lf 1144006672785539112) (lf 86871888822416) (lf 86871888822416)) (node (lf 106115557138605) (lf 1062963869255565392) (lf 106115557138605) (lf 106115557138605)) (node (lf 16175128745) (lf 7674728324857902694426) (lf 16175128745) (lf 16175128745))) (node (node (lf 92919001325701) (lf 3539321) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824421) (lf 2023475) (lf 97318121824421) (lf 97318121824421)) (node (lf 125358017388676) (lf 7231916385199915925512) (lf 125358017388676) (lf 125358017388676)) (node (lf 16175194289) (lf 8781587024572645507120) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161191059) (lf 1134999474738790440) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 9529876494) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 8117360102938608271372) (lf 5704933395) (lf 5704933395)) (lf 17114833147)) (node (node (lf 85232590957988797898440714) (lf 6420241642551826022428) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515687) (lf 806241101328810020) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 8707854072781503954958) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 8855301941074556616748) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523358271) (lf 6936606350433440595976) (lf 8523358271) (lf 8523358271)) (node (lf 16846282987) (lf 6936768495413189017636) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206988890263601156) (lf 9664815176) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 33538393350181) (lf 738665113665699848) (lf 33538393350181) (lf 33538393350181)) (node (lf 876635) (lf 8781641045777941495816) (lf 876635) (lf 876635)) (node (lf 1007667) (lf 8781641085360360095824) (lf 1007667) (lf 1007667))) (node (node (lf 83418980840616371454885892) (lf 864790094165835828) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751783081) (lf 693635709898276884) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 8781713105571002810380) (lf 14295916741) (lf 14295916741)) (lf 14020088513050675216444)) (node (node (lf 33537050976269) (lf 7822284264148849655836) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543145) (lf 12616958003) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357932333383710) (lf 8707601874500905631764) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 8855247898978539700270) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356260913) (lf 6051198663690790535176) (lf 35738356260913) (lf 35738356260913)) (node (lf 9298240007368016167084) (lf 8707854084876131860516) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938927759) (lf 1134999473395925003) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577741) (lf 990866692798906376) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738501) (lf 6493920523659648335884) (lf 14832738501) (lf 14832738501)) (lf 1728691)) (node (node (lf 2080563219) (lf 105562780729408) (lf 2080563219) (lf 2080563219)) (node (lf 1482931) (lf 936830094340128788) (lf 1482931) (lf 1482931)) (node (lf 14430134423) (lf 8707556835206096961550) (lf 14430134423) (lf 14430134423)) (lf 139104127525053)) (node (node (lf 12684861589) (lf 1080950779504492574) (lf 12684861589) (lf 12684861589)) (node (lf 855787295844221082) (lf 16577822828) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 64328208785445) (lf 8707709960891962720276) (lf 64328208785445) (lf 64328208785445)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3260783) (lf 11208351879) (lf 11208351879)) (node (lf 15503532199) (lf 1080969471202164800) (lf 15503532199) (lf 15503532199)) (node (lf 1581245) (lf 8781343808202534502408) (lf 1581245) (lf 1581245)) (node (lf 9372026984762366017710) (lf 129755526299716) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731940489) (lf 810733704497758236) (lf 9731940489) (lf 9731940489)) (node (lf 61027123585039) (lf 1112485874379390988) (lf 61027123585039) (lf 61027123585039)) (node (lf 1958095) (lf 6493992581253686394892) (lf 1958095) (lf 1958095)) (lf 16443547861)) (node (node (lf 10268893321) (lf 6641602569237720039448) (lf 10268893321) (lf 10268893321)) (node (lf 9002857885867424759956) (lf 846761396367941658) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 130851414065166) (lf 14698569883) (lf 14698569883)) (lf 17047617728)) (node (node (lf 12819095707) (lf 810740299956912168) (lf 12819095707) (lf 12819095707)) (node (lf 35738221977629) (lf 1112519961656279088) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081079493) (lf 8781388854094412939290) (lf 134706081079493) (lf 134706081079493)) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3293509) (lf 548883) (lf 548883)) (node (lf 105563586494608) (lf 8855220876281263800364) (lf 105563586494608) (lf 105563586494608)) (node (lf 139100905971885) (lf 1112518865097424988) (lf 139100905971885) (lf 139100905971885)) (node (lf 131956832239784) (lf 8707800036183045177370) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 756683911430455428) (lf 3391869) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342766217) (lf 639585917299965960) (lf 11342766217) (lf 11342766217)) (node (lf 14362984582) (lf 8781442887394336833544) (lf 14362984582) (lf 14362984582)) (node (lf 16175177937) (lf 8117450201319434911804) (lf 16175177937) (lf 16175177937))) (node (node (lf 7748434236364146507923) (lf 864785696119324716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 1112485874513608718) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 8117414146134136815628) (lf 14698602707) (lf 14698602707)) (lf 17114816747)) (node (node (lf 6862900449933387776138) (lf 8412490002516081475612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466535) (lf 936838887815667748) (lf 1466535) (lf 1466535)) (node (lf 995415378645057692) (lf 6493947549655459119124) (lf 995415378645057692) (lf 995415378645057692)) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 1080958476085690412) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 8707493781512778776584) (lf 8523341855) (lf 8523341855)) (node (lf 68727060930667) (lf 8707655926492527198244) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95117487743109) (lf 131951059927051) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477755949) (lf 806241099449761800) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925325) (lf 6051171644292049518604) (lf 1925325) (lf 1925325)) (lf 2023669)) (node (node (lf 99516339658901) (lf 1080962876280012852) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 738671710735466516) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804037) (lf 6493920524759159963662) (lf 14832804037) (lf 14832804037)) (lf 139105067180253)) (node (node (lf 10478164998020038606868) (lf 1080949679992864796) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8120639529) (lf 13154803780) (lf 8120639529) (lf 8120639529)) (node (lf 1859683) (lf 107762072190996) (lf 1859683) (lf 1859683)) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 1080959576134516782) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047669808) (lf 7231790284410349322248) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9298240007367613317292) (lf 107763951239216) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7600842271574581174410) (lf 1080958476085461003) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 130304812884109) (lf 1112519958971924488) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738445) (lf 8707529812508821061644) (lf 14832738445) (lf 14832738445)) (lf 8121131109)) (node (node (lf 14429642899) (lf 139647641436232) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 1062930883168067604) (lf 1482805) (lf 1482805)) (node (lf 14363033752) (lf 6936714440123032567822) (lf 14363033752) (lf 14363033752)) (lf 17114816703)) (node (node (lf 14832607389) (lf 7084324435803647606824) (lf 14832607389) (lf 14832607389)) (node (lf 1548349) (lf 882803945067020336) (lf 1548349) (lf 1548349)) (node (lf 13134604257418382180388) (lf 8707800032884510294036) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3408169))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 8053850184) (lf 15503515783) (lf 15503515783)) (node (lf 1581233) (lf 7231862342004387381256) (lf 1581233) (lf 1581233)) (node (lf 9372022478413690945710) (lf 130855843250256) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11879456905) (lf 1080949682140479516) (lf 11879456905) (lf 11879456905)) (node (lf 131404458762415) (lf 1112503466565697548) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 8117306059743079727116) (lf 62128917192777) (lf 62128917192777)) (lf 1040503)) (node (node (lf 1253525) (lf 1143997876692123672) (lf 1253525) (lf 1253525)) (node (lf 516153) (lf 1112496870435356698) (lf 516153) (lf 516153)) (node (lf 53332555817045) (lf 8707655914397899292686) (lf 53332555817045) (lf 53332555817045)) (lf 3227907)) (node (node (lf 855771350710796430) (lf 7822257249148155150376) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311901) (lf 1112510066856788028) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 114359544709146) (lf 1892455) (lf 1892455)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 810742497369554988) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 1071986461673111660) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1925227) (lf 8781713113267584204826) (lf 1925227) (lf 1925227))) (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 12416524453) (lf 666607515064238088) (lf 12416524453) (lf 12416524453)) (node (lf 44535120437257) (lf 7674728314962298044424) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174948529) (lf 8781641074365243818044) (lf 16174948529) (lf 16174948529))) (node (node (lf 46730922074131) (lf 94567664648236) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446953) (lf 882803942785318926) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995625029) (lf 8117450174931155845132) (lf 51132995625029) (lf 51132995625029)) (lf 16846119099)) (node (node (lf 8043618172539877081226) (lf 7084333436405832597532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023615) (lf 990882084149420068) (lf 2023615) (lf 2023615)) (node (lf 1135028616360984732) (lf 8117261028144852451348) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3293455))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 1026915279752134700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 6051171642093026263048) (lf 17114341567) (lf 17114341567)) (node (lf 13429734148749317144620) (lf 8707709969688055742500) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7527046280383705464964) (lf 783712101566103580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 882803942382665736) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695883) (lf 7231763265011608305676) (lf 1695883) (lf 1695883)) (lf 2056439)) (node (node (lf 7822122132367603810436) (lf 954865385248292922) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320592) (lf 806241100255068180) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295802005) (lf 8707529813608332689422) (lf 14295802005) (lf 14295802005)) (lf 16980549853)) (node (node (lf 12684861595) (lf 7822176178857304195102) (lf 12684861595) (lf 12684861595)) (node (lf 12416622745) (lf 13959618640) (lf 12416622745) (lf 12416622745)) (node (lf 15772459235) (lf 130851816718356) (lf 15772459235) (lf 15772459235)) (lf 3244315))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 9298023803242437673012) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 8781316786604770230280) (lf 12953575601) (lf 12953575601)) (node (lf 110621361578709332567834670) (lf 130853695766576) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 97316511015053) (lf 98962489499700) (lf 97316511015053) (lf 97316511015053)) (node (lf 1062952877965025420) (lf 806225706555179020) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 6493947545257412608012) (lf 7449747535) (lf 7449747535)) (lf 8389566549)) (node (node (lf 1253401) (lf 9664659552) (lf 1253401) (lf 1253401)) (node (lf 93091568007182266614972436) (lf 738675004706947098) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 761947) (lf 8707601871202370748430) (lf 761947) (lf 761947)) (lf 17114833137)) (node (node (lf 121508719730829) (lf 6641611585233067819048) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 990890336124108848) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307497681093) (lf 8781713109969049321492) (lf 130307497681093) (lf 130307497681093)) (lf 3522857))) (node (node (node (lf 9740061028098481635332) (lf 3473779) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 139646433427528) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 8781388844198808289288) (lf 1613893) (lf 1613893)) (node (lf 62129856716849) (lf 7231970450385677025328) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7674638247921714299016) (lf 756691608480841758) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 855780697969049742) (lf 666610813599121422) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513271053890756686) (lf 103363488743436) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023639)) (node (node (lf 1253513) (lf 6420223628153316507676) (lf 1253513) (lf 1253513)) (node (lf 417815) (lf 990890334647713818) (lf 417815) (lf 417815)) (node (lf 68725718605853) (lf 8707709957593427836942) (lf 68725718605853) (lf 68725718605853)) (lf 3547567)) (node (node (lf 10671562897) (lf 9371783751342576058408) (lf 10671562897) (lf 10671562897)) (node (lf 68723570745373) (lf 1071964475467087940) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911075) (lf 6936768489915630878746) (lf 16040911075) (lf 16040911075)) (lf 3309885))))))
set_option maxRecDepth 524288 in
private def p30936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d0c059502181ee407e035901d82e6012c04a501b874a05d41b2813ca03320443c2501789de13127fcc56b1ff13eb62678faca02b12cc25d8596a0271c8c2cc501185e20e92439c84b10e5403e2ed85e90da1403607b809ca017010415f85cd0ef101a605087850f320204064815f03c6083a033c06700d14006077900080d301a41d24fa3814a03c426b8fa2a013188433150079f2e02041da8ecca00b1c8c2e386449df7133c05280f11df5400e779863ea003029426b81d5009202f23c4c8010f1102760bf82a70137026c00e809c9fff133c29b8ffd80b61232284c4c90a110bee395858c84bb0a7c1d2425584ba008c12a40d5814e01bc17d80d49ff71ba43a84ff98ad21b427fbc2a907491ef644987bc9feb00bc0a14ee58ab6187477286129fe70134150825c9fe3133c0278f469fdf131c2464fed857233fa7f5c7850f1b224c3c64bf797ea2fdc1d24fe98572399a7f3c2b91f653f9628e855a9fc7016c2474ebb86a23aea41fc83f10e220527f0c72b0c813b9e77383289fbf0194025809285fb1d6417e867287a70d4422183d29fbb0d441e94fdb8bda09627ecc5110da121f643e86b49faf01440e1810d02893f562c58fd3907a20ba431c863112620ba3d3c51d0b39021e44987a6810b021c000808491131a6c2638502903b222440e4fd1825e1ea644087a89f9f221c42747bb8f76224440743d186a20f427e6c69b0a053ec626b80a503aa3e9406e8fb09f9713147e4c62f0c5a1b427e3cf810ee13f16027848e9f871a2c48e4fc1899214127dfc15f027d3ef635d86c50ea13eee38a83d09f7327f41ec89f086af0d5c1214fb79f0208527dac44d064d3ece16f891c9f63030402982da9f5f14742c747fd90e21ff23cac8010f293eb629b8596907b224c41e4fab89a601542f6848e9f5302a40868f089f4f029c03280e301a53e9626b80a701ba3e8e0ea80bc9f4300d40574f9f8fce20d27cec4a91f193e6e25b84b30c061a3c3384f9983ae085a7cbc03501051f0643887c09f2b013c04c47418e6a1d043684f9380d612627c8c6030cd93e3e15c8f8d9ef602ba7c5c1770a7e04fa7c2c72b1f093e260bb853f021a016409f4f878d161dc27c2c2c1036a190475f80b09f07219c4204f8188c611d41d24f7f89723df61aa835300613dee75f86409ef30a1411c4f7784f60ca23f3c84b0fcd3cfe0208f3e9eeb3dcc14b83a49ee70aa40bc80989ee30164267854509193dbe0f881f307493db601e80b31d7e18fa433c84b10cd3dae26980c29ed3016c2484f67809e12427b2c34f026e0efc1b743cf86a20f3a7b1c17704213d8604087978f2e22443c14f5f82ee085a7aec391071a07da415c82b09613d6e408882e9eb301047abc0af09f63d563ca8801106d0f3e22183ce8f0f22043c34f538f323d46449886287930d240c383c89e9f0d241e44f4d8ace07940c64f4b9e7a02ba7a4c7991023224c4084f478a6e12327a2c68d0a053d0e0c68f419d861e2a79fc0ad09063cf63ca880110311fae44487ea8feb227c3fa47058dea1c12015c02b003e05dc09f4f3b8bb21b426cccd9906b921ee43d835c9e7305fc04a4f37868e3c8636d8f209e6b05fc1084f338a5a1b42790c6f5075a3c82798c17702793cbe22486709d9b0a241c48ecd0fa93cb6376837099cf06cc673435d868e0d7241cc89910711ede1a7841107761bb41b7477d8dea1edc3be888d0e051f6e43c87da9e57201c443c889110d3ca60b48f279e2a22321b9c34f06e53c963ed887911153c8e1a783bb06dd3c86381835b1b331fa4442480b9b3206ac6e6477f8efe202a3d9c7b302d13c7e08c816690bf21e442f487b9e3e059a3c0c78110f61ad278fc7b10fd322643f447ef8f021fbc1c447d9900e22243ec485b913e216a3d7c16707123b343d747b38f662224403487790f221da78ec3b5051a05a43ed88790f693c6e38786d09e331bc41b84f1782fe026278ac77d0f6d3af61a88ebc9e270d4437d871b0da10db61a7836c86e30d3c1b84f1182f60262787ce211cba0afc67e4f0d858239521e3c349078d3af638d8ebc860b08cc144430386060e6c1824f0b82ee074410b4279843e09e23d5c8710f553c262b681989e0f07bc0f5819d06a20f4435f83a486d70d3c1b54f05930a27a41f189f49e070d441e74f018dd61d4277fc42b08ae3bf61c48ecd10053bee0ea805501793be60e680a500a202f277bc7590edd11ce239846107493bd605282d509b2014c05f4ef390ca204e44088129d73015475c4ef1814a015426980be9ddf0b1c05f4eed814e0352775c03f056202bc774c3251dcf1e3444987e49dcb0f0c1374779815e1e3c3bc881309093b8e09384049dc3163476fc7911dbb21c441f4edb88f2173402384849db305cc09e4ed7902e1f4642587d09dab148c2c74ed385d6032a429c03f10a602be04f80ae819702840654ed1854e025a767c67d0c7d3b3644f87ee9d970b9433c833c85370a6c04b4ec98c061262763c78b1d8b22443cb416f82de0e92761c8910f753b063de88930f313afe433884b0f25214e11e87cf8f1e143644087ce8a17142c259850c87070de41c1845290a3214c428426f8dfa09bc1d24ebd888a0f5275dc4450e360f4a75cc4d3091d3ade2168456846f0ea41a3823707da0d6a75ac2a5052a0e92380c6f50e01291e37a86f9148d) (ReplayFast.packedGroup 6 0xdb27e5c4ef1f95449e17580cca1e706748798198a24b0a8412c512380d62002769c4e71da544861d68702a23f166c2cb86eb0e221b4288ec44303394276022909ca2370b3c05f51198bbe17bc36844b19dba12c288bc66110e61e7a88ac05509a63d1a2e0c2710b820892149c5cd1d9d05e603280e520220a4c0bc8fde9d9f18847674ff7852e3fda829cec320a5444e27187a4a023034c8088eeca2230efc1b747ad8f5a210a887c44107a114d629a90d8a023111c808510d86262762885c1c7021a0672884c4c5033a1c741e851078f0a1e348175105891a123c2ed9080a20717b47b4510184f6187287fc567031943f602c84d120ed3c460258f109ee7071c7b950fb80ea0e9287cc10d009614ec0bd813ea1ef032476380aca1eb16740ce90f388862032878c0610101436e86d80aca1df180c30b50ed89b20b5402980c2a1d7189c80b50e989b203c416780c0a1cf3cf481d47bf8f521efa872c2b1015d08be117812ea1c7079443e509f89a2427a838c04d20e1438627281e501990916054810d027a091401850df827a1bcc09f50dd815e436e79e8484a1b318ac86bc6290da1435609e813f21a71bcc1b650d1820a068c42b50cf8e86194a866c7230b110d5e28e848106ae0502865c795105543267fc86d10c561312863c4e51f75051e2688146a04f189c2778685204d4316843879700fd429e27290a6a187088430085c4a18300bc12b41478be63f8a0a0c1470042050285fc2b1050a42f67d08feb1f2d42ee0c08216a15f13542f885e1215d42e60f680d89fdb15bc36840d581d23fb417c80d503e607c47b78eb508e20d0285bc1ed208d42d6164829d2167015c12b802f027d42c626a85e30bb242be7fc859b0b2e1cdc79950ad88822032833c1a320cd422631382c9211142ae7f58fa0a15306c429188809f1701647c550a783ca0322826c2b11f423b1c82650a58f1a02ca837c04f20dd3ce607180651e71024e1498092a1471cf436850a18e86193284fc5e51f8942762918482a137179475c509981e20b3c77850978ee21dbc387875ca12b3bb40fd80d8a127111438d875c9e77178c79d50918ba2211435a485f896612f4328438990be0e22847c0d300da0e92846c53f0925422e31390898d121942843c4e72099421631386850ca1420e2b3882b0f86063283ad0750c5618a4840c52f0a7a1b420bec561031d05be0be816ea0ff206483ec795015941ee1198484a0f31a542f38650a0ef14fc246507589a21a542f28650a0bf417c835507380a60b1c05d50718542024a828c04520a1145628a8116a0df01ac04a506d82ee156a835c105034e06320acc15502b200c2834cec50191419e082818ca0cb05fc10750638dde151a830c6ef0be918e631c858ea0bf1eec81d505d8c06125282dc5c7091d41660358030a0af154424b5019a032121282ac17f0135414e41d858aa0a318fc779903aa09f134c02a80bca09b0184769504b835602c2824c2e1068517fe11085fea08f06ec81850458abe3eba821c55f1055410610f8030a07f06c401e80b2a07b06ec7b94efd9dfa114a81dc523090d40e60b1807ea037015c80d50379d8615840c680170f4940d62b08105031d40ce3a9865ca06304340cc502f806a02b2816c4cf00b21514249502b9d6a0d02814c4ef204f180c33850258ace21f2811c0610191402e15c8fa082db05b40ba83a4a00f13bc24b45ff8bba17fc2e24fed81d20be427980d6845f08bc3b94fbb80c2032a7bac4f100e203627b9c10d027d3db6057800101953d3615080989e871c6c22283d09e7f079442b800d01913c1e31082eb0cc50a8e038880085270a4c15183a49ddf13c403880d2913f01843c58ec5019522662678fc4912f00d4803489380963dd2448c0a91e0d220604f8f3e90ff027c7b6477980821de243ec03d1e8521e615b8fec90d711e480542fd89e60bf242cc04b1ee5215e0518f4c9097029477745fd8df217f22fcc6f90bf117ee37c85fa890711e4241448788f2121a242c47909091c0e37a87028317028c0c5418f8146063a0c6c0a30319033605080cc86b70d1c1ad435f868e0d7a063c0a1018d032605080c8815b027c05640b1813e02c2059c09f016520361a88fba900313bc76447fb901a1fea3efc80d0fbd1ee640687b88ef720043bd47d390021f4a3e1c8010f851eb640087ac8f4320043d047f191261fc200dc89300351f3644987cc908b21e442c481f90f2207a414c89910f91dd644c8774904f226444b48259132215a3fbc8990fed1f8644c87e08f8f22643e3421d913e0872084c89f02111ffe42587fe8eef22043bb47a591221e923b9c8910ee5208e448886a9043224442246b590fe1ad2258c82709611fce41284b08fe3208c25847c9905212c23d2c82109610e263f983888f471fc41c4421d8f920872084c7a302111dd63d2810880371dd400d477b8ef6006a3bbc77700351dce3b9801a9ed706f405e84b503313c260528f6a90e302a4784419b8152066a0cbc0a9032d0676054819c833f02a40cf40d1814e034206cc0a701b10f561a883d48ebb1bec3ae419981520662060c0a50181030e05280c28177029405d411786aa045a1b7c34f06dd08de3728236844b0d4c11240d7814e035a069c0a701a502fe05280be817b029405e40d589e60352424c87110913d0e04f81a3020a)) (q (ReplayFast.packedGroup 6 0x49c68d691a8a4df13c441a882d10e620842d785ab03c6152406c849d05ca17dc332526d8b66137427f516f896a45ba7bdc72b0c423dea935c26524d316e42fe526789e601c43038498a4cb137c33d84fea4c71a4c26585068be3132c3a781d70caa166c2f885e11ff149862638fe2a4bf137c27e50918c421894848525d8bce136416a90848183136416b80c0a4b700ec24f8482a4b30104241522d8a6e48b292bc061202608cc7cb52558992140a929cf6f04294946391863ca38b0ae4057507d8bce193a352c58d20fa210a295c0fd0a15149e3a2864e86f34714058416b8a561a94293416582d60de40b250fb80e643ea927c4d3091945ae0e4916aa49b3cfc3c5524b8cf24812924c359055e2642923c49f00c213843c5878f1d8a1e1c06580c9010648540a5843504c61ebe1da87aea48b06a479f449380aa124a8afc06109c2457c0404ff580ae3fd412d524385123c9438152418cf213fa8cbc35f0fd222148cb523f855a450a91ec83309f5417603084e120461e5c90a49b180e213c424b49af89de41724d6c9ad135e12044d8523b809202f291cc49f09f548de26f867f09f924be1ed892ea46b138427d523383ca408a918c1af015948be15d80b2a45b133c245522b89ae0754060522983ba0502913c6d90e05489648d84f71231488e1f983f907ce29624c9c99307ba0f8c50d521b8582486a8abc06122ae020a8feccdd058237ea515c105007a47f40c74a25869e28ac9118a2507d62642513c6030ce20bfc50cc0710931264e4c98a1907de289a911ca2b07ca0f8c4ce4a2b86a20d3c5158a1907fa264a904c2b51e1a3972903c351069e48228fcd20723f148867408d10a43f1cfc3b8521d83ae108a90dc2bb1c5528c690d8a31144a0f64515521ba436289c1f28a1aa4370f7c1f88a18a4330adc1598e229e430d1c1f18f20a3f704ec8fd521783a2151402c8144a42b127c01d8080a4270104057521189c2032a907c4e11ec301847b080caa41b1a2c30e520b83ae1d1c2cc520983ae11bc3a38420a40f0ae47404f3f9d863b142728f3ea40b1e3441784fca4071a1c8c24ed7890a3b5c12152018bb23fe286dc04121b547fe0268258a3fb1f043c880b2a3f71bcc1b84e2f85820afc7174e81a3f63a0415d8e36a3f70ad41588e3ea3f347a468c91f7855e33e28fac73f0dde1662063c061018d1f66215831304c61f6205bc0b705c6013407f51f38626098c77f51f189c203328f7c4e109f947b67ad84fca3d713f402291a6a3d30ae415982b719e1479e36d9120a3cb1fd444a51e380823d2c24151e18dfa1bec33651df807247760308082a3b706a405851d980e612628ebc05702791de623c8778a3ab43848e9cec110ad3d162758f44a3a3188426f87a4a39f1a0427f4637918618dc3d2506980c241a43c551cd857219f432051cb839e11bc10851c9809203bc04a51c7836246a48e2cedf0b15470e4178811213947062af84dd0fe1167e23b817f0b3d46fe3c78813090614742cc51bd89c2408a2cfc0f7042d16662cc84b50b3d46ee223830087a71c541e951b989da14128dbc1df059603027bdcf7b016521c60e08870a06b40d409783e50b1d46d6395858ea0d7158483551b3893e427241fc83f0b1d46c62378216a35f1f0c421417582ea11c410b41f5907e162a0bcc1f502f146b67aa84fea02700d40308fbb01923e5c040843502960c341318896812703dc0494f9d808202bc3c6882f0f1e204c25a848309fa14748098f9ca357101c0a051a9807a06c405651a79eb6120a8d2c1ab2347010405651a188f2010429181b1015a1e2c3c787910f4a204c76e8639090d1f661d787d8a33f13cc77646578dae1c02327c64f096e195a3ecc28d0fb2115a8cec14b02d11c4e38887130989466e26b81d50b2d466623c849f0ef1465e36d8702a32b1c347a7519380e213c4776477d8db21df40b351918dd63c042688546885f10bc229518f885a114a20cc4191ec946363768f6487a7064c1e9518b885a46261d987031e56114a254c4a9106213f28c3c4e109fa452406551858c4e194a89dc6930996140a3f0c0a103ca159c89d80c88faf03c406042c385120b0c3f087d68e6f3fe439b8594a30700fc8c0c2bf015d45fe34484f30ce145f62d9855f0b5513e62d984f8a2f7112c3ae51798e4616528bbc0531f4945d62cb859f0aba1c8c8b9c7a510c21902425c0531095447688e9030a2e30a248b3d1670ba1035634780d4a2d31a548b4516f898219428b6c1c122d715b42cb516988ee1d0c3b85167904a1f5a8b2c4c10b2d458e02881db01854366296853921b145860e19030a2bf1e8c27d515d83aa43a28adc18102e20e928acc7230b35455e8348782a16b179c85a50d78cae194438890d6a2ab0a741648342a2a71ddc3c751518e86166c260864ca29f11dc10b514d88ee0d0a8a5d069105945263d08836a28f03c477c51458fa621a23d1c789106d1dd600d87750f45450e7aa80aea10704148415141807a02ba89fc325019a1f8e76287e2a27b009c04c513b8f4220aa7a4cf490909093e378824ea273121440b88190fa21e2411e800f010544de2e387230ca93f7638a8fdca26b0acc310912f052544ce13d833ca26301442699076a25f219c3e4512d808e1734243512b8a9a125a7dfc03b0906020428e8fbea25309ec04d424f849e) (ReplayFast.packedGroup 6 0x49348d1437f9672403403b837f16c606fc25384d52681129e07d8bc286ff18cc07d804106fe0dd41a686af0d4e0d241a39343094e2fcc7e88bdc894f135425393458ada07042cd534380820dfc1ba834d0d5e1a9c1a4834716ce2dbc7e8d231035e0ad43c9878f0ffe1ea4201812902d21cb441387b0894f01041a483470e463f445b38b6f246206bc15a84a69fa313542b681c10b2e14747e881af175d4d062b6874f0b353f46020834d068e3f448d1533b8d2649562749254a67319f433050e5a1ca0ac4996c7930fa24cb299ac77321bf018455845ad8542026a122c55f0b5908fe310863b0cc103ee07d9339048a08fc99d47f381420d341a59334847f08fc5e884e7008211e4050834d0696017c3bb91530f3606840648ed303c64d0a07dc24526724cac11f8bd109ce02842af80fb16ae03e434b850a81f7010423c834d069618843f9882b0eee1e5402f80af238a0afc07d4245848a2d7e9958b389127196c0654245848a4ce40be8b79068a0572122d33902fa08fc5e8806b1e2209ec0bd804b012a0d1407b815d16ce0a84175867f1dd62d7a0aec06b1e2205ec025810d0376437c122813d10b20db499188930a9a07ac0ae489380d62164449826f0dfe126a99cd34115624ce45dd5341847e2f44273804108f202841a6834b156201843bb932b22a61e6c0d081b5210e03240f1934126874cfc5d55341967a2d0c07e846b04254cfe0bb80fd041d4cd63bb879b1da54cbe02b932e81f72cf407d8b32a6671474999423fa66a0284400933f265613ac0208479069a0d141a58027003a017c3b991530f96068411f90fb0d1a180c79784b70a0508fe1a583470d1a180c309861b0b8e09ec1e1829f077a08fc09e8b32a67f1bfc4d740fb809a03ea99ec1bb03de4bb421c8210a67703e480e5335a2464cd299cc4e1008211e4050834d069601843b99153101e20b492d858324714cd65dd8041266a4cde02f8800a66b138423c80a1069a0d2c3b9882d156216cc91c417d835646947a0817ca667012c0b9903c82fb0d341a4817ca2a70d341a5804122a6468a797cf2f0cd94cc60f7845f0425024e086819d2062110c02581730222024a995c041069a0d1c8d48523265549d602b9274a1cf010487391a8a65f0d9c820816d23ad4cb61a58347007e0902995c1b11fa33f443c7532988f2220241bc4e108f202841a6834b00c2127c01d84fd0ef620da784c0551e113ea60e38fa8a64f134c7e24f7986960d1c7bc532586920d1c0da872b080546e626491b885270acc1495323837e0f2c0f78196a643157c8e3429b90861e548d440fb81f60a6a98fc2eb1dd54c7679e903ea63705bc04c4ed1809e3b4298cc027027d4c5e17591d4a62b0b6c7785313833212ec069531185ca3eea987c80f10323b143c49012a61b3b1c919406980c201a2099c1330061458626e85b309f543d640683d10c56194a0edc4d703b604342b690f522c14c2e0e1810d1f7d4c2606f919e8d6b1ad442285d4a60f137c33d84fca2670b9489953058bda4982846c05921194c0e2b681c11f594c062f2922ca5fb134497e52ff8abe163a97ec5e5091d48f62c584dd1dba48f297dc51d25f313442f2848aa5ef013c2464f47899e3d1a97ac80f1032204c76287891062032c041831509f945ae26b916aa5e742740b352f189ca0322889c051018519d62af91128817102c856466f8cea12f433752ef89b2030a976c10d032d410603a9040a5d703c477a4c99836206bc64c52e98e161cba973c1a3034e34aa09dc6f3027644428c6c13723194b9636b92e3876e1c0a970c3b9244d4b7e40388870e094b7638683c6a5b70ecc38252d9887a4b5e0ad81f68f67052c1d887b3231d448636d9120a5ab365c0d58ccea5a70f54220833aa5a31b5438152cf8dc20d72966c3bb25971bb41b652c9857e389a890cf2b224141a6834902ea58f1cbc41388848cc7139c33152c5a29243828c0c04123023cf489647cf8f9e09028c4c6d523114b0e3a0876aa58316742e3851d090d4afe3a3859aa20f00d4030910701054af61de86f1049a0dc2852c5c721b505363cc80352149041e0a681068ffb02cc253c4030ffa1e42083c14b020e129c06452bb8f0e01fa8c6c0a9014a46340f052b98e9e194a8c6c137098612e41df81d706de46343798594a56f204c3f94f6b83da06f47b580bd004e12cc06952b58f422132959c325075e0c9a74cce99056a3482958c1df25394abe15a81b501614ab601f90e484f30a443028278a5571d3436852a9850a0ac419452a7850a0c92083c10702960632952c07100614a8e07591b8a543421c17587e2a467139491947e38fc60c9294ec05325394a7e26680f31df14a7616880c2a5370f0c155529989e201c4777849703c615242d65297877e0daa937c071106a49bc43984af0cb9198e33180caa52b0be406f91929fa73f4c2c647af9f76098c03080c9006a02040a584350f5d4a4e030803509fa20bc41688310f1a3b143c3902f019202040d0929183c6057c108519f85f2467a331c79f10e6198a947c4e701954a362748504a517057c042528983c64a1e0af8214a50b0d6449d528389c2018427e87a301054a06175927f9dd202c293ec7990f1a46a27ccc46b1f3149ee0e982cb0175044608881eb033149e61de836aa4ef074c05d527586ce094a939cedf0161))) (q (q (ReplayFast.packedGroup 6 0x13543a7874b0fbd28ae37e849c8fbf0b3495c46af89aa4322279c4d50c9a13042ca437f89660dfa200c4dd06eb159c3d2434d86ce3fd412a834b82be09ec04243478d2a41f20e5c29906e9063e1aa83510339044e406819c81f703ec587818f09da044c0758a8c831f072c5dd81130e8601741568041015e0d343c58ec3022613541a48347268a2d8c2b3818e868f010423c809f06960d3402e82ad015e1e2c3b9805f022613540d08baf035e06a45478b2f237e100c24f8aa68397044c57f874f00ba0b4c26a82ad008211e404f834b069a02bc3c5877300be1e4c3e88349168605f40718b630ace28ac80e8b3882fb15b40e5859a8227044c276805d055a0d341a5804108f2027c057878b0ee6017c0758a8a82272c6402e82ad06920d1c02080af0f261ffc35781131806398c0be932b036a2de45a5840102ee07b40dd844d0421044e02e82ad17861f7c02080af0f1a20bc0898b031561044e0f68fa7097613cc85b81130cfe49b2357c05d055a2c6416987df008202bc3c987d10d5e038c5a1cb891ef22ac258ccbab00ba0ab407487df0d5f010423c809f06960d34057878b0ee6017c0f680d3097642dc3574b03893e458257fc05d059a2eaa548c51d06f12a3e2b6859a80bb03ec02e8b0e951b1a5c2844a8b81a607b43ef49438de205dc88847fd8ae23fb239cc0650807038c80e405d8806171c39c805c8fbf2d8c0be8bc28e9713042cd405d80ba2eaa39cd0e50bce2e22201c691080514067ad85008d5f2d7c5e146a782ee475a32ac4b50982195229ac82f24d9100e02e916f0c9e1c8c293934b080605f499586a70a6a2d0c85b8b6e8a6b0d241a380410a691a9e5b390b7167914d615a81b50ff9100e1a4834700822fcc5ee82b5015e1e4c3ff8403035e06a45a890b716f911b60f790412035119629a859c80bb01749114411a35a02b21bec54b0da108368ad820c80bb1a5402e437586c209521a2c6f106d9062e7b7908e82b720c48b0411398324cac5ad40938dfe056c1d2406d8dfa185202ec05d01d20c2c1ba837d0d4e1acc1a4863300da01740748349175e4d3448a809308ee0cfa049c2f5101a2e2432785c721f101b611385e7053a193c19e82f5101a2454486894322ce0c1202ec0e900ba078c23284d50e9e4ae4260818b0b35017607482a701d20d14049847f01560bc417a8a8f08d60d0c20880a71d6a01b406984b3097a194c328874b0e7217643688225022600c402e81cf02da0832232c2a7068a0bd423581f103da0d0c75a8a8d02fa2a42208c5e722aa0a74327841104a90a9e236833e83170d341a480410342072c056878b1d86062c5b1428d8c4e180c8bf41798ee61e0a072c4650685024e34a80fb01ca493c07d80e515161abc58c834d068a0d2c0208479013e0aec87c91f3015e171c0d081a9035e1e2c8b78b0315fe1dcc02f809281cb1a54357817901ca135403b830b06ea0df41a48347268e0a9c83c833d068618ac17a83d1121a24b414687a70fbe25244a5888f25a11abe34a80fb0d5e2c3a927d34716111abe07282a70d5d05e634a922317864b349278179097a41e632980e506920d1c1539079067a0d0c17a87a7101a24b2966c69526814ac6242927b9eb64582927c4b3178605e4911c0fb161d47ce02080ad0f261ffc1a48347057643e420191918b8e1c8c3274179a65605f4072806501a63bb4223834516c62a3c0bc8b389ef70b047bd43af875e47ca3f0c4e50fc1417e022905ea06f028c81b4f6d89c23db24c9d2231325438e2b390e29457068c515515189aa45423bec3b90ef9462e36a918a8b2316448c84f078cfa3c1a7c2c09f1f093de601c8f78a4630b049925209808a48c28fdc6d70e05476e16091daa36f0f5c9044e2f857238ba786c2b91e19455634a9154a2ff0be48bf5079859241e2854c479215104261a68108843b0d2c10e503b808a40ea7b5c0dd1ed54656078927aa2c7135c8db50df8866465283bc05920ed400e8018484a10b135c8b147f389ae4ac23d3c4112599199e02a924e8927134c24945ff877e47ea20cc6ed0831129e31685fe86ff12f432940fb808211e4050834d0696199c99a87f30cce0dfc050869501f6171c25384d50e9e194c26090df0f4d03ee34a837f01f6193c3a78bc28ccf0dfc020847901420d2c1a3934f094e13543a79351210a0ab416980af0f261e2c3e888731d8a448c5e884e717562e2417580cd0d2208e4326827b0c3e185c3d285f70b52199a842d34f0fe74d441bf84a70e9e135402084790c9e421432a867917a212f430f84c109ce1fcc02f84990bee2eac175866110da1e348d181a10b351fce3f98baaa6a3171c2f38b8921ca2eaa9a7c37f0d2a0b349a0c2a726811e9e0208479069a0d2c3b99153101e06843d38486a1cb01048725349a69213f295cc4d525714d0607b86af88d60d0a1bfcbaf008211e4050834d06961abc15a80af0f161dcc1bf90de8d5f4d045d5437f8d5e2d8c1a2815d06fd405e2b69016a69b0aec5c453499eb612129a0c04108f202841a6834b26824d2499ac2ad26694d269a08baf094e1a549a48b890bce4d2e3a1864ea693010423c80a1069a0d2c15d9335815e4cd43c55341a6824d1e15386952687179c30e5341854e2e2434a8baf21f24cb62e3861ca1f3010415d932d015d3f460e390f88d5f1abc0d48bae8d5f) (ReplayFast.packedGroup 6 0x17dc24b854908f23dd48c981e303da07fc2d885a123a231fc7f2912ca64b13c403884990bee181424b854d0a9213fc992934185ca2464646532590423b0c597809f1eea464c0f181f303da07fc10185b10b42474456a8c6f1ede097483383c506ca317a2d8c5b1095e159c32e8c6ea517271492cc49f19153ba61b083c4938b0104032907101c605fc04d827b09e22cbc24b8eef232615340f982e51dd6271415c8ba59dd247124e2cba51fed246626f935482f705ec1a6c53b0ab508fe1a68e5d047e19ec1518e5e8697156c1a5861c847f0d34151823f09be397a11fc1f1069a39741519369008213f44178835102221cc92c84850a3a01c472f89710bee08fc17289c4869b07c41a6868100824d8a290c1d70b310d360f88919069a4d0433f82a30a42394c99292ad05621e3c8f187870a3a4a2c2ad534183e20d349ae93688a4332c463e8521246d30760e08c6c8a433d54956434d923207c403884f1165e0a8c1a686790cfe30744b88605092e15347c087710ede1c3c3ae917b08923dd21a6c2a3191601049b4936b015a4d04417881124b2010424286e30b8e14744188787106a21cc15a82ad00e2089c73e8bc9179a399c9b384df12e20d3418685f71b7a19842908622a6d70a8c3c6882f246e39f29b3c2b5055a39f47339367246d4da6020901ea6cf0104417883110221e1c92c8485010a14742e38125069a36f2894c3bb0749407e9b080ae923307c403280e302fe246489484f1165e407c24b8eef20e2026c2a681e303e607b45b4cff7171e0afc5b49025167d44a672e891982fe038c03281f10082246434082b9238a1e4c3c687e7105e13f426d8eed05ca44a4192491983e2038c055907126ba0b7448c53658d024d8e8e293618f1a20bc9a0535f8a92154a9aec2b11c55417e2e6856120bd07c61518ae703e129c60298a70a123464c13a8bf286c70d8c0a04f6ba1223daa9adc4e306e94d660bb8369839a04f20a1c54106d2050a0f8c1f11a051856334866b0c294d5631086609f073e0c32251358cf644d299ac51d24b54c4e0e680baa4ef078c777522b85b648aa927c5492669424600e802101ba07b40de931295ff074c78041f183e20a8c573c0dd15c301c4927919294e30b4493b4501856e1cac32241f194e214020b7c06501c613c424c8eef0c0a07cc0f88ff702de026a538c49f054630ac2788071093218140718bf29473038c0bf809b22460a5c5f945018a0233f251ac1d1027d28ce0bb81cf06ce050250ec72b035a1632280c5011a0e01c426e868109fa20d443982a3143a0b9468486210cc217dc4b84a1d8d0213f4417881124b614744e2d1931eea07fc2ad497189e21262311c623212113e626e84f88a03140461546c385ba109a360c7470ee11406071806512e2407457f868120e2140436089c48a032b942808af88d8311fc35b86c10d862bec5708ae70a8e17d429185cd14e12716838817f15fe1a0407189c505c647a404d8a370c2228d42e68cf70b6628ca4e2c17f01c6026c15482971ede11bc10a45019db616cc280497182fe2bfc34080e300ca41c49aa82e323d2407450e809b146e25c41d582a9052e18442ac8a39146a1bfc36b87030b9a22345728f151ede46744e24d19852e024c2ac4aff95fe038c0328d19203a335a68ccd2b0abe16cc0718523213a205476e858b03424b9c67481ed20c92bfe83880e302fe4d541718d1903a22bfc785853b07824d5e2cc92cb0281346667c8d19055e335c1ac8a1d81362874154836aa6ab05fc07181d7236141c6071806502fe41c29a9c6210ce94d463918598a69f00bc8eb507d86ce07640298141028a057c017808504f641f29a6c2b70e56439288fc53b223d4d1e8f68edaa683137427e533583c60912995c68b0c294c9614282a31ca547ce05191f2a63b3cdc52452d18c42190208fc11f0ee512a634084a8a59b17dc50cc4f11431493e2788bf304ea126291dc0a30801215642a85d08ed31d443b452298c4239da911c7530ced3d360268f4ca3e715848e851bb902e45fe4338644a107028c84151358b9a44d220ac34f06a6096206dc6211cbd02fe06d80be83bf09241de841506d502fe02484d7247602fc0ef82daa2e713f47cfcf9f0649459e0ec80ba838b07140ce51438c420dd2801c151074912a676d80470b9a0acc40984a9200544d63109002a23f0d9c9145111a2163dd421e844b0ed5442e224843b0ed52cbe2788b2e9fc30adc7f050f98902163a872c6210cfa45ca0edc53b03b5432623c9134a183057c2ad508fa3a220b283ec2d124e90976148825ca0f3219c32140138a1a004c11e5017854639da7fac10d038604fa7f6c10d038a475a7efc56d03350dd605183749eb71734159863e9833447c2624bf39dde46ec8c94bdd8e7e1b425e1c4d7202d2ebe5be85970e9a3fe25d5cb7d0e7e3fe25bec59b0b3214e47fc4b798ada442a06bc2f501ae10f419f4b6f804243025b1c34f06a6096a5afc29906ca09525adc2bb1c4d2d462b081ab0b19264e0d08993168a068c5b84b4388d6109a329c4b50982194a037c06f20212ce607480711dde07c48084b2f8dfa1bfc038849c963307b40cd41f58a4607d484e4b0f81d20bd40f980d08f7742743dd906a960711c4152834295ff05cc7ef4ab1859a2a9e3a7864e951f4c7484e4a8d80822a2e8a184fc8e97)) (q (ReplayFast.packedGroup 6 0x126a3a6c73b0e9a3fe4368852d0a96405428d8027092d4e2e28e87230a41020604080aca71313242cd53878df619ba2c4c55f0b11423e8479306a70b101c0ce5383902220b441884851d8a1e1c92b53818f0a1e64809537f869e0d4420e537d895e16229abc17703a214ec9ab501b821a406a089c02102254dee0868854a6f30b84581537191223ea29b3c50903a240529a7c1af0165469e7d08feb21e111b62b6811103a2015c054856d208e043423650dd8a3a40f263fc5c721b9225e37d876e8eb31384545408189ce01843c5878f1d8a1e1c06480cb112e02020a8c151042d0df6030808304f60cec17284e5019505460a8821285e74034179837d0d3a14ac643471b8d3a13bc301934f23b24d9c75a437d86fa0bcc34e84770e36469c3ac937109c2010405787930f161e3c433882110261dbc3b887530e464dd463f85cd225a1914321851d09ee12bc2a993778a9216aa9bac6210cf619029b9c6210cf618fa9b8c2bf18e11d6634e8477269e0a94319847f1f0e1dbc37d87590c06200430990fb0dd21b342fa471b86fa0bcc38d521f85ca0cea38dc86b18e10df680682f30e361a742958c870d3a11dc90f829d26da0df4156833b26df1dbc3b893638e1e11243ae437d853a1a7402080af0f261e3c43388130ede1dc430e86fb0e1e1c8c2e385dd0c8a121c33d851d15aa0df42a9534f8d3a4daa93ac54b0aa51c6e806871aa4531c8c3b8471b85e618cc55a8ab30e35469e1798c40a09319ec7bdc51d1e93469c27e4b9983c6084a1a0c1b51ef50bce9a0834105e6127c7a4904925924124030869d08ee18cc020847f1f421e3c3c3881317321dbc3b8870f241a09ec03f815f0ab615643758f010a22151c0e79362a41b4cac374861c9733127c34e84770c6611fc7c3876f0df61d64906827b00fe057c2ad85590a3a44b45cc854d1d69483699586e92419412624f8633177a2f0438d4f4985e6127c9a08d688e371a7423b87710ede1c3c14e861d0c3616f42f586050da21d442a582c50ab20cec224915a85e74d0434e847705e63d2443593710e353d261798f49057e354a7a4c2f306824d04020886b015e35746ad857d8f1a20bc8b042f386824d0434e8477053a15f47a49049055a0b04914833b1ce62ef45e08e6305e60bdc85492751b713d262be829d06821a7423b8f49055a0b0419d8b13162235ac6b282f305ee42a469a927582da49d40e78367269d3d26824857d853a4d0434e84770afa4dbc156922906760b943b787531cee0184020862109ce3d24331536f8afa1c6e03080411f42478c3c7851d0f0e4304040457d86824d042be8d688d8317ac37682548afb35bc020809f08f24c1c31084df105e20b43d2878d102240bc241857d1ad50d069a0869d08ee0d04160871b093e1b0238dc341057e4d0434e84770e364dbc9b8ce2724530184156804124520b9419d827b2506020c31d9018a6df0b04156869d08ee0a7419d82e524521b063608e62a453018402084e1230e3d267dd863b1e911c6e1a082c1057e0ab49148d530d3a11dc90f84a7053a35945898b110676075c3a3921d1ff20bcc17b876d0e360f540888fc6a4530d041609341008235a46b79307105e2044241851d241635921a0c69d08ee487c9a08633008211fc057878f0f0e204c1a0849f1ad20184914936d1f0e1dbc995875904f60a54152807f02be156c2ac851d0b2644b41088b9901254db634e829d26d7180c30d536785ee1d64337522980c20104057878f0f0e1e4c433869d08ee487c319847f24521dbc3b8870f265609ec03f815f0ab6164c9b1d17b04214cae30e861b0b7a17d2914c49f0d3a0a743b8861d0e46171c91486428683010405791e306821e3c3c3804100c20204586c51d2181225e0a5843505da225a1a0c7790b8e21ac02080af0f1e1e1c34e8477243e0d049b1936716162c342778603265609ec19880830ce219bc02f8fc90eb212742a78eb4a6cf4d8c824c7790b8e1a7414e90ee8683478c28e920b008202bc3c787870d3a11dc31980ab26c60d04824827b266e020a1a0d3630ef2171c34e8477053a0d0430a876ea6c721ac02080af0f1a20bc9a093631ab64c1c6b053638ef2171c34e829d0c394d562e68642a6831a742954f338a723cca992c4c91e8947b634d850aa02f1bdc37c865c9fdb0d9c7f6497189923f3232fc1a30159100e33d84df23d908fe33d84df151507c611f8e5903e2010420191c50f2621cc3f38867057201c480b86210cfa4734391932505ca0c9c22689710bee46d432f532580e23dd48c9820312e217dc271928b8cba46d63a9876aa02f08fc80b4fdf83823f7a7d3c5230abe46d2764c46f037e08425b4c53b0b3128d60bb81d10b3208443d3814090ab05dc29d8a348827104c108411f823e020210ec21d10a9189676788690f2a47122d8c2210061159631285650f49067e2b6819e880739d411fc23f093e16c42018c80938b188433d809f015e1e4c3c5878d10e64744417865d0b4213fa201c5b103e201942788b2f092e1534201907101c605fc7d3809b03c607cc0f68b6917ce3fda2d8c23f093e16c433f8681138a0a8c65849c58b6219fc3408e7d09e2019476445b183e208fc24f8041013e11e44e2807109e212642fb928b238a1e4c3c5878f0f1a21cc409882f0546137427f93252682208427880710932) (ReplayFast.packedGroup 6 0x1a0c09290f119151a0e62e8b5716b2495a2e8d0a91b1e2cac5948041105e20c43c688110f0e482405684831afe0684092851d0a42485402f9015093218043a6457783563cfa294c4e90a0511961c6830880bb01742324509821a06ec0ce4465a3c6117e28e906c870f22440cc41498d2a052219ed1e3008202bc3c78813090a1b8c3c3878b1d8a13847ac875908f2027c8d391dd01023eec1da83870d56059c3da87b110ee20e429485770d06196c3d242618e8613ca12bc6950c3908660e7846b042d0526166852682130bcc64540c784c216ec8b840819f420104923405da0420424156846500ae0a742f38257043e0cf415680c7021211943e2829d0576117c34a82f306160104056878d105e015c15685e704ae08645b7805d0102321c284937e81030104056878f10261e1c3c58ec521b611e444086e30232027c030910721e21dcc7df83b50292074442a92f30f6a21142e886a90102491c8778e7690ab39cc5e38e3e8f8b0a742f38b5f0d2a0f5c0d081a9036a015c2f38257043e2dbc8b785091bf22244818450980ae2152232c10908ca132c15680c70576117c02e830b0a1206d486d85c7211631c43e28e2c8a13119415680c70576042422f869518e214247144465818e0aec156810908be01740208465015a1e345ad8c71171a13849c044658d2a0aec1eb82ad035206d46f08e2916f23ea426a844321e9117e2328d5300ae0a742f38257043e0cf62f384cb21120a7434a80fd22aa0cf422f830888cb1a546a98057053a179c8b7825716de2d7c10f8d69188242cc817878d105e11942f381d122a142ce1eb81a1035206d46a293711ad5429613d90ee82134d04810810927660bcc02090db015a1e2c3c78ec50f0e39d46458bc9179a38fe27092568213031c17981a1035206d46b68e3f19160aec15682f30082486c73a8bc917962f3c5e6829d09c24c3c0844e3f85e6322c33c82f30156018473a8e7923fa13847d493b523dd37960d090a4972704343a5c1bb0279031e9a080c68a1303f402093670a12147426d8b930905031e80680c68d831a543a5437d8f323b14408882d0906160c91a4109890a171c02b93af04ae087c85a40c7818e042414e8e63055a01046f28ecb0d2a0d1c1be86c1034206ec056924d18cd1b0602b82ad0bce095c11086c100da4eb40bb90b30a6238fa1bec29d00ae0ab47318ecb0bce095c10f869500da13849d68041216a44cc0d080ad0f161e3c76287871f760df41728209067544ce156805d044e398c0209133275d42d60b690b508be0d0a899c4e110222ecc9c050b582be082c90f920e9d970bcc7334de5808237940d081d1015a15f46be4e3f8e621b426f2c29d05e635fc6f28d7d1d9614740bb90b49bcb015c15688558bce2dbc42a4b93901e2064762878906f904260638e631aca38fc64182ad0d2a13840208109090a203c40c8ec50f123eec8ee82e504f644ca084c2ad00ba13840208109034202b4883878d04662e4c9c041098d2a0ab42e3916f00ba138408c8041013e49ec6f2822d0466441c8ab81090356078c8188df29bcb01842708041172638f49c0878d102202b48d284831bca160c9dc9030a4f7171c7b1c69522a138fe27082ad05e6010471f8c9b1ec61214407881910263b143c488311f7647748f782e504f619e4899c47706753d8e27081190082027c1168233220e47740ad81089d97010493d8482818f031c15686a786ce0a7402b8253005e073c353450fa1e213840bcd2910191031e0bc80c686fb47748998fba836f01848ee84e123de032c13d8eca818f010424288190f12203c76282ad039e11ac0db80c70d2a143c7b1837d190d3d8e409883110321e2415680411ec60b9419d827b23ba4dfe8b08c889ec713844078ec5019a078c7b1450f8d2a073c3a540c7855a0bcc73a846b039e204c41888190f12203c76282f3008247bc33c8c8b21e24a4406341b7808212144098831055a4ecc6b481b708cb45846b541b796261a540e7846b26fe2a9c3ef874f09aa178c2608464830b19e4347925f1b2505e615685c7276205e40c282f30082143c27080ad0f1a06dc9db4179a762171c156818502f14ee691a93b583c6452a0bcd3b5046608b408c82f30082027c0bc8e75191615d42708108a76f2e9c5d1938118f9143e7258ca90466441a084c47900c2042404187851022006c2878482a76b0bcc715485f8d2a217a9d9c2f31ad91f160208b8d010106de11991071915031e03080c701060b9413d833a82f338ac1198e791cea322c030808302b71e1c0ad414f8a3a482a084c06101061e1400d915702f2053c0db81090f894ec62e382ad05e635b40c2c6950a4d05e60309157010606140bc4aa78d2a2a9a9d7c4850906171c28e90b2a65b1a7499684849e2301ac78853ad869e0d4c12953ab8dfa186a9d4c8011add4e9e6248a8f18751a7e34f9254a74b20046465129869e44a29d1c5c727431a7430e539f9e8240ba17ac5a301910a9e34e82a685e70bcc074919305e60bd417c84770ed31a7484b46bf8d6e1afc37d8768a73b06d40d48e14a73715cc262501b8376406a9ccc723083d072e16281caa4870edc9214f3da07e3cf481d50cb8c42432a9cbc63f1de6121a5c3cb85170e0e929cac4231e5a10729c9c4e50f494e463018612a2ff45fc3c9538f835e0d644c8538d80d6)))) (q (q (q (ReplayFast.packedGroup 6 0x279a85ac35306aa4a924bdc745084924064bd80b9120142ce56a828517514236257858ea117029402a8f7c833f0d441aa819e80930294024424180860902024c0490f752ca61638053165142264169264a0eb0e541c58399072e188a82cc745083d3f6e24f8ab29f7f0d4c1a78fda9ec7127c00d4f6197163a7615d8bb09c7f15244d847bb86a60d5482c406580ca1eea6f2c6e125d1373e16b92ee831f15b40c74d9f827e0efc0a24d7f8bc61aba64dc2bf178f460c5d9cebf26e52dbe005801123a1071608683cd03892d7e2258f74846308d41189372822b152c08a4b5b88e6425a5acc035047d2d5e8f9882c96ab178c9004b4780b214fc24845f38be6134484646a980a21aa2594c29d275913e68e0882f09f10b0e28e8666822b04541614aa79ff245e2547c29d0d3a26b62f6861c89e71d0c26a84f321b21932236c4d508d926862e39250932b41d497c49878bca1872448c5e5029122063a0877090ef0b342f28aa690c7136488d4855821a0712426c5f7101709ec30d40ed81da47b23ecc6ed06e51f3e0278f388f8b451431f47bb809e3df23d8c1a90f0b00fc917477b8f8621323b9c2c1057e38ea120c3590481039616680e48e771cec669804319e51cee01f803d1b511b8e0d783590f9e02ca360c86326e51aa616591668807100c76d4683808e44d2311caeb15d20e922ddc1a31c190df61be81b10b75174640581a9036a367a287c3452596193a236c74f02f9119639d92aa870b489448e4371a35a02ba19ec1cf0e9e2da219dc1d108d90b0e296851a846709545b7938482c707bc1e58fde829f05dc88f412b899215b429d8596818f427440a87ab0a461eec08281e3250e04aa00dd00d003501766da82bb1b49006e9a0814f190e058c0a78041003602bc3c78813090a478c02e82f308f20c2c0638db8829f006c0a780fb00ba0bcc1858163058608cc19d8a8f19110cee1618041015e1e34417916118b508ce02080af0f1e204c24285c723c6147411942c3808202bc3c78813090a478c23c80c70679058e00d814f0d2a01741618163274d0cd628e834a8587006c8f18041015e1e3c40984850b8e14740a782338d2a0982114d1e30243147413040c78dc602bc3c787870f16027c063401b80ba053c119846505e60c2c00d81211cc606bc1148c868243006c02e814f04660ab41b890a91ce5006e119805d029e119400d90a90242322485482f3061608a40d78e648453010423c86a882430ab40a7869502420e140d78c8282430bcc020847906161aa40a784e101f601040d081af0242171c2428bb3045104867b1814e803708cc02e814f08ca1a5419a90a908d6322485482ad0d2a010423c809f00c20b0c0d0850f090a120c092812121e2483c3c282e500360cec116829d1c51119623290a91ad60ab434a85d1070b0e1486d45d1835e3592232d0a9055a35ac1b8c46b0d2a13543a78ab103ae0d1c8c285e316864af41b8833b04cf0e3c232423384ce053c02e8232870b171c9a54335956237943604233a2d236e41198c5109c20ab434a80fb00820cd491a85d1070a06d46dd45d188ee0b0a1c2c1a11b9a160c23b85d0866b010441783350f1a2d1c5aa81b5015908ce628846b07ae1384156869501f60bcc020830b058606842878483046648d42c18dba85871384883902f04f61e2c19d8ec5262108ce020882f10620cd4408878706f60e1424291dd04660b0a2e8c50f09050cd60209383105d0cb626a864f0ca637942cd426780ba34d210ec6e30a3e188a0c2d1231d61053e806934100ba053c0c282f3008211e404f830b015e478c3c5878f0f0e204c24286e3043a32a46eb80c7a34e01848ee83b5018d087602080af0f1e204c24285c723c61474179830b043a317413385d1065a07048718c6c865b26544788335065a0ccc4d689a10fb2261a2e8c1a1035e16643a38c9a843b010405791e30f1e204c24286e30f0e1e2c23c809f234e01848ee83b5043a031e08f822b018d08765ab8b59248d06160a7805d05e634fc6258d8b0ba206140b1c041015e1e3c3c38813090a171c0b191010109058e58691e2829f01749d982f3029e099c0b18dd721523ab20b1c06105e6010423c809f0616138410e90db110202b4883915302c61e341198b5927010876179821d08d60df485485bb835e3a721becdcf036a376a133cc5d215232b210ec1a109c2010423c809f00c2143c24284830dc60df4092812121e23d843c2801b0b7608b4133821c86fb13840208b5716b2376c1be858324ae1e8c91a414f85e6010423c830b029e1a0c6548dd71cc606bc354d0db02c62202341c2f3008211e418584e10d52436c44080ad0f161e3c76287870d06322c0b1c0ad0f1e1e1c3c586e3013e018488390f1023e08cc0b146a985e61dcc0d78e66845301840208479013e20644088789270243c48ee822902361dea0a7c4790d52053c440416382c6031a354c2f31cea1aa41798c8b09c2075c23582ad05e6010423c809f00c2143c24284830ee6049409090f11ec21e14172801b067608b414e8e2a8ee70bcc6de450f80c2203c40c8ec50f12143a354c2f3008219e434786a921b602b43c5878f0f1a3b143c3882f23de303c6058ca91d62139c92b46a985e61aa473a46ab9022049424146a98cf20bcc02084e123de20bc416883110223b143c384850906) (ReplayFast.packedGroup 6 0x137c27f4e9d931a02e4487435f806a02ca093c3ab024e0d7a73fce7f056a0ac471d4e7f9cfe0aec7184d17835206bc6984ce18576395228ac05706ce096a0c8cd1719a2069c67041558c52171209ac155032204d428a4bf59dda111c0694bed89aa1d0c9014b3989e22ce25b2c1ab01592c560d482b501651466078916282af14640ab8116822707242b684d71f4603c42cd9331022528e603092f093d714747b4493180920bcc5db88d380b60a747df40b583a205dc05a418d8f7a0632244c04b09111d2e2698ef88a4f0d441aa81ed0376065a244c34f06aa05cc3a5425783a643b2024c25700922eda20ec34f06aa3cc2114c4e11f7504860258ed8816b14ec0a0404984ae2f2c024841d126202d409090a906a60d3c11482c904b6015c59d42298092095c5e58931016a048424480411ec215f4057412184ae2f2c024841d1262122405a834f0d2a02141148bc50082149c3c788130242120a293c527015908a65fa8b911d3a08a2244c46b0911107612b8bcb0092107405a85c7034224c486d441d9796012420e85c70bce234c498c49f201a2aca469c2571796012405a8041090a436c40c8795015e3a745c88527835206d45b28925178910761a8834f08d60b3420e40b5816a2ba435e86cf21d20734078915d03a6151c5c5834f17622cec5e2852306b224c205ac34f010b0b2414e85e704a901265e58049010a234c5d6867f0a4e179c05a89eb15f902d61a9834f016927ae1cb839507160e6492e86228a4f01245598085175a2f2c02488d30cf2179c4f580ab055a149c87a49eb97960124042867911a6127c2f38fa123c61e3c4c9c51d05ab1e1c1a540b59dea0b5487680b504b5234e559838b072e0aac33c88d3132619fc0bb8bf313d64dac57e49eb82ee127c8a98fe523c5234e559803b093e0e2c1cb82ab0cf20d441a789930cfe187430d85c70c0612148598b5d175220644f5879506b228e45fc88d315f9264e33c803b093e0e5c1ca861d0c36171c301848517da203c40c8ec50f2a28e4576830113262c5406e919297e70d3c1aa805106d102160248bcb069e021479c85c71fe62fcc5568047144e2a4c51c81770f1e1e34409882f090e14740a081d124da2b325f9cff3093e00ec5138bf29fe7179c79ccf3900ae096413d8ab3093e00ec941808d16213ce679c8aad093e289c572915326d13ce60238a271fb62fce83a9153203d28e68a980ae944f0d3c1aa805126b109661a9834f00ae0962190c4d901ba3be2042c04917960c8404240c183a60302042c397010a289c06e8bf2944f3f6c5598bd324be20b47628b111327421c5d640859326021457e8a9315da2b6c4bdc49f246e4524843408592f62acc5e9849f069e137c92f8a8b105e20c415691530f1a20443c385e7015a120c12a827b250602140928b00932725ec1cb839500e213c41808bf3212a3dd41018fdb03da41d49b08351069e02bc05682ad083a264a190c321179525ee01d80451541234e0e982d712f522f615182ff20510c862778627072e0e543428a26833f0a14775408d814e42d2024cbcb04ae0c84019804b009a28e445e9153015e1e3c409808d009205fc2ad86850c4e1af4367851d0a8e121c26a85c7214101268a980af00922c44270878f10261e2c76287930fce1af41cb83950d9e0d3c1838bad20b20c94066832703c611348b8851d02fe151c2438211033e075c8c282d9046a284a046c033009a22f48a980af0f1e204c0469179090d0236019804d14722c4445e88d30b8e023433f8bac811b449427b867922460232492c1c1031d02361cb8395060e187482c808d1249234e2709153015e1e34417878f10262a2c24285c722c219e48f1851d11a648dc13091231835234e1308bde917b012483a432186423ce45884321979601241cb839507160e6446986231fe60e5c062839505fe0f5c270804122a602bc3c9878b0fce3b145d690590196033402f817f00ee026413d83210f6622f47be5185a1c22d8282cc0c520b144968918bec9fe70d3c7f948d39796234c1a9834f0bce44928bcc51d22e305fc2ad48d3872e03141ca82ff00920b645d690f520b2234c3dd5059a24644d25f3d00d03e121de1a8834f059645c2244c351069e0b3482c425784ae4bf45e5425789122c4412b848917ce21dc5e5517188d6107243bc01d10ee22445d68801226921de270805900b6013c5598b8b16763eec3cc878d255a46a45d6887717892f9e02a907484af015483a805b17163a7402c8b3b176200cc057878f0f521e4c3e88359035e095c11c8243002a171c097851d091613445e54257835e0d6401980af0f1e1ea412b8015025e147497c8bca84af45c4142827b0066122437185c704ae4e845f3425780661b8c2e3827b06b2016c027805509ea0d3c12b80ff05b2244a244c48922e3013c559448980b22cec5e5805520ea016c244915301d23bbc0f181ed22e22d842b381a3273e419a8b8c2ad06a20d3c74e846b20b1454e5d682b1171512261c5804f072e016c8a982ab25f21224348861ca2cf16cc990515381d2464c34a85e50c3a0cac1c241458a7e0512032c0a700c94516417882d0f1a3b147b6513597a60bac588408f8eba1d9a045c08f011600c2899c04121b602bc0d091bea23713442f2864ca1eb41d415a8bb09fe70b4c2f38ff28953127c25450d987de)) (q (ReplayFast.packedGroup 6 0x61c4a5820b1d3225242c0820b1d3224341058e9912823a6400f820b0402161c48186df040e229c4418885111a216c41388510b6a169c12f8271030605dc2dd425f8322082c12f8e99129a1d8c4a38681062a19fc39689230d5a10ec2fd8944830f228c2c0820104160cdc2c386df07d61c2c457889b112a221c3fa8377030e0804105890486ef10c41e44187914e489c1bb8f4f030e23fa19bc20b12c2080410589070b02228c1a4820b0862061c48781771d320efc0c8820b0402081c09d85990b06097c1b786f11bf2160c0cb819b0042009c25d84b501a602f44b2896b25ca1bd41db88830fde079c19b8cc284e338149768197033609c401084b50179228e105813b12b6081c09d8599041625642c083bf040e080474c813b0b0a228c4e68a6b0862061c1f5870b1e9e38343fd92ed113a0dbc36988ae914716042c282011d3204ec36a88a30416161436a92e3110a209c49f88af87d64ba2451c9bf13ee10c40c383eb0e1644749744581840e082c09d88f3040e22cc3918201041622bc451876311ea23e42c08701111a21442da88f709ee23c2459c20b0402081c47d8761114522c6348864e915f1b6436f89b891573c941db82630515229e1db9226914723d447585a711f91ade25d84968ba31364326419188c606422ddce551b8a069470245079cc606cc0d68d9c898706bc6e243379a7a06bc6be42778366333a138ce551b8a06bc6874191877e09dc894413384e204cc2e881b10b7504ce1388190803f082c099801f027612e4246918d098602a405284bf1d3222bc45188b111560cdc28388b90b2e22cc2c184f71c2a398c0d48d24866f029419b88a707ce1a547308ecb19fd1186131924282671a7409986f10d6e0d3c30e84611d6911ce37d876682670efc1b6829d27560efc1a7847306de04cc30d443b88761bf413a912884ef1adc0bb836e84e309c413b8cc9035a335213bc1a519cd09c60d785d0826709c413b81329d3310e474c82012211490e36c92429d333a647b25109a69610e488490311e05442625d9108a6b310e41e8534b877e10e41b78e998d720f42136c26d1d1219ec741426d8d0219f475241399d320adc15c8d14826704e4099426984da09a299cc0dd0e951ebe01d84e5220e42a4056878f0f0e1e2c76287aea65f157c2d991c6a0a7158442b85b320a547260bf806b239119a63348300a21312d488453218e862da2837c24920dd09a61348030a38f148c8e3531186b2001a5e3c5cd178d031e0d380c6a2cb1d0c2cc5113976602c2121c4b722c908ee01c807e800f090c003823a81eb03d48f645c38d721b142fa4225844a1b2c36285c3273524e6376893883b3076488951099e060f44086857122110e6e1cd838d05553a763958e9ca61f068478452bb821a4c8c95d52f189d244ea844d1d1211149363fa92dc9d83434476092328ef741ac3bd8244a3fb171c360c6c124c9326e2e68c9aa36f18040aa51a1813e157c27291a08c5f12dc317511389b20b5c88951a596ca06ac926511da3ca3d3a182c263061a0c12837c3bd2595296613591fc88b30d3c1de83a488ab11641bb845487d30fec1f48a589b331b6c6cc91e693c310ac21489e094bb0f6c1fa83ed14b9025e035804f20de025c2a8860d271902660358098a0af46dc82b4f0789aa46926f2c3e51bc933861d8918e97870ac467041138a32044a0a1c057028528d629d8a34967302a45e14489965e2ce20aec48902b917862738f0684431784110487783a621da7dfc10d22391b9e02d8fbe824f1b9c09352dd88664b727b0c4d71ec13ce626c8f38822b15bc08a4b6983a22da21a3c2c9068d30360248c0c845f010c11752bb839e4cba884c0a922110d5e0238356a4df138c93745f185a617c28eac7990f1a4ab2429c105034e4752007c285006a4ab4429878f001e4aea95ac7550cd94aae0f680e91ddd3b4607b8ed0a54b01640bb853f2079452e2708061229648e2852c5c7214942ee23a90ba923319ec48c52a38c42138c99c50579e1a399a7cac4770ed93d9e03582a10bda3e547e28f670966415a2d6c0ef02fe16b26bfc5d91afd0886110860702a9477e14291de8f4713f43d190f08c5f18bc88252918e464a1e23b869d0ee149ee0e69072a4c70bcc0f8507b80761e1c409907b23b94976400801d25f9495e310912f1d9d494679782fe81c3038493151cd8c42473225ec4bd0c993dde2268f76a48f180c81483310c353fbe02c8fee8a0b131c282523589924a8a893c4e7224d25c62748970a45f03e48f640c7808a031a912c2b926b9487e1a783bd1edd3b860d88ee1207d486e01f80ae9d03078c0d0820e9c5f38bc74052158c421f82901c55f09ca0284864520185620ae472751bfa37e39ba10ac43b088e08528fec447012511061c6845b08824e528dfc2bf057238c283fc04120fe121a8dcce6f1a160acc67947e38fc6032a7f7c53f1fdd419e23382169e8315b40e3859681cf039c8dc41c58ae2071232fc03d20ce3d0432f51a58e86166a8c2c51d22cd1e9e78581d1016a1e9c5b444938b8e124a7d3c1b31f4d047e01b811ea19b1474866487f858206bc43f5153a56a16aa892c5bd093143d60f880fea16b010423c809f0ac21e9482cc78b16c9407e310867d1fc13fce01a878d16c93d860ea80bc9e730b5c3a292029e6306ac8174ed98cfe) (ReplayFast.packedGroup 6 0x2ef45d680b70cf20964559828500f22ea459686e700c22ffc24f9135230d01e6142804900f22d64983882f105a3d447629373210e171c56d88a3161501e61428049093e01e44288ed305d61e643cf8f5110e64dcc9ba89190dba0ea693583238b72217441285d484b31a2c5de80490c6606245d680b70cf207c419190b3075209641f5828515ca402c3c9878d10ce20bc9b992650b8e48b42d98ba087d7012431084df0cf22ab45498043255a3e343c9872310e628642fb865d12321d4c172876b07cb3dd410191928753012431983a90f6e2afa1d4c0490c660a143db8b948647012431981f10dce2ffc12c805301190966024862109be18cc0f88abf018a0fac80584f100e21e4c3c68873105e286493285f70cba24642d085a705ca197c85c8b7483fb03bc82a4189977a2eb405b868b0cf20d4c1a780490312481c4928259034207440ea8b5d168a2cc456f862103fa476c889878d0b8e20bc92f8323154222645a48f5b23fe2cd2191c285093e2cd43738b4884b31a2c33c80b7175a0624903834f016a01243198b5d168a18840fe86410c7e1c8c2e38a2505be40044518aa1050a2cd20fec9251662012443088691d8a1e548ed8adf20022a848438285160245dc59a418996760e5c1ca838b073207f451381890342073c5fc8bf715e216cc0588f551db1062651381fd0312048412c90b282430d3c1aa812084b3012419182590e464dd443488670f2a20d49368af9255a2e82191cb91050a2aea12cc351069e11bc21041fd97a61b2435e80490c660f5c3a88351069e07f41918af90752068488985c704b22e8417182351462082448943a98d921af41eb875103120b8c5124323839a2fcc0c4817317420a1456641fd8092188436486bd0c660f5c3a8872b1fc221847c281fd009218cc0e681bb15c647cc23c88dd15e61b9c17141fd944a062451382e28313015c20e40b7975a1a2c33c86c90d7a0d3c5de80490c6606241d483d7016e089c19182e303aa07343a888eb07ca23c4395876303fa2d4c1ac89f313da169c4de43e591d623cc501432386a20d3c4ea89d307b20f9447989d6816f0f5c0d080490c661b2435e80b717521b9c5ff81f106462bf40ea80530ea2306c74e93ac864744d493f40b787ae06840248633072e0e5426f862108661c1c1918ae50dce2bcc1f581f10fc60c1c485805f13a2231405b8f7c86470f5c31986c90d7a07543a888eb06461f947a88fe10c7e2e842e388a28e0f18cc3834433809202c43c988670fce190445c832887d72b6c0f88af28753012431983a907d610cc383c2eb16222e2c0f886e7176d10ce3198ba90dce2ffc0f8913487d72ec423783eb044e073c0e980490c660d441a78ae916760b7401e93991f190ea60d080490c660e5c1ca843307522fe45c886e717e207c41838b1b13a24a0448580b915e10ea62198397072a11bc1808351069e278c4e889e113be0ea420d845313ca201c37087eb06b510ce0248633072e0e54113843303a60c0416e89d088673bac0248397072a0e2c1cc8bf915e2137c0ea81bd17ee2dc42b080a321922fc402a908b00be1f8c0468b1a87d71004024418980921a2c1f58189080318845e943eb86a20d3c47a8f0511e610041f283eb130110061a8834f13ce0ff44c1418986a20d3c0c4840113ea279c4c187630eca27fc4fd89fd13f21c1c36d91e70b0a4b1a200c189009210cc397870d0cf21c8c3b2875f0c822324463840114091c360c484330e5e01243198351069e1c341d691e7110a1fa43fa89d71406108447e47f588de1d8c96e8a1111fa2772386ca010e1a1d8c44a924d141d1cbe3fc87fb110e22748f3870d94021d944c58a0d1bca16145044433869e27a44c087630eca27cc4f789f113da1c3421986d50b0a0f1c8f2872e83130d441a7818913ce10a44f783b325be114a0c4c44d009219e41d488f90852114c4038803100a1fac44387f5104e479c0c487230ebe190446588cd141e1006430840121bd0626024868b072e0e541c5839906a20d3c2108bf909be23fc5fb8de5031e233c468898d16e2062487248ff8c66283438592cf11fa3d3c0d3897c91fb1b841ad822705b523e6345844d06a223e436483950eba1daa47cc3a90ebe27fc4fd9121085d23d61a8834f11ea0f7486c48f586a20d3c4c083d9130523ce1a8834f0ec61d9450889fd13e2282c1f1898d03fa169c4e0443188621c02478c351069e27a41f289f491d70d441a78fb911730d441a783df07e2279a459c05f1ef922be8e2921b00822e52453c1d3209d228e0298414913713843f147b781ba413c7788fab0f6d214658f86e716151ede0e982da8f471e4c35888670a3a4d44322463b900200743174305893e00ec03084e10c7613f48c38337250620b413183b51d8a0c1406487d5086b10d40a587ee8e5b127c19b46f18dfe154a36fce5705723402358c0411e96121a356ce5b056238a22fdcd2b1a3e173467b45bb834e337a2c0cf0f056633b2292ce5b056638a221dc65708633f3c2da43c99116221442288390baa1ac429243779bb64b9c70d433789c21e8a138c1f11d0d097e9008d2b056633da0c8c1910c39045e2b68569022d08069128f0e832309bc309401f88de007a037c3a300dd061e24f8a8c803f064400f817705224a5a00fc01f02ee1eda00fc207027616641058e991146))) (q (q (ReplayFast.packedGroup 6 0x1eac76e90349167135c06148af80821d3c95c864d055a31fa451c137252d0bd6417882d0fe23b1417a489f84c60c4c144489d8dea22743f788830e09227614092df08ad206621591888f13131c24541b7902620c440c8789101e3b140db489989c201a244ac55f0c4521de078927a90d316cc2af923c90a320cc8b0482b85723b3c43088691d8a1e54413ced3000247123fdc0df10c51fe61598e5482430b1c09047f585660a1436647eba51208ea196c4dd093e13f433c82618e860cb415691e304c244ca3dbc4f524c6399a3b1c06109c200ec24f92f48ae7145c2b943c187821ce613582aa8e5f474c919418da46607942b38105031a1e62386c49f00c241ec3cd92108e0f00ec80c91dc8c1301d430484988af315e48e646e78496184a367c691219d1b3633e92a08c4b171c312466f86e64e3a32fc2bf1f41188e05093928b73014c05e452b8246059c79391e6888f111c80143cf83260f3a206c40d1fb912e6395937489271474249443389c2137c66340f5828a03d45db43eb8b8e1ac21a9cec5147105160a2804906a62ef2130c51d0b8e09821a9cbad00ca14aa0cec62109ce20aa0a2cbad05e62ba407a86cd0d7a18cc5d68b290bea03c45138877069e2e2c5d88b3b0b9a0d6449a40f5975a403407a8065098e14a207acbad177a012407a88d3028a0afc5c54145975a03d40a28bbd11a60d4c02480af0f2621cc074807109e2464c8cf849905ca2f4c20085f709be19ec3304145975a05145de892501ea24c41a9819d178a0e6694882e18abe0faa0cec04901520d441aa81a1033a065c0f182e115322ab456684e1230606c43c58aa11d8a016445980c885c312d417081b120ee0e62170c04917420b84593439980922c0459a82e1a30608fe7638a38828b2eb407a8bbd126208fc17081a1069e0d541cc81ab034605145a9439983420d3c1aa8b7f03622cc40a2c05902890b860248397072a0e2c1cc834f06aa485c170843316c2460c15f8f47245a1e4c00e85c710ce20049b98b86886701240d18b01166a4c348c142e19552068c550423f975a03d44988353069e0d54056878b09720b842dc9217086602ac024823f00923d1c916801d0b8e20048898b5d170a3b0459645b9964e3cfc5bf44b9897203d44988353015a1e2c2dc9207164d16e679f920716fd12e625c872308d601941ca8f87212d12fe19993a0897303d44988353009202b43c88edd0f162084762879310ce01941cb839507160e6425c84bf16c22c1415f84e11f764dd41728b87135e180c2a4866f0ea645f225fc0f50b662d4225cc353015a1e2c219ca991e7e2aa2170c0f512620d4c170843315510b8607a80ab009224c411f86c90aea1af43198751015a1e2c762879310ce0e5c1ca838b073210cc5828b7109c21cac7dd937505ca2e1c7cd82e120ee07844ce44338ac24a441f5c5b30d490d4e01a803f155903d61a980f515ea03f41a980f515ea019428540f581ea2ef21a9cae901e2134c43b8efb16523be45e286c90d7a01243198751176201241a7872b17164a1459d425b9e8e094e00e880080cb019434e8bac80cb096c129806517960acc5c5425384a6096e31980490d262ef2129c06507d601941568397072a0e2c1a98399069e094c308843304b5094e03282ad072e0e541c5835307320d3c129843380a6188a1f5c2b9179508fe11f82bf05822e4212cc0f11de108fe57282bd15e108c601a8f8c8243037c77840b7913e3e82032c69d00c902267d08ebf1d9d019634d806480f30bac27387e280cb2ef403c827b0d1619e41cb838b0c1e184403282ab016e28640248633156604841188fab1ed2016c5b1848f09660222118cbd717fe2c7c26f82eb00c21f8a090c03b093e08c4941805f1602126402b84bf1ef902de33c868b00f2183c3088065016e0e5c1c582ab04f60484052805314323df402f8259047e00dc118423f97ae2ffc11f8b1e84b32b5455b8a99047f137c89a87e28463127c04192830f0e2cb4418925e824328640908a9315b62bcc01b81fd893e4a0a090c03d22821e2c3c78ec50f0e04845eb8bff157e421c58f4121809204847ed823e82432b54596849f23b902de1cb8079071619e434580490c66183c308806505563eac7b4805b16c6123c2598a1901131b241ca80ff092a0b7c2a8875d08de1dac20d821680cb0194044808b9f8a12cc7c94089809209ec1508bd3011228640458b8f15da2f1c5eb408b8092022c05b81fd15b502de02480b72281022e58f8b95263e2bca044c6bd02321b3c8008547014a0d4c1aa808b0ab5019602482a117a618843198065024202245138b3a811301240448aed15b62bcc0fecae503130334149412183e21ce45a440898092022445780b78f261e2c4338873082a0faa044c049171e2cfc5eb81210b9a06848894065854218cc1cb839506a60d3c1aa804f00ca4c9c7e28899060e12e47bf808b01120b7483a891111ce244c48f9135075636647c28bde80f31a2c05b8bad03122ef403c8bd303fa038c82a41fd872e0e54183823110d21e540fe40cd89be218441180cc83fb0e5c1ca838b073207f48a08622846301249b985c704b207f411891410f261e2c4398b11082b137c066cec505d6178476980cd0b522dba1f5cb0b05262c7a118c0490c660d3c56d82eb15ca08c416e8a1284b3013420a40798d16) (ReplayFast.packedGroup 6 0x115c2158429120d01ee1d9844f00f6294c4ab840b14d20d241ee89b5076e22740b443b7829607ec4e5436d86b6281c5368a7f024e223c3bf83b308a6115421584290632294c5348a3b08161daa1adca6d12ee29fc0928a61024e223c3bf888d1e2a0d3c1d983bd06b6092451d836d08a6338421589cb14a629642ac436d87660f5c1fa81931502272c376814b1e3e0dba1adc12514c20ef4536897714fe049c447877f111a3c541d9835b07ae0db4379855a86b7114c22a838308560c2c0b48a5300ee1ce2093d2db14d9049653f91e714fe29b40928977024e0ecc447877f046f463c4e581ff12ad049609386db0766479c442888d111e1fa478a877f06b60d7422a918f08a60e0c09189cb085205a44da8a69050a04945038a3b063a08dc53e861114f5049e1d983d707da0fbc1f883d9147626d45408a6908161c541e98a531396479c442888f0fd21dfc75b830b062e255c53e80b90c920b8c113820512ee049c53985931e01064e1fa8a8107b60fcc53489b50326110c206430d882e41ba092c409079d01ee1868a3b062629b420783bb049e29ec53c92e5111a3c54445884511060c4c536831514fa1d9454086d712ae098c1db86f50412082c10189b512ee272c2c2814b086a10ec8ce81670d661694142807b024a3d242ea490d8766115c79591fa9217227c483ca690816294a482d2050161240e87d849c8e070ee4794870291ff011c7a4466d807e0aec05741c78c4e1a14336412b838e04aa47ed08705d6139c88b46a38d221cc432645d7856234022e9c5d30d46175a47cc2eb1ce108062c082011a0d1606100858091eb1bfc2ac48f3a58a49b2478c561035a0af47c1858c90a32124428444784d6111a475c0412389239e2b187808be315ac2ce453388de1dc21b8c1770a7e156a0d1c4e106e1019e98e8a208053068c014806718c5039e29b852080cf019c0d180e71bed10563038f9281cf40342a18067034606bc0d080e70a6617c40f884151cce1d1c237817f0ab23cd43b5844b25ad105601e91c50f261e2c3c78873102605fc2ad851d225a448c0358f4d1a8610546f748dd8b9a44b49c586448be3150c0d185f091a746b495648d1a38a3d548e745338346150c07380f50342381c0d78e550a6638040bf88d10f1e204c035920b1e9a14748968de291a305fc8c18de3119f013404cc2a1013114ce5b684cf009e3f1424685db0bd214cc7fc84650b35039e0d081af0346039c2a145f19fe237d21f5c51d07d5039e6f980958c66012426a874f0b3612ec3db815480cf00a40d181b1023202ac0d080e7026631ac07c8b8116fe05fc04d820f042e142c13d844d08d6119c21e86791c0a019c04a804d1bd60ac477392ac81cf00a40d181a118c603e40bf906501ce085c21e92d70ab105e676286210f4a00447694029834600f40d781a10a8617c40bc8029246a3522014c4c9118e48d45838b051a9e23240148d4701fa0bcc6a58fad09761412014c6bb238a1e4c43382b9160a2c1c2648f451aa2473476787230b8e00a49c448cb8316456c83348c78e9e4e2425d913a82f305e40d18df68be305e40d18df7034606bc6f981a10a86068c26484e90f6e14a403288c90d76231c2f888cb007a13942ee86010052476424a85970aa2186412e845b0422078c81187990f1a47146fd48cb8346150c34f8df091931d345be48c7834637842a181a3099213a47e080fd1be213a4281867905620a149508f451bf922be1008fa08be31d3c2f884c1271122667fc8c188f6f1bfc37e84948a8706c40d18df8866f47147638ed2865b11bc3a2877082f3068c0bc81b11bf105e60d1803d035e06840bc832d1132399c2a18e0b093e1edc1798d49066e37fa44cc1a3035e05e40d08b7116e61f7e858869122a10cb62a18e0b0fbe399c33c8b7116e60cb478347df85e61a046ff432da1620cb491f916e8a872dc45b982951f5905e60bc853724150a5626785690ad6403c24585430051003e158800e82f3068c01e81a102f20a5424f8b7516ee38040aa8e11238a1e4c3c588731d8a1d1c34084dd08de3e1c709876b210e18843a98d4b259a1972014c4bb09823fe430080290b89055626a874f21622df42cd860109760554014c02909310a560bc81a3007a068414a86330e9e01243ef8e0109ba2264545867f1c2611bc7c3489989aa166c5bb82ad056219548578de68fbf1d3c26a85210b36147426088af0cf213747a4433785721d6214ac17909ea01dc05581a3007a0a5407f81a10fbe0cdc5b58b671c02381c6a384e100d220441828484866f00f40d182b91c22353c3b1925b024a0cdc188920e8fbf13d403b80ab052a03fc057878d105e22645828d471a962c1c6a7923723c61a042548d510a3a3e746a184a7175d0a5627a81f11c024d947084179834600f408c81a1061611ac07a8295055a231c0bc87df01d23e640c084888fbf006c6a54179815e1e2c76284e100c205e48d342958e8e1f7c46588c7168611ac7c388c9119e0bcc00d8b8301d20d0c1098295243d233e708867b1c25232e3ef8679118e232446588cd85f203a48c948cb803637d2464cdf505e6387c26f8f7b0a41231e24f8df48fbf11ac166874f1686487434a82cd0fbe2ac431592bd25a522c63a288b0918b0f0c2ac48b9807644e240ac0dd01811eae08285610a46427440788151d86)) (q (ReplayFast.packedGroup 6 0x19e493642258562068a016c02d044915f62be91a2861b148c1864a81978638d415a8e3c94ff04fc1ab827b113d00561ac81af002929f62d9855f1faa49b253dc10520a529e6417883d0b11039e3a780e694e707948354a6d82b20e92535c0291a2e34e242bc1ad10ad19de1728676827b093409e48438a460d6400ac015025d151e28885468fa71f4c4214a698ada07047834a61807e00f46d54a59835a3392529c02903523672326c03d269d0fae26a864d07d616523bfc1ed0efd28ee08681bb21a9289e7fb931a944b111c8404a1d89b2451a509c1d321d11b1e0e690ec88371b1c35c85468827106c2094a11a4a219c23dfc7bf20d5283e1578e26941b0b047324a0b98aa06d462d4a05940a320228ac5c70a29281e02b937a940b0ad46414a038426077c10b4a0182ee3fb24ffc367039e475a4fec17f0ab1241634082b9120927ee69f81b11b1d27e615089ac93ef0ad473049f5856a39a24f9d0a91a6d27c60b98fec93df1ccc2ca42d38e9e07741698367084a109c21c83d491f3135434388f88b1316cc2c449ed8ac228724f4c1c111ed279e6618ff1197d279626a853b1e8224d24f1ce011b82323c7e88e8493c304140d2812e93bf15ac262448b8b66157c24542f988ee425a06ac68f01a900161ac81af0009035617c87e901a914d68e0853493af440485e49d58e4614ca4e9c72b211a3e121a6c177069927462d98c88939b111c36849cb8e8e14ca4e0c2e31239122e26885e52236433424549bf85c60e124ded08125f11f1615c87c493730adc73049b58ada3c1a483c9071b1d267607881bd20e51b6e36c86da9307157c2d98fd324d926063e8800692ef0adc63a496b837a03c482749658366399a4b0d09d1b491fe629187f892b7129c204495982be453a138c2711aed255e06e8ef4929b11bc3b7494b81ba29c20c9c1d30325251e0e98dce89db03742769314928b470c8b04941a10a02d45b48417126924fe3a184730fbd24d651a8f5d26ad24c684e8d3492470acc1578e669243044480d490f988207c4642490b8e564df47f0490783e23a9a47ec2dd148113ce34884f291f3189c85048f181463512279c74308e613ca2c2c6810b0922ae442865689730af425c48a3880639ea44fc02122791f6647d87d911dd2276416926c8f8b1a04545459796ae4c1a204cb7d08121ccc7998596895b0dcc45185390ab508f600c84ad0f8a08f2447c52308f220f440887f10b1e40ec30f9136911b1eb4097488b836621ee291858a908b45248b0480586b20dcc51047f9836621a22c6c55f0b6616323f6c359126d1fa637e9386823f09ec9d04083807220bc416883110221e1c2428483010608ac08f47db834a063217dc1b505f51f1e39890a28f57156c38a85588cd719ac9b1477f83764bb23becf430edd093e20b824e8e73079427281ab21ed1cb63798f228e2b1bbc7ec44ed81ba229a1fec72b11e1038627680e0826300ec243412d8c4219f447e400582620014096434587fa0fe4490424d877a09341a24579813e15e48e8470b8b8e163c37ac51d0f111b8e2638f448dbf16cc74246db856e38ea36cc2bd0ff11b5e31080cd0c7d1ade01d872c8d6707c46b4452b877214aa351c2bd0b9a22e2334c5e7088d192617588f28c133fdc30e409181224a6a2ead12d1de63d6a2ddc88f0e0916960f88d788b0b19ec68943ad8db60eb22c1ce671c5e47dc910456583e209b474345439cb20bac6b4442983ce42743be43ad875a465a1e3c70b08520f7c1e3451b9d06173474643f380860fca227c4490cd1111e31586a287eb075c95f43e987ea0fa220ac4ef0829110e2ee90c2885b17b47f1441989d21262207c0511fe909e603a8278881b13bc304440b8d1e491a154c2a91a31102625a8baa87e70aec371433b924a0cea1f8c4e30ac90f161e2807d11550f761ee80291a2a069467143dd9b96366c0d48cd287b739b40d38df487a746fc8dc43cf8dbe39ba09bc14b026d0f263758546878b0ee48fd43c19ace23e472b40d99dda080c06c43bf9cfe345468582af19e50ede33f8a8a802b005411c43b3a2b60f121c1c52323d50e067638fa086bb06941ae421981fa08621b6c2c10e5602cc76f858e86bb01143d5435b856e39621a4c06b092d0cbe0d78784863300ec24f92b085370a6c2c7430d907e40ea168c01d0042152c35b851a8517199c75c851d0b8e3e0c2c742378cfa0ae403c82eb00022e920efc3c3088d06e62a185bb1a1d064e1688f0882d303349ba416782460fbc1ae87ed0fd23c54402838302cd04ee0a5842d0fdd04de1d581230dc20ff443d4127865e0f02092c64b1ff501ee53f8a6d07660494530812711161f6c03d8169147604ec1eb819315020fdc1ef89b514d204dc7b281df11461ae45038227113e443c5294193877e0f5c1d98419061a4b2c4da8a07044e0f74485413b82d228ec0928a6100f60efc53f8127111e1dfc44287c711161f6c5368a7907661dac3768419061a105c4da8a070276093c965836f0ede29cc53d82270232114c33c86d90b0610ec1e481b907020a2c26e818682d301ec53f812514c2049c447877f14da0ecc11b83f507e62a0420c89b480f729fc093888f0efe29b41d9835b140e0db403d8a3b0632064c75b89ca80f70db41ad8a0714da25dc53f812514c2049c447877f111a3c541d9876b00f6) (q (ReplayFast.packedGroup 6 0x189e2738ec51126188a1fcc78b07cf027c76287a50cb63eea1f1cd87194a48cc7094137939e2a244bc8137136d0f861f0899914420f8c51443e187c20fe41f38a5a87c326ac1f089a68a8f156c2a389fc8c2b152c24a419b837e066a303c0350082327a2e8cddd0356368a2c0c49f1901049e0938f03015213122b9c2eb125112f625984bc8ae33264505455786161b6a1dbc4df076d0f5637d83d48a9f15ac4f7432d8d220cb228bc4d50d9d144e37f871487d3127c383406f872e01ba17ac4e505e90eae26e89c4874711cc7e34179814205e20b3c3ab02cd0e860238ed6873f18cc2c0413b876204ea0cec0a1033901be1d0806e85ff0e8c1cf82ff0fd105660ac81f6844308143d541c7856a1de2042c6fb0e321b4428b85130aad0096012862709de1a143018f2f0ae2071c1a78397010a22f20e3c68509de189c3018f2f038e47842f3902704421d8430a83e9053e09742a789028ae31a1431380250bce0d1c27786030546284414890ee8adf08242cd43ff80d63c5a1b0c06b04a310941f6424786c2091c1288a6c87f713bc20687b707db43ec89583a4868b0fb41a2893b07fe244a1f6c8ef11da0fec47d431b87da0c6a072c40d01c90c4e2b789b313120c4c4d1456f8ade0c5c18a89848adf25fc18f899e8a1f015c054810d2082406a212c6ff14550fb61f683e1125d0fb649683ed12790fa63b8875521450a361468e6287ab1bac78d428da73a29646924223844628c41f48a5f07c2299a111c44d14ba28c2072c09321f6401a012c025014a189c27780e504461a143018f2f0a1e0a321e8c3d107aa0f441c684391e32109a1e8c42508460eec78c40e5804a3ce401284ef0c061a143138f2f23c20f4434284ef0c4e180c79780e50a1f0e5c45e43d1861603d428f432b80c213948ee8797019509ce1578e6084470b3c5f641278e3e0f42072c0e5024e088a072c0a509b243ac03880e50655020e11580828447029426c90eb09de189c813868504e5049e05284d921d615bc2b884ef0c4e1a148f08f3b0445039605284d921d615bc2b88b2f0c4e1a1479d916f0ba2029426c90eb01ca1a1c3138126866301440e692ee84e7180c195827314210cae2778603038e127438c857285fb06f478442f780a2070c97741f5836607d2111c5d1032a1cf43fe419589de181c2e282231421049e325873d09de47843fe82fd0c0e17144068671005e008c0cb80cf0179039605c81951ddd00960128e2705461a1427786270c063cbc813832b01ca009457a82f681cb0a8c09380e50d0a13bc31386031e5e409c195c40d05fd039618580f50d0a13bc31386031e5e478440091d921f63ad420580e4824f0094731868509de189c301902722460a8c09380ff10160aec16c8a1104d62422093c0251cc60aec34284ef0c06071c81391231e86186c15283310656049c287831b922624541ec891684a701c485c402584a613bc319804910020094146c6270d0a478426a84c516aa23e2129d123051a31c4146825319ee00d41518d5d0d1238d4813925d05ca3914114849f0f321e6c762878d0f0e20b47d091dd063647ba344cf6324ba3912129c28d0d120a8c65b877510aa33bc2d9803b093e1d8c115915f24b6427466d815f0a3a332c129903c8eeb1dd442ad25d19e51dd62d984e10076127c115914b2472457c66d81e3105e057c408909d199606ec3ce4689851a1a24151855f0b661374277902724ba180c1728d59038e2adc1144689806a0a3424f90a909ba16cc8b08f57105e20b4156878d10223b148178f3124b612140d081b50a3a171c15190270d0a0b94327916f045234cc6a18d5702ee46ac42a428da2462aec3ba828d15a213bc31980490c4e409c342860305ca3cbc26e840d054612648ec83a51892017c065936b0f320a943c692ad19250a3655d87750c6601241468ae305ee409c92e82e51d0a475411442f789de1edc34482f695c7409c1728af0851b1dd45718abb0eea127c14682a31aea4cdc85f4ae3854649746c2428d851a3d8a56fc17723611dd63ba82a31576448c56f8aed09c213bc5714aed89de310c30192ad038e1e2c3a98821135e152426e917c8f3b11dc10842f785ee409a3bacabb054613bc26e85b30abe409c92e860305ca071c3a9879d0eea2bb47dd8ec5105a48e472b4aed95da35c23bac4dd0eea4ab2576c03f093e2bb47ab479d8b66157c81382e509de180c0e38753007e1a1492e84dd1ec6359c0308fbb0e721e643ce8df50f1a21248d4866d015e16bc6db8e61055a078c82387450ca51dd63c588210ee92bc6114870d07012bb61588d629577448c55d8c3500720a8c6618061204e1a1492e82e51a3e484424f87990f3620443c38485214a47721b1c1cf06c52aee1518aed0d0a497455d86030632171c3094aeda24613bc61184e115c7409c30182e5038e1d4c400805f135e16cc2af92110a92454a56fc4ef0c4e1a248f0863300920bdc814451f900201cc28f4abb997e018427084ef0c4e16cc2af90290c060b940e380cb156f1d4c3ce88490eeb16ac2a489ae85ef180c17b91d90a3f3ad49b54287835a3cfa0adc15b23bd09fe13d807e845707942d9914a8107127c23c803900c202842d99161229620bc418808303ce07a4408878724b612148ee851f050e09fc115877495631374556c5b30ef52aa62a49006951b) (ReplayFast.packedGroup 6 0x8f6009829104921f3c11e80770d0213740bf83d5239e20b4762841505660adc8f4830f196d105634088fc87ab013c1ff817f1fe2092411e868109ba16cc12f8af90f760e3423a88c50a96156c3b8876f212e10541ea4249847a1f3c03b84dd02fe23e48e7882d1d8a092415b868110f232e4187c46f14de25e418787b323e109267f88d05009e13748e788350fce0ffc13d8681065205fc22682492452260a47ccff10fcb16cc68247bb8f9e11fc4f380a11fe22be402783ff04f623e4696862100f20bac0088325227e1f942d187f08dcb35741508e508497429c6fc4249948225e41258249150a29943728166847b0ae402786811ece08f43dd836091f30fec2318ef691db26c49278f7491b3188429a47ad9f7e24822c8c87905be29021f2c1cf1f150a46009829107ca133c7a389cb0a6e153c916801d05a20b8c8f4855b0de2403c400838504160e5484b43e585221d541b8868107ca164417191e9070a290407f85b3165e0a8c50c8cf7186a2be430282851f02276c1cd90968b2311bc44b87710ede1eac39a87530bb6164457c8797210249d22c8c4dd0b66157c936895d105a03fc410937713610f9634082b90b221eb43c988670fce2104226846f064e0b8c172838507ca03fa420c771200a1eaa3d6d2ad228236b23d5c61d0c260e6c30190968b231a0426e85b324e2234c4688035189d0c7e44b831e852317b4216837122061d5425984b70a7a14bc4d6861308860a7c14886030daa0e5436490970eba11bc2c887668cd71dc4335876e8027004c73a4757885a12dc22184b30bda3da450c87550a7a14bc30289ad0e0b0a7c36a4085965e0234042431f863e1dc21e5c1b50f590c7e4d892670a961d02145c1b524e60bea0cdc1ef0796066a11ec2dd11b103be4e385a71499021627889b1143215442de80850f55004e38280ef0cce147475c85db0b8e134c2169115226214bc389823d15ce1d5c2af828b1e120ab400984e510823934142831e908305e44308ece8027356c0098d8c8517157c333851d0342074c0de8e63056e1cac2c7828b107619f47628e19246636323abce491d5e1fd46c4445d80aa023422e431f982a376460987971126398c1ac81b30ead004e2718012847b199c297851d1d72176c2e39131222a2b2463c8ac5194e31643cb82b30abe224c73183590366163c14588410fa21ffc003831f0809004e33e8285007208f400948559d8a23bc8438d8881df1c14077842d096e110c881852f0a7a12cc2f6805b0eaa26b4309829f052217dc30186d5011a2b14609812d16491b563db86d10daa0fb2077c80b0e0a23b40778af519ea2bdc1c482851a5219f43668cc1143226c430286010a9615347c08797212e0b8c1cd89da81df23b4405900b0f26219c0778f470a6e48b400e85c710023b3c609800f1c9903be476880b20161e4476e879310ce0dc442a855f112647340778c131c9a376400781b11f5d21561b8900b0f1e1ea43c987d110ce00d47248c051baa0a1400783890a3a3abc00a8855239923be33e8621117619d2476c80b186631e45628389255a00fc65587930cfa1884433863f1f1a171c449922d194d22f60e081af2491224e391872b0ee211bc73140139d9e495c0098864910315d44e582e306e6246c48f89130b6a3f3c8f3485593aa398a007c55b02be05c400785c70c3a1f4e1cd8ee48eaf163c3e980068e0b025c382867d2246304c1b0c17f06c11c164fc8704874f027c6ad8d8d074e4ab2382c7cf02fe202c3828af506c30d842ac4705809e0ffc13d912302fe0dc453091c50f2615643f38361064a2c941758c1286c345c402783ff052e01ac7f886ff0a9a289c7c087710cae441478084b306c11b567c086578eae1dba1d3c4e32195093e32b87050e02479c36a8963074e24dc127896890170acc15c8cf48fd30ab436047ad8a02274c2e389ea87d3180c9b5861304f6171c1f4479788de22020cac19511311de613d936a8eeb0b9481447619f0248a49ba475582e215342ac4713885a03be206936b05560e2c1c4409789a603bc04b46e79f021dc43b790970cd62d7a30bc6030dce4daa289cf8124510a8611b827b05d60ae441585c70c2e17dc48c886d10ea1e343d08f6c809b013415083fe88d30bac48c445d814a134c27886671d7201c424c86011362144c2a885e9010b1c4c3b38717010a131204bcfc5012e4bda1b0c7b706923e4c2a586050c021d043b8845d08d20d8221bc4cf245a14dc7a385db0bd2153c37882d10da10e2640089af0c0613bc00e86ff0a96184c31792b5201d099615c867d0c420bac273882b046e3b4c2f0912725661984132926b00c610dc1c4473da2f244b238fc51d26bd1c5609787ad0b1d1bee07186fa8e0f103450846fb85ba247236dc303142d1b3e89386898f420672343c041057245fc8e2462b82e627fa314c6290c5626f2342c06f0315174634285d119b11a160148d2d034e33aa329c03b093e4d22327c4d50082484c8d182ad0342193c32992c08ce30094684466d804a39c2166c0e909120b34581465b836a260a240c49f1eb10fce14292a084370c0c494410786b206bc336878f0f521e2c7618ec50f261f440238105025204bc0838481000e0fcc10d8f1c844b00fc112415583ae0552325c4dd1c6a33bc2af80410822471c0d58da702ba378a11fc23f1f41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c13d87710fc61ba41728fc92051140621f813d0006140434085b318e214c624f8a748a031a04936882f10223d442d982b30952173489686452076140428e85870a62074c4db4531a0da3152253c2b30b9a1884828413d802639ac73981f11ad204f42af843f190e2ef42928e77053f180c27784a70eaa4dac30a840d0c260a7c2f586d48a4b11e43449086827b07c46b4855f03e210fc05084e5027a398c713846f21922ef45e08e770c0613bc30a840d0f2e1eac2df8a10827b000c27280a10abe11e41eb872b269a389c2e6830d1cee180c6dc88010c26186c02881cd02ee009c09e430d83660c3221fd1c900050a463b8843f0ecd003e7db90bb03763d72001c291001e1a04009800303e2149429885a90bf6330c12f86d7224634b22d4c5310a4a000c0f88291001e1a0426e855f24da20bc4168f51102216a489185728b530a4c0bc8cb68ae71cf467d4531809a0a42292c00303e20a4400784dd008223442d9804d0572484c3c7881322460e9c64d86e4874f1cf472840038026000c680431d91b6235c84440038522003c00980031cda01dc34084dd0b66157c936927111a620bc4168da90f1a20840b992af063a38ea001ce6d0572027c34084dd0b66157c936927111a220bc00480030f1a422430f92af016206ac83883a71ba63a6c4f88e12874f20b4410806b09ba13bc6b3914505ca19cc3a98aa90b550a46007868109ba004c14883a721ea149427685fb0ca630d2292c6810572484c48e879305c6219c2378840874f0a4400786810026149407f88b711760e9c6798d1f197e30c415982850a6a018444d86cd0c3e0b948148d22874f004c00782910a4a03fc34084dd05720e9c48e85b305c6391423792ad0f26219c42045258d0213742928cf31a3e30c415982850b66157c9368835105a1f9c4108329064a11341728f7503c616bc3a9876e8a4b01c4278868109ba0ae41d385b31c8a328495682851dd61e4c172886701b221021d3c68111a6234401a8c768523003c340829103e243d41d384ed1a090e9e34084dd057201040c3891d11a216cc62482a10c2e32ba148c00f0d02004c1d380ff0522347c276c5b312b90a4607f8681057224741488d850542185c75443a780263404007801305722cbc1488bfd19423e843c9886714320a8c3aa86050ec23aa2148c4dd0b66234401a8c84801f003c00982911cd607c489180b919ea330469292031a5102e60f8880b24261e4c3c5878f0f22219c4098edd017239241498eae817311e42af83a709ca05e42bb86231c9a386405c912d26663762148c04d001d08f61878178817306c487385230c71003e009823d1cd611e40f890f5001e33d46198cc1050a14940308783101e08ec586912c801f39ac4058607238a1e2c3c787911ce6204c76e800f18f2173489690e70a3a41b462c400f8abe027c4778ec508f20a442768177001e139411f8fbb0aee188c0f182e50c3e40a405c8e18801f356c592800e89db36ac5a6800f801e44b211ec013047a03fc2768d028a4b34942af8cc100c213940508ec510aa1e940658d290c3e1dd2276ce6b013e181c8e2878b0f223b7473988ef09da321c2af8ec5057211e40bb852509ca08fc7dd862303c60b9430f82792052100460a87551f6d14965928d8d0eaa41b427784a726d6103429885410e0913b66dc82918362148c44992fe847b004c0f88d1d1d42181c8e2879310ce0a8c44991cd1d4902e60dd820e80270a4404b829100aa3d1c14884d3047a303400987130cce14bc8988eb90bb617a47d584ed0a4a19fc7598e531bbe30842d987971cce0dcc4918359036624cc50f80b913491496297851d0a4a32b45698c5d14fa1e5c4b245258a5e147429285b314fa49b40d0882f209e20f42c481378e461dc4237820b04061cb409b8a648a4b305c6c78e4f1d661e5c0308285124601e2148c291047a303421b442f8c061c1a148c291047a30341b043d58ede425c225821086f313742d988d31c550c762378a6f12f21ecc0b283b10b5e3c54404842e852308f4606801307aa19fc2d4823d063a399c00983d50cfe0a44606852501fe15cc2af8e67056a06d41bc851d22060b8c48d4525856a0a8c7598cb10abe06d43ab83791ca6003e28e800e863b004c1ea867f047a0a44606852501fe0c742d4c3891a5d0c76009867f047a303418e857387123aca18ec55f0cfe11bc1b883890ee2253c6ef8723063a3b82292cb2f092728644d88601082b152c3cb43d5802608f41488c0d09ba13fc4178835105a1e343f38821082a399c1ea84931cce137495788ed186e0b943ab8583254e33e220ac013047a0a446068415092703fc4ae441589ba1054695875711a6393a20ac9b10a92137427f882d1042157c2d5875312990f566958cad056a3e821becd071cf249c46de4291802608f460685b31a5632b401a83710712376c759867f0522399c1be82b501621e4c3c5878f0fa23b143d490871b1e1d5c7278285001e147400a42919d6611bc3b8876f0e6a4d8c8bd8f7501fe15cc6c7423d847a025c14840038006002429a4291847a01547a38290861f17842d4912685230c3c148823d0026199c28e8eb90bb6171c26987130a5e1a041ea85b314fa068478482ad05b61b045e98bd50f2d0f563408d6b0a4a1b5c73d430f88ba08f2148cfab0479092628084931215) (ReplayFast.packedGroup 6 0x93e001900102cf000c4e58167001e1a040f8836921ea0a84340824f087e308a127c681116e137423c82b90082061c057891d152e2a6c54c8c450f261e2c14f886712ce313412791cd1d9e47441f888830e521724473436982ce003c0f88003002601348f482e30d020da465b8cbd0b9a29148b8817b0dde20146594369808247a405787930fce1a0415082e3148201dc0bf897306d224d4535899903f6082425689c7145e28842d387b307b2293475d8a2886d305fc47a8681054247a41718925038215b40888fd106d607bc4cc8203145e0da41d08d5682cf000c4e5816721ea003c1cb83a2875b074429d81771e16155496c820e87471a044a9849f185e0adc3408fb2872f43d43408fe682cf01340b3436b838221c41088f77113d059e00781f10006004c0b390f50d02272c150c2e323d224720b3c2a102ce075c3a3846f0eda0b7475e842282cf0b8c34091e9123a47a40bf8973072e271c7ae81fb04064d5c4cc8a2f06d60e84510812302ce33442e586e10d0d0e5e0bf8973148201dc0f181e70b4e28d45268ebb14520e8c1048a2f0f660f7c1ec8396874705fc4b989991e6a11d41b58a490a562882150c9cb038215b408889250d020b8c8f4891d04d2271c0f7820305c647a43408a2f1332225c1b491e90d023f441d08cf100d60a844008e4087430fdc1f783979496288439f837286d347a434082e30b9a29148fa85f50b7a3fdc30d426983c63f7c0e089251482169c526844521263cd423a83fa801f003c73a41858e66045c7ef415b9a4e07c46c58e4b255a1e2c762815b03c6449c0c2415b9c9607046938fa910e2375c0ad920b0e8e11bc76485ff0d85056e0108e6305c606bc924927907fd045e9ac877c803f135c2b6916b0b36147439191bb2259003e3598003003e075426b800f1396398c15b815b00a6030c643861704d2045c609831988120c3e2ee82ff8c02184a0b8c2ff12b5056e00189cb1cc60adc00f84e5001e004c0ad803b00c209341348171245509a6096884d0d9905c63aa89cb03aa135c08b8171081109361c583970d7a0aac99541719cc61aec30080912656184c40b880f04f6171c12685bf0fa23b1405a80cb05ca40a472693111bb1045e37f89af182902460ea80a50d76180499586130b8e093424380b50a3a466c80a855b022e1264048801d04d1056e00189cb1cc60adc00f81d509ae003c2ba801315922b1463c84090b9a16dc35d86012656184c13d824d016a31641ac83a1000e1294286881b103a219442d884f052617e42da8a62803f000c00790f502b6007c6198af502e20a7c694417180c219f4310852505d6198c2d0895c803f272c73182b7044e0104057878b0f1e3b149228787190e08fc03090c7210e078c00f81c116f60a7c70c401f8426083c0af8171003e01fc18a88f712ce24dc0d783ac82b743d4405857513961e9c17188811236247c3698430801f0134001900103e2448c0078cc119ea34a405084e521920a4c4308ec510460c3a007d123000640044058041015e1e3c409800f0cfa1cf4726400f8006400440590010aea272c1718a4122e2292428e843b0d61000e0098003001e39ba09bd08722923b62007c003181a004c00789071d5a043c656897b07d23aca007c5010b6613740f88003002614c4007815b063216cc606816d053e04dc01d849f0ec6452c8af8483085229da09bc1370cfe32c20adc1f10b6613740ad831998960c6424f92390b8e20bc41888110f0e4cd41a5415b981a16cc3aa815b15a60da44ae867f19624dac301840d0736184c7c083a322b6170c10b8aff0ab5056e24f897b07d2056c72943698eaa2b4c09b867f196213bc9b58603100210341cd80910c261854013801d08b2156c1b49062826f16cc26e855f09fe2a1c417883d07723174291887b0b122a0c0d08136877304640bb897902cb05941dc87b90b75003e2d98c0d21ea003c0b6c95d0cfe0a7c4a8849f1961003e0f890f50b66157c606875512ba254433f849f19622b4c61b936b081a471c1cd82ab18ba05b4007453180063034009810f82fe15643aa917111ea152c087817f11ea45c43aa91231e220a5c7fb8f810522195c1ea81cf1e0114060018e74821f0f2414890630c11000e009810f000639b209ec2a31ce1000e280813d0b66043c3408013000649b4417883d0a623dac06e8a711cc227b46fa45319ace1a04936882d0abe13740bc8bb7053e39c2280c55f027a16cc087868100261374001926d105a20842808d6701ba4a62280c13d0d0249b441a87e7105e3d4408780130a02389464282b3050a0ca422688408a031a04936882d0abe13740bc91231ce110fe24f8952821f043c21f81f1027a1a0426e80030b5a1404624803b0ca6127c7a485c709fa147416a88308a031a04644803b093e25ec94187791cf5043e09e80130a02000c21f86810b6607c40878531121d043e2af847909ba1a04936882f102220b4029862302f2187c2c385a903a64a7425984430f6e043c2178c8d236636fa087c41d02ee27fc08787968b532ec414f8e688b0f1a04936882f1ea220f42d980530e563e9c4f6890b130614740d085871b7e2cec14f458782ee04fc2078027100237f2280c0030b5a10fe0f8813d09ba140421f8e290d020acc2548acd15a231240c48caf0eaa20044d7840d0c064dac7c0805f0a96)) (q (ReplayFast.packedGroup 6 0x14dc91686f10a9e3ffc171838501fe28642de8221081105ae07a8d0b17b2323c7868fa10f26219c3aa816b14320a8c30287611d1105ae72a8d0b1e1a0d346e081af1ae203fc00f816b1c0209b44f441f782e23fc40fb41fb8dfa126a0fbc17101ea045a0b8c17103ee343c68582030b66157c72a80f505420a8c3ab81fa854316cc07a80ff071216144ae42038b66157c72a8f67224607ee67782e30b0a344c15e831c83ef05c407a81f71e1a395405f8e8519263e843c9886706e20e243aa8dc51d2606bc9ba91130e46171c3b882910c3a184c23a826e83ef05c407a8e55017e0d8474241719d0634347868e551d1606d439580b10f223b7497f851d22060dc42ad82e31c66370c94b835913220814489416b870a185c17140138026000c0b381f108f203d40b88cbb014205ac87a8c2d093e07dc66f8567211e0fa468941f7893e00ec57784dd038201a440884831db61474677859904861cfc3998443022a1b420b8c4dd03e211e472a80f51e1a484c3c5878f1d8a204c0b590f502e206840e081f71886351c0c391990c6a48ea0fbc01f18ca127c92d9107045221ac230895482e343d478692130f1e204c3c38171093e466492d81858b8e0cd20b8cf0d1caa0e141a682e30c2e314c64b81af0cf623da034c49f00d105ae23f811682cf000c72c40ef8f46484a009c00301ea004c23f810e817f3c34036c55f0b660a2a009c0031cb207c407a90f5002601b465d858507d230b2036c67b1caa3c3490987910f1a3b74417806d10d6458471a829f1d2501b624f84f71926157c17d4013802613b4687401389ba3954786818719261cac32d400f8e56260a001c013001e39bc00180ef00da272c7d8406d8006272c0b5806d002602fc0078681000603bc0ea84d702ce014c2dc88b3055a32140b883c1060629540c28b21163e0c620c2c68100c2226c8c3921100fa1e7c4ba887303fe27240f285a70bc2384a0b8c1d500a6185c45941678d0207542ab82db03ee059a0b5c00301de135c2b683f5000615b449280ef03aa135c9a290f3030a00847b088b303fe080c16d817107a903be00189cb0026003c680800301de004c0078139054201b4340809f05be164448e88db02d602c44cc878b03f6271c2d191d1027905ae2ba83dd005214ec0bb8a3d12e605ac41c888525c22922077c2a100da003c00180130ada070458c81ed02721a0416f8f4301de1642150c003139602fc07f800f002601b434081391f6509a63f388731d8a0992127c2b9228102fe02680be82cf0f0436d40bf8006059c05f816700da003c00981950d021bea0b3c36900da003c001801302cd065615982b919e5059e4e5868100ee155c17182a111b6448c0ca816719c632fc691824d8ace079436741958aae1a040e08269138e080c0ff83d482cf155c0b38d7b1c16438c0b6c9351b95059e2ab868109ba059c482899903f6082410289c7145e25cc228919d0f6a207c2514167926a0f72036c013001e39aa00fd2450f16476a007c00f03e2007c0b3806d16563034001801302da135c0ea831903aa135c0ca867f03ee364a0cacc4b1abe127c26e865311fe171c28e83a282db07c4625849f181a43d40b689530cfe0a7c6c9416d83e23314625849f1abe093485f867f00be20046c9406d800605b40ea84d7014a004c007801f02ce303426e824f0cfe06541cb803b093e1d8c92d84850a3a171c8b5919b202a090c2cc856908860cac39f827b00da22620cac00f0026000c00f816702da093c33f81d509ae02940f88c0d09ba0e8401d849f0ec6496c242851d0b8e45ac8cd9015048616642b4873f065609ec142806d032a394a195d1570656079417290291c3d0e8e3aa87d300cd0e860ea81f103ee32c2127c1d5181a137412783970076127c0fe86531e9209ec2e3851d00da466c12185990ad615a42218bdc872f075426b8ad30631093e1cb89cb049d0e5e26e803b093e07f427e8f49050a20b428e8ec522d648cc6f6424f9cce075426b81f1181a31f4491806706d6093c93c87ed18b9093e63e804715a6399c0ea84d70eaa019c1b5840904f63174300809106b2184c40b85c7130105b6001800f003e059c87a824f07420e5c606867f02da0a7c27b8cb11a5e01840e382b50b8e275a1cbc3970743272c733439792a60d3424f8c5d186e48240d7878b11ee3cfc60e424fa1ea272c2c189be849b43d44e58583138107f601d81fc822f01ac0bf8f4d022d059e02680130006007c6068117a24605fc8b8875511ea14e499582971fee3e04148859307a9007e007800302ce093c08b801f03aa1a0426e81f1049a00ec24f8f490a3a466c2cc82430e7e2c4458984431ff1093626b81d503e22a6454e8318803f000c0b3801303e2003c127811703aa1a0426b89cb06d6007c90c82db049a28dc033849f073649e46228f0307c1045e0018167001e075408b80531166135c2dc81f1044e1a0430b8303061e0e5c204834f06a244d45278a5113463c8452b439791ea082c44b41f789de10bc9c8862d20c2090a08bc0130006003c0b3824f03e2075426b868113960dac3aa824d003e019c1cd927903ee486416d8f03146e271c1f0849f03ca319a033c61b241a4eac3008b7c803f272c1b581d509ae4d1400f873f0e660dcc90c82db022e0f84033401f8566173400f436b83b624d21b4d0010005) (ReplayFast.packedGroup 6 0xc3e1758d0885ff0bfc0b9804b0172024489180991e220b8c8fc827b0c1e45c4523851d061e34ac13a8cc2861f024433c92130d620c3c4838e4f263e3aca187c78f102617341d38b9f04d2357217fc173009602e4048867905be0a0c03580991e22216430891710a3a434c17f8e670b6628fc5218a1f0b9a3cda17fc2ff06f2341a17fc72b14f249b2141c87920ae341a05cd1c9017109a63c982690f1509b63c78813225a09b46ad427d90160ac472540b9817207a6348809081730244032867905ea02e47518ea5012e188468e8d8305d6139c41582370b8e09ec30c85f70cc221b443a878d0f42209a05cc09105ea45c40bf851d0cf202e46938d290c4217544678cf481732f9c04882f522e214740bf867900ee01ac7a680b91816303c6c58e4b1d624ab4158931f0f16478c141827d1d8a129476991271036018c0f487ee85f7073c11042f58d16024214bc1e520d646bc2c6428787b636da10dc3c1043509d667b81891a5909b63c58ec50f2621cc3f38b971736448c1328e4c8443484c3c788130f261f44025886b225a147453f402782fe3d34013862a84130bac73d42039aa235041ae8d8082df119c22d83a48137188485a409180ce427c0484097965e05ba048c06b02fe019c01288f50ab21d542ad832d1e9a152c04d80911e2221642a0820306aa0e5404b909684070a5c7fb8f810cae3cec0c2c2ff0da1026e0bf88f509aa1d0c3b8876705221d7436487191fee15bc04d41679b924cbc74941179b0e374c8718e12821f04140d29316812f012c80e820921a902460bf855b0a8e1ae437580858522023a033c003000e016c033911500ce3a3407a82711d0e400464a81d509ae2fac20489cb1caa02146e380910fb6381a048c6bb0d9600ec24f847900c2135c05284dd17d615b48b58fcb0a3a3a5492d8f49101e204c7628627106203242d19238810b03140ea853b06d6090c22140679d1a03d474891c9192a019c02a84d30b66157c05290771d72199c6e386ef0a3a14bc0428d77012e39540d9858b012220ec0de82871c0d025e5f58220812301842d9855f14fa162c461883b0c4e0e2474a4067992a3a342d984dd17ca2fa41388e87010608ac24f9239007638dc703882f22be014c408815f213a496c86e8dc680b7001c00180671d1a03d40488f471fe2016c4e58583040502467468d1109ba03d41388e87018a045c64a90f51396024470383ad1d82371a048ce551a2201040e080690f1a3e849048583140e371a033c003000e019c7468e910b66157c68884dd01ea0d8464a809100e213c404b90b911da381c7f98846812f26c42a68a1917d609d47c0866a8123325468880f51aee03fc4ae88b506e20e246e38e9507f246a2033ce8d1d2216cc2af8d1117ca2fa407a82711d0e471c6e38177021e325487a849f22963a043d740138d82024453e40078026000c033800681230ab4987406780aa134c72c80a501ea025c0338f4719263ae4333853d010a35d405086670a7a14bc75c85c700aa3d1c26990771b8a2f8c7d58389044238d41b98e931caa1b641ac867b26e61b0447088611d8a47442d18a3880cf3eac07a8e5900aa199c05284d31d7214f4042852f0a3a16cc0338167012239520b3c5b30e56162441d8edd106649941c48d79050e3822033c6670a7a14bc75c85c709a641dc07a82fd037a0ab43608067012311bc44b822080cf39541b983891c7237241ac81b31349001e13680030026396407a82fb00ce3a144e58e5517b2135c0ea84090d76323c18c860126560d347188a190c2609ec6e082bd1ae2171c2df8359000e1f2c2868ec510ca48cc9b98e0116723a22033ce5909ba03d40f880670122272c6498d75063a059a048c49f1396324a033c0911caa1374640803b00ce13ec417883110221e1c92d81850909019e26e8067053e0c3c18e8e9303aa0bd218ec03b0cf64c1c3298f491062171c4c942f59d262fbc26b840880cf11e418e80671aaa38e405080610c420bd49834067857a173420188b91d2609ec26b81d500cd0c761f4936b1aaa09ec35140919caa127c55c8c930eaa135c0ea8409069a0c646298c7300ce01141ac82bd0b9a09ec1cd80070fa2143440b886501224dcc85d83fb192d0bee001826d1cae39642c09161105e20c44088787190200ec92d818525610a863aa829f0c0610343098f810b863fec3b8426da392004a110c5db0f2d05c613c8f8082cf0fa474940e5a4ca3d548c140138442059c00980031396039468785b305f6342c4e58d0f0b66157c23780f5054205c418f88e304d90bee61690f5093e2542072c0030442059c00982fb06e211bc44b80f5063a37142498c9308de225c07a80ff1aea3b0470281bf2176084c0f780e5212d0c76237889707ae03d42d9831d092603fa17dc0030442004c237816709ba03d417d832b03e23a146e085b324e20c7c2b2432b88de0f5c07f832b1d0a324c6e28d751d8238143b8876f07d206fc39a917b04250cae2d9831d929e1154403888725b6257a17dc09f09ba073c0bb81f7042243d407f81ed191e3a1470080350abe16cc79881ab05c2104431b878a8443004c001822084db23948448d128443272c11080f506c1088607a810e83ef05dc0e7821682d712cc25d83f48027000c009816a82e30a8c2c2416b83ee05c472c816b19fa03d47868203899e))) (q (q (ReplayFast.packedGroup 6 0x188445088a50a6907a60de90e903d239bc0de899d01e2032626f8d671c4a398403084b910c23b140648477173107a60de90e9232a0b2c01087d7096a06640f18e6f0cf6137c2af926d105a3b145b780c91acd02ee738806d01ea02ec34784f5004a15d427787b7054102ee16581d30175068e07a817389de1edc38d40bb900200740618173017505fe0128e6e82e712dc205406d9a02321403681731cc105ee0bb83d482e706d401a839880db32140368173065a39bc01a86210cf6389415f815a82e703d47388bb90e3505ae34a82cc82cf0afc310867b02b74a447c6406d82b601b4680412f8c4219ec7c2406d990a01b414e812f006a39840ae8e6e80db13d4336936d1d363aac160806c82bb19ec1a0415b82b60b14353415b9a02056c0ae84df1b6e39bc33d809882bb03d4738869d053d056e3a28346826b13d4336412f8d224d0a083c72b0b9a44b40838817095e41e2094c68b00cd041e41f912c8123191432085c7095e3ebc248408b826a00c2027c005009e02441ff860f0c22022a031cf85095e0a2a013c269049d00160488691004e2f9c0028e56804f02443488005004e35c474180910cf205fc031806b23923d346858e3107a6041c01f86df0345018e0bf8005004e3a0c7438d7100ee395403591c91e9a342c1718e31077e156c05f801f1d0a38044f1817b0a7207043374027a39207a4013404d835637c2013c02700c60134083c2dd0251009e0138479000a024433c817302fe233c0bf802700c6001409782711aea355415f85cd1e7a34dc0e78106825f024433c812f1c6a16cc325412f82fe024433c812f2246059c2ad8c9b0a3a3a448b38dc6825f05fc0e781071d2205ac0ae882d0aee381a083c2bf0441009e03180051a1a041c0eb8005012219e40bf812f1d1a146c0134107800a3a2c686806302fe041c097c8cf1c65041e0bf80051d1a146c15f8f3d05f6370a031c1e9020e04bc002809102fe018c688815b119e33ba0adccbb09c219e49a3406382fe233c0208005012219e4717875900c5041e04880050cf205fc0838d1100d6448c7a68d1319de156c31080470db2173428e9396820f056c002817f119e0b8c71792130f1e204c0bf8e5500ee156c0bd851d0a720dcc11a8d771c6e371c1ac8107035e26440e08e06846b44b4710415b825e001423c80910cf2056c0b9ccbb1a22343c050912311b2344a0adc17f119e05fc72a80910cf238bc909878f0f1a204c417816b0cf21a2c2ad851d02b505ae9368e9082b701048968e35068238e2097c0051cb1038e3ac8a8b012f137c6bc40639aaa21ac1384027857e03ba002c04d0009003615a8fe8800b0034002802720023402013c09100ca025c0028d6701221a440488005001a400401391231cde0f4c16e812900c5009e7358005801a038c0028027200233b2013c0912002038c6819123200232e468481890d22341a002c0910d22448c0138041001a4004048867904020b740578129000a354c7168e2b171a2e24134412983ae05ac905846f0e8e0d247c98511243a109c30086f31e261daa013c02701c7038c0f8802515c1009e00680910d22009a08bc359035e04a2031c679200201dc8b8817b0a721cec1b980af0eb21e4c25188731036216c031882b046e49ac23440639d36391c08b88bd1ba5001602080af0f1e204c3d4807702fe45c40bd85390a3a0dcc358912d0b9e399c031831f06b206bc0028a23025e040c3814063815e1e2c762815b263e3b4c11a806312de1c0c511415b9bbe06bc79f92490382387a013d171069a1474800802724261e2c761826d02b6362c6eb90d11c2d02e615c86b0804f202c13e8d26801b4724006809100ca025a006c00d004e39b2025c4e124da157c0bc882c804f0034680800d2246012c0f480b91b0e137c04886791cde0ae40138d3b013316cc93840278cf2009a025c1e90172448c00680910cf239bc025806b057205fc7a6873b0551012e33c804b02e63c4404c827b046e391c112c5b30449009e0ae8d4b24da3d54825400d85ea02e4048800d198605fc891869100d634ac7a68274801b0244348912301720bd401380910cf200346c88907193601346ae400d809a097c90982ff0f1e204c3d4878b1d8a1e4c43987e7008213840bf91710ab2147428883c920c60c3c35891f124220c9419381e3001a09ec22682110c321dac0d085f70ea604bc33282351ca10bfe6ee8ddb193636b217ac1e905fe009c05c80910cf20bd4026832b196e331466384a719650cae68380a108f216cc936855f105e4224408857285ff024434880910cf202e401382ff009a448c18f81b10a4629f218fcd331a82326c69f42ff809a0bfa18cc2b904d202ba17fc0b9012219e401382ff08de448c0bf91710ab2151c28e851107921bcc3b590930842068453e42ff808247e4154c5b30345009e1548173009602e404880271986448c04c82750d2234aa013c0910d220bfc01380b90552012c23c80910cf2097c90987930f161e3c3f3881302ba0ffc891827b064a0c3c26e8d91120e450c6a6430f85d60e9c75942a983d20bfc01382a905fe073c0b9804b0172024433c868b086611bc10881e307fe09ec1008cb9061e44fa154c1e905fe02e4048846f039e05cc0258065004e45c479a851d07fe0aa4225876b0e46080490987911dba162217fc1e905fd) (ReplayFast.packedGroup 6 0x26c42a58a190c0a18042fb8ae7030202ec1b881b905ca01340d3816a809b0b9459780f503da013472a8ec90e82442c8ad416b817605aa026c0bb009a05ae0b5926c837313c412991931eea07fc2ad851d14fa069e2ba81b925a9060650c8601165e03d426892f90bca28920b5c82f106a1e34439902f1a262464688404d836a09da003c00f000e013426981578d161c4a061c845246502f627a80138cf2019a003c00f009a001c05e80131a8e35e46bb867b00aa134c2d9842d1d7235542e383fd1caa074c3f480c2802735dc6bc82fd055a093a003c00f00da013405e81571d72199c2e3851d09ea004c7048e95246616cc762882d09fe19e400340138b6605ac703867b002505ae27a92331d8a019c416924082af003c05e804d05fa3ae42e382ad1cbe16cc3608e5c817b426c026409789c213d401285b30abe02f405d889c809b013427a802502b9013604b806d0b66055c01a816b01760134208416b82ae157c2d9816b1a8e3cc40d587911dba4bec2c5416b806a018439c90fd25f246146cb41579976337c0f292330f323b143de882d20d649b466790fd0175025e0ab809682bb1a2c02d415789de03d426e85b30abe358c0308801135e180c03a87b70a9218ec05e8a11105a2a32072c549017b3b1441080cb013316ac1729222812f13d407f809700da03d42d9855f013200d405d84ff24e2104441781a10f1a3e841818201085a09e425984b50f6e1eb46d940bb89ea19e402d40999976344c68880a1116a422204bd0fd25f2147467e91671b6501b62708096805b1a647ca400f805a01b4007808b00da00b404c82a3001d026607a806d005a003c074848925563bbc0f18099030226c42a480bb18be2ac463740bba55603a477781e3091202640c091931362152426f816b01760b9450c85f7123221bc4248244817731b45568c5c81334aac074857504e9003e07a800f01763232007c00f2136015426980f1017a068404c81a6801f03d40078c2a813319ec645400f801e22440ab8a8f0b66157c072809882af19640cd40e580ba19ec6368c7d0aee00fc82c40999896039461f405d813e137c2d9926d00ba20b4004857723a231b202ec4ff105e1e345b28c62801f057426f800f00ba19ec097809918a901762ba857100ba317401e839880bb01740ab8aa504d901762af85b302ae15d42b8847725f2455402e8a90801f05746178c250366061461b867b001d0576615815d21fa322a0aec12f190500b6036802d02ba022c036802d02ba03d41438071161e11ac32c8768830314fc244818106c50a1e2ba80e909124aac13aca190442078485d422180b214fc87e84910c1617b49bc41a78cce147453e415d82ba069c12c9099055a093c6b641a782ba199c28e8eb90b8e069c33d81e98b66004a0d3c05509a625ac0789099228e02f40d086670a3a36f453d8dfa82bb069c13a81e9044200d40ae8d64844300d40ae867b09be01842d98739082206841108f891be507a665c867b00c233fc39581e9130633b40d985ed168e33320f4c6330aea00e40f44275834e03d413a8cb900c2341c97c90fd0d2a051c28e853d06e633fc6668ced03660d6457586290b66157c53e848b1076237c313427d834206cc0d68cd71f1233a213ac1a7006a4a1c1b8872304420b82136c5e5097e2652110c1b1036a36d20d3c1a7044232e407a867b0cb20184936882d1d8a429c66e819b8d3a066a110c09f0cf6188434e8220834f03d426f8891034e341c01a88910aea16cc20881ab1bf60df408683e4834f224432c867904da3314943837103361c8c66b81a719d109b644885b30336157c01a928706e21c8c3528269835606c46d0419b88d64a1c17c88970335093e2d991fd1d7108de163825883d312e443281678f0e08d2090c0f1114d00de01a8166805b01b401680368117286403880a709a6015409080df0cce02f42e0808b1ddd055e97d9166805b15d40f482371a1203a48c982f1255613c403880a709a601540909339005a00c40ab89b0846f03a4955807109e23bbc24b81e30a9208dc3c58821048b13742d98244846f3cc46fe41e981ea035201bc06d006e07a406482371a11066e39a819a846f2a3c11b824f006a06c41cc4235a50e1a7423b876f0e1e3c043a8855b0bd2057c13f93a08337066c99184b50469093e27083711b62460c23b869d250e1dbc3c587910e461d4c4108edd0b66157c2c4871f0b5508de07a8e7d030b1a5497c85e50a7a14bc23b92870e62225c0c2423580424412110c5b311ca14d20d3c1a7052d07a603680370192331c01a8399034206ac0d88d511f123502064c0f5017713bc3db868f0c0618ec797851e806f03d484c8037017639f201bc0f1209e068412c82c700aa46542698ef912d600dc06480bb031a36fa064c0bb1bf900de6a28d351aa6041401b8d650e560d64333851d111a162205dc4ef00aa1a3c30187b70a3e18bc797406d990a02ec03680f501e203247b581e91bea398411082371b6e137c2d98eef03c638fc3bd42218e5618840d684df0b1a20ec93b903683d303c48ca82cb03a600743eb8b0f09662ee485d8684819307a411080c91bea08dc11a81a1035a43a47334237943a39ba11ac1e91bea359c0c68db6819308840788235034241cc06442358cf6003c730422183d203c450981d30d5239bc2ba82870cf6)) (q (ReplayFast.packedGroup 6 0x395424f80bb010202fe0da857c810303ec0308e550076127c07a8be317c202fc70280811b8a48240d7878f2652436c0a5c7870a3a031e2e386910695020608c8177009a020499e81eb0a1e2a0205fc1e5035243da05dc49f1a1e16cc2af80c3229607d466f81e3009a333a034c01b000e13d487a847f09ea016c33c80bf08de01a4688824104e101a627a805b0cf202fc23781f1093e07dc05d81bf00d235d44f98cba817713d402d8679017e11bc0fb81f1093e02ec09480c6817f13d40f8849f08fe395405f8e911a2209c45f48be5036a1eba05fc49f017e138403086b7230e07f441b84fd0ca6098c1da882f105a173414488111d8a1f543ee90231e2a10d40a592f317c102fe72a8d75017e32ea063c49f018e42a46ba82591d25031e6e28d37049e372205dcd0f19be031c66740698426059c10b4037893e098200dc01b119a02ea00dc03700364574034801b006e001c0cd82ad058e35b424f8fa3003a044c9d484790c424c1c341882d26b6350a034c01b006e457400d8037000e09d416382cb09ae00ec24f80f103aa451c0348113090614742cc8723049609dc73382870fb637b2143ce6706b21f640d28dfa84ef0b1c1658edb1c461f6c6f0424b83aa135c07891470226092c4ac905c84eb00dc0cd801a849707946ca419b89ae07543eb401b800e127c00d8cb9006e45a401b800704ea00dc003824b08ee4a1c34e876f13960d3439990931a3633648bd8fdf033509d632c825908ee4a1c34e876f13960d3439990931cce335c8bd8fdf0fb633a212cc6210cf6137c24f9307106a21cc80b882d1d8a100c03081fd0d6e20dc8c3902302960ed417782ed1d9906360128e7a806f063401b9295017600da0d1c0f1039a05dc8a74037834600da125c68f07d101a6270803b102201a201bc24b031a001c01b8d6f093e096450e9161105e2044498400b893e11e42cb84030c42350c33a800b036d0966136849f08f203c412c8d3f0b66157c456908884db127c4a2425981e2451c0e686a9096a35b424f84790b2e096408690f3250d096626f849f1a9e1a7418e40378496063401b8006843b1e1c0dbc051261500de01d849f01e200dc12c821d17a209d416790e9143a06dc0de826c84eb307c0418e52843b087412cc0f10076127c16392eb10ee26740db909d0186368210ec0f10076127c13a825900c21384050803b093e11e45d18ba7256206047a4821d09f109d6078803b093e09d416790e9143a06dc0de909d0456365213acbcd1792020a01bc24f006e03c401d849f058e21dc4ce81b704db42740618da2806f00dc1278e2c806f00ec24f803684b30b3c50e81b712c1093e27080a10076127c23c86210cf64c1c8478f490ca620dc41788350af63d444399375202e0c12125cd6b000e063412580f100c200ec24f84791cf2136416790e90d2a06dc0de84850b8e194430f87e11bf1092e078803b093e092c71482c7053a06dc996424b893e228a0c6c1a3017606320fdc38f072207ea0c6c007093e006c0c6424189c2127c949418d9a12001c24f801b1972001c68284df0076127c2d99239105e20c44088787090a47742e3811e8303157c8b086271059059e0f1815f20b900de2e692b0800f00dc0038e56811711f423d86b4800f06040038e5b006f022c01b8c84811703d401b8007086e322201bc0f502e6059c01b80f5000e022c73680df09e2464c178807117ea2cbc24481d508e205f68ad821682cf00dc00381671cda359c26b85190226451c6db8df50fb639820b3c16700aa3d1c84d8e7882cf01540b38f471ad5059e75c85c700aa3d1c269907712d6096407882ad209e06840b38ddd031a38720b3c06126e62184762824a82b701440789312806f068c05d8036822b075c46540bb88ee1a740388b0f212d00de07a8007017639c473691691ace39b4680834d006e39bc0ad81d708d6389414e82c5177236dc7608df50ada04540be8167046505f60be921d096e0f3422181d70e9a3ccc290415b8cf600d40ad8e61053a0b049d181ec82b718843b9815a806f00dc73741678bba119205dc0bb000e059a11ad093083d059e0b3818181ea10da0b3c0f502ce06020fdc69916b5060659784f100e226c473c823503f615340c08333202108d615281fb8d2a261a0b3c0f51cf634140fd8167091107ee074919305ca07ec110c79310e64b3448c41fba30638a20b3c47101d24aac2f68a191362440c0e58551042e08840f040bb800e03d40b380ba83db2ecc7d041b9899e151481689a10b39059e07a843702cd05ae3108fff196e3dc4659922d0b8e3d1c00e8537099e4c0c0b58cb5197a0af49b9886110ca0dd428680190481066e3ed8cea82cf35ac0b38d0503720afc1b88a8f033636b47608dea83733e843c98867250e1c8c9ba8e7a82cf18cc6828035037219ec5068d911f4201840b3878e8373341401a81b91afa3644160862102b506e66828061006a18cc0dc8e9f046a0b0485541b9806a18849438723141a3e32007c5371e8e48b4168800e834f1bfc0fd416b83ae05aa0c2c5e525f2134422386130dfa180484041818bca217c3db899482d71bc44649015224900b63a2802c8177061421b8e78801f177c2f7853709a21bc439b9118800f003c6408007001e395a026c1bb02ee083a003c00f000e0a8c026407d92e628dc03e89da809b) (ReplayFast.packedGroup 6 0x11cc7fc83ea818f0cb400d867f0616008427a80c7185e30d408580ff18460bac936855f0b6623cc417882d184e20f4762912703c601344458c24821718cc07dc04901c713d401280bb936202ec50c40c7803619fc26f830b00422814909878d105e274427f40bb8a9a2cbc30286910dcd008626e8021018e00ec24f81d501763d2428e9164817719e43198049127d008601080bb01f5031e010801302160ab406381410296049c4a3805301c6076427a802502ea0a140b281fd1add059627a802506221c346b741278076127c27a8025198e1d8c09384848283031c085816501c613d4012801302ce0ab4010849f01f60cc40ba90ed037a05041014167850a0abc0b38d81062207f20bac49f1ac236c43b1909c82cf1c341578d8082cb0084009803b093e137c33f897b1e9205942918d6a82cb0ab465c83311a69056e01d84df093e19fc22f8f4882170cb4063814b0216038a0a0c763213a36fa085c4dd02b600ec24f84f5004a042c27e8f491062148c3c38dbf002613d401286c70282477c7164141804a35ba085c01302b6127c27a8025021605043b1909d09ea00946df41419b021fe46a0410b82ee004c18584f50d8e073402886790076127c3198049004a05943b1925b090a14742e38141027e187430983bd02160e6c13741659ac21d540bd82851172118c23a85c70321056e0108013093e13d40128cc70ec6496c84e851d20da33620a5c0c7002625ec6b5849f002619fc01d84df1e92148c28e897b018e41b469a41278b8e22c2084c28522e5031e05d807109e20084009830b093e13d401280e3018e03ee27a867081c713d40c640c780da037424e8eef0a92078c42882448177127c009923710621e1c26f803b0cfe3d2428e80c70ca500de18580ba8043008426e803680430cb401040938dee1be433240218026127c27a8025004213740498e9f056a071c7d091e3030e171c3c7851d0cf20b52049c4dd09ea00942d989f50901008601d849f09be19fc91b86531e92052c418401b811e006c07a80a3232a007440082cb03a61f5c25a84b3232a007401080f108d6038c95593230222024c0cc40e3a32a007416581d30fae12cc24b8499084a03c453886a908d6038c30280fb08820cfc307833881f74b5c10640e381e242ec2444093884a3ad424c84970672181413380928147006c00980070146038a072c1cf02e9028e196808f8036004c003808f0146044c53480e3821230aa06aca9502f9028e047801b01aa3e8c00e819b055a03c40ea90730026001c0718c63274a159c05184dd08f203942e68c7081cb1884897937281c7006c8ae801319150356047801b0026001c61582f322d2322a05ec80f2075023e0098c83017a023c00d8013000e03d406a8c89133a322c39580e30abe31c42e6872b061a3142071cf6b02b6451c15684b3096a12dc2848f4301ca038c64640e58abe11e4310937510c2188c62040e38d1e3e4206acc891916038c631872b035a039464680d50b1a20ec79f8c4081cb188433d84790ac247cc430883b21f218f2071c1a318c60d7462840bd802630ac0478013000e042400d408f803603d404780f110c6007416784f5004a11dc34c914d067e09ac05e830908921dba05ec69908ee225c587915b03f6494a047c0131856004c64480070036023c05e40c383763d7a05fd14d229e225c19f81df0425023e27a80250036004c0d0808f0ae102f60208398811f1a5423b817a8107468c3c88edd20fe46442c7408180be0392036c0dd212101a6474816512bd006e6408013803613d4003806903e2004c01d849f01ea01b40ea84dd00ce19e47a484fd0ca6147441685c7241645ac8cd82430b323b1439f80831ff2180404085c5004622ca041cb1724662db2040c44305b501b6009801b09ea001c034803b093e137403386791e92147490581290cf213d40f8803b093e11fc036808309fa038c416883101023c345e18ec50f0e20dc5f49012810713d40f88d131a22096465d408199763c341384069802601a400384dd0e8600ec24f80f503aa166428e8f490cf224fa034c01b0026001c041932109ba13543a19345006e333c65d806919bd00de01b81a1010100de01d849f0e8600dc2cc86791ef5020e00d8013000e13c459780a709ea009426e803b093e03d43a180830a3a14b429c8f4922221abc33c86c5011d020e26e9165034233f4040c49f006e492c8d140698076127c919810503ca1e6439786ab20b9004e00d8e5b00d2006c003803b093e020c26e80bd1e92148c6d9803b093e01440e6801309ba05dc05e8f490a3a4c64400401389ba00ec24f84f502ee020411580bf081e14740098f48817f381c1278e08810313d40f8847f010235e41389049081d020e034801b000e127c27a8025017602fc0618061045603ec0de90ed128a2d0459e80831b4d03ee26e84791c12365c0c083828187251469b40bf8036001c24f8d6300c24584061882f1062204410e8df0817713d40128ae6810313d40f8847f08f209c42d285971a8d01a6034832d003633f400d8e55000e020426e80bf017606a470284c309e205dc85b877f267a12d426081268177127c05d40bf89ba127c0da80bba3464ca486d878f0f1a14742e38787105e13f433c834a810313d4034801b000e03fc19684f5004a01b424f8e55010235d405f8cba8103)))) (q (q (q (ReplayFast.packedGroup 6 0x255c010407b801639bc27a800b000e0c2c03d80ff004a39c433f8691043501ee005804901c639ba010c00b00920084737800b1c4a002c09a800b000e0a1418584f5004a0f0433f8d671772018490892a11d8a09cc4168155007749b473640379c4a0a142eb8e710cfe4a846b3402180160084737800b006e001a010c00b009239bc2788b2f014e002c003830b0042135450c86011362152c0aa8d7f0d5e0b643a485390caa1652010c00b09ea009459780c5000e008433c867f1a46391c50c92ad0c0226c420a803a804313d40058025000e01ec3c6882f004101ee71292ad1a0101b66ac8e451c8e01a62d9813680bb002c0038d2f0cfe26c450c86010bee2cbc02485b324da49bc3a9846f0a964b0a010c00b09ba008427f85b31d51006e00580070062137400d805d1a5633140058007006201742d984fd105a2084733830b09ea2864476800305ca182c0348f690a3a09f4434406980ba0c2c2c1810919f1017601a800d1515014e3488184807700d4005878d105e00846c38c011d523a6c50c89b10abe16cc93681b50a9a181435286790a25008600580071db202ec2d98d84803704e47558d21006a0eda005c00b00360c2c0108052802713bc3018801010226ba005c01300163232009c01300760084018876324b6147486086b680570744785853b02ee1e9c02b802b027e083c7b9802f087a056201dc0210016004c01d830b00a713d4094403b89ea0c2c0f88d6e80630c2c27a86790005002e018801b00ba00ec03484d703aa01b49a287230016014c45982ad02d1002e00d80310c4219fc034806d00ba45ac28e85d509ae4d14391856d0076002c0b483f512ed01b6034801b007600c4005805d08f201ec03687f3049a319a036c06d003600c40058479049a318203dc03b00d201740ea84d7003602840188621004213d418581f10cfe002c26f847907ae0adc8ba853b021501b600d8189006101a601d800b00d2322201dc01b0616008427a81f1007501a605080310cf6188423c85348077002c620403180f6002e02e80210026127c01d84df0cfe3d2428e84f5061607c44bd80690016466c2ae856d08f223c4847400b80da25ec6b5849f0076137c33f8f490a3a48dc4188787105e2044416897b0a4634d40de849f014a01440db810d1fae017c5b780311b3e002c1b3855d043e0e1a036c621093e48dc01d84df0cfe3d24416897b08f201b4047935b1a99023e23c85970a4634c2036c4a9093e00ec26f867f1e92147491b88310f0e20bc7a8897b08f235ac2cb901f1a8641f46a44069861607c46b6405d8cb2008427a80a3061607c487a805d00d201b4492856d038204440478c37152a308c0c48c290126058c18182791f020352049c021014613d418590f500ba01a4036808f03e2308c61b867f152a0624614833b0c42070461782b7019a19043918599217614e41b782df0689023e26f8041011e010404f81c1004213d418581f10cfe137c23c8c4b152e2a6c15c8621238a23447c687930f1621cc8e880ef0e12172c2e4856307561684414900910ba0b9c2fe406d8042028c27a830b21ea017403481f108f201b461b8c27049a308a036c4df008201b4047c07b238a23443c9878b10e63b142f085a7224d01ee0108c8a80db010401084f5061607c423c8c4b187a18848e2935b0f1501a627a830b03e219fc26f8479093e00ec4bd8f490a3a01b40e08069198a1664456895312a2423c3af87650b4201ea036c49f246e20b44bd84f5061607c423c8069198a32d4310935a80d325ec01d849f09ea0c2c0f884df0f8a35b202ec4f50042028c18581f10cfe01a402e8c37186a012c611405d8042028c27a830b00d207c433f84df08f2010402e808f012a0bac049405d80ba008405184f5061643d40dd8adf00d902566258c490b662342036c05d0042028c27a830b21ea01a40f8867f00da003417592130f26030c3f38fb48127024c0109258811f00843e28f49195a148c62e405d8146008426f84f5061607c4034808f05d619fc02e8c3511e6309a02ec2eb0cfe137c23c804100ba024e8e288d10f261e2c43387e710e63b142bc80931596099202ec021195a31b42b0805c811f308c6258c49013630f2036cc23189631240978c4480d313d418581f1093e00ec4bd9237105e1e340ad8069198609b46594069a38a27ec817402189ea00940108c8d00da01a4010863300922ad40aa406980d201b40ea808f0042025406389b5021731046288c83021e318a063c1d521da279204ac069006e023a036c021191201a4036801b012a19fc0ec82d709b2008423c855f24da20bc416883d1022310462886230a4640ec30f91370b110256034881500db01b400d867f00d2008404a85b30abe49b4417883d18a2222c6414095804201440e686c702ee02545c98a3b077613d4012869107a9025633f8c410c92318a036c01b061601c4278806909ea0094036849880d30084319804909ea009404a8ad700d2055403484f5004a008404a8c390036327415a92130f16042c626924514d231ba034c32d09ea009404a8021195e30e400d830b193a4abc0da87911dba042c07f855f0b6621ec034817718bd0256063812703ae0252093c0211856031c00d867f06160084319804909ea042c07f8a0509e61a4409386471239049e3a184f30a2e1a442f185d9055a) (ReplayFast.packedGroup 6 0x26c4597854d006201943078f810fca003c31980190016001c18582dd073e137434091cf00460b9403d4031801e18cc0058007061613d403340238046285200cc00b000e003c185863309ea04a400c803100a601a4030805309ba089c018800b000e003c340830b0782032c3cc8ec51ea220b401b87f31372226c1408e71025a3b3c9ba86dd009100de007800b000e1a0401d40198016001c007830b0c6613d40948053006201f4036800f0016001c340806109ba0c2c18183c1006e032c310813703aa1e643cd86630f9a1e1c2d385a10d9e389400c8009117e0d341598285047608e40918db680db003c005800700da0acc14286cd1ce101f6029803100d3002c6b34031a22a134c00580070616055c7d580530016001c00786810062016c71482b3050a4a846b540319cf61374333851d1d723eac0058007001e1a04185863309ea16cc9368a7d006220bc41a81a1107a1f9c7848589055a019c3088e2d050a0ca419288191411016e333851d1d72171c007800b000e1a040f440538546002c003830b15cd00de0058e708063003c00580070d02473c417883d1ea2092200dc0ab001e002c003900b0f261f9c15c80210d020c2c27a801b01fe00c401b8fff0bda10b488184b3096e1edc22180531002180c03986130c32019413d825d21020c943ad867680a7402c3c6882f0f163b14340805b04520824340926c806f00dc319830b09ea057201bd00b0f1a20bc3c787870f163b143c987e710ce0ae4340803700a6133c91685370b8e176c2f486f10c7e19142008aa680a7014c02dd26d1b2100c627a800b000e0c2c00d80ff0042003c805879310e6219c15c86810c66137c31081ed239a1c8c36e8031044e10b4881808f096612d425b82e505ce1edc2218279009219743a9805b00ca4204390876b087211d41f640318016001c00782b903da171c805878d105e1e4c43391cd0f163b14843862110e61f9c340922d006249b46ae40318dba1c8c26f8659033e4aa4173844d0061014e14292a9089a014a00dc02100d2002c003800f00361a047ff82a320161e34417926d1cf501a600d802109e20a8c007800b000e402c3c6882f0f261f9c3408037050a067c95482e50856094c7ba91931432181403884f1165e0a8c84a81ff03e6113415c8633061613d41b8855b00b614dc032860f0ba23dbc4be898b07660b8c20b83d72312263201bc681175249b421b8e508043002c680800f0016001c27a830b00fa03fc01086330252002c003800f0d02402c3c6882f00d21e2c7628d8717fe300426e803707c6408c11481c10ada078c1728213022205c2034d00b0f163b143c9887310ce0ae4113868109be18840f691cd210e1c8c36e8b1f16421d5404782e505ce09e40248068811f0ae40f6900b0f26219c8e686dd10e61f9c3408919064a0a04024407d801604f4005801b1a0101a632e8f812369012619192688037003c31084df00e213c400580070d0200d480582b91f1a1e4c00d8220804300840058007001e0c2c27a804901fe389468082850d0218cc18584f520161e4c3c5878f0fce3b143c392a9089a014c0948d8680a7138403087eb20450126010800b00920a8c72340498016340427880210016001c00781950d02402c0cf878d05ca20bc7ba825303c601241518e13204a0d346e94049854600de9368ea88043002c0038659006e34040108e2480631dac3a990930cba49a442e885b0fee220c1e387011291008601c807109e2003c31084df0016001c0ca868120163e340cf879300371c8c1728873143203642fb928a802718ec009400f80fa012400d8031001e0082018c069003600c40a380208063012400d84f500620094029808e8127002c00384ff1db21384626408f8016001c6238c31194a328463b867f044901f600d8c8a80d3426c00d80208063006c02480e31915008e8868a2c8043002c642401b804200c402a8f47004200c4269800b000e0c2c0ab800b000e006c0118d6d1cfa01a473c403189ea002c003830b003603fc0118021006235b4113830b085a17b425984b700fa1a2c217407d86160c0c03e89270ba62094455892a8063008c27a800b000e0c2c00d80ff04020b746b6808f00623f0a047c30b0606244403ec2eb1cf9008e01084d100924bf42f292f9003a008c29e852f034e46dc4e6401b8042006c02eceb91432182c22e401b80e2200407d84f1165e029c01080490016001c1858ae11432180400d84cf1ee23ffc14a84c505ba18c438e86b90e2215bc90e8e6706e6088a00dca1901f6002c003830b09ea01f400580070616008402e89b12206154427880710a7a17b45a3854b0a9a089c50c86010c0a03ec59780c500923e04047830104a242541298ee905be006c1418133132e263c4be896d078a266a047cb2f071a44443a082df06de095202eca1901f6002c003830b09ea017403ec60f00b50176005800701f600c40108a190616080416e807d1c560a143028ae100e213c44ec808f212a094c4be8377026609a402e408f80620a144ed830b019e113c4dd85a713b901f65a381770c1a182c03e40818cfe3e7c76c407b906a1f9c417878d1f420c941428cec8043002c010807b010239bc0058007061613d401290ed0d8e0f040ea81bd1cda023c6c38dd310a6384a047c67f24da20b476290871acd02060058e6f00f6)) (q (ReplayFast.packedGroup 6 0x1fcc03d421b83323e82084c109007a057210bc823006d07d60a28abe81973d4c0654133809e04ca0f4c2b506bd06ce0fa803d18ad000e33c800282cf07a40b3404583660112109c3930425005615d8014842b009409440038616000a0edc1d903b501be1c7806e808b0114421421387160eca107c34f048d005601e8014841b1a3c28f417989ce05e2101cf0d1f4107fe15c815883fb00a405641f788f2139c050862103ed07ee33c8502832b324c6568acf15960c620bdcfa1207e313a0bad087014905760ba817b027a0c6409b407d810201f40ca831902b907de95b912c83eb323c55e8ac10632328a0f6d1c50f261e2c439803789ce00da0f4c15d05e604ca0efcda71b5e2cdc599831883a305641798098822f31cc63e8aaf15560c6201fc03f022d073e16080b2839300e403082852189071e1758cfc8003000414641b98002283a0dbc00114a5069e0008542833f00041ad419b8002141a0ccc001259106560008ac283230004607418d80023ac20c4c0011821061e0008c08830b0004731418180022bd20bec0011a4d05ee0008c0682eb0004601417180022ef20b5c001182505a60008c0a82cf00046194165800230520aec0011951056e0008e4a82b3000473a41578002375a0aac0011d19052e00084a082830004741413f80023a3a09ec0011d1504e60008bda826f0004756413580023012099c001193d04be0008ea0824f00046e8412380022fea087c001169d042e0008db8821300046ea410780022d2a07dc0011b8503de0008ea481df000465540e380023aba06cc001178103560008e0e819f00046ce40cd800237da063c0011c2d030e0008e18817f00046f440bb80023852058c00118d102be0008e02814b000464340a380022eea04ec0011cb1026e0008e72813300047354097800235a204ac0011ced024e0008bbe811f000465340818002324203ec001158d01ee0008e4280db0004719406b8002389a034c0011c91018e0008daa80bb0004726405b80022e72029c0011a19012e0008af6807700045914031800235ca013c0011a05008e34c914c804324044e1401b8e9e1a54327401988ee02fa009c35913c1003e806804e800f135c2b6800680170af429181b3020d001e0e4859a800b135c42540018002001c27a800501ee000400384f5013a0012003c00100d613d4768804e8003000400580191909000626e800104b600c400580070026006400788d1239e00f400d92a518b62a84007800b000e004c468803d0572473c34088d30036018c0548019004231c46288ab52575006e0058007001e004c15c882f0f1a0064631904b0045000600580070026003c15c801b00023d1c91680330c49000601d80010016001c0098019001e0dc42d98c4915962b3c0138c5a807700ec26f801a8077004c00c8b2f0076068402593031ee23eb40148aa10529012e0188000807728642fb84f100e2003c00d86210016001c00982b90d0202c401d879305ca219c43980d90c82197439191b48077002c003800f05720884058401b80322b5400085b3086e32ba000c4dd0002002c0038013001e0ae400c868111a2234c8e7803b007a20bc41a84af0aba1e347a887e710e618fc32080b10dba15fc0d0805b00960b9402940018016001c009800f057200643408093105e20b43c68f511d8a450405780b10002006c0d084af0aba19042bf805b1da630ec0dc8c4880b7317c0dc8cae8037002c003800f057200643408093105e1e340578009013e006a029c4f104a6159c631404b8016001c00782b90d020c941d489188077002c003800f00262344004809f0032006e8448c8c8027006400d8c2b00aa3d1c00940379d8a08f2009c013006300644e84013801e002c003801909ba473c41680370062008c5598ab50abe004a01bc019188100c60188019189a016c62440318032003c00580070d0232340258c888047006464440218032320a00dc01900ba30aa00cc0190042008c12d80190042008c301801b0bda1a2c309401b80460064010801b006234144d785491002017c00e84ef0f6e180c00580070616025c574862e80630064010802309de1edc4d785490c06006c01884dd0016001c007868115b6330c65b863b0b66157c93682b3050a20d441687e71042026419240318546008e27a80190016001c185802301fe006c26e8021001e1a04018842d220612cc01b8621197202840309087025a04dc17586630f3217dc2d087f10932125445480750aa2085418340378032006c684403180320084011801b09ba002c003800f006200dc01d82b3050a1b3456d816a80770064010803100362b9421b403780320084018801b15fa10da018c00f0016001c340801b0032008c319803b006e0064010801b0016001c0078681009616cc2af926d15ba2b6465b882f106a20b441882b3050a3d443f38b6f0f0e1b04040901f065208ec2e382e705d20ec45a38031196500ee007800b000e1a0400d8019004613d418580ff198e33ec696806105660a149368835105a20c43f38ec50f0e0ca48de823b089a4a2201bc25f19ee0fcc661403182c23bf2011c01b003200840118fff0fca002c0038fff09ba003c8e78835105a21cc4108a190bee342495182e511da3412011c01900422864007800b000e0c2c31984f5004648b430580668047006c00c8a190c0a) (ReplayFast.packedGroup 6 0xf40308337005201ec04e8a8f033101ee02c8029022e007c03d803d00c20cdc0638455100e200c40e8117003e139c01480f30f163b147dd82ed20461e3c3c3803d08fe016405180930276052c878407b836201ea063c059030a045c273801f005203cc3c58ec52046078c3c787a90f0e1e4c4338621007a018419b81190142027423b92870e46190c2e393a104f60a9403f815f151e3cb42ad841300d6286c28e88d5023a08ba02fc2bf23521e3c3d487870f261ffc0d8803d0e560d6401fc40500be040c0b0803e80bf3bfc1d790388053045c02c801f007a00a40bf80c700be05748d4878b1d8a421c8d0815480bf031c02c82f3250e04dc39185230abe017a063c0590172007c0c782f30d3a11dc84b876f1d8211142258fdf018d063e02c815900b2007c08b8061007a0cdc04e402980b2026400f8117005246a43c58ec5210e1e4476e81b100b2148c97f8723250e0272014c17f0052016404d4029803e3b0408b805914d200a48d1878b1d8a421c8b480ae82ff016404c411780b200da088c0e700d103ce8d48059007a02b403dc07b005102de98180f680b3016408b811112e202e400f913b09b602dc7dd87990f1a46a473d40b781e646a47f580b681e703cc08b40b7822e0b9402c86932276044405c801f00c200f40d891a90f223b7405b84bd0e464bfc28e818e816f171c2f290e71ce1016608b8111017239f400f84e50172045c18580c5057202dc02c817f23420f020c7d1ed0d36156c102820b02be09fc189417f803e045c27282b9016e03ce05c89710411016600f811709ca0ae405b89710172082400f8117022206c4079855f20161e2c7628a3905721e4476e879310ce01dc0bf818f08de4c1434d87710e4601620c7d00b0f223b743c987e710ce0ae418580b900ee02ac982869b1c8201641718a4923164aa20bfc4c702c719e429440f38abe06c480587911dba1e3c3c387930ffe139415c80b700c200f408c872b01e64bfc18a83171dc601fa079d00b0f223b743c98867057201dc39583cb01e5045e9a081170172397a08bc1172682007c27391a90f163b147dd80b902c64bc472e4163818a46841e0813389d2222208bc9712682396a088c01f022249f48434111803e018401e83371da61e643c68811022e04cc0bf8fa103ae1324185803d055a0ac40c791a3005224942b6934522da058c088851d090e171c715856d04662f3c12e418f831e02ac1e7418f803e4c0c7ff8ec11bd905fe099801f00c23b4c3cc878d007a11b40fe4133803e018476987990f1a01f4408803d066e399c099816702fe468c4fb417f855a132401e81a10052063c9a2916d0e92147429689f7090e171c5da84c90d26435a0b3c06107023b4a099c07d028e4c0c014835f0562388a08bc03d003e018419b92f11cf101f60d781e8803f007c978816680bf06c414d401f803e017c01e865900fa4034052405f803e00de05c8094803f02e4099803709ce007c01e922f1946131c08b934102e632540d882eb23521e4c3c5879110e63b1476e8ed3224e017c29484190cf217dc2af86650b4e162c30586f4806f00f49179341022e00dc0b94117803e00f408c8c8b03da4d040d993031ffe319408b82bf21c500de08c801f036606c401e9305022e0afc05987930f161e4443388731dba0654391872b006e05fc72a41958c42190c2e390450f1105fe34d853282f702e46464173832a02e4657401f803e4d040b3c0ef0149007e00f80ef1901007e00f803d03da03bc0b392f10149059e64580efa01a091200fc167003e40349178080803f059c23f801f01de4d0464b416788fe007c1858129026748bc6464129809e03ba03ec04f00fa03ba048c18502b20b04013405981e6016404840b9803e1b8c05c41239b7a3b046fd40f381e61e4c3c888671dba1c2c32240f3a30605ea064c59f009d02e610a801f0616032203dd3030135007e062820d01e602e40bb823d01560314012817f025201dc0308035003e0354091814101fe402c120804c803f007c39c90a7030a04bc3cc911f0f1a460c03d412381e6048c0b9412982ce04ca079c0f302520852123c077015643d402681e3047e0ae415f8f0d140201b2094c23d004a0bcc0944167a042059a122d22f009d090e8c0886b050a0d5a11ec245047a090a122d3410487085405c822582ee009c0e680f1229d02f623c9042817302e401284eb227502e605e80b91b6d03ce9a0823c817303cc05c80bd013213ac3468503096e4c941128e6c81e702f404c81f501e63402120c78b03c60d4a11cc1130a3203543ed8184844b46a43c58ec50eea431a106d341044504a66068172817b02f411e830b028a05ca05ec10b025208940a2809d0d1e11e427786030f6e0834797861f0c26171c04d889501790896992822502530c2c0944225a64a05140b9809c83eb1a3428540b9a24632148918c8b048209148918239048607d4628822501720afc79e8c88817331cc05c8c7a844b171c11241f5a2460c2c0fa8172848b4c9411c40b98a4602e2120c245048208e2122d1231855090e9b6823d047109062668f44847b0314111423b899a03cc9464239a24602920cbc7fd06a2065a115c30b009e0292005c00b021508a680080a48103013c04042258c061a3430942238d1a3d1425b84eb085d088623c87e0843f0ae4013421d830a))) (q (q (ReplayFast.packedGroup 6 0x3402640298d361dba006c02b003600f400a8029001a4d042af817700823954101872b036a1e4476e8fe50b1d01060bb8fef1cae188427380a1017a1e8481181e3239500f60208015007a3972015c01b268200aa026c12b1cb500ae01580158052003484387990f1a018401a83370616006c0558fa1056a005402680411cce2804100404d801a00a40178061006a0cdc6fd8041a5e2006a00ac061006a0cdc00a92f11b7900be01e802f003600a401a801524661e643c68203008201347338b151b8e3fbc743404d801a00a400d802f007a010491987990f1a00d48d2801500b201340368fff13ee059a036c02924661e643c68035002a006c017803d0082469402c804d162a060c062930102d9013672a804d00da369c7f78e3080db3ffc72b4059806a016458a8e5a80b33a5c7f78dcc808348cc3cc878d0406204401a91a500c211e47d091a30fc206840d4861f1cce39941568697099619442e384870a3a4054281403da682006a017c029261a006c9a08029006a2d9400a803d1b7600a401a8b65007a48cc3cc881100363fbc736817700523e8402082ad146627fc28e802f0a2a04c2020c0290d5a3e8201ec18300823ffc0a780590082053c00d8029007a048a02cc029006a018400680150c420cdc1108dc08083006c014800d0156010419e88ae808300d400a802b007a4ab40ef403d83ae231a015c0151b65006e0148015015603140208059007a48cc3cc878d003603fc01587a7255a03ea015c0ab018a006c07f8059008200540158062803701040358029007a48cc3cc88110f1a0164020801a809b0aec0d4835e80371ec40c2801b01ce013200dc015009a006c19e8126807b00f40664059807a03340148035234a010403492330f321e3432f81370f620cb40c24041802a042c01e8029008200d406691a50135010601e80cd0a7600f401492330f321e3402080591466061202cd1db02b1010629d85f3008206140d491a30131010626a81dd05a61d3c2f8403d808200f2026c21b02b1010600a810b038215b45bc80b516d23efc203880c807b026c01e8185018a02ac00a8029001a139c0da906903c600d4056878b1d8a421c02090c703ce157c02681bb0215013623b8035015a1e3c3c387950f16139c83481e300c200543ce815f02ee01fc0878107075e23040ce83e702ae1a644d9404181fe013407d403d807a00fc05580c501fe06fc56f403f802a042a01ec0150216003432c810d038a4a94991875d005a0742014c0a500524bc46454029802a314400686210052010401e82f316d21c8c92a86791f1e320201ec6210c66010427380a105e605cc05e91a50f2a484c475918318c63c345008c72805300a401e800d002a2a7c5518c57098e13a428280fd18a60c64415803320b500f600a802925e23172014cfef1909003605c800d1cf602e404a817b017200f40958029007e08fc0f28dfc807f00fc15a8e5e807f397c73482b9067a39f2014c0c501fa00aa006c0b9002a36fc014817b017200d400680f7234a030c0bb81bb007e016409f869508ee0f5202cc035234a030c0b2816b0156031418580ff009a078c0f581ef047e143c158805c807f06341798246801b02e401f8dfd02f602e4014803f25e2016401a800d02ee01b48d181b500f60bcc8c191c51c7101ee7298e67255a086474a406d837605dc23c87930f161f9c3e88ec5112a28e40f19047267e084425a844d00da3a547298163255101b60dd933f02ee38b406d805f8572090a006c17b017200a401f92f100b2015c0dd8a01083a017c7d091a3001a06d47658e5480bf04340dd817723ae0d940a1933d00ae02a43c58ec51472078c81888f5032e43ec2d84059806a157c7558e1302ee01647238057140240f474d851d036a0db202cc1bb02ee197c3c9878b0fce3b1451c81e320624cfc10884bb096a3a2422681fb255100fe0bd803500c21ce2014c17b017200d403080290e7205ec05c803f1fde3dc4071403f805200546ee92331ffe14dc3cc8db10f1a460c97c8dde8053005401480c31fde368a01ec0151b7d00a600a92a51b7d007e2748fcc802b00a402c8015030a007c448805f02b1007e02c8015030a017c0148117003e018401e806d1da61e643c691a9007e051c088403d80b2017c08b84e7003e00f48268154807b007c08b805900520184980803d013a3b4c158814c807b06c404d4015807a005201fc15b1ffe04da01ec117003e01847698ec700f900560d7805f0052045c2738059003e018401e807b065e0d6415d87930f161e3c3e887ff1d8a1e1c3d48fbb05da031c00a819102d24a1c391803e802b4be42f2851d023e0052063c15525f21794348851d0c3a09ec00a407b80f601b60aa814700d9017e014811700b2007c030803d066e017c04e807b951e01aa02fc029022e188401e801f00c20cdc07a80f30f26219c03d82c10212139c3c58ec51f76031c0d782ed05de1e3c3c387ff08fe016408c835902061cac918805f0c8610141bd81390b8e115c9d0880704f620740a58f968213133c91685370b8e176c2f486f1154e190a081c67905820f5c07a86210c6604240c384770ee21dbc3918fbd0e1e190c20290810ea224342ad86ed1352081449c40c780f60b0408b86210c6600a402c803d02320d0443f8f8d0b8e1c8c9169287021101ee02c8117003e) (ReplayFast.packedGroup 6 0x1e54179802123da1a6c29480032345003601b800c802f00cc05280eb23d9005600a8016808f13a4278801280870104028809d0ff600da020c03712ae01ac01b80dd0216011c012909b00820d640218099019a069408280590136158429187150e464a1c570405982e203640ea87de808f3dac01b4041806e010407081848083205401bd2f10025002611d8012800703f407c8009000600ca004c2b90011000e0228fa10f261f4407e81ab036206d40d08009006e011c00181771402017c0204045898e0112029cfab0131013e15180128007000c6a2404780063592022c0031acd01060018d52807f000c65c403d800635ba01dc0031ae100de0018d348067000c620403180062c72017c003007500b60018b088057000c5884021800600c200bc053043e05f2009c003012d00360018d6c8013000c6b140079ad6000e006823b00060d340154003801a08ec0068021000600ac114800700123bec11c4009a22a0502003c00d000600ac1148061000e004c05c8479001204fc90a80ae801300340158007004214640c280cd002611e427280b903ca069484186210129000e003800d002602e4004830b048a000c071808f0176159c29280328007004c3198003000e003426b81d5002e445411587f5005a02fc06a87f30a4a06142ae9159005d00b600987f5001a00842b387db0a4a087200bc0130c6602e4001830b000e00340108129018648cc3cc87db1ea220440c287f300ba0acc46e911501ed001e00680b90012001c0168017006e02dc0714037837a03240199303013100ce0098009011e04bc3fa8fab00d100b6089896b025d005e0048141222a04f2003c00d005a06f427280130172031400b802b09ae15b400392bf0e4606140178081027e01840cf81a701964b42017c01301720adc04a801300da4b4200bc1bd0172002418580f1022611dc0a281512662061c23b80170d3a40aa016c1bd002602e4319867900ce03c423b9331212d00a60d284792105003601e802d12e2004c05c8009001a343c6968af915f619f431084e9048a30d4096802f0bee1d4c20c91d900ea3e04014402d801a1a7c0048d04804300844b8810a804300246dd40138042002473c8971002500869788013807a008400981588057002404d40138012026c0ea84d9044e004c0c2874f03b20b5c236859b0ad60f4432a4013817202548ae809d018a089c01681d522ba13643a19165268a147400987990089004e043810b019a010c0094021805600840ac803d0012026c0ea90ec8057008411d802b001a00244b88d2a805700240068d050e8600aa010c02100d500b60ed89408043003411d92f119f10026004823b001248bc0109341001100860068033185a00340168c3108f200242748037152600fc01080b91872188427387b70142157c9a687c9185e21cc0b785e10ea600a2019c02d001a00cc680403f87220e740398250806f01d430284188067008405c800d1a12018400680a109ce188405e87a1038e4a3a010c021001a341a016c133001100ae34985e7097a44ea010d2f10011006634c8477004600640f08149005a1d1495e8234802f1a7423b936e801300f4004802101e2030401590e9037a06140278017008e042c2918359019a07943df89e0805700840049099013100260048158802f0084004806b25d60562004c02101e20c2c07a8037014218840048017005600cc0c282cb0d52074c235803f00c6016c33a880f2076171c9d08a03054d00fe2af802b004203c401981850d5200dc01f81f6806700ac00b80370c42139c0508041009e1cac031855f0065013e0d1802080570084078800d009e1d2c015404f8042013c4b58098809f002401b855f033a1f0c0668a730215005e0108237013200dc273802101e218845388877133a0614395819b0012028400b85610f4a042c41d8ed4802f00840788a71030a267443b803709ce028402080ce80130084004847901310026078812112d608dc3a5819b00d6042c0c2872b0956005c004804d86b20b0c38a40418abe11e43108058807f148c085403388f244bc01f4021804201ec026818480430084019809d009e00dc0ac82f7055a070c87681d900a202e40bb8b9314760eec052806b00c20a141ea867900f10086010809d0066157c898804f001a0564020802a804300dc04e8021008b0bac84390e1009e02c2010c09d006e00cc0ec818505d602e406287990f7a03340f281ad10ae04040ec8051039a05dc19886c7055a43541818f5d004100ce03e8159009e00cc03080a4806700dc04e810b05d6214c066809d006e3b4c3cc804f006606140de90ed037201ac3e68087014a042c142909b008a026203ec033030a01ee04e8037203e01b610b886080b312c47d340338066027401b82eb0216214c0664033809a02740ac810b09b20b5c12b894705fa00cc2af804f006e01643cc817480b300dc27380a11022016403580a501320a140309087039211e481d879b02361fc42e387770c3e19441168679254101664478098809b0274026855f056600dc27380a1219205e44308ecf0b8e3ae404c404d80d6027402781930abe0264020c0370a4a029201fc2bd26a900f60068026805f018417586628057340494f8098803743f404c400d801a0914810922f007d00560ff809c801b006c9a08015005e37c400d80150056)) (q (ReplayFast.packedGroup 5 0xe4300860500421a440004003a0da00ec29f80988003005401c86050036000c0078025069e0e2c36481810086011405a906d065a00a402b81350a3a021400080230106049430e40159f021f1c3b84005800a0052026c00500cd000e1908002808b023400140438a4e000a01fc9b1000500f60028ae1000500ee001800503e100e650c8002806f3dd4001403581a2000a019c00505b100be00282e28057001404e4023800a0aaa00cc0eb0005004e0f98002801701c40014005a682000c466800301d20c2c07a8005015600ac2788071165e3bbc0378b0f03c6002c08a80290046042c066887d055a00640ac80130331008e00180e9061603d407284888027000c009800b061603d4244847100e22c3c07484f100de3bbc59782990396083c109400b800603a477781e3030a002c0858005005606dc18580f50912403400b8035019a041487f87c10f22073c0ac800301d20014197864d00d60ab414c80228017000c0c280e9061603d42448471201a005c0028035015600ac7858001013600bc3c58785016601ac0058090805f000c04a84e3005603340748eef03c60c2c07a848908e201c458790370c42056434c90968053157c2b380ba8017000c16480e9061603d400280ab00561a6423b88970032008c0bb828f0532494a002c00301da1a74001802f061603d401380df0016001442582c7129612cc001806f01ae11dc35f914d0532062a005c02b019a000c017802700523e948ca818502b2037c80680170016413c3a581a10136157c395806b021600e4082804c8017000c017802700523e948ca8159044a026404d8185001601aa014c00301be0c2c07a802b003a0154028802922c611ac0e982cb067e0d0c3eb84b301a6078c0198189140500ce066806b0216026482f809a8053056400180df1dde078c0c2801d2612014402a802b012a033408580990c42138c014403180261d7438b89de805f0c2c0218026805b14dc267859480574aac0014021965e000a009c0a70005001e15c80888007001c009800309d61edc015871a800f000c1118012800700840038003245e004a010c9710025003680587930fce19f495482850f1e1e1c01a807f07623e5c15c832505d2188443382931f0a114c403881d0295002617382810649000e01e800d0c42002401f8017006a027c271800320160ae433e8f8d0f261e2c3ca87270e4a219c4398675017a18fc80b847d002211ec2e380210d6a00bc01892610059008680587930fa20ae47bc8033217d000e01e8009001a00fc0018021006e004a019c781006500de35080450a5100ce40d814a80430084099803a80071884271809f017a) (q (ReplayFast.packedGroup 4 0x6043b8829108ea002c00340098132008400d90e70b8e148c00291a90f223b740d88001004a4bfc391801d0d22021414886c908360052002c0050019001e01c860500850016007804d0d160254004802b009a19e4002801b1f421e4c3f392a90f16027c01d81590146024c310800704624d4c36e8725011500260018009001b00640134009803e0564007802b0036007c01d804d0cf21134004804f01290026805879310e61f9c433878b0572027c2719353001218848e68ecf00221c8c393800d0ed60124819401f889a004e0128691212e4dbc00980368037007404d40198036006200ec01f0a6e133c246801d0266156c378922d0bd2176c7fe80290046482c4a1804d030a00bc03284091ff208140fc8207005a00d4856831a803f00cc00f84c90131007e00f80988067008c4b8803a8063180401c40298032008e348802300521d3c3b8402988de008e99d84d500020094020874305221d9c04280310cd200cc1bf4019847600ec04c84d300aa123c01c860b0099001600280190076056401582b300a601aa00cc23b000b00140148005003200f200bc0770045003e0778016801b00340074043808e0942014c01903e90086000810a8037000402040158ab618741e186130aa6054c137400f8056000e00c91ec8003000c01f854d0a96) (ReplayFast.packedGroup 1 0x18005000217940a3800f0d22004c309861d08ea181400b4001800200140208009009606040038031007e152c3e340078002001402080090d22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30936 : (runProg 6 (evenMask 217) (s30936,get4 s30936 0) p30936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h80 h85 h99 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s30936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z809 80),(R Z5370 u124 124),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1521,Z6564,Z1521,Z1521⟩,⟨(R u116 (R u99 Z2623 99) 116),Z7333,(R u116 (R u99 Z2623 99) 116),(R u116 (R u99 Z2623 99) 116)⟩⟩,⟨⟨(R Z163 u8 8),Z3854,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z995,(R Z5788 u100 100),Z995,Z995⟩,⟨Z1726,(R (R Z6806 u21 21) u85 85),Z1726,Z1726⟩,⟨Z2875,Z7640,Z2875,Z2875⟩⟩,⟨⟨Z406,(R Z4770 u8 8),Z406,Z406⟩,⟨(R Z1196 u85 85),Z6102,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6961 u21 21) u85 85),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5075,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1371 27),Z6272,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2341,Z7126,Z2341,Z2341⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),Z5439,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1549,Z6704,Z1549,Z1549⟩,⟨(R u37 Z2703 37),(R (R Z7489 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3977 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1031 116),Z5962,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),Z6842,(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,⟨(R u128 Z2905 128),Z7742,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z466,(R Z4811 u8 8),Z466,Z466⟩,⟨(R Z1222 u8 8),Z6132,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2126,Z6998,Z2126,Z2126⟩,Z3155⟩,⟨⟨Z671,(R Z5105 u100 100),Z671,Z671⟩,⟨(R u91 Z1390 91),Z6378,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2385 47),Z7185,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z5490 u112 112),Z908,Z908⟩,⟨(R u91 Z1590 91),(R (R Z6735 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2777 u38 38),Z7520,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z297,Z4147,Z297,Z297⟩,⟨Z1115,Z5991,Z1115,Z1115⟩,⟨(R u101 Z1901 101),Z6893,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z508,(R (R Z4842 u8 8) u112 112),Z508,Z508⟩,⟨Z1252,Z6187,Z1252,Z1252⟩,⟨(R u108 Z2159 108),Z7051,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u80 Z701 80),Z5206,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1425 91),(R (R Z6420 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),Z7228,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z938 27),(R Z5616 u100 100),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u128 Z1641 128),Z6765,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2829,(R (R Z7578 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z383,Z4455,Z383,Z383⟩,⟨(R Z1146 u85 85),Z6036,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1962 37),Z6921,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z567,(R (R Z4887 u8 8) u112 112),Z567,Z567⟩,⟨Z1344,Z6238,Z1344,Z1344⟩,⟨(R u37 Z2285 37),Z7093,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 Z3294 128)⟩,⟨⟨Z722,Z5328,Z722,Z722⟩,⟨Z1505,Z6471,Z1505,Z1505⟩,⟨Z2574,(R (R Z7307 u21 21) u85 85),Z2574,Z2574⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z817 80),(R (R Z5400 u112 112) u124 124),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1534,Z6608,Z1534,Z1534⟩,⟨(R u99 Z2639 99),Z7341,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨Z173,Z3861,Z173,Z173⟩,⟨(R Z1011 u52 52),(R Z5848 u112 112),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1758,(R (R Z6812 u21 21) u85 85),Z1758,Z1758⟩,⟨Z2889,Z7650,Z2889,Z2889⟩⟩,⟨⟨Z429,(R Z4784 u8 8),Z429,Z429⟩,⟨(R Z1200 u85 85),Z6113,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2061 u112 112),(R (R Z6969 u21 21) u85 85),(R Z2061 u112 112),(R Z2061 u112 112)⟩,(R u57 Z3111 57)⟩,⟨⟨Z628,Z5084,Z628,Z628⟩,⟨(R u27 Z1377 27),(R (R Z6349 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),Z7146,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z5450,Z884,Z884⟩,⟨(R u27 Z1554 27),Z6717,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2732 101),(R (R Z7495 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3995 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 Z1035 116),Z5966,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1880 37),Z6860,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2920 57),Z7757,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z480,(R Z4822 u8 8),Z480,Z480⟩,⟨(R Z1227 u8 8),Z6158,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2140 u44 44),Z7014,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3176⟩,⟨⟨Z679,(R Z5124 u124 124),Z679,Z679⟩,⟨(R u27 Z1395 27),Z6394,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2398 47),Z7205,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,(R Z5503 u124 124),Z920,Z920⟩,⟨(R u91 Z1597 91),Z6742,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2794,Z7540,Z2794,Z2794⟩⟩,⟨⟨(R Z322 u8 8),Z4271,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1134,Z6000,Z1134,Z1134⟩,⟨(R u101 Z1933 101),Z6901,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u27 Z515 27),(R (R Z4846 u8 8) u124 124),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6194,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z7057,Z2170,Z2170⟩,Z3201⟩,⟨⟨Z706,Z5231,Z706,Z706⟩,⟨Z1470,(R (R Z6437 u21 21) u85 85),Z1470,Z1470⟩,⟨Z2547,Z7236,Z2547,Z2547⟩,Z3477⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z964 91),(R Z5671 u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1645 128),Z6771,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2841,(R (R Z7586 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4744 u8 8) u112 112),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1157,(R (R Z6050 u21 21) u85 85),Z1157,Z1157⟩,⟨(R u101 (R u99 Z1985 99) 101),Z6929,(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4899 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1353,Z6246,Z1353,Z1353⟩,⟨(R u101 Z2307 101),(R (R Z7099 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u47 Z744 47),Z5341,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1509,Z6483,Z1509,Z1509⟩,⟨(R u116 Z2581 116),Z7312,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u80 Z826 80) u112 112),Z5417,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1539,Z6620,Z1539,Z1539⟩,⟨(R u116 Z2686 116),Z7359,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z184,Z3866,Z184,Z184⟩,⟨(R u116 Z1019 116),Z5930,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6821,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7675,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4799 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1205,(R (R Z6118 u21 21) u85 85),Z1205,Z1205⟩,⟨(R u121 Z2093 121),Z6979,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3136 121)⟩,⟨⟨Z645,Z5089,Z645,Z645⟩,⟨(R u91 Z1381 91),Z6358,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2372,Z7161,Z2372,Z2372⟩,Z3376⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3691,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z894,Z5462,Z894,Z894⟩,⟨(R u27 Z1565 27),Z6721,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2748 u85 85),Z7502,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4014 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1107,(R (R Z5977 u21 21) u85 85),Z1107,Z1107⟩,⟨(R (R u37 Z1888 37) u38 38),Z6881,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2926 57),Z7815,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z485,(R Z4829 u8 8),Z485,Z485⟩,⟨Z1233,Z6170,Z1233,Z1233⟩,⟨(R u108 Z2147 108),Z7037,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u128 Z3186 128)⟩,⟨⟨Z689,Z5142,Z689,Z689⟩,⟨(R u27 Z1400 27),(R (R Z6406 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2408 47),Z7213,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,Z5528,Z929,Z929⟩,⟨Z1617,(R (R Z6751 u21 21) u85 85),Z1617,Z1617⟩,⟨Z2802,Z7555,Z2802,Z2802⟩⟩,⟨⟨Z347,Z4307,Z347,Z347⟩,⟨Z1138,Z6008,Z1138,Z1138⟩,⟨(R u101 Z1937 101),Z6906,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4861 u8 8) u100 100) u112 112),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6209,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2253 108),Z7066,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3209⟩,⟨⟨(R u80 Z710 80),Z5313,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1495 u85 85),(R (R Z6441 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2563 u52 52),Z7249,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3823,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u91 Z977 91),(R Z5755 u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u80 Z1649 80),(R (R Z6793 u21 21) u85 85),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2855,(R (R Z7595 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4758 u8 8) u100 100),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1180,Z6058,Z1180,Z1180⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6948,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4956 u100 100),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1357,Z6250,Z1357,Z1357⟩,⟨(R u101 Z2322 101),Z7108,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨(R u80 Z755 80),Z5350,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1513,Z6494,Z1513,Z1513⟩,⟨Z2585,(R (R Z7320 u21 21) u85 85),Z2585,Z2585⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z830,Z5431,Z830,Z830⟩,⟨Z1545,Z6665,Z1545,Z1545⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z7375,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z191 u100 100),Z3875,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1026,Z5958,Z1026,Z1026⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z6833,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨(R u128 Z2900 128),Z7694,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z459,(R (R Z4803 u8 8) u100 100),Z459,Z459⟩,⟨Z1212,Z6125,Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z6989,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3143 121)⟩,⟨⟨Z666,Z5098,Z666,Z666⟩,⟨(R u91 Z1385 91),Z6370,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2378 u112 112),Z7177,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,(R (R Z5470 u100 100) u124 124),Z904,Z904⟩,⟨(R u91 Z1580 91),Z6729,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2758,Z7510,Z2758,Z2758⟩⟩,⟨⟨Z287,(R Z4034 u8 8),Z287,Z287⟩,⟨Z1111,Z5984,Z1111,Z1111⟩,⟨(R u101 Z1893 101),(R (R Z6888 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z499,(R (R Z4835 u8 8) u124 124),Z499,Z499⟩,⟨Z1248,(R (R Z6181 u21 21) u85 85),Z1248,Z1248⟩,⟨(R u108 Z2155 108),Z7042,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3193⟩,⟨⟨(R Z697 u16 16),(R Z5190 u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u27 Z1404 27),(R (R Z6412 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),(R (R Z7219 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z933,Z5587,Z933,Z933⟩,⟨(R (R Z1632 u16 16) u64 64),Z6756,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2806,(R (R Z7570 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z352,Z4354,Z352,Z352⟩,⟨(R Z1142 u85 85),Z6029,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1941 101),Z6915,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z555 91),(R (R Z4869 u8 8) u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1324,Z6223,Z1324,Z1324⟩,⟨(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),Z7085,(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124)⟩,(R u128 Z3246 128)⟩,⟨⟨Z714,(R Z5320 u112 112),Z714,Z714⟩,⟨Z1501,Z6456,Z1501,Z1501⟩,⟨(R u116 Z2568 116),Z7270,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3510⟩⟩,⟨⟨⟨Z151,Z3830,Z151,Z151⟩,⟨Z985,(R (R Z5773 u100 100) u112 112),Z985,Z985⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6798,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2859,(R (R Z7620 u21 21) u85 85),Z2859,Z2859⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4765 u8 8) u124 124),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1184,Z6078,Z1184,Z1184⟩,⟨(R Z2032 u38 38),Z6956,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z605,(R Z5038 u112 112),Z605,Z605⟩,⟨(R u27 Z1365 27),Z6261,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2332,Z7116,Z2332,Z2332⟩,Z3322⟩,⟨⟨(R u80 Z804 80),(R Z5356 u112 112),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1517,Z6526,Z1517,Z1517⟩,⟨(R (R Z2615 u35 35) u52 52),(R (R Z7326 u21 21) u85 85),(R (R Z2615 u35 35) u52 52),(R (R Z2615 u35 35) u52 52)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z811 80),Z5371,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1525,Z6605,Z1525,Z1525⟩,⟨(R u116 (R u99 Z2626 99) 116),Z7335,(R u116 (R u99 Z2626 99) 116),(R u116 (R u99 Z2626 99) 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3858,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1000,(R Z5798 u112 112),Z1000,Z1000⟩,⟨(R Z1734 u38 38),(R (R Z6807 u21 21) u85 85),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7644,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4772 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1197 u85 85),Z6105,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2058 u100 100) u112 112),(R (R Z6963 u21 21) u85 85),(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z618,Z5076,Z618,Z618⟩,⟨(R u27 Z1372 27),Z6284,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2342,Z7129,Z2342,Z2342⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z872 65),(R Z5440 u124 124),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1550,Z6713,Z1550,Z1550⟩,⟨(R u37 Z2712 37),(R (R Z7490 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3978 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1032,Z5963,Z1032,Z1032⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z6845,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨(R u57 Z2916 57),Z7745,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z471,(R Z4814 u8 8),Z471,Z471⟩,⟨Z1223,Z6137,Z1223,Z1223⟩,⟨Z2135,Z6999,Z2135,Z2135⟩,Z3158⟩,⟨⟨Z676,Z5111,Z676,Z676⟩,⟨(R u91 Z1391 91),Z6389,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2386 47),Z7186,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3749,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,(R (R Z5491 u112 112) u124 124),Z909,Z909⟩,⟨(R u91 Z1591 91),Z6736,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2778 u38 38),Z7523,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z298,(R Z4163 u112 112),Z298,Z298⟩,⟨(R Z1117 u21 21),Z5997,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1902 101),Z6895,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2937 121)⟩,⟨⟨Z509,(R Z4843 u8 8),Z509,Z509⟩,⟨Z1253,Z6189,Z1253,Z1253⟩,⟨Z2160,Z7054,Z2160,Z2160⟩,(R u128 Z3198 128)⟩,⟨⟨Z702,Z5208,Z702,Z702⟩,⟨(R u91 Z1428 91),(R (R Z6425 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2532 121),Z7230,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3811,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z941 27),(R Z5633 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z6766 u21 21) u85 85),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2830,(R (R Z7580 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨(R u80 Z384 80),(R Z4657 u112 112),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1147,Z6038,Z1147,Z1147⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6922,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u57 Z2954 57)⟩,⟨⟨Z579,(R Z4890 u8 8),Z579,Z579⟩,⟨Z1345,(R (R Z6241 u21 21) u85 85),Z1345,Z1345⟩,⟨(R u47 (R u37 Z2287 37) 47),(R (R Z7095 u21 21) u85 85),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R u128 Z3299 128)⟩,⟨⟨Z724,Z5329,Z724,Z724⟩,⟨Z1506,Z6472,Z1506,Z1506⟩,⟨(R u116 Z2578 116),Z7308,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z820 80),(R Z5401 u112 112),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1535,Z6617,Z1535,Z1535⟩,⟨(R u116 Z2674 116),Z7343,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z175,Z3862,Z175,Z175⟩,⟨(R Z1013 u52 52),Z5882,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z6815 u21 21) u85 85),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7661,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4785 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,Z6114,Z1201,Z1201⟩,⟨(R (R Z2062 u100 100) u112 112),Z6972,(R (R Z2062 u100 100) u112 112),(R (R Z2062 u100 100) u112 112)⟩,(R u57 Z3112 57)⟩,⟨⟨Z639,(R Z5085 u124 124),Z639,Z639⟩,⟨(R u91 Z1378 91),(R (R Z6350 u21 21) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z7149,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,Z5452,Z887,Z887⟩,⟨(R u27 Z1558 27),(R (R Z6718 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2734 101),(R (R Z7498 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z247,(R Z4002 u8 8),Z247,Z247⟩,⟨Z1036,Z5973,Z1036,Z1036⟩,⟨(R u37 Z1882 37),Z6861,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2921 57),Z7766,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z481,(R (R Z4823 u8 8) u124 124),Z481,Z481⟩,⟨Z1228,Z6160,Z1228,Z1228⟩,⟨(R Z2143 u44 44),Z7024,(R Z2143 u44 44),(R Z2143 u44 44)⟩,Z3178⟩,⟨⟨Z680,Z5134,Z680,Z680⟩,⟨(R u27 Z1397 27),(R (R Z6401 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2403 47),Z7207,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z5504,Z922,Z922⟩,⟨(R u91 Z1598 91),Z6745,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2797,Z7543,Z2797,Z2797⟩⟩,⟨⟨(R Z323 u8 8),(R Z4301 u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1135,Z6005,Z1135,Z1135⟩,⟨(R u101 Z1934 101),Z6903,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u27 Z518 27),(R Z4847 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6201,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7058,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3202⟩,⟨⟨Z707,(R Z5276 u100 100),Z707,Z707⟩,⟨Z1476,(R (R Z6438 u21 21) u85 85),Z1476,Z1476⟩,⟨Z2558,Z7238,Z2558,Z2558⟩,Z3488⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3818,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u91 Z967 91),(R Z5677 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1646 80),Z6773,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2850,(R (R Z7589 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z388 80),(R Z4751 u8 8),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1158,(R (R Z6052 u21 21) u85 85),Z1158,Z1158⟩,⟨(R u101 Z1987 101),Z6930,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4901 u8 8) u124 124),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1354,Z6247,Z1354,Z1354⟩,⟨(R u101 Z2310 101),(R (R Z7101 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R u80 Z751 80),(R Z5342 u100 100),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1510,Z6484,Z1510,Z1510⟩,⟨(R u116 Z2582 116),Z7314,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u80 Z827 80) u112 112),Z5418,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨Z1541,Z6622,Z1541,Z1541⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z7360,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨Z188,Z3868,Z188,Z188⟩,⟨Z1021,Z5954,Z1021,Z1021⟩,⟨(R Z1763 u97 97),Z6823,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u116 Z2897 116),Z7676,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4800 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1206,(R (R Z6120 u21 21) u85 85),Z1206,Z1206⟩,⟨(R u121 Z2096 121),Z6980,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3137 121)⟩,⟨⟨Z647,Z5090,Z647,Z647⟩,⟨(R u91 Z1382 91),Z6359,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,Z7170,Z2374,Z2374⟩,Z3378⟩⟩,⟨⟨⟨Z35,Z3692,Z35,Z35⟩,⟨Z896,(R (R Z5466 u100 100) u112 112),Z896,Z896⟩,⟨(R u27 Z1566 27),Z6723,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2753,Z7504,Z2753,Z2753⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4022 u8 8) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1108,(R (R Z5978 u21 21) u85 85),Z1108,Z1108⟩,⟨(R u101 Z1889 101),Z6884,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2927 57),Z7840,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z488,(R (R Z4831 u8 8) u112 112),Z488,Z488⟩,⟨Z1239,Z6177,Z1239,Z1239⟩,⟨Z2148,Z7039,Z2148,Z2148⟩,(R u128 Z3187 128)⟩,⟨⟨Z690,Z5144,Z690,Z690⟩,⟨(R u27 Z1401 27),(R (R Z6407 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2437 47),(R (R Z7215 u21 21) u85 85),(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,(R Z5550 u100 100),Z930,Z930⟩,⟨(R (R Z1629 u16 16) u64 64),Z6752,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2803,Z7564,Z2803,Z2803⟩⟩,⟨⟨Z348,Z4314,Z348,Z348⟩,⟨Z1139,Z6020,Z1139,Z1139⟩,⟨(R u101 Z1938 101),Z6907,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2946⟩,⟨⟨(R u91 Z548 91),(R (R Z4864 u8 8) u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6210,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),(R (R Z7082 u21 21) u85 85),(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124)⟩,Z3211⟩,⟨⟨(R u80 Z711 80),Z5314,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1496,(R (R Z6442 u21 21) u85 85),Z1496,Z1496⟩,⟨(R Z2564 u52 52),Z7255,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3496⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3824,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u91 Z979 91),(R Z5760 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1650 128),Z6794,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2856,(R (R Z7606 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u80 Z394 80),(R Z4759 u8 8),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1181,Z6062,Z1181,Z1181⟩,⟨(R u101 Z2000 101),Z6949,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u80 Z602 80),Z4962,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1358,Z6252,Z1358,Z1358⟩,⟨(R Z2325 u111 111),Z7110,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3317⟩,⟨⟨(R u80 Z758 80),Z5351,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1514,Z6509,Z1514,Z1514⟩,⟨Z2586,(R (R Z7321 u21 21) u85 85),Z2586,Z2586⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z833 1),Z5432,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1546,Z6666,Z1546,Z1546⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z7385,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z192 u100 100),Z3876,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1027,Z5959,Z1027,Z1027⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z6836,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7695,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z460,(R (R Z4806 u8 8) u112 112),Z460,Z460⟩,⟨Z1214,Z6126,Z1214,Z1214⟩,⟨(R Z2112 u97 97),Z6990,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z3144 121)⟩,⟨⟨Z668,(R Z5099 u124 124),Z668,Z668⟩,⟨(R u91 Z1387 91),Z6371,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2379 u112 112),Z7178,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,(R Z5472 u100 100),Z905,Z905⟩,⟨(R u91 Z1584 91),Z6731,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2766,Z7512,Z2766,Z2766⟩⟩,⟨⟨Z294,(R Z4035 u8 8),Z294,Z294⟩,⟨Z1112,Z5986,Z1112,Z1112⟩,⟨(R u101 Z1895 101),Z6889,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z501,(R Z4836 u8 8),Z501,Z501⟩,⟨Z1249,(R (R Z6182 u21 21) u85 85),Z1249,Z1249⟩,⟨(R u108 Z2156 108),Z7043,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3194⟩,⟨⟨(R u80 Z698 80),Z5193,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1421 91),(R (R Z6417 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2497 57),(R (R Z7221 u21 21) u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,Z5594,Z934,Z934⟩,⟨(R u80 Z1635 80),Z6758,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2810,(R (R Z7572 u21 21) u85 85),Z2810,Z2810⟩⟩,⟨⟨Z380,Z4355,Z380,Z380⟩,⟨(R Z1143 u85 85),Z6030,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1958,Z6918,Z1958,Z1958⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z557 91),(R Z4874 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1329,Z6225,Z1329,Z1329⟩,⟨(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),Z7087,(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124)⟩,Z3252⟩,⟨⟨Z715,Z5323,Z715,Z715⟩,⟨Z1502,Z6463,Z1502,Z1502⟩,⟨(R u116 Z2570 116),Z7280,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3512⟩⟩,⟨⟨⟨Z155,Z3833,Z155,Z155⟩,⟨Z989,(R Z5778 u100 100),Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6800,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2862,(R (R Z7621 u21 21) u85 85),Z2862,Z2862⟩⟩,⟨⟨Z398,(R Z4766 u8 8),Z398,Z398⟩,⟨Z1193,Z6080,Z1193,Z1193⟩,⟨(R (R Z2033 u8 8) u38 38),Z6957,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u108 Z606 108),Z5059,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1366 27),Z6262,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2335,Z7118,Z2335,Z2335⟩,Z3327⟩,⟨⟨(R u80 Z805 80),(R Z5360 u124 124),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1518,Z6538,Z1518,Z1518⟩,⟨(R Z2616 u52 52),(R (R Z7329 u21 21) u85 85),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z814 80),Z5372,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1526,Z6606,Z1526,Z1526⟩,⟨(R u116 (R u99 Z2630 99) 116),Z7337,(R u116 (R u99 Z2630 99) 116),(R u116 (R u99 Z2630 99) 116)⟩⟩,⟨⟨(R Z166 u8 8),Z3859,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1001,(R Z5839 u112 112),Z1001,Z1001⟩,⟨(R Z1735 u38 38),(R (R Z6808 u21 21) u85 85),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2886 116),Z7646,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4781 u8 8) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1198 u85 85),Z6106,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2059 u100 100) u112 112),(R (R Z6965 u21 21) u85 85),(R (R Z2059 u100 100) u112 112),(R (R Z2059 u100 100) u112 112)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z619,Z5077,Z619,Z619⟩,⟨(R u27 Z1375 27),Z6286,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2345,Z7131,Z2345,Z2345⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3665,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z878 u85 85),Z5441,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1551,Z6714,Z1551,Z1551⟩,⟨(R u37 Z2714 37),(R (R Z7491 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z3979 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1033 116),Z5964,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),Z6846,(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨(R u57 Z2917 57),Z7746,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z472,(R (R Z4819 u8 8) u112 112),Z472,Z472⟩,⟨(R Z1224 u8 8),Z6138,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2138 u44 44),Z7010,(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3166⟩,⟨⟨Z677,(R Z5120 u112 112),Z677,Z677⟩,⟨(R u91 Z1393 91),Z6390,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2391 47),(R (R Z7202 u21 21) u85 85),(R u47 Z2391 47),(R u47 Z2391 47)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z911,Z5495,Z911,Z911⟩,⟨(R u91 Z1592 91),Z6737,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2779 u38 38),Z7525,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z300,Z4258,Z300,Z300⟩,⟨Z1132,Z5998,Z1132,Z1132⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6898,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z510,(R Z4844 u8 8),Z510,Z510⟩,⟨Z1254,Z6190,Z1254,Z1254⟩,⟨Z2161,(R (R Z7055 u21 21) u85 85),Z2161,Z2161⟩,(R u128 Z3199 128)⟩,⟨⟨Z703,(R Z5212 u100 100),Z703,Z703⟩,⟨(R Z1446 u124 124),(R (R Z6426 u21 21) u85 85),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R Z2537 u97 97),Z7232,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z945 27),(R Z5634 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1643,Z6767,Z1643,Z1643⟩,⟨Z2831,(R (R Z7582 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨Z385,(R Z4659 u112 112),Z385,Z385⟩,⟨Z1148,Z6046,Z1148,Z1148⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6924,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4892 u8 8),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1347,(R (R Z6242 u21 21) u85 85),Z1347,Z1347⟩,⟨(R u47 (R u37 Z2290 37) 47),(R (R Z7096 u21 21) u85 85),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u47 Z739 47),Z5338,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1507,Z6481,Z1507,Z1507⟩,⟨(R u116 Z2579 116),Z7309,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z824 80),(R Z5415 u124 124),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1536,Z6618,Z1536,Z1536⟩,⟨(R u116 Z2677 116),Z7347,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z179,Z3863,Z179,Z179⟩,⟨(R Z1014 u52 52),Z5890,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z6816 u21 21) u85 85),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u116 Z2891 116),Z7664,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4787 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1202,Z6116,Z1202,Z1202⟩,⟨(R (R Z2063 u100 100) u112 112),Z6974,(R (R Z2063 u100 100) u112 112),(R (R Z2063 u100 100) u112 112)⟩,(R u57 Z3118 57)⟩,⟨⟨Z640,Z5086,Z640,Z640⟩,⟨(R u91 Z1379 91),(R (R Z6351 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),Z7150,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z890,(R Z5457 u112 112),Z890,Z890⟩,⟨(R u27 Z1559 27),Z6719,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2738 101),(R (R Z7499 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4009 u8 8) u100 100),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1095,Z5974,Z1095,Z1095⟩,⟨(R u37 Z1883 37),Z6871,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2923 57),Z7805,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z482,(R Z4826 u8 8),Z482,Z482⟩,⟨Z1230,Z6162,Z1230,Z1230⟩,⟨(R u108 Z2144 108),Z7025,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z3179 u64 64)⟩,⟨⟨Z681,(R Z5138 u100 100),Z681,Z681⟩,⟨(R u27 Z1398 27),(R (R Z6402 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2404 47),Z7209,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z5505,Z924,Z924⟩,⟨Z1606,Z6746,Z1606,Z1606⟩,⟨Z2800,Z7544,Z2800,Z2800⟩⟩,⟨⟨(R Z324 u8 8),(R Z4303 u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1136,Z6006,Z1136,Z1136⟩,⟨(R u101 Z1935 101),(R (R Z6904 u21 21) u85 85),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u27 Z520 27),(R Z4848 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6202,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7062,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3203⟩,⟨⟨(R u80 Z708 80),(R Z5282 u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1483,(R (R Z6439 u21 21) u85 85),Z1483,Z1483⟩,⟨Z2560,Z7242,Z2560,Z2560⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z970 91),(R Z5716 u100 100),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1647 128),Z6776,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2853,(R (R Z7591 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨Z389,(R Z4753 u8 8),Z389,Z389⟩,⟨Z1167,Z6054,Z1167,Z1167⟩,⟨(R u101 Z1988 101),(R (R Z6946 u21 21) u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u80 Z592 80),Z4906,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1355,Z6248,Z1355,Z1355⟩,⟨(R u101 Z2311 101),(R (R Z7104 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨(R u80 Z752 80),(R Z5345 u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1511,Z6486,Z1511,Z1511⟩,⟨(R u116 Z2583 116),Z7317,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u80 Z828 80) u112 112),(R Z5424 u112 112),(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨Z1543,Z6624,Z1543,Z1543⟩,⟨(R (R u116 Z2695 116) u124 124),Z7371,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R Z189 u100 100),Z3873,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 Z1022 116),Z5956,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),Z6826,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨(R u116 Z2898 116),Z7685,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4801 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1208,Z6122,Z1208,Z1208⟩,⟨(R u121 Z2100 121),Z6982,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3138 121)⟩,⟨⟨Z648,(R Z5092 u100 100),Z648,Z648⟩,⟨(R u91 Z1383 91),Z6362,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2376 u112 112),(R (R Z7175 u21 21) u85 85),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z898,(R Z5467 u100 100),Z898,Z898⟩,⟨(R u27 Z1570 27),Z6725,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2754,Z7506,Z2754,Z2754⟩⟩,⟨⟨Z284,(R (R Z4023 u8 8) u112 112),Z284,Z284⟩,⟨Z1109,(R (R Z5980 u21 21) u85 85),Z1109,Z1109⟩,⟨(R u101 Z1891 101),Z6885,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z492,(R Z4832 u8 8),Z492,Z492⟩,⟨Z1241,Z6178,Z1241,Z1241⟩,⟨Z2150,(R (R Z7040 u21 21) u85 85),Z2150,Z2150⟩,(R u128 Z3188 128)⟩,⟨⟨Z691,(R Z5156 u100 100),Z691,Z691⟩,⟨(R u27 Z1402 27),(R (R Z6408 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7216 u21 21) u85 85),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z931,(R Z5568 u112 112),Z931,Z931⟩,⟨(R (R Z1630 u16 16) u64 64),Z6753,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2804,(R (R Z7567 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨Z349,Z4327,Z349,Z349⟩,⟨Z1140,Z6022,Z1140,Z1140⟩,⟨(R u101 Z1939 101),Z6911,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4865 u8 8) u100 100) u124 124),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6211,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z7083,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u80 Z712 80),Z5315,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1499 u85 85),(R (R Z6444 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2565 u52 52),Z7266,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3508⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3825,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u91 Z980 91),(R (R Z5770 u100 100) u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6795,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2857,(R (R Z7609 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨Z395,(R (R Z4761 u8 8) u112 112),Z395,Z395⟩,⟨Z1182,Z6070,Z1182,Z1182⟩,⟨Z2011,Z6951,Z2011,Z2011⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u80 Z603 80),Z4975,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1362 27),Z6254,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2329,Z7112,Z2329,Z2329⟩,Z3319⟩,⟨⟨Z761,Z5352,Z761,Z761⟩,⟨Z1515,Z6510,Z1515,Z1515⟩,⟨Z2592,(R (R Z7322 u21 21) u85 85),Z2592,Z2592⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z852 u21 21),(R Z5433 u100 100),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1547,Z6702,Z1547,Z1547⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z7386,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z193 u100 100),Z3879,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u116 Z1028 116),Z5960,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6837,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7720,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z462,(R Z4809 u8 8),Z462,Z462⟩,⟨Z1216,Z6129,Z1216,Z1216⟩,⟨Z2117,Z6993,Z2117,Z2117⟩,(R u121 Z3149 121)⟩,⟨⟨Z669,Z5100,Z669,Z669⟩,⟨(R u91 Z1388 91),Z6372,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2380,Z7180,Z2380,Z2380⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3743,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z5477,Z906,Z906⟩,⟨(R u91 Z1585 91),Z6732,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2774 u38 38),Z7516,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z295,Z4066,Z295,Z295⟩,⟨Z1113,Z5989,Z1113,Z1113⟩,⟨(R u101 Z1896 101),Z6890,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z506,(R Z4838 u8 8),Z506,Z506⟩,⟨Z1250,Z6185,Z1250,Z1250⟩,⟨(R u108 Z2157 108),Z7047,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 Z699 80),Z5195,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1422 91),(R (R Z6418 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2516 121),(R (R Z7224 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3443⟩⟩,⟨⟨⟨Z87,Z3786,Z87,Z87⟩,⟨Z935,Z5596,Z935,Z935⟩,⟨(R u128 Z1636 128),Z6761,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2827,(R (R Z7575 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u80 Z381 80),Z4363,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1144 u85 85),Z6031,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R Z6919 u21 21) u85 85),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u57 Z2951 57)⟩,⟨⟨Z560,(R (R Z4885 u8 8) u112 112),Z560,Z560⟩,⟨Z1330,Z6226,Z1330,Z1330⟩,⟨Z2276,Z7089,Z2276,Z2276⟩,(R Z3263 u111 111)⟩,⟨⟨Z716,Z5326,Z716,Z716⟩,⟨Z1503,Z6469,Z1503,Z1503⟩,⟨(R u116 Z2571 116),Z7281,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3514⟩⟩,⟨⟨⟨Z161,Z3835,Z161,Z161⟩,⟨Z990,(R Z5785 u100 100),Z990,Z990⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6803,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2863,(R (R Z7630 u21 21) u85 85),Z2863,Z2863⟩⟩,⟨⟨(R u80 Z399 80),(R Z4767 u8 8),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1194,Z6094,Z1194,Z1194⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6959 u21 21) u85 85),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u80 Z608 80),Z5073,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1368 27),Z6269,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2336,Z7122,Z2336,Z2336⟩,Z3337⟩,⟨⟨(R u80 Z806 80),Z5361,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1519,Z6546,Z1519,Z1519⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z7330 u21 21) u85 85),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z815 80),(R Z5381 u100 100),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1533,Z6607,Z1533,Z1533⟩,⟨(R u99 Z2632 99),Z7340,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨(R Z167 u8 8),Z3860,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1003,(R (R Z5847 u112 112) u124 124),Z1003,Z1003⟩,⟨(R Z1737 u38 38),(R (R Z6810 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u128 Z2887 128),Z7649,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4782 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1199,Z6108,Z1199,Z1199⟩,⟨(R Z2060 u100 100),(R (R Z6968 u21 21) u85 85),(R Z2060 u100 100),(R Z2060 u100 100)⟩,(R u57 Z3106 57)⟩,⟨⟨Z621,(R Z5078 u100 100),Z621,Z621⟩,⟨(R u27 Z1376 27),Z6288,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2348,Z7135,Z2348,Z2348⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5443,Z883,Z883⟩,⟨Z1552,Z6715,Z1552,Z1552⟩,⟨(R u101 Z2729 101),(R (R Z7493 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z3990 u8 8),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1034 116),Z5965,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1879 37),Z6857,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2918 57),Z7756,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z475,(R Z4820 u8 8),Z475,Z475⟩,⟨(R Z1225 u8 8),Z6146,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2139 u44 44),Z7013,(R Z2139 u44 44),(R Z2139 u44 44)⟩,Z3175⟩,⟨⟨Z678,Z5123,Z678,Z678⟩,⟨Z1394,Z6391,Z1394,Z1394⟩,⟨(R u47 Z2392 47),Z7203,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z918,(R Z5500 u124 124),Z918,Z918⟩,⟨(R u91 Z1596 91),Z6738,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2786,Z7529,Z2786,Z2786⟩⟩,⟨⟨(R Z321 u8 8),Z4269,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1133,Z5999,Z1133,Z1133⟩,⟨(R u101 Z1932 101),Z6899,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z511,(R Z4845 u8 8),Z511,Z511⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6191,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2168,Z7056,Z2168,Z2168⟩,(R u128 Z3200 128)⟩,⟨⟨Z704,Z5218,Z704,Z704⟩,⟨(R Z1469 u21 21),(R (R Z6427 u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2541,Z7235,Z2541,Z2541⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z947 27),Z5661,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u80 Z1644 80),Z6768,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2832,(R (R Z7585 u21 21) u85 85),Z2832,Z2832⟩⟩,⟨⟨Z386,(R Z4736 u8 8),Z386,Z386⟩,⟨Z1155,Z6048,Z1155,Z1155⟩,⟨(R u37 Z1974 37),Z6926,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4898 u8 8) u124 124),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1350,Z6245,Z1350,Z1350⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7097 u21 21) u85 85),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R u47 Z742 47),Z5340,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1508,Z6482,Z1508,Z1508⟩,⟨(R u116 Z2580 116),Z7310,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u80 Z825 80) u112 112),(R Z5416 u124 124),(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨Z1537,Z6619,Z1537,Z1537⟩,⟨(R u116 Z2680 116),Z7354,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z181,Z3864,Z181,Z181⟩,⟨Z1016,(R (R Z5902 u21 21) u85 85),Z1016,Z1016⟩,⟨(R (R Z1761 u97 97) u100 100),Z6819,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u116 Z2892 116),Z7665,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4797 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1203,(R (R Z6117 u21 21) u85 85),Z1203,Z1203⟩,⟨(R u57 Z2074 57),Z6976,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z3132 121)⟩,⟨⟨Z643,Z5088,Z643,Z643⟩,⟨(R u91 Z1380 91),Z6354,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),Z7160,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z5460,Z892,Z892⟩,⟨(R u27 Z1560 27),Z6720,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2740 101),Z7501,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4010 u8 8) u100 100),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1106,Z5975,Z1106,Z1106⟩,⟨(R u37 Z1885 37),Z6872,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2925 57),Z7806,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z484,(R Z4827 u8 8),Z484,Z484⟩,⟨Z1232,Z6169,Z1232,Z1232⟩,⟨(R u108 Z2145 108),Z7034,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3181 u64 64)⟩,⟨⟨Z688,Z5139,Z688,Z688⟩,⟨(R u27 Z1399 27),(R (R Z6405 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2406 47),Z7212,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5517,Z927,Z927⟩,⟨Z1608,Z6750,Z1608,Z1608⟩,⟨Z2801,Z7554,Z2801,Z2801⟩⟩,⟨⟨Z334,Z4305,Z334,Z334⟩,⟨Z1137,Z6007,Z1137,Z1137⟩,⟨(R u101 Z1936 101),Z6905,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u27 Z524 27),(R (R Z4852 u8 8) u112 112),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6203,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u99 Z2211 99),Z7065,(R u99 Z2211 99),(R u99 Z2211 99)⟩,Z3204⟩,⟨⟨(R u80 Z709 80),(R Z5294 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1494 u85 85),(R (R Z6440 u21 21) u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2561,Z7245,Z2561,Z2561⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3822,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z971 91),(R Z5734 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6777,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2854,(R (R Z7594 u21 21) u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u80 Z390 80),(R Z4755 u8 8),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1168,Z6056,Z1168,Z1168⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6947,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u80 Z596 80),Z4953,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1356,Z6249,Z1356,Z1356⟩,⟨(R u101 Z2320 101),(R (R Z7105 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨(R u80 Z753 80),(R Z5349 u124 124),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1512,Z6488,Z1512,Z1512⟩,⟨Z2584,Z7318,Z2584,Z2584⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u80 Z829 80) u112 112),Z5427,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨Z1544,Z6664,Z1544,Z1544⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7374,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R Z190 u100 100),Z3874,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u116 Z1025 116),Z5957,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),Z6827,(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨(R u128 Z2899 128),Z7691,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z455,(R Z4802 u8 8),Z455,Z455⟩,⟨Z1210,Z6124,Z1210,Z1210⟩,⟨(R u121 Z2102 121),Z6986,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3142 121)⟩,⟨⟨Z665,Z5096,Z665,Z665⟩,⟨(R u91 Z1384 91),Z6369,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2377 u112 112),Z7176,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,(R Z5469 u100 100),Z901,Z901⟩,⟨(R u27 Z1572 27),Z6728,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2755,Z7509,Z2755,Z2755⟩⟩,⟨⟨Z285,(R Z4033 u8 8),Z285,Z285⟩,⟨Z1110,Z5982,Z1110,Z1110⟩,⟨(R u101 Z1892 101),Z6887,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z497,(R Z4834 u8 8),Z497,Z497⟩,⟨Z1242,Z6179,Z1242,Z1242⟩,⟨(R u108 Z2154 108),Z7041,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3192⟩,⟨⟨(R Z694 u16 16),(R Z5174 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1403 27),(R (R Z6410 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2488,(R (R Z7217 u21 21) u85 85),Z2488,Z2488⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,(R Z5581 u124 124),Z932,Z932⟩,⟨(R (R Z1631 u16 16) u64 64),Z6754,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2805,(R (R Z7568 u21 21) u85 85),Z2805,Z2805⟩⟩,⟨⟨Z350,Z4353,Z350,Z350⟩,⟨Z1141,Z6024,Z1141,Z1141⟩,⟨(R u101 Z1940 101),Z6914,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4867 u8 8) u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1307,Z6221,Z1307,Z1307⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z7084,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u80 Z713 80),Z5316,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1500,Z6454,Z1500,Z1500⟩,⟨(R Z2567 u52 52),Z7269,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3509⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R u91 Z982 91),(R (R (R Z5771 u100 100) u112 112) u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6796,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨Z2858,(R (R Z7610 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u80 Z396 80),(R Z4764 u8 8),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1183,Z6072,Z1183,Z1183⟩,⟨Z2028,Z6953,Z2028,Z2028⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z5020 u100 100),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1363 27),Z6256,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2330,Z7115,Z2330,Z2330⟩,Z3321⟩,⟨⟨(R Z776 u111 111),Z5354,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1516,Z6512,Z1516,Z1516⟩,⟨Z2594,(R (R Z7324 u21 21) u85 85),Z2594,Z2594⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z859 65),(R Z5436 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1548,Z6703,Z1548,Z1548⟩,⟨Z2700,Z7395,Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3881,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1030 116),Z5961,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1831,Z6840,Z1831,Z1831⟩,⟨(R u116 Z2904 116),Z7721,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z463,(R (R Z4810 u8 8) u124 124),Z463,Z463⟩,⟨Z1219,Z6130,Z1219,Z1219⟩,⟨Z2122,Z6995,Z2122,Z2122⟩,(R u121 Z3150 121)⟩,⟨⟨Z670,Z5104,Z670,Z670⟩,⟨(R u91 Z1389 91),Z6377,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2381 u112 112),Z7182,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R Z5488 u112 112),Z907,Z907⟩,⟨(R u91 Z1586 91),Z6734,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2776 u38 38),Z7519,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z296,Z4135,Z296,Z296⟩,⟨Z1114,Z5990,Z1114,Z1114⟩,⟨(R u101 Z1897 101),Z6891,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z507,(R Z4840 u8 8),Z507,Z507⟩,⟨Z1251,Z6186,Z1251,Z1251⟩,⟨(R u108 Z2158 108),Z7050,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u80 Z700 80),Z5199,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1423 91),(R (R Z6419 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2519 121),(R (R Z7225 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3445⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨Z936,Z5606,Z936,Z936⟩,⟨(R u80 Z1640 80),Z6762,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2828,(R (R Z7576 u21 21) u85 85),Z2828,Z2828⟩⟩,⟨⟨Z382,(R Z4443 u112 112),Z382,Z382⟩,⟨(R Z1145 u85 85),Z6034,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),Z6920,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z565,(R (R (R Z4886 u8 8) u112 112) u124 124),Z565,Z565⟩,⟨Z1331,Z6237,Z1331,Z1331⟩,⟨(R u47 (R u37 Z2278 37) 47),Z7092,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,(R u128 Z3292 128)⟩,⟨⟨Z717,Z5327,Z717,Z717⟩,⟨Z1504,Z6470,Z1504,Z1504⟩,⟨Z2573,Z7290,Z2573,Z2573⟩,Z3515⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3839,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z992,(R (R Z5787 u100 100) u124 124),Z992,Z992⟩,⟨Z1712,Z6804,Z1712,Z1712⟩,⟨Z2869,Z7633,Z2869,Z2869⟩⟩,⟨⟨Z402,(R Z4768 u8 8),Z402,Z402⟩,⟨(R Z1195 u85 85),Z6101,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6960 u21 21) u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z5074,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1369 27),Z6270,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2339,Z7125,Z2339,Z2339⟩,Z3339⟩,⟨⟨(R u80 Z808 80),Z5362,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1520,Z6562,Z1520,Z1520⟩,⟨(R u116 Z2621 116),Z7332,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30936 ok30936)
