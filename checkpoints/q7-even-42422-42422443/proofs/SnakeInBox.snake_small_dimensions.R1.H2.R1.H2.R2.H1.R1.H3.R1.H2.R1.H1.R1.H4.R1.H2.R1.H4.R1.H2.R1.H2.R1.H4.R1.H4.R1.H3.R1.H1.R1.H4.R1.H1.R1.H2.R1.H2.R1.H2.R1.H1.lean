import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s19394 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1135017070347386952) (lf 286725) (lf 286725)) (lf 106114751783085) (lf 1810525) (lf 70927023611969)) (node (node (lf 945840594210685075) (lf 84671790792716) (lf 945840594210685075) (lf 945840594210685075)) (lf 4362592315) (lf 107598678076773038304280612) (lf 3408183)) (node (node (lf 122606352326799) (lf 1441840) (lf 122606352326799) (lf 122606352326799)) (lf 4899528773) (lf 1941613) (lf 3260781)) (node (node (lf 89464347826477860678582308) (lf 7231862345302922264590) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1744981) (lf 16980549845) (lf 954870334661230632))) (node (node (node (lf 1597603) (lf 1035951072684589152) (lf 1597603) (lf 1597603)) (lf 134152768102564) (lf 69825498701911) (lf 17249018081)) (node (node (lf 5838725143) (lf 96766553096206) (lf 5838725143) (lf 5838725143)) (lf 17114325179) (lf 9003056068993060733092) (lf 3178821)) (node (node (lf 6510092321) (lf 122058944790596) (lf 6510092321) (lf 6510092321)) (lf 1695939) (lf 13503516619794991923246) (lf 3449251)) (node (node (lf 1342130966160048162) (lf 8560289130689348747284) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 52232641372183) (lf 8523849851) (lf 1026927928967725100))) (node (node (node (lf 4764917767) (lf 9371846796239801221150) (lf 4764917767) (lf 4764917767)) (lf 1368215) (lf 9371950412022486253726) (lf 3408153)) (node (node (lf 828750302635278484) (lf 127553281785876) (lf 828750302635278484) (lf 828750302635278484)) (lf 869299194036617376) (lf 1908841) (lf 3244369)) (node (node (lf 29140078370853) (lf 127558247841886) (lf 29140078370853) (lf 29140078370853)) (lf 6241755149) (lf 17248886961) (lf 878296495538143256)) (node (node (lf 130304007577741) (lf 8707755012281399296048) (lf 130304007577741) (lf 130304007577741)) (lf 16711950551) (lf 70926889492573) (lf 878307492533633076))) (node (node (node (lf 927837191354310794) (lf 9371846811632964010042) (lf 927837191354310794) (lf 927837191354310794)) (lf 16711622837) (lf 1153045214564941984) (lf 3457321)) (node (node (lf 14832378005) (lf 107762877497376) (lf 14832378005) (lf 14832378005)) (lf 97926681079912863791333380) (lf 16712016101) (lf 3318163)) (node (node (lf 1368103) (lf 7231862344203410636812) (lf 1368103) (lf 1368103)) (lf 7449862223) (lf 2007157) (lf 878307491057238046)) (node (lf 855780697969049742) (lf 1117015867118911640) (lf 70927023726655) (lf 1144021520219095098)))) (node (node (node (node (lf 548883) (lf 1008922877850550356) (lf 548883) (lf 548883)) (lf 12953460911) (lf 12839366271999406669900) (lf 70926620958785)) (node (node (lf 10182981044251920580612) (lf 1146892) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 4228341807) (lf 130307497681093) (lf 3522871)) (node (node (lf 8191075032088930599054) (lf 127555160834096) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 13490512069) (lf 13429720636300764741676) (lf 3211631)) (node (node (lf 10920940896786848227364) (lf 8191147080333092323342) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 12544308438262509879316) (lf 16443416757) (lf 1035935127954047016))) (node (node (node (lf 4630618117) (lf 1035953271707844708) (lf 4630618117) (lf 4630618117)) (lf 516153) (lf 69825364418591) (lf 3318163)) (node (node (lf 14429642899) (lf 122055320911886) (lf 14429642899) (lf 14429642899)) (lf 1581121) (lf 57731273482279) (lf 3293509)) (node (node (lf 123705863954585) (lf 140750642741316) (lf 123705863954585) (lf 123705863954585)) (lf 1925315) (lf 17114718383) (lf 3187075)) (node (node (lf 3288702989) (lf 90170691190816) (lf 3288702989) (lf 3288702989)) (lf 1540282755446259734) (lf 8255135803) (lf 878300895061114926))) (node (node (node (lf 13355901063) (lf 9371846801737359360040) (lf 13355901063) (lf 13355901063)) (lf 3825639465) (lf 8657838175) (lf 3522841)) (node (node (lf 10404369013426501148690) (lf 90170288537626) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9445602264933327044768) (lf 66527500755017) (lf 3490133)) (node (node (lf 88255274378863047984037892) (lf 129757942218856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13758931085) (lf 140753462198448) (lf 878307490654584856)) (node (node (lf 1062946280693858444) (lf 130855172161606) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101239497) (lf 141304224768221) (lf 1008913530995081268))) (node (node (node (lf 122893) (lf 9371909869724328706120) (lf 122893) (lf 122893)) (lf 16711622825) (lf 15772459235) (lf 3244331)) (node (node (lf 120957017735316) (lf 127554087092256) (lf 120957017735316) (lf 120957017735316)) (lf 8412670170696942895236) (lf 16712016073) (lf 3424613)) (node (node (lf 11342766243) (lf 8707655913298387664908) (lf 11342766243) (lf 11342766243)) (lf 16040845519) (lf 8121131061) (lf 1008913529518686238)) (node (lf 8781505959783715618958) (lf 6241869851) (lf 14093889002892771967038) (lf 1008913531800387648)))) (node (node (node (node (lf 1335429) (lf 1135023667417153620) (lf 1335429) (lf 1335429)) (lf 864788446912544936) (lf 139103322218709) (lf 141304359002305)) (node (node (lf 14295441557) (lf 122055186694156) (lf 14295441557) (lf 14295441557)) (lf 8523341871) (lf 134705812644037) (lf 3350935)) (node (node (lf 1318945) (lf 1802332) (lf 1318945) (lf 1318945)) (lf 127556839325892) (lf 15906676909) (lf 3482023)) (node (node (lf 128105521225897) (lf 108861181181966) (lf 128105521225897) (lf 128105521225897)) (lf 16443482325) (lf 1693423836756607032) (lf 878297596391964716))) (node (node (node (lf 10000375941) (lf 1117019164512288870) (lf 10000375941) (lf 10000375941)) (lf 516119) (lf 140202833862815) (lf 3547567)) (node (node (lf 1261025489527685140) (lf 84672327663636) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11806492703664705568800) (lf 13208337187768711561254) (lf 3293511)) (node (node (lf 15101075617) (lf 129755660517446) (lf 15101075617) (lf 15101075617)) (lf 630853) (lf 17248936173) (lf 3539325)) (node (node (lf 7315234829) (lf 96768029491236) (lf 7315234829) (lf 7315234829)) (lf 14967038103) (lf 16980598971) (lf 963877534318641198))) (node (node (node (lf 1269899) (lf 8486529186987256873000) (lf 1269899) (lf 1269899)) (lf 4362543129) (lf 70925010313249) (lf 3326235)) (node (node (lf 8043618172539877081226) (lf 122056126218266) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 811075) (lf 66527500738601) (lf 3539287)) (node (node (lf 125906229469349) (lf 140753327095916) (lf 125906229469349) (lf 125906229469349)) (lf 1695823) (lf 1666398940121808978) (lf 1008913529116033048)) (node (lf 7449600047) (lf 16711852185) (lf 139104664527069) (lf 1144021519816441908))) (node (node (node (lf 3288604685) (lf 9371972920119112007752) (lf 3288604685) (lf 3288604685)) (lf 4228341787) (lf 57731139264581) (lf 3440943)) (node (node (lf 1302559) (lf 1343524) (lf 1302559) (lf 1302559)) (lf 98531217821735768226848834) (lf 7449976939) (lf 3408231)) (node (node (lf 15503515811) (lf 127552744914956) (lf 15503515811) (lf 15503515811)) (lf 1513262256589733960) (lf 7852564565) (lf 1135014319085289502)) (node (lf 3288719405) (lf 14832853203) (lf 1153061709118423230) (lf 1135014321366990912)))) (node (node (node (node (lf 1335431) (lf 1117010368419266646) (lf 1335431) (lf 1335431)) (lf 1387172460663054356) (lf 16980353237) (lf 17249050873)) (node (node (lf 7822230218758660702340) (lf 140746884644876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953575583) (lf 134705543946405) (lf 3473729)) (node (node (lf 53330676293663) (lf 1949806) (lf 53330676293663) (lf 53330676293663)) (lf 1695949) (lf 9298226494919463764140) (lf 3252619)) (node (node (lf 1044936279962468516) (lf 8707908115977032499214) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 134705007206597) (lf 17249018041) (lf 900827139401121836))) (node (node (node (lf 13221666949) (lf 1144050657881211000) (lf 13221666949) (lf 13221666949)) (lf 1515687) (lf 8265145767599913156766) (lf 3293453)) (node (node (lf 1261038684137005076) (lf 107762072190996) (lf 1261038684137005076) (lf 1261038684137005076)) (lf 106115691323553) (lf 1071984270166999238) (lf 3293515)) (node (node (lf 303139) (lf 127558113624156) (lf 303139) (lf 303139)) (lf 6241755205) (lf 17248936113) (lf 3441023)) (node (node (lf 59926403915789) (lf 107763951239216) (lf 59926403915789) (lf 59926403915789)) (lf 14430150857) (lf 16846250171) (lf 1116999921649516590))) (node (node (node (lf 3154370575) (lf 9371846803936382615596) (lf 3154370575) (lf 3154370575)) (lf 8120639513) (lf 17248821471) (lf 3326245)) (node (node (lf 10403094669) (lf 140747824168986) (lf 10403094669) (lf 10403094669)) (lf 1859779) (lf 15638257893) (lf 3277149)) (node (node (lf 8412490009117514285188) (lf 8707502790911056789516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 647183) (lf 2056419) (lf 1144021517937393688)) (node (lf 105015240155279) (lf 16711753881) (lf 1139548161054703836) (lf 963877535123947578))) (node (node (node (lf 1812111379) (lf 9372081006510169096264) (lf 1812111379) (lf 1812111379)) (lf 16778772667) (lf 59930430971941) (lf 3473717)) (node (node (lf 88521357615247) (lf 122056797306916) (lf 88521357615247) (lf 88521357615247)) (lf 7896134315035445444742) (lf 15906726115) (lf 3309929)) (node (node (lf 57727112241189) (lf 8781695091172493295628) (lf 57727112241189) (lf 57727112241189)) (lf 14430150867) (lf 16712114405) (lf 878300894658461736)) (node (lf 35737416605737) (lf 14967070875) (lf 70927023841377) (lf 1008916280780783688))))) (node (node (node (node (node (lf 155655) (lf 1144024265844047944) (lf 155655) (lf 155655)) (lf 11879702701) (lf 68725987057755) (lf 70926889590881)) (node (node (lf 1220629) (lf 87970325725196) (lf 1220629) (lf 1220629)) (lf 4362592303) (lf 107598678058756990325784612) (lf 3424567)) (node (node (lf 122608365609119) (lf 107763951239216) (lf 122608365609119) (lf 122608365609119)) (lf 57729259987013) (lf 68726792429613) (lf 3309933)) (node (node (lf 10920940892388331929636) (lf 8560027918612425900046) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 46734814781461) (lf 16980549813) (lf 963877533915988008))) (node (node (node (lf 7158066364012550996100) (lf 1117015865977405536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134152768102548) (lf 53332690001951) (lf 17249018049)) (node (node (lf 10671562903) (lf 1163278) (lf 10671562903) (lf 10671562903)) (lf 12819226783) (lf 9003074083391570215076) (lf 3195205)) (node (node (lf 10805829785) (lf 127556503011396) (lf 10805829785) (lf 10805829785)) (lf 1794255) (lf 13503584176538449985582) (lf 3473785)) (node (node (lf 1342130966965354530) (lf 8707908119275567382548) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1540282755446358086) (lf 8389615675) (lf 1116999921515298860))) (node (node (node (lf 10134610055) (lf 8412616109902717845544) (lf 10134610055) (lf 10134610055)) (lf 104465954029718) (lf 1843297) (lf 3424537)) (node (node (lf 1269787) (lf 129752305074196) (lf 1269787) (lf 1269787)) (lf 1153027620231119024) (lf 66527500755045) (lf 3260753)) (node (node (lf 55528357437477) (lf 129757271130206) (lf 55528357437477) (lf 55528357437477)) (lf 7315496973) (lf 140753462198504) (lf 878297595049787416)) (node (node (lf 130303739076749) (lf 108864805060676) (lf 130303739076749) (lf 130303739076749)) (lf 15101255833) (lf 14020102025499227619436) (lf 900827139937992756))) (node (node (node (lf 7600842271574514024582) (lf 8412616123096857378880) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12953526441) (lf 6913040483) (lf 3506473)) (node (node (lf 14832377997) (lf 108862389141536) (lf 14832377997) (lf 14832377997)) (lf 8412670172896167502018) (lf 15638241481) (lf 3342687)) (node (node (lf 3154452519) (lf 8560027917512914272268) (lf 3154452519) (lf 3154452519)) (lf 14966972615) (lf 8389599349) (lf 900827138461597726)) (node (lf 1071961176731410598) (lf 1794139) (lf 70927023595583) (lf 900827140743299136)))) (node (node (node (node (lf 9518817198302440767492) (lf 1026937276360065108) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686313) (lf 12839492374438441861196) (lf 141304359002361)) (node (node (lf 14295408787) (lf 107761535320076) (lf 14295408787) (lf 14295408787)) (lf 4228341791) (lf 125909316706469) (lf 3359035)) (node (node (lf 8191210140627843104918) (lf 130853695766576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128106595147973) (lf 13429788191944845393964) (lf 3285391)) (node (node (lf 128104447402149) (lf 8560081961807954444302) (lf 128104447402149) (lf 128104447402149)) (lf 14832804051) (lf 2039929) (lf 1116999921246863400))) (node (node (node (lf 2483200005) (lf 1117018065000661092) (lf 2483200005) (lf 2483200005)) (lf 466983) (lf 105784551419033653416149022) (lf 3326211)) (node (node (lf 14429708439) (lf 127552879132686) (lf 14429708439) (lf 14429708439)) (lf 70922862469153) (lf 61029942616135) (lf 3342661)) (node (node (lf 123708011454623) (lf 120959567364166) (lf 123708011454623) (lf 123708011454623)) (lf 1925339) (lf 140203773452463) (lf 3219847)) (node (node (lf 7315267629) (lf 8117360113933724549152) (lf 7315267629) (lf 7315267629)) (lf 14967038163) (lf 17114833147) (lf 878307492130979886))) (node (node (node (lf 13356032135) (lf 9150593959243499175976) (lf 13356032135) (lf 13356032135)) (lf 3825639449) (lf 6510338081) (lf 3162395)) (node (node (lf 10671579283) (lf 1261594) (lf 10671579283) (lf 10671579283)) (lf 1153027619828400288) (lf 66527500754985) (lf 3359063)) (node (node (lf 88255274414894044026257412) (lf 130857453863016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15906611405) (lf 140753462165680) (lf 900827138058944536)) (node (node (lf 1433647) (lf 8707908145663846449220) (lf 1433647) (lf 1433647)) (lf 16711950549) (lf 139105067180253) (lf 1026927929504596020))) (node (node (node (lf 3288604687) (lf 9371954905720602493000) (lf 3288604687) (lf 3288604687)) (lf 16711622809) (lf 15772475619) (lf 3309867)) (node (node (lf 120957017735308) (lf 129753110380576) (lf 120957017735308) (lf 120957017735308)) (lf 8412670172895966150788) (lf 16712016041) (lf 3457381)) (node (node (lf 11745435815) (lf 107761535320076) (lf 11745435815) (lf 11745435815)) (lf 14966972559) (lf 8389566565) (lf 1026927928028200990)) (node (lf 1071961176664227982) (lf 6376087579) (lf 140203773386943) (lf 1026927930309902400)))) (node (node (node (node (lf 1597573) (lf 1144030866671910996) (lf 1597573) (lf 1597573)) (lf 1482805) (lf 15101305045) (lf 17249067257)) (node (node (lf 117110136316053) (lf 127552744914956) (lf 117110136316053) (lf 117110136316053)) (lf 8523341855) (lf 128108474179749) (lf 3375425)) (node (node (lf 35736342749209) (lf 1818718) (lf 35736342749209) (lf 35736342749209)) (lf 876621) (lf 16980484301) (lf 3359091)) (node (node (lf 828759099802173604) (lf 130851414065166) (lf 828759099802173604) (lf 828759099802173604)) (lf 14832803989) (lf 1693419988130267192) (lf 878300894926897196))) (node (node (node (lf 11074117765) (lf 1135033563021803622) (lf 11074117765) (lf 11074117765)) (lf 319511) (lf 140202699612319) (lf 3383707)) (node (node (lf 10330428900450345598996) (lf 87970862596116) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11806492703664705503264) (lf 13208364209916567142438) (lf 3162443)) (node (node (lf 123708011454617) (lf 130855172161606) (lf 123708011454617) (lf 123708011454617)) (lf 761933) (lf 16040960177) (lf 3359103)) (node (node (lf 26941055082509) (lf 7231916400593078714404) (lf 26941055082509) (lf 26941055082509)) (lf 14430036119) (lf 17114816747) (lf 1008913530592428078))) (node (node (node (lf 1207006484530044932) (lf 9150611973642008690728) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 8120705081) (lf 8657838113) (lf 3440927)) (node (node (lf 10805797013) (lf 127553684439066) (lf 10805797013) (lf 10805797013)) (lf 1614019) (lf 57731139051561) (lf 3539291)) (node (node (lf 125906229502117) (lf 140753461313646) (lf 125906229502117) (lf 125906229502117)) (lf 647239) (lf 2056437) (lf 1026927927625547800)) (node (lf 7449468943) (lf 16711950537) (lf 1153060609606975724) (lf 878307492936286266))) (node (node (node (lf 270349) (lf 9150620998433449492552) (lf 270349) (lf 270349)) (lf 8254873627) (lf 59930162520133) (lf 3375413)) (node (node (lf 52229017165851) (lf 107763145932836) (lf 52229017165851) (lf 52229017165851)) (lf 98530627489893313900199942) (lf 893035) (lf 3424615)) (node (node (lf 15503581351) (lf 130851279847436) (lf 15503581351) (lf 15503581351)) (lf 5839167571) (lf 7852564533) (lf 1144021518340046878)) (node (lf 35737416622121) (lf 16846135515) (lf 1153061708313116862) (lf 1144021520621748288)))) (node (node (node (node (lf 1597575) (lf 1135024766928781398) (lf 1597575) (lf 1597575)) (lf 11363716797751741415444) (lf 9298167940976811344076) (lf 141304224751809)) (node (node (lf 1237015) (lf 81373390077966) (lf 1237015) (lf 1237015)) (lf 17114341567) (lf 9003074085041039229124) (lf 3506497)) (node (node (lf 4362346521) (lf 2097280) (lf 4362346521) (lf 4362346521)) (lf 1679555) (lf 1957999) (lf 3375481)) (node (node (lf 1044936280432255142) (lf 127553281785876) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 121510330671253) (lf 16712016057) (lf 954870334929666092))) (node (node (node (lf 13221798021) (lf 1144052856904466556) (lf 13221798021) (lf 13221798021)) (lf 1515671) (lf 9371954918371161194654) (lf 3326221)) (node (node (lf 10805780631) (lf 108861583835156) (lf 10805780631) (lf 10805780631)) (lf 141300197744801) (lf 1071984270166999206) (lf 3342667)) (node (node (lf 319523) (lf 129757136912476) (lf 319523) (lf 319523)) (lf 7315497029) (lf 17248919785) (lf 3506559)) (node (node (lf 11068532859376786243596) (lf 108863462883376) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 16711868629) (lf 16846119099) (lf 1135014320159031342))) (node (node (node (lf 783713206178758790) (lf 9150422825756193669166) (lf 783713206178758790) (lf 783713206178758790)) (lf 12953526453) (lf 15101321377) (lf 3375401)) (node (node (lf 14832328853) (lf 90170691190816) (lf 14832328853) (lf 14832328853)) (lf 1613893) (lf 16712016103) (lf 3342685)) (node (node (lf 8412526037914533249156) (lf 84671790792716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6375989319) (lf 2056403) (lf 878294296917508126)) (node (lf 131403519221903) (lf 1117015867253227672) (lf 1153060609204256988) (lf 1008913531397734458))) (node (node (node (lf 10403094675) (lf 9150621013826612281444) (lf 10403094675) (lf 10403094675)) (lf 137451705688218) (lf 57731139018789) (lf 3506485)) (node (node (lf 122606352326811) (lf 127554355527716) (lf 122606352326811) (lf 122606352326811)) (lf 8486430125394151096454) (lf 16846266603) (lf 3178861)) (node (node (lf 57727649128485) (lf 87970459942926) (lf 57727649128485) (lf 57727649128485)) (lf 14295916691) (lf 16712114389) (lf 878304193193394216)) (node (lf 3288703017) (lf 14698569883) (lf 70927023841345) (lf 1026930679290298440))))) (node (node (node (node (node (lf 286727) (lf 1144024269602144328) (lf 286727) (lf 286727)) (lf 106114751783081) (lf 68725987057749) (lf 70926889590849)) (node (node (lf 46732801155093) (lf 90169349013516) (lf 46732801155093) (lf 46732801155093)) (lf 4362592287) (lf 107598678076771388835266596) (lf 3473719)) (node (node (lf 122606218076303) (lf 108863462883376) (lf 122606218076303) (lf 122606218076303)) (lf 7047028807) (lf 13429788191944845590604) (lf 3342701)) (node (node (lf 10920940896786378440740) (lf 8707601871202370748430) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 51132995510293) (lf 16443547861) (lf 1008913530189774888))) (node (node (node (lf 1409392645) (lf 1135030264486920288) (lf 1409392645) (lf 1409392645)) (lf 1098979476296204436) (lf 69825498701855) (lf 17248821441)) (node (node (lf 14429659287) (lf 108861181181966) (lf 14429659287) (lf 14429659287)) (lf 17114325167) (lf 9003074085041038983332) (lf 3227973)) (node (node (lf 12953329823) (lf 129755526299716) (lf 12953329823) (lf 12953329823)) (lf 1925327) (lf 17114718439) (lf 3506553)) (node (node (lf 1417261) (lf 8781695095570539806740) (lf 1417261) (lf 1417261)) (lf 1540282755446358038) (lf 8523833435) (lf 1135014320024813612))) (node (node (node (lf 11208351879) (lf 8486403086197690269736) (lf 11208351879) (lf 11208351879)) (lf 1515577) (lf 6510338141) (lf 3473689)) (node (node (lf 1270064574955216914) (lf 130851816718356) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1153027620231119008) (lf 57731273498697) (lf 3293521)) (node (node (lf 55528894308389) (lf 130856782774366) (lf 55528894308389) (lf 55528894308389)) (lf 14832738501) (lf 1153052362330144944) (lf 878300893584719896)) (node (node (lf 129754184655012) (lf 127556503011396) (lf 129754184655012) (lf 129754184655012)) (lf 16711868617) (lf 14020102025499227619420) (lf 954870335466537012))) (node (node (node (lf 2214715405) (lf 9371846814931498893376) (lf 2214715405) (lf 2214715405)) (lf 16711688377) (lf 106993846205060452603936802) (lf 3522857)) (node (node (lf 14832279693) (lf 120957017227296) (lf 14832279693) (lf 14832279693)) (lf 7822338331541218279556) (lf 15638241449) (lf 3514795)) (node (node (lf 6912548903) (lf 8707601870102859120652) (lf 6912548903) (lf 6912548903)) (lf 16040714439) (lf 8121131109) (lf 954870333990141982)) (node (lf 1071953480082833550) (lf 6376104027) (lf 14093889002893577404478) (lf 954870336271843392)))) (node (node (node (node (lf 1106053) (lf 1035944475614822484) (lf 1106053) (lf 1106053)) (lf 12953460909) (lf 12839492372788973043788) (lf 17249067261)) (node (node (lf 117110136283283) (lf 108861046964236) (lf 117110136283283) (lf 117110136283283)) (lf 8523341883) (lf 130307766132933) (lf 3391803)) (node (node (lf 8191210140627843104910) (lf 1605700) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 15638012103) (lf 13429788191944442740780) (lf 3309935)) (node (node (lf 128104984289445) (lf 8707655914397899292686) (lf 128104984289445) (lf 128104984289445)) (lf 14295916741) (lf 1693423836756607080) (lf 1135014319756378152))) (node (node (node (lf 4630683653) (lf 1135032463510175844) (lf 4630683653) (lf 4630683653)) (lf 466967) (lf 140202833862871) (lf 3416479)) (node (node (lf 7895918115861830975622) (lf 129751902421006) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11806208975238511067168) (lf 13208364209916567371846) (lf 3162439)) (node (node (lf 12953329817) (lf 122059079008326) (lf 12953329817) (lf 12953329817)) (lf 8634058124478226382986) (lf 9372022478413690945710) (lf 3391869)) (node (node (lf 3020201997) (lf 8560081971703559094304) (lf 3020201997) (lf 3020201997)) (lf 14430134471) (lf 16980599019) (lf 900827139535339566))) (node (node (node (lf 1155211) (lf 9298167911833444024360) (lf 1155211) (lf 1155211)) (lf 8120639541) (lf 8657838173) (lf 3277083)) (node (node (lf 12550660251) (lf 108861986488346) (lf 12550660251) (lf 12550660251)) (lf 565315) (lf 57731273269289) (lf 3408215)) (node (node (lf 99517413531813) (lf 140753058660456) (lf 99517413531813) (lf 99517413531813)) (lf 14832738445) (lf 140753327947952) (lf 954870333587488792)) (node (node (lf 7449485359) (lf 8781695121958818873412) (lf 7449485359) (lf 7449485359)) (lf 15101239449) (lf 141304224719085) (lf 1116999922052169780))) (node (node (node (lf 270351) (lf 8486529204579442917448) (lf 270351) (lf 270351)) (lf 9150449853405299277976) (lf 15504007331) (lf 3326251)) (node (node (lf 120956615032972) (lf 130852622024736) (lf 120956615032972) (lf 120956615032972)) (lf 1630279) (lf 15638012073) (lf 3539301)) (node (node (lf 11342766215) (lf 108861046964236) (lf 11342766215) (lf 11342766215)) (lf 16040714383) (lf 8389566549) (lf 1035935127282958366)) (node (lf 1450033) (lf 104576584825608357357961242) (lf 1153061709118554334) (lf 1035935129564659776)))) (node (node (node (node (lf 1138823) (lf 1008923977362178134) (lf 1138823) (lf 1138823)) (lf 64324987297813) (lf 139103322218701) (lf 17249067233)) (node (node (lf 14295670933) (lf 129751768203276) (lf 14295670933) (lf 14295670933)) (lf 12953575611) (lf 134706081079493) (lf 3408193)) (node (node (lf 4362346527) (lf 1900648) (lf 4362346527) (lf 4362346527)) (lf 876635) (lf 16980484269) (lf 3391859)) (node (node (lf 8560118009301034123428) (lf 8560172033800502018062) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 16443416773) (lf 1693423836756508728) (lf 878304193461829676))) (node (node (node (lf 13221601413) (lf 1144040762276560998) (lf 13221601413) (lf 13221601413)) (lf 1396149973103722518) (lf 140202699579551) (lf 3178765)) (node (node (lf 1261038683667218452) (lf 90169885884436) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 96718788228421268019740704) (lf 131407277777095) (lf 3195211)) (node (node (lf 1008911880453079192) (lf 140750776959046) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 893005) (lf 17248936169) (lf 3383707)) (node (node (lf 59926672416805) (lf 7305703376888051138596) (lf 59926672416805) (lf 59926672416805)) (lf 999917328870719638) (lf 17114816731) (lf 1026927929101942830))) (node (node (node (lf 918828891447050372) (lf 9150620980841263448104) (lf 918828891447050372) (lf 918828891447050372)) (lf 3825541145) (lf 15101321437) (lf 3227941)) (node (node (lf 10805797005) (lf 129752707727386) (lf 10805797005) (lf 10805797005)) (lf 1630403) (lf 66527500509225) (lf 3178845)) (node (node (lf 6641602578041397330052) (lf 78074720927756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 778319) (lf 2007267) (lf 1116999920173121560)) (node (lf 91277957943850287122137102) (lf 15101141145) (lf 1153060609606975708) (lf 900827140340645946))) (node (node (node (lf 401421) (lf 9371981927318366765128) (lf 401421) (lf 401421)) (lf 1414197357364863002) (lf 55531981545509) (lf 3391797)) (node (node (lf 52228882915343) (lf 108862657576996) (lf 52228882915343) (lf 52228882915343)) (lf 98531217785703672605851654) (lf 909419) (lf 3457383)) (node (node (lf 8486285992611741450374) (lf 8560172032700990390284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6107603027) (lf 7852433461) (lf 878296496611885096)) (node (lf 3288719401) (lf 14967070931) (lf 2105473) (lf 954873085252239432)))) (node (node (node (node (lf 1597579) (lf 1144031966183538774) (lf 1597579) (lf 1597579)) (lf 101716973625493) (lf 1826911) (lf 17249050849)) (node (node (lf 2080579607) (lf 87970459942926) (lf 2080579607) (lf 2080579607)) (lf 12819325103) (lf 9003074085041039229092) (lf 3522881)) (node (node (lf 6509830169) (lf 108864805060676) (lf 6509830169) (lf 6509830169)) (lf 1794253) (lf 69826438291503) (lf 3408249)) (node (node (lf 1044936280432255140) (lf 8191345242015231868948) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 9003002017000365523092) (lf 1153058410180968632) (lf 963877534184423468))) (node (node (node (lf 1105927) (lf 9150395792063801491480) (lf 1105927) (lf 1105927)) (lf 1564839) (lf 9371954918371161129118) (lf 3277077)) (node (node (lf 10805780629) (lf 120956211920916) (lf 10805780629) (lf 10805780629)) (lf 106115288670369) (lf 1044962122311188646) (lf 3178833)) (node (node (lf 124255955353763) (lf 130856648556636) (lf 124255955353763) (lf 124255955353763)) (lf 5167947789) (lf 15906709681) (lf 878288798956634136)) (node (node (lf 97318390243469) (lf 129754184122416) (lf 97318390243469) (lf 97318390243469)) (lf 14430150809) (lf 9372081034554964132026) (lf 1144021519413788718))) (node (node (node (lf 927828394254614662) (lf 9371846805035894243374) (lf 927828394254614662) (lf 927828394254614662)) (lf 12416622761) (lf 15101304993) (lf 3408169)) (node (node (lf 14832328845) (lf 96767761055776) (lf 14832328845) (lf 14832328845)) (lf 55531042054213) (lf 15638257865) (lf 3162463)) (node (node (lf 8412526040113556504708) (lf 87970325725196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7449731143) (lf 1859795) (lf 878296495940796446)) (node (lf 131403384938639) (lf 1117010369560772760) (lf 2089087) (lf 1116999922454822970))) (node (node (node (lf 14161191059) (lf 78074720927756) (lf 14161191059) (lf 14161191059)) (lf 16778748058) (lf 64328745918533) (lf 3522869)) (node (node (lf 88521357582479) (lf 129753378816036) (lf 88521357582479) (lf 88521357582479)) (lf 8486466157489704943750) (lf 16040943843) (lf 3195245)) (node (node (lf 57728185999397) (lf 8560009904213916385294) (lf 57728185999397) (lf 57728185999397)) (lf 14430134419) (lf 16712114357) (lf 878307491728326696)) (node (lf 4362477613) (lf 16846119067) (lf 70927023808609) (lf 1035937878545055816))))) (node (node (node (node (node (lf 286739) (lf 963886881576763476) (lf 286739) (lf 286739)) (lf 11879702697) (lf 105181121531399715726983244) (lf 70926889394241)) (node (node (lf 10182836929063844724740) (lf 96766418878476) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 8523358271) (lf 128108474425541) (lf 3506487)) (node (node (lf 122606218043535) (lf 120958090969136) (lf 122606218043535) (lf 122606218043535)) (lf 7047028805) (lf 13429788191944845590572) (lf 3162479)) (node (node (lf 10920940896786848227366) (lf 7231916388498450808846) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 64327135043605) (lf 16443547829) (lf 1026927928699289640))) (node (node (node (lf 2483134469) (lf 1144037463741677664) (lf 2483134469) (lf 2483134469)) (lf 134152566636692) (lf 69825364451415) (lf 9482770506747171569856)) (node (node (lf 10671546515) (lf 120955809267726) (lf 10671546515) (lf 10671546515)) (lf 17114325151) (lf 1892455) (lf 3260741)) (node (node (lf 15100813471) (lf 130855037943876) (lf 15100813471) (lf 15100813471)) (lf 1794243) (lf 16040911023) (lf 3539321)) (node (node (lf 3288703013) (lf 6493992592248802672672) (lf 3288703013) (lf 3288703013)) (lf 1540278906820018198) (lf 8523833403) (lf 1144021519279570988))) (node (node (node (lf 13355835527) (lf 9150485872852442087464) (lf 13355835527) (lf 13355835527)) (lf 4362543157) (lf 70925010329693) (lf 3490073)) (node (node (lf 1270064576834265106) (lf 140747421515796) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1153027620231053472) (lf 57731273498665) (lf 3391829)) (node (node (lf 55528894341157) (lf 140752387571806) (lf 55528894341157) (lf 55528894341157)) (lf 15906480325) (lf 130857723297968) (lf 878304192119652376)) (node (node (lf 129754184654988) (lf 122059079008326) (lf 129754184654988) (lf 129754184654988)) (lf 14430052505) (lf 141304224768237) (lf 963877534721294388))) (node (node (node (lf 3288457229) (lf 9371900862525073948744) (lf 3288457229) (lf 3288457229)) (lf 12416524441) (lf 15504023779) (lf 3162411)) (node (node (lf 87971266199692) (lf 122056528871456) (lf 87971266199692) (lf 87971266199692)) (lf 8412634141899923931268) (lf 136904835899561) (lf 3162467)) (node (node (lf 6912598055) (lf 96766418878476) (lf 6912598055) (lf 6912598055)) (lf 13893165199) (lf 8121131093) (lf 963877533244899358)) (node (lf 1071961176731410574) (lf 8255152219) (lf 14093889002893577273406) (lf 963877535526600768)))) (node (node (node (node (lf 1204357) (lf 1117009268907638868) (lf 1204357) (lf 1204357)) (lf 12953460905) (lf 12839492374438441812044) (lf 141304359002337)) (node (node (lf 12147957909) (lf 120955675049996) (lf 12147957909) (lf 12147957909)) (lf 4228243487) (lf 130307766132901) (lf 3440955)) (node (node (lf 8191210140627843072142) (lf 1622086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 15638012101) (lf 16980484325) (lf 3342703)) (node (node (lf 128105521160357) (lf 107761669537806) (lf 128105521160357) (lf 128105521160357)) (lf 14832804037) (lf 13872528070710125199416) (lf 1144021519011135528))) (node (node (node (lf 4630814725) (lf 1144039662764933220) (lf 4630814725) (lf 4630814725)) (lf 516135) (lf 123710025162911) (lf 3514795)) (node (node (lf 10330428900450345598996) (lf 130851414065166) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11806492703664705568816) (lf 13208364209916567371814) (lf 3211591)) (node (node (lf 15100813465) (lf 127556637229126) (lf 15100813465) (lf 15100813465)) (lf 1679437) (lf 16040960233) (lf 3416479)) (node (node (lf 7315234853) (lf 108862389141536) (lf 7315234853) (lf 7315234853)) (lf 14967038151) (lf 16980599003) (lf 954870335063883822))) (node (node (node (lf 1171595) (lf 9371954888128416448552) (lf 1171595) (lf 1171595)) (lf 4362543145) (lf 6510321697) (lf 3293467)) (node (node (lf 14698143899) (lf 120956614574106) (lf 14698143899) (lf 14698143899)) (lf 581699) (lf 66527500738633) (lf 3490135)) (node (node (lf 125905692598437) (lf 130857722298476) (lf 125905692598437) (lf 125905692598437)) (lf 15906480269) (lf 958563) (lf 963877532842246168)) (node (node (lf 61026184060967) (lf 8781650099156684619868) (lf 61026184060967) (lf 61026184060967)) (lf 16711852233) (lf 141304224719069) (lf 1135014320561684532))) (node (node (node (lf 401423) (lf 9150611991234194735176) (lf 401423) (lf 401423)) (lf 1531963) (lf 1876069) (lf 3457325)) (node (node (lf 120957017686156) (lf 140748226822176) (lf 120957017686156) (lf 120957017686156)) (lf 56630687899719) (lf 9150634525732254580904) (lf 3359079)) (node (node (lf 15503532199) (lf 122055186694156) (lf 15503532199) (lf 15503532199)) (lf 794697) (lf 8389566517) (lf 1116999920575774750)) (node (lf 26941189365801) (lf 14967087323) (lf 1153061709118554302) (lf 1116999922857476160)))) (node (node (node (node (lf 1204359) (lf 1026938375871692886) (lf 1204359) (lf 1204359)) (lf 1387172460663054372) (lf 16980386013) (lf 17249067201)) (node (node (lf 117110136283269) (lf 130851279847436) (lf 117110136283269) (lf 117110136283269)) (lf 12953575599) (lf 130307497435301) (lf 3440961)) (node (node (lf 6509830175) (lf 1933420) (lf 6509830175) (lf 6509830175)) (lf 12175328519692063703106) (lf 139104127590573) (lf 3539315)) (node (node (lf 1044931881915957412) (lf 8707745986390446866446) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14295802005) (lf 17249018089) (lf 878307491996762156))) (node (node (node (lf 11074183301) (lf 1135043458626453624) (lf 11074183301) (lf 11074183301)) (lf 1564857) (lf 9371954918371161194702) (lf 3195149)) (node (node (lf 1261038684137005078) (lf 1212436) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 11806492703664302850080) (lf 128108608413863) (lf 3260747)) (node (node (lf 1335331) (lf 122060555403356) (lf 1335331) (lf 1335331)) (lf 630797) (lf 16040927409) (lf 3408255)) (node (node (lf 59926672416781) (lf 129753378816036) (lf 59926672416781) (lf 59926672416781)) (lf 15101255893) (lf 17114816699) (lf 1035935128356700206))) (node (node (node (lf 1171471) (lf 8412616112101741101100) (lf 1171471) (lf 1171471)) (lf 8120639529) (lf 123710025212065) (lf 3309861)) (node (node (lf 14832378011) (lf 130852219371546) (lf 14832378011) (lf 14832378011)) (lf 1728707) (lf 13282196222757368004680) (lf 3195229)) (node (node (lf 8412526040113757855906) (lf 8117206980551277395980) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 909391) (lf 2007251) (lf 1135014318682636312)) (node (lf 97318524477583) (lf 16711950489) (lf 1153060609606910172) (lf 954870335869190202))) (node (node (node (lf 401441) (lf 9372062992111659581512) (lf 401441) (lf 401441)) (lf 12752216218) (lf 59930430971973) (lf 3424565)) (node (node (lf 86441664369572614550765582) (lf 120957285662756) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8486466157489772093634) (lf 16040960235) (lf 3539303)) (node (node (lf 1384489) (lf 8707908114877520871436) (lf 1384489) (lf 1384489)) (lf 6107619411) (lf 16980582645) (lf 878297596123529256)) (node (lf 4362477615) (lf 16846151899) (lf 70927023841401) (lf 963880284506996808)))) (node (node (node (node (lf 1597587) (lf 1026943873429831776) (lf 1597587) (lf 1597587)) (lf 101167217803412) (lf 69825498701915) (lf 17249050817)) (node (node (lf 5838675991) (lf 90169483231246) (lf 5838675991) (lf 5838675991)) (lf 12819325087) (lf 8707908163813707907236) (lf 3547567)) (node (node (lf 53330676293657) (lf 120959433146436) (lf 53330676293657) (lf 53330676293657)) (lf 1925325) (lf 13503584176538450182222) (lf 3424633)) (node (node (lf 3959808045) (lf 8560280123490093989908) (lf 3959808045) (lf 3959808045)) (lf 1761367) (lf 2056315) (lf 1008913530458210348))) (node (node (node (lf 4764852231) (lf 9371846792941266337816) (lf 4764852231) (lf 4764852231)) (lf 1564823) (lf 9371954918370892693662) (lf 3375385)) (node (node (lf 12416458905) (lf 122055723565076) (lf 12416458905) (lf 12416458905)) (lf 141300197695649) (lf 1071983720075411622) (lf 3211601)) (node (node (lf 1351717) (lf 140752253354076) (lf 1351717) (lf 1351717)) (lf 7315628109) (lf 17248919729) (lf 878294296514854936)) (node (node (lf 130304007577765) (lf 7305793455477668479024) (lf 130304007577765) (lf 130304007577765)) (lf 15101255881) (lf 2072701) (lf 878304193998700596))) (node (node (node (lf 927837190347636870) (lf 9371846808334429126708) (lf 927837190347636870) (lf 927837190347636870)) (lf 12416622745) (lf 17248821409) (lf 3424553)) (node (node (lf 10805747853) (lf 1310752) (lf 10805747853) (lf 10805747853)) (lf 97926090784102505085681668) (lf 15638257833) (lf 3211615)) (node (node (lf 8412526040113757855876) (lf 90169349013516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5302181903) (lf 137455329886418) (lf 878297595452440606)) (node (lf 131404458745999) (lf 1117015867253129368) (lf 70927023726687) (lf 1135014320964337722))) (node (node (node (lf 14161240211) (lf 81373255860236) (lf 14161240211) (lf 14161240211)) (lf 1564735) (lf 59930162274341) (lf 3359031)) (node (node (lf 105014166282383) (lf 140748495257636) (lf 105014166282383) (lf 105014166282383)) (lf 1646665) (lf 16846282987) (lf 3244397)) (node (node (lf 10920724719606218145828) (lf 6493992582353198022670) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8043744303020015894674) (lf 16980549861) (lf 900827139132686376)) (node (lf 4362477609) (lf 9224371956933029675162) (lf 70927023808577) (lf 1117002671837872200))))))
set_option maxRecDepth 524288 in
private def p19394 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x67216fc2cd05bd0b8616682e085e30b3c17842f5859e0bd2179c2cf05e51a7e14089d28ccb1a7c33246498d3e1922315c7210c551a4639086e880171a44005466d8d2219b232cc6910cb1194634886508d0f1cac34346cf8dca1b3a364c6e50d911ae638886ea8cdf1c4433746b78e5e1c5235ac72f0e591a36397868c88cb1ca423246838e521a0a359c7290e0d154638b855088cb1b9c23243ed8da60fb218bc6b7062d1a1e35a83168d0b1ae418b46838d660c5a11ac68704691a0634282348c571a0c11a400b8c56002a273c33b0d0109a613484e6887f0b4c21f4a738c2e29ca068c05101a10bf616a82fc85ef0b5417b405b809e016a4eec04f13b9018e0278062907b094c41e437f85ae0dfa172c2d305c9275e2b989d685f30b5417c42e385a60b8a175c2d305d50ba616982e885cf0b4c173405d809e017202ac04d00a90e66169839880bf0db402f4a9585a62a52536c61914d919c616986708e6301e43988052873300ec1a2839909320baa55cc36506590fce1f98ab8958b0b541848a948e1b075c12146e18dc21c32248c4870922157a561c34505a60e3c1754ac189e606c45474a978bbe148a22bc36b07de115c54b4abf806e056255ec4f10a4527ae03488888e3316fc1f1841a8d030b840eec7190a11057e1698345071e00ec1724157846a15444f586808023057c008815680bf013c02281dd00bd2aee2bf85d895730fc42af464f8cd6193a344c2350d3e1a2255bc59707c118de3958636829f053c0cb4ab585ae0cb2553c2d300760b9a4e5c7e90fe617f43f745b58b6a17c24d1c9a3070a272a333caa70ccd2ace14f827a956311442054aaf86a6243a379c7210de51c5638a8550955b00640ac4aab88122aa636b86be8dfb1bf439586be93c32784029464b8c962a9e39486a0954b0cb4551c4ff09fa157a030c04f00c117ae2f5843c954316c413c4a9f85b2157a54ec72b0dfa142a54dc9fb0df518ee348863a8daf1cac36b470b85a60d2401a849305cd1936385864c8b3316641ef42bf85760afc1214a9993c2142a54bc10108712a5601c834507360b92549c0fd01fe090a548c16513a12a3e1a1802500a6278428447038dc21c0a21fc03b05d110ee21f832308750c96192832b087128961508a24951b09a40cd46bb8d760c5a545c6a30d7d295614f82768e6729543994a898e561bf2514ca2904312a1e34987358e6a1cca542c2690b392a0e09882c6950301e406246a38e561a8a398c0c513c618d236ec6dd0e521af234ec69d0d3e1cc233bc7210ced29fe04282188d171cd4345497592ea01a44ca4a7d89be12f60b784bc94f71a5415643a781420dcc1d34a79948e086253bc42d0be208fc1da44e789ce1672524c24d149107ae152852902d607aa53ac4eb146929b6134857714d928ce2bf8a3294e7098c14d820f058529c6161823d032529be1348a6d89d61672535c583147f097c51f4a698ace0e944f2c5930d972954365467d846a279432d46318c6219f2533c5ab0bd91b1e39786c694cb296405a4a638a1e175a33fc2350b2619fc52ac7350e3519d612b8a548cc31c44330462d8cea18b432e817e94c3096c0ad4a5f8a2a175a52ec6970e3f1c8438f454f8b26153c2574a5b80b22272527c583149d2966317872494af14a40f24a55830e294e2c98a518cc21c443914a4f84b6088a526c515038d292e12b8569028229262c98217148f289c38e4a1580e62852522c20d058d290e444810d80d2228a084c109047e0432032c8e9115601944494a418c621a7251fc08f044528f61568a1b016d190e39086429477096c51cc095044518ce11a867f0c6628de31f80b68deb1c4437a4a358afa09842ce47138c661c4c2a84a338a1e174a518ca270c8128be0428145116928b623384bc94571334177892e94531a54513c72f0ce928962db85f0944718cc33f82348cbf1a5c390865e8ddf1cd43774a21828a134c47d4a1f918222e418188ba943b08d44f2863e93db27b41d24a1b8c861c8434b48ed91da01cc44b4a1984aa061c05b8a178cc21c443224a1580d22272323c9050602240a317c62f0c8d284e18088f2942316dc2af4a0f8b56174a506c069110d261e18089869417061c37787350cb5282639a86ca940f16ac2f7463d9116079e180888c83cb079411e81e68bb71c2c31e45d78bb6154c2eb49db8b6209f22aac5810bb1129614182b5046a2794349449f82e211b425d42cb893e155425242c7859608dc16346f9875e0be2314c6290df1070e02681c3069e00cc02a47198dfe1a9638c86a48ce300d44ed41d583aa08d433887210d050bee16a82fa940b013401a834900a9280e1318267026906760de8054832f065c11c819c9403013c02f49ff82e627f623384ba93f71ca433349f9867611dc28446d98e161b624fbc2cd08fe0b824fac2cd067611fc01782e08cd718a433549f3805e0b34170814b13e31aa432bc6e10cad27be27a81cd034127b62a886cd13d71cbc38a46ad8e521ab24f4c4f30a11279e11a867313cb1cd433f460f854e16ac30749e38e52192a4f0c7030dc218e232ac7190ca9277e23c8508874b0dcc1d2460f8862183c2f849dd86da018a4edc34905cd04661428119056914ae29589d982e612fa4ebc24713ab051c10b485b85020a0c42d49d3848e0aba4e8c463095d20f612382511079) (ReplayFast.packedGroup 6 0x211e14382b0908b14942f94843850a0ac2398c0850165144e0668ab2882b144c20a85d68d571aac42388450986210a355c6ab09a2132c43646ab90e6131c437465d94ba0ac232bc3ef06d20cb22e5c3f30b96106a273c03b0e6105262228370817f0bfc05f82db0622243c48086ab029200bc0ce88f08293139c48883531202130419889910d521a8432b866b033a23c40a4871887cf237c03688a2829304e416684f308fe06bc34189f3029206841f4824902c6061c1f3868d0cb9264656888b70062067402a88f1038227dc48b44e789ce00b407288b689cf24040ce88f10e320b34279847f035e139a4b7c44d06e11aae17f82db0622243c44486ab0e3314f448b46ab86a606c4279849700520cc438c89110d5600a419882cd15a222dc4b78af50d751c660148331059a1c641c082df0d572bd4355471988ba014c31c86350e061a0c38c850a92e716fc20d4403880614124aac6830df6142a0cec033033919e63308678853f0a7c5504395820204d205fc955072902ee05f80bb048525be1f480d3119525b618b86d9080d2556187890c8e0f0dac080805c8d630dac57544698d061af21cac3951229002e03c83e900150e561ca890e881f06bc207439586220e5448084690cb32b3c48b446986220b3c1a9865911be00d402682d305fe140419a84f3033a23c40d784790a121bec38186830d8a0f8c1b8806d0886112c22788a3122624441b58ac3071e106c234832c8cb300d40718acf122228140ce8917067e03540d288f109e611e4465850907d22c52207c33509e611e428489550cb21c121cac31105fe0e5400680390076222445b890f12022454478840f092f01cc46f440f835a01a445184fb0e0e24621cac91506220e5435882ff111201cc19b839705d6237c4878901122e125c4788027035a01a44518533081e24621cacb1d07291cc624b8ac2872b245435882ff072a222448788df12021cc448b495582720522398c8b700d2228c383853312311c1e0128337081f13d4207863700a5103e25583530d5e1afc384839305e20dc4290851f007a072c210805b0202244a1cac889121e1ac40d68353066e069418882ff1202245c478849715860bac4888381072a146429f85bf123611341b88aa9081d1ac618882ff0d620e5c175846f163a2c6419a890f059e0d4c46f84f30a12038406986fb12221cc446546b1922a2c7438384f3163227ac45b8991007a0cd458d895d12ce25544b682cf0d620dc435e86ad072625ba358c2cf0d6225be4b9896f0dd51ac616784ab07261abc35886870dc22c7c28f496f81e2040407c896f12b7256c03c8a9493230d4c1aa8357135e27244dd8991138e2c8608086ea963f17741f18443083e25bc563c101158d2c7603988888e0f2c644f5870709e6222458dc8b7066a2a3c012890f08de014c1678ac30c7218d431b89110e061a0c35f850b08060dc2383c35106a60d5c4e489bb0e0e264258cc1b111112a9616a8aa48ccf00bc33389f6960b0b3458249f7867627da587c587161d1c5638a8684961313cc35d86510cda2c224f8c9f1029127e60d589f895bb0d7456e4107820e0172584cb0901892c5e27981ab0a122c56381868496270fdc1964b1189e61a0a1d9c3b305f12c3e0a98220961b13cc3434aa586ca2a92585c4f303560682584c00703412c1e126858e960b11dc2734b0387de0ebc581832d08d60bf2581c3af160612ec17e430d861a12d2581c2d5061a1b4a079c07901e50a862db82a10bdd2b460168ad096031ad42e143fd838201521fdc3fd07f62bf257fc34905a60134575c10507f20174030832d002e076457580d095fb122424a855e95f70e3c18482e495f300d41a4819c95ef115420d4af58c76014a579c4f10a110f9e09c84f303460684341828907ce09d2234c46915e315fc24e49f989e627e2577c3610d051c3602e870d14012bb612f82228e1b0a8c3864aeb8b7209e2243c2e505ce121c1c640f381e60fac062471189ea06821c9c35d0e2101f61cd848b07320fcc1a282d30726013c1b58455065a106c2d6849900fa0eaa574c2a10b6e09e2573c347072e0b92572ca230cb6061a55cc2d515712b8e025824287570eac1bf4ae182d6078a25ac365096909ce246867084e309c41398156957313dc55c44fb86da1c1a178c35d09560bc227cc4fb09f2157a56fc3f30abe13ec1964add89ea1a1a56dc46f05c12afe169834706590bd61ae82f4954f0d1c24b8aa6956b2afc11145d18ba2172c1f98ab50abd2b6614e8aa095a30ce45684ad786ce280256ac30315a711ec1704ad1870a0b7a567c1c114092b3602e804304852b2e29e84a09593193418b4ac786d610f254ac3eb15290e5627d84f9071b0e341ca855e85eb11ec18182e109561a8435682f486f70dec0404ab788be2ada54ac3170c9a0312524c33f0b8214324f1c1390341274e350873187d21a0a397c58509391cb6237838105d51cae19f85c10a150bde1d782f6801713cc09c800b0d751ca60d0866d0d751c8618682fa8e2f00940294499891612642af47158dc21482004c9e307d203140048682818f01e4063471189560bd21cdc34500720e6c175470783b6280237cc30b15291b9e1f586e68dd7076c1b68060896b12d417d46e986ce011c02e46e7804a1cc2372c569149117ae1b485ea8da70d8c37c419d809a)) (q (ReplayFast.packedGroup 6 0xec4448835508ba0cc416680c9112e13c402d81cb035604ec1c082df0d521a8435286e115ea1b042918383883e0dc209dc13b00ba0c64191841b01ae16fc44083eb12a904ee0e580f101f222041f581ab1611016e1aa8331059a016c07880f912b50326016845711260d5419882cd06da077c02f830d1402035c02e8acd111a072c44080f1048a13cc0d583eb00f22dfc18b89e90e522c34350864d08fa11cc002813b0d5e2c6406482f307060e841384457931a1aa438189f887631174198836b0202115c1f783b1087a0e7c1d7888d06a61c1c5ad800d003200f402282a505e6090c05d86af140604d4351825b15b52a2e5458ad0976f05ac0ca4bb5852e0b0a5d9c4f106ba1a0a5d8c4f106ba1a1a5d7c625058d2eb64808bab80ee237a5d4ca8909e606ac395853511fd142e278850a974f1bd439146f18d6e1bc45484adb95b6056a333c667173d2c2e1f48af493d313cc4f481dd0df600044fd8b0a974b0a641604ba388fe07725cec47f173906d6017847f036a077259fc14d167d2b4e0178ad293db01044f64ba18146090a5cfc4f3035e278a5cdc47709e606ac5cd800103b92e7627881dc973727e454d8b0a97330d542258370853b0a740f14b97886a189a5bdc36b020a2dec06849e9835627a24aac4f112a92e461f58b16959306d42798b911536278a079c3eb159203ca5cac367008e0bec25b8b72972701dc4754b9188fe06d42844b738dd22dcc4d74b8f860e0c0449749dd860e252203dc0ef00f603aa083c043020d005e08289dd002e03425c6c0470dd203f43864b8b83b203fc02d4b8987d20f94468464b95a2192c54049cf86ae0d544e74b8786ae0d4c4994b85888a11344a34adf8602238a4f8c13913e11c4609c871086970d2c56f4aeb926e2bac4954b8386ae0dc25c0c35516ff0fac3414aef87ca13d45774b7d86d6041402e4b7b802e01725adc36b0202018258fc0130042055203dc07b01a12b365498acc95ff02ac1214a9786c22a5a4f8c02f13e1170e2fd85c2894b093c2524487861e121a57ac33515e90bd601782f495ab0dac57f4a47849a291a4eac56b13a926c62b28b1e836f06dc4d849bb84b626ea232c02f15a90b46168846496a309345ad4b4b850e2d4259ec28d16952cde2638b36964f15a459e44158c3a10524e4c24d1391271e14689c683bf0db40ef43ab87ea0eaa1a0c3410e2d2a462638a9083bb0cec0ee82e0956b00d459342eb86920baa283c25f0a0d09a62bc8268834713d40d14011956a00425bcc303072510ae1f2842a96ef161c24d46d385aa1b4a57bc3ef15ed2dd6198835715aa2a2e545837096e70a8c0f14b718e3e1a3a5b7c30113e92db61b08714861b011c1864a9f85ae2a7a5b5c2cf07ca0d6c3414b69886217c25b3c48d13092bee1a28afa93e327c41704b65806a0e3c5934b6387ca2bba523cb5b148e2c1a436c4a1068e12721d8c3b10871170e2d085c310d917162d185c495db15cc10c40938b12024c5764b618aca134412b858e96930a345a44b5f813e02da5aec11510852d3604f80b28d3b15a45a645c38d3a170a5adc569042d2d6612d8b578b060882571c56915c52a1e543899096ab168c13a4b53854a17ca5a8c5fb169f16842f34b4d94ba2b8a2f2c7350bc9002e015800a9437286c0584b4b8b4e179a112c25d0b0e05441124b498b4e10942f345af849e16bc0c04b4784c2088a51dc2610afa08821a1c5891475014e1a1805293df04e44f74b45865214b2575c2d515d52d0e1b380470dd20be4078839f085509061208192843f097c10f42f786c60bda573c33315cd2ab60ed89ae88d311a41b8470f801a2ab224fc019093e0bea336c5210cda1c3a5a0c46709712cfe12e821e896b011c25a4b3d849a086a59dc4f1153125be1ab833115a22a2c4b7417f84aa05fa59cc28b0d112cde0b28b3588c612c237ec6fd0a112616187838f13092cce02e81350086011415f4b31817604d2597c9e710e52cb626c89fe965703e43744b2982021ba2398c2d506121b4a116c24b0e6102e605083a4816302e411680b095c709342c8404980922b8a593c34905c92c96393859285d700d41754b2394a6060258fc4cf0b250e261b98388963719e410d4a0d89a219d20abc46302ad26f6023836705f12666523821a932f0d141754985868a0b8a4c1c5670b21260621882a70be525a64b48981130611dc4c2496992d211ec23f899892d3265c23c89948a1b126401d82ea8a0f024c4b441d582ce0752189c507062614324c6c33b08ee0c1c17048a1941a22824b4c589044925664c6896900de25624c6c07500d226324d8c1b9136106ce4de81b3136d258e4b1847f12ed15463188550894b07cc0b184a4923b0c1c182891c941b01bc5064b19805a0b7a58ac1b7036a257a583c569160d2bd627883570d052bae02386d295cf0f941aa86868d630414358801b00b92a661a18a9900a52b5e0d886e695030fa454046db8ca21b6a559c63500a50b7e19882de87fb0d3c1fe4aa982aa05642708a34954315942c6465f89aa19d22d7c65f056916b62d685af06592a5601c830915cd27de26189d0914321f403a88a083bf077c07f806093e70b4c1a2832c939315a42c949c78b4e09d213dc29504f526ee09882c4935f011c56b49918b421792439c56d04a229fa437c60d054a14a4503486d8bf6) (ReplayFast.packedGroup 6 0x18de32886e287070d5c31c86350c6e1b8434186bf0706147a336c4f50cda1c42443c1af0362258242bc47910ad1ca63c981450f411c3e23c870e8e4300bc5ce464f8c9e278a387c1b909e22a3a359c1b10d651b6e06880ec8d6706b44db438b87160dfa291c0690a4518465c28937089224fa291c8ab0a7a0d8225ac64901650d860348360880f06b44784361915a0cf6039802911bd077608288ca83571504477410d80e623ba014c10d035626bc0148407171d06ae0d5810d00520cf41b041ab8a82043401481ab067a13cc0ed81cb05fe0b34180893512a60d9c59486e9008e0bec4a380f9094e03fc46c4029805214e425a81ab036213cc0ee44b58a6e00a601481b1096a148c2798b051295148e25a81ab0a82254a25ac407036200a448a84f11609077601484b503b9101e2a081ab1235076614385ae835706ac086833d03b20d86180830705fe0b34497859b06ce1ba44d7804705f613cc4a080f90396076c25388d301fe252a0ecc1b1035600a42798b05122906ae0d58361021a0764186891883b30c0429b893283570d84278810d00520cf40d881ab080e2acc18082cd0d66006454b81cb135e24ac06b88cc83570c0427882ff021a00a40ec81ab15d50766086845d12260764383436186c214dc48c43618362148c1b086108c97095c591436186c213c419e82cd0a161af400c891101ae232a308c10d072b166c48941d986d62d6c02281d901762b3415e83948b371c1c080845b06d62d6c02281d916620af456645238b8200a459d452189e62a72285c44906e112d623b894c88fb289c53d440786c2101a239c5c10a15111e034889e880f1704278833d059a111c1f28b6312da1bec16e840688af274c568443988fe11dc47d440789e2141218ac315080d107e1f289128807012436943df89e22e0c2018af487430ebc1b1843886b71704558426d80322aca00bc3f9002d06d62cd826c8357170454c418f86b62dfa0b9c57f0945010e1ab804280030004480414980e6237209dc25b0485000603a8000820f166c1ef40ff87d62db2064c04706ce0bec01bc9af02e62dca00cc36116fd00065d6803700320002002c0050db62a0200cc01906020bfc487804706ce1ba44d782fb01fe05cc0f1404389e2148200cc3070602006417f80d501c6041c0218b8901920d540718043088a0cc4166890f036a2d0a064c92d061a2502021c939061a24aa00cc9dd061a24c2002c3e9070a1022000cbad006e2404002801901920cc416680d501c6041c0218b8900020d5409d400180020d5c4a24043866224dc49589cf008e26bc5b984b502e6010a083cb29121d032619882cd1262253c594894301c624ec03c8aef0d790066002814906da0cc41668019001a00cc3838a01039611f41aa80e3020d0066002814900320d54557830d165226bc0e584568033038c06a800502920cc41668019019218442918936819300140a480e30032035420e80c8829324c437480e301e203e449d88d50c960e82002c917031e0d4c19882cd01aa038c239800102920d4c49e88cf09e207340d583eb16fe1a143948bb10d7a1b8400286af06e2107c55e400186620b344a288d1126e13c40e683e9161606ac39486a10d7a25540008371080a0b7a239c2cd06d6040422d870716b600f402281e3054a10ec21e839f07c60bcc58686ae831f038c1b6891706a60cc416684730032003401987071402072c23e81078292063a00cc331059a035400c8149119e13cc5c086bd06e2112429a893e8033035419882cd0032041c49b8b8911f211fc58b410780be077c1b683310202116c0838b5b0396063c1988ac917521afc05d8371026a113415f88fe831f2b2447b4019922606ac5ad81cb13d211bc02f81df01761c1c00c845b0202077c09a870f02b6063c29a82c28e1f017c0ef836d04b62b32239c36d122e0cc4387800d006611cc500470f81c6245c1a98331059a03540648611829212d61668939119e11dc5c840c9866212d42918b5b019211ce0e584728a470b344a08b8908ee2c5a064c33116b6072c383801908b6040402f81df06da06ac4f4846f159a02ec50180c8896b24dc49c8b5b03962e6a23ecac911f111ce5648b9b11f5115e5cd8940883f108417943b1839a13d409c87288743037c461421d839a13d438a41e788f6069c4f84037806e0c1c10e82ff03ce2e54449421d85fe0b6c31e84b5112506d658686de8193298409a4037806e221a021c3670e4100de44a8037110a13cc0da4037912a0cc45d682cd0086223c064887f0742011c4468353006e05244484037808a006401b8bad017a0dac080845b16b604d414b8acd043a280c0e3815487431c1c448835502930f9409dc079161a1afa064c33115a21a8435286ad0d8201e4448836b0202116c383810716522d6c01e8045111a0d4c1b882f3089a0e7c44c843b057e0a94598407986aa0522021cbad01c2010a02dc611140d010e44a8331175a0b3443f802d076222441aa805b007a0114023888d01ae22041f58079008602ec0ef889709e22bd45d883170d7a1abc326837105e6108c062404380b601140218bad08ba03245498243026a077c15d854881932eb443f802d0762016c4488355112a0cc416680d71102032435084f316fd0326016889506622634170889308de063c0e3870e80b72eb444a887f005a))) (q (q (ReplayFast.packedGroup 6 0x69447889fb0cda1bec253850904e211e41858914805f010c35286c1067613cc16786570602001c04488f1035e00bc5d140898cae06741a6891106e20fa422788cb01aa237a021c33b09e60b3c32b830116de001c478819d069a244456883e9011222da003c6830d421bec34386bf000e243c01988f1033a2be41a6890d12220c042348079089e244c2cd88de8067243c019891703da06bc5b7890d06920e1a019c3fd001a00c401a84fb116e243448c830100062b440718910800f0c5c32686850cd61a0c350804f05aa011c1b386e9135e13ec0e589190cb22434003803311e206bc48b804305fe0bec253871480872b4c29e891480671a1433589af03961964486804709f6246434186a10d0e1c240ce81c3069a245c4888043094e09c417f846915a2113c45b80df11bd001e07889e3034223c400381370066008c06580c5119519665028af9034a278c478465786ae0d4c48c8aad121d195603788a28c7315a45838b010e3915762ae855907fd11b612c8b4c82e3154c2ac84a28217028c218810a827b05c4236813c8c6f051447d4629847a08dc0c9403f950218dc215400b807e002a235c31d05a62c4c243431f863e11aa1c9c16303ea061a15bc25d16ad0ace0b5839284530adc11482b28bb7184c0db45b3848e28a442345a98ad229e4583402d922e1acc01641b3922e2c540d9896686970b4c244834a82f724540bd88f0800b0ce4002418f859e063a2d2c33515e5052603a814880f30ccc03c451f824a2e92282c2cf15b90fc60d389ee85bf15d416f407f87e201fa26bc3631605123602886b0891716cc196444187861102211c4231225074601a81d088d713fc24344658a82246a229c55d0939107e2938b2c881f143c57843ed84ba2a4a0dbc529054a17ba0d9c1b703650f7e14b82a302690ec615181e887270a8c57f438d840a098c5da438b92c611dc23d896486fb081c5db437b876a0f6a1bbc46707190cbe0d383b08633027459c8b2485eb181452342f1842e19e40c242df8496021410d40a788c61bc2033c9b912d6019c4c7408b814e032c045837a85a30b4c1a2865684e72804151805c81530d9c5c6408186fa02a40404271808e0d9c17d41e782f6079a0e8c34703a10856187870a83a3123418582e68383145c25141ab861e09ca0c6c18d02b5068e1fc8b7a82fb000c06c4179883e2442072c30b01c9052e01d8afa827311ac25d40e589260b7a06cc0731119021e33c82168007237c0018b1d01ca021c06c8139072e2ad417f8911089e0cd41ae82cf06e2232c58586bc810f2c74001803107fa021c48b413980620ff448b408786ba0b3c28f8335010e113c1b886bd1616022606c88ca810f0394488402d835e2212015c90d067a2222001c8df0356125c0e0802b005a000c32c890c80830ccc57386bf00f1000e180802f0006230c4608b7508a614fc4634003805e0c04198891509560bd423d846516ea047400180410d521a843538453089618a435685db09ae0bc4043808915c61b2c1d2402d86ba23ec45a88fd07be0c14016833106e2114c29f88fe805722dc24b81ab038223c418c802b0c72125c0d581c1063223c4015835d05da07b409c8349017e169209cc1af0a020c441658923065e215a015c02b05fe0c145b28922805706bc09c840100560cd4278835d059e03741c58915095611e4207866d15e605f40bc81d10df61bfc4fd86ad0d060b4432a81a307260bc40a585a900820ddc344821504e20fb21c5c1af066a112c07986fd11a50cbe19a850106220b2c4918479119a0484106886286330c0418c838a8383125c282832f0382281429e89248383070448b43df91e62b3c47e432f8a0a0f7c180833106ba122c19785050a7a24ea282c49703560cbc1c585050c730bfc2d2c335059e2434502867101d206942378ad515e61bec4888aef1225141624b81ab065e0e2c074890d15aa0cd4488891307ca1b8a1c5c301071623bc45a438b86020cd41ae848b11de23da197c497065e0c041c5890c865f0cbc19a871887bf14f4461432f8e32125c0d5831909e20d3417681ed065e1afc544890d140a06941c3c50908de02fc338432f86320d741b8845307161504494431986321afc35189f511e10c661a686390632069402a800d12260dac50081cb0cce23c218cc72111e106ae24b81c3033a2be4197834d063206ac4598387060223821c3c8eb059e239447488e108ee00b456886a90d421c0c1ef41ab863222cc24b8319033a0d3457c88e511c20c044b781aa8633125c0ce834d063a0cbc18c8af9038614141ae82cf1172230c45e830109e2113c1b886bf0d7a2b9c3568b0b117e22c41c38b7d073e00f41794505892e2be4282851f86022432282c49706ba06741a6832f15f22434488848b889e2a2a213c38115690e2e1c7830f15690e1e082838716f501fe03f838a870f2ba4220437580762b0a170c46f15810b7e01d834505cd00b627a84ab005a0c04198835d059e1afc36286bd0d462b7437086ad05be0b841ba851f16f20bc41c384710b4a109c4f643f3868a0e6401d899708de122c28283f312e524c6249898491df06bc39043ab801e0eaa24bc4971111237603988ea91b30d1c187848d05c511ce19f847280170cfc00548d184ae0602466c1af0dfb13cc23c86fd06e11b8e167863917661af231cc3351731) (ReplayFast.packedGroup 6 0x3345ae884082df1814583872714821c7435a871b0d160bd412985a90ad2069414085a30d3e0ac431c84f3022a07dc32785c4829b21dc046885f006221940cc88790c0a05340b7884910ca066443c8605029a08c40fb885c846321940cc88790c0a05340f684c102d608c443884c310ea149c11e81e2846307b40a7416f90ee218c26581f310e221d420f885c829b06941298901069a082c34b88490e3e0c4a046c03110ca21dc04684c104a608c443c860512360534480834d041614e434b88490e3e1344265816f10e221d411c89fc829b13040fb81ff10ba212412e814d06f90236018887710ca094c11888790ac618142c7872714820d44424825d167e0534047883f023602321a8c253046221e430281ff069b2404436820310b905be0b78b0f10e105be5b084c3109221d4105816f069908c628a861d0b7e069422188051006160c2e98415122e16b41a8833506e2148435f422590f2066620b861d14bd025e28b8aba8127046c0584031806221dc421885f10ca21ac3048a6b0c4e246a018c093109221ac432883f023e21dc421885f00621c9c52087250c5e182412981ff056a08c405b409390d6219441f811f10ee210c42f80310e4e29043048093029a21640fe82288127210c42f825d044216241f0408d856208a414181ed09262172018c86510d6182412988051006260c4338093107e047c2c885950aca130443883791092089412e8151011a025c018819886f3094c2c8856510e2158c43c8595098216242658875083e119c42e840f094a054c04f885910d20de40cf88b90abd024e432825310d618244c1809310cd210e43b886b10ca1824571886510d621dc12987271482182409088430562210414080cd10c123ae52088568aab10642aa48e9813e1a1a45cc5b110c121ee2b9821690af07dc14182b486272164109858b03da215c106886515c61814304887910d621c42bf85bf10b214444028803088618742e98415122e16b418983510e061b1419a837090db0a0c157486390ee134442f81450dc9215e43b885f028a13442b2825714a60622117c22b045e0ad452e8b6090ab0594266818490a713cc2344851846a1b3c1d44657828a195a178c573028a0bc22c6c1670b1912be5d384ae8e77027459c473393922964059472184b60b0a38cc28302c6093c572471580b225a2353c16b0d4d1c2e0148916892312444c24237847608dc08746ff8636004c02a46fd8cca06122e3c5c70b9a2a7a378c583044507360d381cc847b08f411b819a8dc7059c28e89d081bb159450640a5814a0372370c20314011b2e00383e6892705ac0c9443f89260c3c21f46bb87021ac235bc27303c51ace1848aa68d630ccc55583708cdb12ac0e6c1cd0cd91aae2b380b90d9616422e2c5a304ea2a042e2459d84ca1672354c56706e61ada353c2a317411a8e2b782168d4309842be801114751a1e16f8a3104590a4e214829301722d3c367873a8d0b15f45a340cd819a2952341c5650b2502d604f80b48cf315cc0a28b1b03090d7627a835d0d7519a60788ad68ccf0c241384637898e18da32cc18f0c69195e0b282f08ab704fc0e2435f899220aa005c2cf06be002a10aca05042a071221ac435054e02ac2f8855b07691636147809d144515265b885928a3316f454f44df8a5a152a26bcacb0945123e2a5848f0a91127614b82090591123612b84d50b250b96250886d05c9068650a81a080e30dac0384107923a041a23cc71d0b2503d602e88a0800b03d4002444f86360ca428c4071808a0172035c07100d6255a224c20f1141109e2128293169d0f1e1908b4482930524441434d829a137c0ca431f8bfa0c7a0f7c1ef03b90cee19d806f00ee25f215bc90100ee0ada19dc9ad00da262a18fc58d0e662cf217dc133175d0ade480806f12f5097e03788a6843f195448041dd82c6192a0ebc16311a2095c2b38a52834321f40368882817310a405c416d85a605a6287849a818304b412f808f018104de09b86aa8273023c10f4137826e131426984cf10a904de09b84c9099a214a09bc85109aa21ea083cb8f124503a64688a510b1903761e382fb076900c60b68030819701e420482ff084d031629481e28113112423440438176041a019c14d056d00c60b48022805f05ac0f44007809e00bc48b834f07fa0034009803509f6243448c82cd09ea195c198800707c600c40198003121e0d9c4d78271065a075c29e81388067195c017891707fa00d448682cd001a13ec48c84f50662001c071870702f100c632b802f122e0ff401a890d059a003427d891909ea0cc4003834f03da02fc01880e3165205e2018c02f122e0d3c0f680bf135e075c1b3865707fa00d448682cd001a13ec48c84f50662001c01888b70026237c0198179091a03a2019c91909ea0b3402780dd119603cc26b8912805f13cc28081ed009e195c19a8043121e0b3c0178007121a0f8c1698349006a2be405f82e705ca23c42c280330cb2072c062800312320db4044832d09fa1272062c0e316b605e2044c2d3009e0db418f832c806719a44fd86a50df600ca021c3350cae13cc02386e9135e072c021890d059a001c04482ff0da6244c0bc83eb01ba232a044c0f1066a195c279866711e20674044834d0d7a24440bc800903b9010e02384fb123226bc0e583350cae13cc5028af90cb2)) (q (ReplayFast.packedGroup 6 0x1c6604f871884d3142c13483d30d6a262c2a98a6e8d6b201441782dd10251a3e48d86070a160b6416a88710f6610d414188150d1e09a453a84eb150a29f440f87c90af62084123880902ce0b743fc83d90ea2027c597468f923621c43c28653049e058c0f984c109b613842748821103e1fe41778a0b1669044e02b891b0c0e044c43887b30ed21a3c3c287430ca71ad440f81f98ca607e23a1c1f3098213a43fc898507a21d4404e87188d6b11bc3c28021002628d4424815b0f9218dc410468f8506246c303850b05b20b541348a7509d62a1453e881f0f9215ec41082471012059c16e87f907b21d44439809d13cd07e613484e10d69044e02b83d303f2044a329c5111295044e28582a70ca60f5c089465380360c84031850b04d20f2c302893f0f6a0b743d746058ed60b743b242a780360c8403187ad127e1d8a089c01b0642018c16a82a70e861d7c0898ade854f0b5449f81f70e7a1d6c1e0811b0ece238c04f83030e3107e602b812f03f20f4c088850b05aa1eb43a1875f07820a9c12882850f622d7c3bb862f03fe1a6c15641f980ae0f4c09781110a160b5414181f90ec61cf41e082a704a21d9c5af875b013e18fc0b18a22854f13ac5c741f980ae07dc141812f0222142c1e081f90e9e094404e8a3c83f304441e982d5014207e43a58b8f03ee130427587190e7d07e60fb828304a20ab434b864316bd042616c82d50ffa29f43bf408f8602229202bc91b0c0a015c3ee8ae910d5015e084891b10d60aa4302805710be07e412782470b521f340478b3f0f46255c0cf821a83f3246c329876f054e07e43d1820300360c84315c05d03c907e648d886b10c22d4c216881901420aa416a82d90a56148414289570b5205940fc862b0d2e045415642a790c204bc3b782a900360c84153465390c204bc3b7886b0552006c1908529054f086c031893e80af0aa448d860510d604243b7828504a2027402b862b021e1494294852102ce086a087c16112360b6416a84bf0a42059c0b2821b0b520a944aa405792361814084876f013a044c128828510d6194c34b82ad03da043c2948b5303ca107402b410f855207dc10d4109923621ac43082a90c0a0b54153812710ce23bc2188435108a14a43ee88190a42086c42d8167021e1d54128809f0c561a3c5aa80c3129a0422087c91b10c221ac21882a701462534087410b854e04a4085498b854e2da24c2c50b1012138416e881e92fb16241ce497b90e21fcc3f885f90fd125ce2c1880292db25b44e5486b90d618142ff883a8dcb1b943e7496f85b20b4c5bb494b85b20b4c4a5461b8042004c30d815c882f246c20b8583141e25b64b688270bfe208a4b6c6090c0220e24b5c7850c121e2a4b4c7850c021e3a4b3c4e5059505ce16c82d3082e251c0b98965903e18244154947928e207c300817f105d258e17783c1102d2586275819692b704bc49f4957854a14a44aac20715c1254e4c08770929f161c251494d80360c8402e8a010a5226024a3c2d905a6251a4a5c57909c2126a4a3c579094524fe08a8a5a927b0274399c0850e6524e60a386e4926b0824494ca010341247650081a111ff0c6c0098a4500a923f604e868691df10c45124887910e2492424c2d905aa212245cc2c71236038c54185d710f122663c68801105a28843e7487990f2226441385f7104922662fe8603107521e641b88390bf2208a115c1fb0f2d062616c82d50a4e27620c1c1890456060a394c7290282050c3e5487785a6240a43ac4e309c2145a438c8711076180441248718c0e17ec413486190c220dc304882481ef1e14300886f0f1d015e02b80f68d070964341486b907217ec41b486985a60b544e148679236218430285fb130220e2432c91b0fe21fbc2fb86030fe626043f448638a2a0152430c6050c0e208a42fc7550c0a1d2242ec1070ff1216608387e29093149425c44bd85b20b5441a84bd0f1d210e16c82d50fda12f43be484185b20b5441484bd0f0d20fe1888800900716ac54f47d18fde130c3f5472b80ea25aa351c7c30c9f091c351438d871a29cc1e3435f8c9e0d7c3fd464f898a193a370c7f5098a202a36dc4cd06221fea36bc7ff100217dc402421b84361eaa2d4c5a90f191ad616c82d30042004c554857909411a9e18887fc8d170b4c4e2467986221dfa327c4c30ffd18e60108013146a186e13481548c1727340e989948a43148441945c585a60b5408345a98efa18143c54521906218143f645178fc61ffc30288008a170b4c4864123864e007c09186da894b02f404c44938f9218043e8446785aa0b4c1884441864e0c84220843c882b006c19086e0821b043444c41b5817606d2207c41d07690b8e1a2838f06120b8a1bfc3550a15003e006800f075a0dfc19182f886fb186c2ce437984a2286c15a41bf894206fc24d431595121b5c19a844d0b820c5439543518a2a18642eb426784ce1a9a0bfc5ab0aee182c2e9408784aa15bc0a0808702fd0d3630f825b062708245da42c98b62176210dc7bb0c0a1ee2057c24b0ae60514269821b0cf219ec119862f015d0a5e2b38592847b02741428a22846309542b284d10b25081614b82050591089629e85d682df02c450b817e829b188c53740cd813e08b2046c641144e29fa018c031044a0534046885f10ee21941298605160e1c9c520816f10c2) (ReplayFast.packedGroup 6 0x164c40d872314561984419818907261eea0c0c78d025620440a687cf1236177443c818107921e3441684c1106e093436b84ef1362062439187bb0cc20e4a0c0c4c1025620440a688370f9e15a4126891b0bba21e426c84e310661b5c0b28133879a0edc2c9875710361c6c04f82ef0dde288c2f084b282571f3c1348833025604cc116878c8267246c0a685dd0a161394276882d05ba1b5a095c2690f9e015c3f885dd026608e4095413384d220cc3e7814d106e246c2ee887905a61e3429584cb02ca04cc09f8141059614443d241338f9e09342b485930e3a289c3c6864b164e07b40c0412b80ae1fc448d814d0bba21e4131820f032a04fc1638111025604cc3b888fd0ead08e619483210472083c0b584de847308e4010801b062605d2134c14d106e1f3c2b4850b05b20b4c16a8a7d031209a43c687bb09b2058c0fa865f107d09a616c82d514fa1e343e78021002620b40ad82dd09a2051440084dd11f508b60a688370ad2059426580570fe2246c2ee88790cea07b4541418180ae1fc40428757025e0b1a0a6c5dd12360c9c18d80130642007c0a6818107b20f4c27483cf0eae0f144128a351022106c40d84370f9e0264210809f010a092c1d2899d0da2114425a418183f2053441685dd0a160c9c19082d510020b74134881105f6136c1dd88251066206c21b842105de24b20a6c1f9045a177448d85f9029a207c2a783d703f21f2c1e987fb0796202c009801f05aa1d4c04c80850302136c4148963117506061e5880b0ea602143fd82d305aa287a0a6c5a1123617e411682650bba142c193831b05a6004c190801f0ad605341ec83d309d20f3c3a883c5146a202420d8815086e1f2404c8373010a0aa44d0899f0bbe10a42e089a3134a1da4299851e829b246c2fc822d0bba0c9c19082d503020b7c17d880907a215ec1dd87510b3a053440a843709b61e1404f882104aa0bbc0b28b37125a1bdc2f1868885f708b42ee854f07961f1417d813f028e05143cd8781041a258217dc3cb0782201c0fc82fb0f02083c54142fb8f8a008400982d502ee056c47a8a2105de136c40642df8ff20f2c3fa41818b42246c2fc822d04ca177428582dd0ff212fc26084db09d61ff43bf854f0f8606041e087f6830305141248165123617e428582dd0ff2152c33282df03021d2c0f682fa8a9f0ca4193857d153e16f414a89ba8a971bdc37183130f5912fe28582dd070215ac009801f07ae28d41e0874b0f8602643fb808506e60aa44cd42df8496142c16e86310c922754066879902222912154c47b08e2154416f422d8bba015c285891b12f60f2c3f2811383f20f4c3f5806385ba1f8a02bc50b12360aa402b85dd0bf625ec43583d3079607e4400881105ba20b202bc2a91236015c41d8113106e018c416822d0982130c4248520845b015c41d891b02260aa441b825300c620b42b2822d023e1bbc38d8592845b015c41d891b02262184154883704a6018c416822d0a2e0efc40d856513021dc414280a10cfe246c16c82d502c2176c25f85a90a4213b40b3854b040e086a116c8370a16246c26782dd102226c438d87270dde282408f89810ee20a843ef822d076e206a116c0a1167207ce48d82d905aa058425f852102ce0bbc10d83a9083a2d4a08fc51b0a52149410d852102ce2742031c06312360aa408980571076181c2908861106e094c08f822d0b52176c28b82a50a5217cc4c0841d085a1dc440d828505de0284428406392360aa408980571076181c2908861106e094c08f822d0b52176c28b84d500360c8410d81f3030e153c28d89810ee2018c31b454f8cca1c9c32d86ef0a9d18de28582d500b2023a303c4d91091176e0b281630a42062410d422d92360b6416a8a7d0a4208b40b38957043508b641b891b0a2e0b6416a8a7d0a4213242ed8607045a2042303c4c90ace164c38d86ef14120f0c40d82ef09660e9c28d89528bb720dc48d851705b20b5453e852109921d5c1168811052e1c9c1ee82d5085a10d451287710e761f7a116c4e505b20b4c2c284a1027e0544372411f85a60b542718310822707e402b882d0a16044c41283d310020b741e588108227015c41d8157106620b428582d905ae08b427584e90f1a200416e881107a215ec3ab8a11023e044c3ef422d80ae20ec0ab8833146a1f3c123826910020f3c408852b14de0f141ec855310361d5c2ed809f023e1eec116828302ce2872295c7cf105a0084009878d02b618da134ca35105a142c010801305fe0b74408857b14de056c44c415789b62122089c16505020f443ab82510776206c04f8a1d16bd029e2bd815680af246c16c82d50c0e015c053811310e214ac0db81f91042154c40f8a6f0f0a194c1278165098e13a43fc898505e21f240abc2611471044e05380570a160f2c0fc83d303121ad41e082a50a5206dc4c085f30aa6167c2db841d07ae29bc0898605050a09a43c0880d0e9a055c403426985ba1e1c4148753102e055e1278165013e0bbc42841138efe1fd43fd874b0fee1f543fe824f02ca15b404f83730502055a053c0570a16044c34783cb04d2029c1e981f90d69029e28583c11302262c2cf83d707a607e428d86e10efe1fd43fd87f70a4a15b41b980a70ff91b8629286e105ba1ed43c388290ea6205c0f984cd0e311b863d78781101a1d34370880703e6)))) (q (q (q (ReplayFast.packedGroup 6 0x5943db408d8256015c28587f3011a1f0405081f902ae04a43f587ed0e92092c05682dd098a1f942bd8a6f0efa059417840ad80ae028405687e902521d24046832706361f8c1e7841b023a02ba056c0a100ae029e1e587e50226142a050c057011a1f042b7812b0fe6246c16b82d50fde180c12687e90142029c3f38435076a0f0c3b083b7047e1d243f285f3108a29fc29485210ce6163410d40a79236015c043812b0fe602343e0856f0fde093430187e9014228943e980a70a2e168c056810f10ca042c29485250186086c29082890992152413a410f815a015c3f7891b010e04ac3f9808d0f8215bc12686030fd2028405385170a161d841e687e505ba1fac303852105de13244f283a6815b246c02b8087011a1f042b787ef049a180c3f480a1014e02b43f2841308c102b61cf838107b9029e1df84610fce10041ea83c90e921f940428a7f07121b2433d40a180ae246c3f786030fd202343e0824d0ade04ac3f9841d085a10c43f38761014202b43e985a3014e1d240878517029a0e9408f414d80ae1fbc12686cd144e29fc08fc3c90fc9043e02b87ef049a02b43e980a11236043c36886cf16721c942ed89c909821324421410f80ae1fbc050812b0fe6142c1d482ef06061fb418c852503e502b605080570fde246c09587f305b20b5c2db8a11054206dc28d85250436148414781670d0208d437a86cf13ee0e943f585850fc9029e02b812b0fe6246c3f786030fd210b43f384310ec2028420e808d0f8209341e687e5074a29a436686d109821aa459c884909521482046c057123602343f785630c061fa402b87ef123604ac3f980ad0fca029c28b83bf0fce043c2a9858713161fac3b080a1029a212429083d50fa21d2412c811f052d053602b87ef123604ac3f984c109da16a412b8593023f29a438d841d0dde047c2f6410f8fde145c1df87e7153e167c23384c110ea13b426e87eb0b52148423182570d5211e2053c057015a1f943f7891b02561fcc28582d900260bfc16e80a70fd621242c382e50a4204fc0a9815109921e5c2d481ef0bb61eac325852903da123a056c2d305ae0254209897c814f015c3f7891b02561fcc28582d905ae0b743f5858709ca2a7c50885a90fa612343918661014e28fc3a440a7923613942d485db00ae1fbc12b84c105a60c640c28761027e21942978170811b015c031ca350a1607e427480a700c61faa043c057015a021c0fc87eb0a16023451a80a709d2018e03187e4811b015c04380ad011a1fa409481110f82043c057412983f21fac28583d10fca0b741ec87e2815f1f040fc87eb0a16004c00f8749015e1f9404c840505ba02143f184e9078a267c3f3847b11d102be0fc87eb05a60b5c2bd83cf073a29bc3f18083015e1df2087c057015a021c04681f90fd615ac09587f302ae1fb4193831b08360f442bd83cf0e9229bc3f1824b0efa133432b408d80ae02b404383c10fce117400d8321024e017409783cb0a16246c009801f05aa023406f8099146a0f4c45087e30a7a043a046c3cb0fca04bc3a4856d02221a143e0824b011a0332056c13102560c9c16b832105aa02b411f829b0532209c3b9843d076a108c40e40ad815a021c13282c2821f245c2e08301125502b615c808704ca04ac193831b0042004c00d801f03f20834104820f089e056437f86a1025a0494087815715d205d40688243015a0eec04c841b01d9043e01687a6810f246c04386030252043c09282090262006c190805d0ed21ecc02c88a2821f246c043860300ae1fa40938057010e246c30187e9029a1d240c087d304b204ac3f9812903da04443b0809d05160754087828b013a096411a862f0329075628d85290a4a086c290805903a90606095805703021fca0a6c91b010e180c02b812f0fd104a648d80870c0604ac02b814d0fe61fa4094818188b62892094c91b010e180c02b814d0fd204ac3f9811105aa1f4c0c08865086a04a429485250fce1d2410d8521013e096414481670c65060602b814d0fa6246c04386030fd204443b0812f03021d220cac259016d060604e8259146e0274145812b00ae1fcc48d8a23021e14a4292821b0b1a14820a6c91b010e180c00d8321026221e4092805d14ae1ecc48081f514e61e12043c12b00ae1fbc41c829b010e096c16180570fde021c193831b00360c840988343024a208c407841b0ede017410484050f720164453408780ae1fbc3e6814d03da04b43aa820d0412083c3d187b90f16058c043414d80ae1fbc00d8321024a017410f412b80ae246c2ee814d10f204ac2fb87ef030204c448d85f70f9a0b1c2b781ed041a082410787a30f721e2c0b18249028218b410b4181829a015c48d812b0bee1fbc2ee88790042004c09889bb150604cc106820f0b0e1e8c47f844f02b200b2095c91b029a177443c80570fe204c448d814d0bba21e402b87f10256096c24e87bb13762a0c14a820d0fbe067c3d2413386520c9c14a85188257053441b80570fe2246c2ee887905b20b543e7824d0302098c53e88330256130427284ed105a1b5c4d8871b0dde1b8c3dd8131040904ae0a688371236177416c82d5030229f44198879025620441e486d70992015c3f8820f04c61f3c2b4824d026605840cd4181825620440a688370f9e15a4126891b0bba21e416a878d03020f2436b84d5076e) (ReplayFast.packedGroup 6 0x1fec09d825308c6163c38d872714820804090811502361fe43b1874b0c2a0f340df80310fea1fdc2d083730e250806129821b10ae09fc01787ac817b00ac16a8905031606ec0ba80570a6a14ec2fa84eb09820b6416a8a7d005602f441988310276094c2c78727148208040f287b6840320c412980570bea21b205ec2d30056261c17780570bea139427584c1017a0a0c1008059037e1dbc102821b84a60ad434b871f0b1e158c2b2882c840b048408a811b0ed20f0c39e4201850617d440c881b102e158c129858f0e361c9c3778a410dc60ad440e81210c2a205205ec0570a6a17d427584c10056080440c881b0f62158c129816b03d2163c13f80bc840305d402b85350bea13ac260802b037e18a401787b90f761d7c2b18253050a04542c781cf94ba0ad20ddc17500ae14d429d84e509d613b416c82d514fa00ac3f587ed0fc606ec0e7820504021eac104c16b0c5207a2102c2d305aa26fc23f89c084030b4c17787e7037e1d8402c8986837f015c16b82d5037d073e1698001120506ee27687e305b20b5453e87ed00ae14ec275802b05ae006c19081bb0002017443482ef0fce06fe05583b508b22e5a0ddc4e50fd60b6416a8a7d0fda118c27687e309d61fbc02b85350bea130401581bb0fce0bbc550871b0dde282425684b1039e058411987ab075207ac0f482a30fe610a43b041bb89da1f8c16c82d514fa1fb427587ef09ca1fac0ba80570a6a1304015862903761d24341871b0dde00bc3d586e30fe618541b787e883771fc4193831b077a0f0c20d87e50fd2101412f418b82ea015c29d84ed005606ec0c587e3037e01bc44f41bb85a60004479418b831605d402b85350a7617d427584ed005606ec3ff81bf03ee07ce0f287b8837f0b4c16a89b5060226ca0ddc4eb02761304129858f0e4e290439186b905ea139427682d905aa29f40c381e50f521edc3da87ad04ba118c24182dd0f5e1624110418b82ea015c29a853b0bea139427584c105b20b5453e802b106620dc416846304a615942c787230e4e1ae452084830002061c0f287ba830f07dc42b806d12fd05d602b85350056062c10f802b00360c8435b8a00805700ac10780570a8200ac10780570a7e17d4009831b04160154190801b040e28040bb81ed05a60b540ba813f0622041c0d081090f321f8c400811104521a5c34c86910cee19bc32787c312de1fec2b5850308c612141b081ba82eb00ac10780570a7e004c18d820b00aa081c190801b14020b4c4b3816f85a60b5418881070f321fec44383610715015e02b80870fe1050e043812b107502f63938a41055d00ae05e80870a8200aa09dc2d905a615842b58563094620aa04ec13b0cea02743b7413b8cea208c3aa876f022e2862099c11b013e286205bc09f023602da015c02b023f0b4c16a81070cf100ae05e80870a7e047c169802b027e0b2c05e808705aa14e420a8203020e0c443fd87ad0226182c21c891681d30b4c16a83110596041c3fd80e90872248a08fc2d3005604fc16580a185a60b5408383110ff6050c3cc402b863604cc0ce80bd010e0b4c29f80a112de2c7c20a802b01d30b4c08f8924814304ec16a82d9017a021c29c84b9026617d40f680210026056410180a102de20a4415856301d105be16a82d9017a021c29c84b90266008400981590406028409d81ed05a615ac08981070622192c3ff413b85aa0b6405e80870a7212e429f831b0266067416980210026188431186131296056420a82030276044c345802b06c225da09dc0870bea207c3f5882f10521ed4090824f0522215c28e8a86826702f404382d905a60b5447d81130a7214fc25c82cb0db620a2089c4c709a60b6416982d50a7212e435340bd85b20b543c68175105a02f4099813b11f6131c41984b90a72044a09dc0bd02ea20b409d883702de1e32099c0bd02ea20b409d88370f1a04cc0b7c14514761f3a099c13b106e13a405e82d305aa200450988f4817b05d409d88370f1a0084009813f02b60564130857d0446061c04181ed0b2e015c3f8820102660b143dd8111017a058c0b78756830f04ec41b802102ea004c0ad8159027e20b43c68a350bea07b416c82d50a7218843118203097220943f887bb014220cc1418121098e16ba0bac13b106e0b64169857902ea061c0df849b0a7e18e20c3c13b09c220da0bac13b106e15e416c82d309ad04ee3c68187027605d43dd81630bea07b416c82d305aa14e429f85411682126c16588330ac204fc074c4cb01d105d609d818705a60084009853f040615044b78155059504ee02b87f10412015c3f8812b10760a6c0c3878d04ae07b416c82d30042006c3dd811302c60a842f787df0aa60a2426b820d0c0e04fc58f8175106604ec265809b0cfa23420c3c78d03da20b40c387bb02c603720c3c78d030e05940c48832830f20b43c684d103e617d45b087230cc2095c0f6818683e7015c10487f0818b0a940624133853604ca0f7c615129907562b38388836f0b3c1ae4195899e1a0a0c2c5f9084d06062b3848c82e315dc1be405b8536016a043c5bf010d055e19c8456804b00941364151866a23320a6c33f06b5044e0438112823f0d8444a411385a60b5429b8107107d02360cf87b2810f0234043810f858e006c190810b84122472057c1650cbd02b639487870ef2051c3ba40a182c6)) (q (ReplayFast.packedGroup 6 0xac30f801b0642050408582c6828300ac18d8013024a050402a80e314bd0506190801b00ba016c0bb801300560084450820d02aa05042238884828305dc010801302aa0b6416980ad0afe043e28784a2818304fc16c82d30f9a05140a0882b0f4615fc0e0405b80b60b6416a8a7d03ba17d41c6802b03ba016c0f4820f0bea0e0406084e50a1e1512060c02b100629b410782630bea0c9c010801305ae0c8416a82c3021e08fc14c81c702ba0304541843d06f507ae3d981f10f3d071e0e3802a83d300ac536820f0bea0084009857f0b0629cc087815d038f145445c81c6821f083c2fa826314e1016e01582d905ae043c3c785ab00b614940f4855f0f121bbc2bf85770b061c6c3c3878b0ef2130c4e441e98a3616ac16c82d710de14942af87770f1215fc2bb81670f0e27dc3c5410f83ba17d401581e90f0a04c408741e58a1607e41e981e50f0d07a62fa850b0bfa1e2c0fc81710f0e13a40f2c2dd0efd0776015861f1235054e0a984250eb5062e40f88230f92159409d418583fe04844d540679056132c414402f80b22622015c02b043e00ac017806682a7107421080ab0f05050e16982d506222162043c0e300af01dc470402f831600bc01582d905a60b5428080570bea14ec298811f0622041c25c81ff03f61ff440087e30f32185c31286230a2220143fc87ff026e1fec2b18b6108c61c6c39187350d7206142408763028a054c3e140578a0200bc015808700ae050c3c6829b03f607d43d287bb0e4214440c487cf105a20cc12481450ae6131c231816509021bf4376418b831600bc01582d305aa06fc0f281dd010e015c0a1880105360c4426e84e309d21304419882d106e059439085650f9e051432541dd831600ac0df82d905a60b5429d8531062212e40ee87fc83cb1e3408f853b010d077648489050956242a0dfc2d305aa191a0c5c02b0316000410f41bb81560f6a0a9c25b0a3d023e0a9808e83371d3408d87e48327208c0ee87b2831700ac43b41878ad204ea0bac7b90fde24fc3b7416185b20b4c25081c30935031603a8888817b006c19080bc811f0b64169894e805f023c062880105aa00bc1698106829f1fa43d9893f0ed104ee126899915c502ae16b82d501560ed207dc327064203ec21e412b9072108441140fd84b209443f740c5805e0b541698311005e031409581770056006c19085c502121f8c07e851b0a3a151c3d6850102d604ec133862a82771d2c546811b04a21ffc2b185c281fb0314095802b005e17143f182870bba021c2fa89910e6e289c0cb80fd027e0974351412b805600bc06285dd04c603f208ec35f10821ff4267883081fb0b6416a8a7d0652006c1908197033605ac500852d1142070c2a340c5810e00bc16982d5018a185c07e40c5818a021c01782d502ee00ac169811d022204ac309861508ce04ec090885c8277210c3f787e309920cea095c11102ee0b4c16a87f3097a048419d88270c4220e4264831110090476062802f023a0b4c16a80fd88ce03f208ec02f05a60b5418881eb010e184c2fa802f02ee00ac18d82d300260b5408388a102121f8c3d687ff00aa07dc141814f06be086a062c02f0056006c1908a0102d6023c06282d305aa03f60838804811f00bc23340318062046c08e87e880631d240908750805f00c4047802f09da098c01580fd11420a54160808705a60b5c06f80e301aa04b413d8553073a2ada07ec08f010e14ec0158066811f00c401784e509d6130416c82d514fa00ac4198837105a04ac2fa85350c2e20ec550871b0dde1b8c3dd816b053900be01882d905aa29f40178535071900be276803104c6139427584c105b20b5453e812b0bea189430b813b005e20cc41b882d0fbe2094550871b0dde1cd43718b3d16921eec21087710566206a017c4c109da1394018812b0c4a185c09d802b02c20aec131862502ee006c190808f02121fec3fc851f00ba1d8c01781850f5a1ce437986e2811f006c190890100de023c500805d01fa05ac15f408f85a60b54047898e82c300c4131802b00360c841608273056d04ee402836f104d04ae0188087025629cc41d40678002142a018c4e509d61304015831b0026006c19080570bea14ec29a8175006201540d987a10f461e5c2b282530b1e1c9c520806702d602f635b81e480cf004c18d805505a6006c1908a010f22019c4ac847f030d00c602b85350056006c1908031140209cc57040318062062c0dd817500ae14d42fa84eb00560b5c16a81f7017a091c12982510f9a20dc3dc87550a0e05ac0f581e9044611044078839047e1dbc1da8293103102f6018818b037607dc02b853509d600ac0f98031031606ec0fb817500ae14d401580bd04121eea05ec02b02ea062c0dd803103ee02f402b85350a7617d427284eb09820b6416a8a7d0276163c38d86ef0e6a08040df82230f6e1ed43d8820508c60bbc2ee8b4b0962189c20e81610326049c11b422382d60ec2102c2230f79080626080570bea05d4275853b0276163c38d87350056062c0dd803103ee02f429a8201040a07ac111c61506de1eca102c1e50f790806018818b037607dc0ba80570a6a00ac16b82d5169610740f2875f08521ec41da823b048102f602b853509da07943d64031831606ec0ba80570a6a14ec2fa84e509d613b42608177005602f408488010ffe) (ReplayFast.packedGroup 6 0x15fc03581ed0416081c046891b0c1225943d187b913ae0a0c23e408d804201ac10582070642006c500802b0afe160c009815d0a7e15040b7407b80d60044015807b012e044401880a3053e29ac01787db0f9202743c2820b040e02343cf409d83da00ac00d8321015a0274135870d0341027600887e91046027434e869e815b20242ba857f0aee030c40f409780221fa4035802b017a1f2404b85610afe15dc40f80ad0f0a030e0a280c2815b082c103879f0f660a0c05640c3904607b42688a4b0326080c3cf409780221fa412381ed0056200c4138287055a1a5c33b80c3012e246c4b68a6d03f21e1440f814510f5030e28a850f0f3e275c40f40bd80d600440158583100602f429f853d123628d44b640bd8056160c00887e900d6175c04bc803104e0a1c0f682d905a60b542fa85390a82186424d84b91046207c07d882080f70044035802b00360c8402e807b012e2b640a74097805616c400887e90ed20a1408a8321003601741698021002604d40178a6b10121f242ba80ad0f3e082c1018a5f0a2a025c0ad87b30a821c5440f40ad848e07b416c82d3015901ee00887e90ed2045403d40ad855a1a5c33b89d7042e207c09f857f09ad01ee193807b00221fa43b4828500d607b40158135024600bc535808310121f242ba824708fa0862035c0ef123601ac01582d905aa186430680c302a602b453e80bd120103460178ae30b22159c3e240bd82220044015832705ae006c19080bd053e04d421e802f014a07f406840bd81ea07f40fb87a30f4e1e543c885a702d6094c15880bd0d26146c2f240fb84a6073c09240f5850e0a043f040ad82a6030c077891b005601ac08882d905a6008400980ad0b0629ac04a80f502b2143c24d84e3156d03d601585831236183430c82d905ae088408782450b8e157c0d9859f0f461dd43d3879f0f4204dc5b040d18f461e9c3cd875d0f3a094c35540ad80d603bc0618153015a042c48d802b0c1a186400d832101da03ec06885b10a2603d2068c0ed00d60c9c00f812303760342085c06b0026007c25240ad8042004c0aa891b0056183430c81110b02042c0418131021e02b40c3882b107215cc2d9410f85b20b4c087413182621e4a04ac095021504de143871b0e4e1cd452085e7056a07fc02d412d80360c8416b8327087a029412985910e361c9c39a8a41026e04b442b87bc825b094c1438421025a17a4406851d0f5d04de42b87b0825b108435585e90eda14743af40c38056293400880ef123600ac16c82d3025a04dc287849b09ca138c06181bf0fc504de00880ef123604dc29d8142826f03bc48d812d00221e5c035802b0042004c16487d3036605640ae819f14d61eac09a83df02d60fb40f0412d80221e5c0158021002615fc2c185cd02ba06ca077c011005617d4077896d14be21bc09687970f5607c4480412d805600444b6886f025a18243d1813183fa2402096c1eb120103be0158a6d005617d448080f714be030e008822b0ef901ae008802b00d6030c2fa880312da03bc096802b0bea0044401896d026e29b4077896903f204c42268184826300ac40f80f7026104de53680210026297c5544131934e051451d87c881ef07dc0ff80f70eed03be0fc802b14da0044010801300c61f04094877d0fd6056c018814511b5030e48d80c300561864098813b149a1e8a075c0ab1031030e035802b026e246c077813b018629343cf40c380d604dc48d80ef0056200c0a082d905ae04ec0a980c30f2a16c42af40c38f4e03ac061832704de169c03d81490d1a271a0a9ca4d00550526129873702921f8414385e7083a108405587d882931a5414082b0828300ac008813b149a1e5a048c41d0156024209dc9010352257209bc58b013903be0158011006200bc53585f5026e04843f287c10ace0934571871d144e03bc0418218826f00ac008803114d61fa43e4811515c61da438e8727053e289c52087db0d3e07f45a8879f027e14540e4406b802200ac2b0857f0aee160c0a4813100d617d42e680ef010604dc090881f0f92062c09f814703921e7a09bc7eb0f8204ec09f814703921e5a098c0110fde0484411406b805615dc008891b12da052403587e9025b0aac480406b8056006c190845110de28040358906824b1594261858e813b0044015880312d902463f384210fe5016e0a9878e8023016c008801b0642024449a82c68123187c015402f812200ba02dc0110056187c47f401180560c6c009801100aa038c30f8a5e805f160408540118056187c48d8125025a04c4008802f0ac216042bf857710121d34405880f0bfa204c4378a730f5e1e040fa816309a20272017c02b0c3e246c09281310022200c0178a4f0216202440985fd101e29b40fc805b041a293202dc8091236204c2fe880f015a186c02d410b85a60b5c20c839c80b70c9c190843d10121d94409842511f100be01588030c3e0c8400d812500ba04c400882d905a6008400982d501c2297c2eb850f005e057422480ad00b614f4299817111f612e4188813680b70c8400d80f4805f0c9c190843d0042004c04a8b59069a20243b288130f3605643d78425041e07c401740118056008402d81770216160c5278b5904b60504070861f14be175c28780108283042c0158b59063605040ce861f058d050600d810b00560c841a689288217))) (q (q (ReplayFast.packedGroup 6 0x1f9c05a8748805f004400e801b014e1fbc16c82d5031229f426c87ab0efa1fac0fa81630aca197a016c011028500a6008801d0036029c01582d905a61304014857f02d100a626087ef0fa21fac2688842803f00ac16c816c803b00ac30e801b805e00740088029005617d4285801b12da1fbc2d5880310de28cc2c085830f561fac3f287c105ba1f8c00f802d0efa13440a281d6805b00a400885f50a1600ac00d896d100616043f282d90b5628cc3f582dd0fc6160c3e087ef10de1eac00e82d514fa13b43f687d102ce272438d86ef13ee146c2a1401f8fd61fbc16c82d503da07d43be8a7d09da1fb42a287d108c6059c28d84af1391006e2fa8011005200ac536877d02521d24009801d12961fac00d8021003e106403187e50f82056c04c8a2e803b006c015832906360b6400e83210ba100a60178011003600ac194831b05b20084009801d06421064014811100620aac090811514d61f243b485d1053e028c48087db006602743c2820b015a1e7c2bf815d005900ce48b850b00560c6c0ce817308fe23c2014c02f0a16006c015832906360b6400e83210ba2245c019890100520cf44ae819d135211fc0b94029922e006c015850b0042004c07180e1005201543428a6d129605fc4b4815b0926251c0a2895e80ab245c2fa850b0052006c01580e300220084009841712da16ac519896508ee11fc4b8818d12bd00ce0178011005603dc0fb8a6d12da21bc3d986090f7100be00d802b05b20b5c48d85cf0b92157a00dc01100560c6c009806500aa00bc2c18a6b012a00cc401803100b6006c03d82c901ea01643ac88130f1e09440ff82b506f21a5c041871f0d0a260c41c4059803600bc01585831006004c18d806500aa016c03d82c901ea023c5358011006200cc02e87510f0a1f6c40f81ff00b208bc06e405d8056004c18d806500aa00bc2c1805b003601ec2ec859f10060b2407a808f14d600440188033012a019c128805d026e1f5c405878104620162033c7470e7e07fc12782b50d261cd45a48b3d0e7a107421080ab0e9d017601580130636019402a802f0b06016c00d807b0bb2167c40182c901ea29ac00880310066094409b898300ce07fc02c837900ba1f72033c02b005e0c6c009806500aa00cc1a8878a80b3094416b82d503fe0ad41bc86970d26020c32187350de21a145af8b3d0476103c40c401b80b600ac017858310060c6c009806514d600440188055006602543f4801b0e921f943be87f30fa6095402c87390e3e190c4c180b10fde01760418684805f0044017802b00ba1fcc03d860d0bad0176009831b00ca01540158515002200bc00d87d30f821fa401585d70bea016439c871f01262b8c3f740598b4e0a342ee8b490bce02443b0401b80221fa4015806500360c842d8829f15b201743b087ab022e016444e80d504f900be01580130636019402a802f0f92091c02d807b06a2208c2b485910e3a1c9c5138a4100ce1f6c14f8ad90ed21ecc08a885680cf091c34f821703da156a02dc02b00260c6c032805b00a900be01580130636019402a802f00b717d452f402f8056246c306812100ca00ac017805b0aa616c407a8093107a019c32e808c812700ac009831b00ca0d4402a408d8b222b8c2ca8565098205843e5405b805e01ec01585550bb215842bb805b107a04840468ad901ea0ad434b871f0b22019a046c83d0126023434b4093856a215c14387bc811b20f438f86430b22203c3e68755010a024a033c7cd00ce1f72035c80f101a130c405405b83fe07dc017807b005615542ec85770ac201ac26083e109da1ddc02d878f0f162b6418f877a80d701ec015802f0aaa17642bb82d305aa0c441f0402f80f601ac017407b8056004c18d886300c901ae090802b00260c6c032805506a201ac03d80670f9901ee2d880f50242094c32e80d080d700ac009831b00ca01541a885b101ea167c09082d905ae006c19082d50fba1efc3f0825315c61c6c09b873514fa179c20e8421014a1f62017c12100560194008801b064217642bb802f0f9a019c3ee829f15b201740ba80d513b5019e1238839108e1a4c39a8b3d1692107409580eb0edd00be2b0812104a616443938a41005e03d4158402f84a60484015802f0b221c9c520885705b20b5414f8ad9025a1d7c53e811903fe1dda032c06b00560b6416a808d00ce15fc2bb807b123614e42a0860d00c901ee0bb8011005617d44b6886f14be0842033c08d00f601ac015880300ce0894008891b05a60b540a18311020e180440240678056200c16c82d305aa14e429f85410c32126c032c4b900ca044c033406585aa0b6429c854109720b4c04b806502ca0c4408387fc812f05dc0108013082a056405088fa80cb150429f85f503da004416982d500ca04440a18311020e03a4402813f03b1023603580110056023440180ad0efa25a404b40ad8056200c00882d905a6006c19082d5040e29b453e8a0112da246c29f854109360f1c16982d50622041c08e880502121eb44ba85230a3a25e2046c06b002200ac16c802100260b542bf85770b0602343f5877d0f82082c53e879702ba1fb40a387d111f61504112408d8056160c2bb856100f601ac090808d0f9a1de430482530b22081c39388eb0f510236015857700d602344b580979236150408f408d848e01ec090802b0aee) (ReplayFast.packedGroup 6 0xa4175409d8aae114a04dc635068100c60e5803081330c244d782e313fe09c204bc075112100ce019890a80a301cc44e403380ea225a00ec01d04ee0144019401b8646006a04ac1a70cd900c60d7803081230b340ab408f88b62b1a024c0490766090a008c09100210206040802280bb2454183890c8023023c02e8010810b00d457d405d8a66038c5d6401d8b7609e2008c01100ba243a008c533043e00442998b291759004600e830d0a66021404c830d011e01341a78ab90a66065c023836504e626bc2988611002216d4293827105fa025c1e2809481331ba4047804d069e033c55c4097808e09c41df82fc812b213c426884b0bee246a010c3330041024e293866680bb017446f80770a66240202ec05d0123070c047405d80ba14cc29782ed020e2404486891511e20cc40f3405d86a6023c00e8a0501c614bc1b684f7009e2afc1f18911122a0c14298891b089a144402e86b0811f14cc0628900803b14cc10f4011802200742ea408d80a20fec019408582f62402041c3e911a501fe1878aa680f70fa40a6402d89e606bc016406b800e228a033c45f06da017c0ef80bb166501965448a490e5a0c52031c36907ee13fc019405d87020baa02dc0710539016629e88aa80ab06e401640538362009c01687050c76014a008c0110b5900ce008832c80470044011403189e62e7c54d802c803710cc00d402f87d603fc0db819f0ca2031a016c33513bd00ae1138a3b02720e441f0402985fe1aea010c3e5088a102a00fc07f154500762ab83fe803700442da848b0be1004e1ab835913250046014801d1236006c015801300220f4c1e4880f0bfe204c307886f03de200c3b287af0afe160c49f880b0f8a116c53381990a4a1e6c03589388023004c014801d0036110c008802b05a60b5400f83cb07ae29b40fc83c105be066c3a687811016201c08381ff09a6027c26d8a1902ca203200fc0130052007448d801b0056007c40785ff1026183c43781ef00b21d943d7895b07b9007e014801d0a16006c01582d305ae0b542c08411079a200c1ce8083003e046c01680210162037c324862f0e4e1a6c0838a630056200c014811b04a2130401788390d0620ba017c2d305aa18f4014828700ea0ab2016c029003a015448d402182362b7a00fc029003a00b448d4013870200a400e850b1236006c009802107ae0f0c00f802f0d6a17fc3ff82dd105500be009802b00360084014860f10de00bc09782a6805f006c0f7802b10de183c1c0850b002600841eb83c3003e00a416e860512b61ed200fc02b0afe200c00f80311009007e015857f003e1364272810f027e00a400e891b05aa17fc40c87ff0f1620c41b9824f03fe06fc42a82ef0a6e196c4998a090bbe0e8a010c0130052007448d801b005e0f0402c8021006600b63aa85ff0eb100861c08029003a142c48d8021005a1ad416e85ff0ffd016600e801b00560b5c16a85ab14ed00ce014801d123600ac2bf8803006601563ff85ff100900ce01582d70afe007c26c84e50982043c09f802904a2007448d801b05aa00c42ff878b1062046c0ff885502ca196c50c823d01361dbc21783b4806300ac2bf801f09b21394401802910721e3c41a856703fe02ba016c02904a20e0400e850b1236006c01582d305aa20ac3fd811b0bfe041c35a84c10c1e200c3b5893d005900be009838100520074285801b00560b6416982d705aa0f742bb8a6d03f2157c0f2859f049e07fc010811b005e1fec40b81070982136c0998165105100be16e85710fee0dcc5af863f0c8a1c4c330847108ea060a010c74b05ba1d4a009c02900360f4c1df83d5002609441298754802700a400e891b003600ac00980210afe00b44158753102e046c2ff809f019a20bc399863f0c1e21bc260876b0f6a21242c68828804300a400e891b00560b6416980210bfe20ac28784e30935008601588030042138c417402d8afe160c3e540218056200c00f882e80270b4c16a801309820c42009c5710052006c015802d002602143aa81990b261d0438e8a2713ad004e01680830ae211bc00d802b0042004c01787cd0b060664378822704ba0562017c029003a246c01585ff0b261c94317802f006220744b987c6806302dc014402f80561d144b98758805b15c4014802b005a00bc2c987250c5e00cc40185830f8e00c43a24033803a246c01485ff103a1d64018c11b08d900be014801d003600ac3e688190eaa160c08d809f100602cc41c863f0c82282436383a501720e2420e876f0802049c230402d805200740158213005a20643aa811b013e1a1c0a380c10f461e2c28a820b09da1532016c5710b261c745138aec80530074285801b002200ac05387ef005200b42b085810afe160c3f287eb0f820b7412687e3077e0f542c987e70e921c7404f80850d8e29a439981d5083a04442008460805b004400e801b014e1fbc016802f09c61fac2b284ed0efa095c26e87ed0056200c3f9802912360f241df83d50b261f943f387490e36027c3778a690bbe2a42017c02d0022007400d80a70fde142c01582d305ae1f8c017877d09ca1fac16e87e508220e741db83cd01061f9c3a4809f01fa29940ca402f802200b43f1802f0fda007400d80a70fde00ac16982d702ee095c277810f027e215433186650c5e1c9c0c087e508220e741db83cd0106)) (q (ReplayFast.packedGroup 6 0xb341f484f316221b5400a88b7070a024420680a700b9005606f8013800a2404001800d8e162222002c9010006005406f80d5001a01ac4898911119622dc2228004801b240400a83fd001a000c06a80df00221c1c48c89111196004c45b84f501220bfc18086d3121d005600d8003120200541808a431656243a00dc003120200744448911002a006c5c4830105fe004416689191226243c1ab8445168613d457386de803b22240018901002a166c00dc30700d2016200ac911002e244c00880151231005e2cd8a42802b0b34011400380062402007c0430101000e48680031222003c07186ca801f000c0078911002a004400d88df003a013c1b6853700420b3c1a9807309f62254449803d066a0c14279802510fe005c0268041089603cc35e815108d22204356888507c60bcc1cc89f3073e007a00bc011002d0096008801b11be00840398895003a13cc19a82cf0a6e036c4408017009a01045c086bc8043006c06c88de803b068400dc0110036290a00ac00f1486005446f817d11d9005648c8003001e00544888a43170e243c444802101c2009c273859b1226035c19b801d09ea0cdc1678025060a12ac1c184070e2d009647d88d3035a009200ec4f50a7e0072013c0e1066e0b3c2cd89431292230c27a830509560e0c06b88d5005e1c5a010c53d0b36250c07088c301ae13d419b82cf11aa0fac01281b70a0a194438480c70a82067c54b8950803b0b3c45888c1118e0fac1828088802b244452183350b36005444b8933128a13cc0d880d7003a0384462401d91ae196438b40159222290c2cd84f1002a0384013802b003a035c16780e109e20cd4010837508de06c42848a8f0df622c40c788be803b035c278801c805713c419a889111260e3c22e80d71102063c37d802d07e62212013c88d125e22ec02988f505c20dd200ac9111486166c4878889002a035c07082cf126200862788335036223e446480251169005606b8014803b009c010801c804f0cd401388d280430cd40c786fb00aa245200ec335004e250200ac8cb037213c416783351226063c01286fb0b4a11bc1cd88b6801f003c00180851221003e0078aad1485003e001801d13d6008400a802b009e0d9c007402b80a200aa00ac015004300ac562802105c611bc56288dd163a2b0445940218612057c0108099113622bc45588ad0e1e227a010c021114500ae43e804f06ce00ac00788948057022c0108893029626bc0188884803b223c19b8039127600ac45e801d114e01cc37488e501e2040407c8937119e1b9c0d686b311ed00e64478337005622f403488a7163a23945948b2b126e1ba433488ce8057007401c88a6803b01a44474017868a076c1b6804f08aa0fbc168806309fa00ac01d80e7020a005c2f5801c80770e3c1a28af7073601f4578402b871e0d1424383ab0921006e27d800d00be14dc1a2838f08ba265c516801b065613fc20d857f0a72174a00dc1df0dd60d140ed836d009e27cc29685390035003e57d830905c60e3c0078495069500861858271096e1be4072804701522e2c15e819108ba00ac0da4015871e2bec18482e308ba003c2448495071e0d1c2e58afc8007000c480400b8076143424c83b905cd00265ad805b0345001e1aa803e8007243400a800b000e002c199890f06a6000c008836d03b60184078802111be01cc44a84f30096220400486d500f614e4086404b802201cc44a84f303b60db40308333020a01345b586bd0a6e01060398893060a2e62010cb21004214e45c2402183b60db403080f90a6e2c845c48353059e0ccc010804b1229008600889168007243c0058021000623b2011c4f500810086487800b00da24641ca8353066613d416788cb07d20c5c36c85050d7e111420480230702245446c8541087e245c48d802111e101b648782cf00161004444808f00da06c4069891902f222dc57a809a80db002c04782cf0666246448b8913068e2bbc05f8635154e034c2038341116d002e4518a43013a0044487808d15f201b446f80df122e22dc465800b11e1027652188a315f22b3c5028917034a24640e980ab11e1023606a83e680970c144294023860a2e0a00ac90d002a008c025408b963a220a025c90d00960052026c89100e6239a025c497165610040768039935e0c2401c8270802b0054521891907ce14dc008840101aa28140de804c802b290c5678a05034a0f9c28d80d5002a0d5c489844517120ccc014846f122e169438087030db21b140654027804e06e404540238612008a024c6dd0139010e1a384950119007613c85b9003900e61848039072e107c1744015802a0c241b18731075e116c17b800d009627f425d82e70ab20c741d08437020617bc20180bb0b31005618583630e620ebc22d804b002a040c021804881571c4454d834909e20ccc1c340a78b821192010c1af0b8211cc38086d90041023e1fc81a315d2023a046c4f90119008e1388047009e00d457c8ab5027a008c374409d86aa1114215401586c6116c39883af0742003400a832508d501361a4804d061219c455a809d0b0a1cbc0538309156a19c41a4804d05ee018c1bb403f888a1ba40788a81007e19341cf86c3014626f2045c9e100a9008e045802281030be424f8080814f157455240a586120322051c2ff00f1028603a8894813f038c5d540298ce2) (q (ReplayFast.packedGroup 5 0x142228007122600142268001000601dc46f8101001e0022002c0010006027c488800b0002000c03b88df01aa001c008800d059e00145578335171200a42378b1680230004001809f1222002c000800300ee237c0048101001a00142808aaf140a06941a4803503da0cd410a8915060a0dc435f8065001f019c48d40098002000c03b88df0e0e01141b58b5b020200142808a05069207b40e281e3054a116c21e843b07ea0022006c90f0017001c44489af0126000400181ed000a1404006854680130fdc0054005922e0014000800300222e1c007807711be00240e180150026244448c833301aa000400188f1059e0254041832e802b0004001809f0011004e00481ab00022432004c001000601d444580150012139c44740098002000c0078075002a0014008801300ee237c1678b870666002400b88930956087200bc001000601d403f888a802b0004001800f00ea00140088013170e221400a809511250056000800300ea00545b3888a802b0004001800f00ea22140028011002601dc46f82cf170e223c199832f0013000400181ed114201d400883e507d2025c0048880801f243c002c005000f000432a8002800b0004001800f000a001c0718b92800f001400080031726001400a8943001e24ec06f80d51186001c46a40158002000c0028b29172500160078015002200d40e88004802b003c00a8001010e000a00ac00f0386000448f80151242000c008892706ae23cc1f881cd0cd6129c36280a304e1005600080031652015a007c0010006028400780110002000c0f680a4801f00043958002801b0c2c33884d904e1001618489bd075a2a541a3804706ce013c00782e680030014037800d000a07b400088a2801b00440068918802700cc0f68004801b0034009809f0009004e00a800500de228c00680df000a005c19883011222006c0f6801100262e1c00c401b860222dc56886a50d8201e4489401988b604043838b5b00e200f40f182a508762b1c1cf83e305e6141435740178026243a004c0f90011004e00980111231004e009801597560012009c01301c60032009c911002600141ab800d06620b3403781c3002a22a444f83e5065d00560f6801106ce011c37480f1019200dc17f82fd073e244c0248078802700140f68013056e00140088363008e0ebc17e81ed006d004e0028b290ca900360628005801a00143658900801b125c002c00501ae001407180131202000c00682db002a14f402e40158022246448988cb059a0cc427a80190d7a14fc1bf891a80270014071801712010016009800501aa232a002c901002601ac1ac8911000a245c001833105b6) (ReplayFast.packedGroup 0 0x1121a0004001807511120004001809f1222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19394 : (runProg 6 (evenMask 217) (s19394,get4 s19394 0) p19394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h68 h78 h85 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5985 u4 4) u30 30) u68 68) u94 94)
  have u89 := (R (R (R (R Z5986 u4 4) u30 30) u68 68) u94 94)
  have u59 := (R (R (R (R Z5987 u4 4) u30 30) u68 68) u94 94)
  have u123 := (R (R (R (R Z5988 u4 4) u30 30) u68 68) u94 94)
  have u40 := (R (R (R (R (R Z6831 u4 4) u30 30) u68 68) u94 94) u104 104)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s19394 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4584,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1229,Z2329,Z3274⟩,⟨⟨(R Z455 u89 89),(R (R Z6715 u4 4) u68 68),(R Z455 u89 89),(R Z455 u89 89)⟩,(R u27 Z1554 27),Z2563,Z3574⟩,⟨⟨Z759,(R (R (R (R Z6818 u4 4) u30 30) u68 68) u94 94),Z759,Z759⟩,(R u40 Z1819 40),Z2753,Z3814⟩,⟨⟨Z1011,Z7085,Z1011,Z1011⟩,Z2117,(R u121 Z2978 121),Z4280⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4656,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1355 u89 89) u94 94),Z2388,(R u120 Z3307 120)⟩,⟨⟨(R u27 Z531 27),(R (R Z6736 u4 4) u68 68),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1592 91),Z2591,Z3632⟩,⟨⟨(R u8 Z797 8),(R (R Z6843 u4 4) u68 68),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u101 Z1894 101),(R Z2829 u56 56),Z3861⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z7283,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2188,(R u57 Z3106 57),Z4348⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5276,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1390 91),Z2434,Z3433⟩,⟨⟨(R Z612 u68 68),(R (R Z6760 u4 4) u68 68),(R Z612 u68 68),(R Z612 u68 68)⟩,(R Z1653 u94 94),Z2647,Z3691⟩,⟨⟨Z894,(R (R Z6874 u4 4) u68 68),Z894,Z894⟩,(R u37 Z1914 37),(R u120 Z2903 120),Z4064⟩,⟨⟨Z1137,Z7657,Z1137,Z1137⟩,(R u108 Z2255 108),Z3172,Z4428⟩⟩,⟨⟨⟨(R Z350 u72 72),Z5671,(R Z350 u72 72),(R Z350 u72 72)⟩,(R u91 Z1424 91),(R Z2485 u104 104),Z3512⟩,⟨⟨(R u78 Z710 78),(R (R Z6783 u4 4) u68 68),(R u78 Z710 78),(R u78 Z710 78)⟩,Z1735,(R u120 Z2684 120),Z3756⟩,⟨⟨Z936,Z6949,Z936,Z936⟩,(R u37 Z1972 37),Z2946,Z4212⟩,⟨(R Z1195 u85 85),(R u108 Z2275 108),Z3220,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4596,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u120 Z1236 120),(R Z2351 u14 14),Z3283⟩,⟨⟨(R Z481 u14 14),(R (R (R (R Z6720 u4 4) u30 30) u68 68) u94 94),(R Z481 u14 14),(R Z481 u14 14)⟩,(R u27 Z1564 27),Z2573,Z3579⟩,⟨⟨Z772,(R (R Z6825 u4 4) u68 68),Z772,Z772⟩,(R u108 Z1846 108),(R Z2776 u56 56),Z3820⟩,⟨⟨(R Z1015 u4 4),Z7113,(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R Z2140 u44 44),(R u121 Z2982 121),Z4296⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4676,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z1363 27),Z2401,Z3326⟩,⟨⟨(R u91 Z554 91),(R (R Z6743 u4 4) u68 68),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1606,Z2598,Z3639⟩,⟨⟨Z810,(R (R Z6847 u4 4) u68 68),Z810,Z810⟩,(R u101 Z1899 101),(R u120 Z2841 120),Z3866⟩,⟨⟨(R u21 Z1098 21),(R (R Z7400 u30 30) u94 94),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R (R Z2195 u44 44) u59 59),(R u57 Z3124 57),Z4372⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5381,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1396 27),(R u40 Z2443 40),Z3439⟩,⟨⟨(R Z644 u5 5),(R (R Z6765 u4 4) u68 68),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1657,Z2655,Z3713⟩,⟨⟨Z906,(R (R Z6878 u4 4) u68 68),Z906,Z906⟩,(R u101 Z1938 101),(R u120 (R Z2909 u104 104) 120),Z4080⟩,⟨⟨(R Z1147 u94 94),(R (R Z7703 u30 30) u94 94),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u108 Z2260 108),Z3187,Z4444⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z5767,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,(R u91 Z1429 91),(R u121 Z2519 121),Z3521⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z6789 u4 4) u68 68),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,Z1762,(R u120 Z2690 120),Z3778⟩,⟨⟨(R u91 Z964 91),Z6979,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1998 101),(R u57 Z2950 57),Z4228⟩,⟨Z1199,(R u37 Z2285 37),(R Z3236 u59 59),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4616,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1248 u72 72),Z2367,Z3294⟩,⟨⟨(R u78 Z498 78),(R (R Z6726 u4 4) u68 68),(R u78 Z498 78),(R u78 Z498 78)⟩,(R u27 Z1571 27),Z2581,Z3613⟩,⟨⟨Z777,(R (R (R (R Z6833 u4 4) u30 30) u68 68) u94 94),Z777,Z777⟩,(R (R Z1867 u68 68) u104 104),(R u120 Z2792 120),Z3830⟩,⟨⟨Z1033,(R (R Z7119 u30 30) u94 94),Z1033,Z1033⟩,(R u108 Z2155 108),(R (R Z3075 u44 44) u59 59),Z4316⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4700,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z1372 27),Z2418,Z3339⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z6748 u4 4) u68 68),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,(R Z1629 u30 30),(R Z2618 u59 59),Z3649⟩,⟨⟨(R u78 Z819 78),(R (R Z6853 u4 4) u68 68),(R u78 Z819 78),(R u78 Z819 78)⟩,(R u40 (R u37 Z1906 37) 40),(R u120 Z2887 120),Z3879⟩,⟨⟨(R u21 Z1105 21),(R (R Z7501 u30 30) u94 94),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u108 Z2203 108),(R u121 Z3138 121),Z4392⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5403,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u27 Z1400 27),Z2451,Z3449⟩,⟨⟨Z670,(R (R Z6774 u4 4) u68 68),Z670,Z670⟩,(R u37 (R u1 Z1678 1) 37),Z2662,Z3724⟩,⟨⟨Z924,(R (R Z6882 u4 4) u68 68),Z924,Z924⟩,Z1958,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4096⟩,⟨(R u21 Z1163 21),(R u108 Z2265 108),Z3201,Z4468⟩⟩,⟨⟨⟨(R u8 Z367 8),Z5778,(R u8 Z367 8),(R u8 Z367 8)⟩,(R u21 Z1461 21),Z2544,Z3539⟩,⟨⟨Z724,(R (R (R (R Z6795 u4 4) u30 30) u68 68) u94 94),Z724,Z724⟩,Z1786,(R u37 Z2703 37),Z3786⟩,⟨⟨(R u91 Z977 91),(R (R Z6988 u30 30) u94 94),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R u40 Z2032 40) u56 56),(R u57 Z2954 57),Z4248⟩,⟨(R u8 Z1204 8),(R u101 Z2307 101),(R Z3260 u123 123),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4640,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1330 u25 25) u30 30),(R u78 Z2374 78),(R u120 Z3301 120)⟩,⟨⟨Z509,(R (R Z6730 u4 4) u68 68),Z509,Z509⟩,(R u91 Z1585 91),Z2587,Z3617⟩,⟨⟨Z787,(R (R (R (R Z6837 u4 4) u30 30) u68 68) u94 94),Z787,Z787⟩,(R u101 Z1889 101),Z2804,Z3854⟩,⟨⟨(R Z1039 u68 68),Z7167,(R Z1039 u68 68),(R Z1039 u68 68)⟩,Z2160,(R u108 Z3097 108),Z4332⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4728,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1380 91),Z2430,Z3378⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z6754 u4 4) u68 68),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,Z1640,(R Z2641 u123 123),Z3668⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6870 u4 4) u68 68),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 Z1910 37),(R u120 Z2894 120),Z3883⟩,⟨⟨Z1114,(R (R Z7633 u30 30) u94 94),Z1114,Z1114⟩,(R u108 Z2251 108),(R u121 Z3149 121),Z4412⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5472,(R u8 Z308 8),(R u8 Z308 8)⟩,(R u27 Z1404 27),(R u108 Z2467 108),Z3496⟩,⟨⟨(R u78 Z702 78),(R (R Z6778 u4 4) u68 68),(R u78 Z702 78),(R u78 Z702 78)⟩,(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120),Z3746⟩,⟨⟨Z932,Z6898,Z932,Z932⟩,(R u40 (R u37 Z1962 37) 40),(R u121 Z2939 121),Z4120⟩,⟨Z1182,(R u108 Z2269 108),(R Z3209 u94 94),Z4484⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5788,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1495 u85 85) u89 89) u94 94),Z2554,Z3568⟩,⟨⟨Z752,(R (R Z6801 u4 4) u68 68),Z752,Z752⟩,Z1813,(R u101 Z2732 101),Z3799⟩,⟨⟨Z993,Z7032,Z993,Z993⟩,(R u121 Z2093 121),(R u121 Z2974 121),Z4264⟩,⟨Z1212,(R u101 Z2317 101),Z3267,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4586,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u120 Z1231 120),Z2332,Z3276⟩,⟨⟨Z459,(R (R Z6716 u4 4) u68 68),Z459,Z459⟩,(R u27 Z1558 27),Z2565,Z3575⟩,⟨⟨Z760,(R (R Z6819 u4 4) u68 68),Z760,Z760⟩,Z1821,Z2771,Z3816⟩,⟨⟨(R Z1012 u4 4),Z7091,(R Z1012 u4 4),(R Z1012 u4 4)⟩,Z2126,(R u121 Z2979 121),Z4284⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4664,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1356 u89 89) u94 94),Z2389,(R u120 Z3308 120)⟩,⟨⟨(R u91 Z544 91),(R (R (R (R Z6737 u4 4) u30 30) u68 68) u94 94),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1596 91),Z2592,Z3633⟩,⟨⟨(R u78 Z804 78),(R (R Z6844 u4 4) u68 68),(R u78 Z804 78),(R u78 Z804 78)⟩,(R u101 Z1895 101),(R Z2830 u56 56),Z3862⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7287,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R (R Z2191 u44 44) u59 59),(R u57 Z3112 57),Z4360⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5376,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2435,Z3434⟩,⟨⟨Z618,(R (R Z6761 u4 4) u68 68),Z618,Z618⟩,(R Z1654 u94 94),Z2649,Z3692⟩,⟨⟨Z896,(R (R Z6875 u4 4) u68 68),Z896,Z896⟩,(R u37 Z1915 37),(R u120 (R Z2906 u104 104) 120),Z4068⟩,⟨⟨Z1140,(R (R Z7688 u30 30) u94 94),Z1140,Z1140⟩,(R u108 Z2256 108),(R Z3180 u30 30),Z4432⟩⟩,⟨⟨⟨Z352,Z5711,Z352,Z352⟩,(R u91 Z1425 91),(R u57 Z2490 57),Z3514⟩,⟨⟨(R u78 Z712 78),(R (R Z6784 u4 4) u68 68),(R u78 Z712 78),(R u78 Z712 78)⟩,Z1759,(R u120 Z2685 120),Z3757⟩,⟨⟨(R u27 Z941 27),Z6955,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1995 101),(R u57 Z2947 57),Z4216⟩,⟨(R Z1196 u85 85),Z2276,Z3221,Z4516⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4600,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1240 120),(R Z2353 u14 14),Z3291⟩,⟨⟨(R u78 Z492 78),(R (R Z6721 u4 4) u68 68),(R u78 Z492 78),(R u78 Z492 78)⟩,(R u27 Z1565 27),Z2577,Z3589⟩,⟨⟨Z773,(R (R Z6827 u4 4) u68 68),Z773,Z773⟩,Z1847,(R Z2777 u56 56),Z3823⟩,⟨⟨Z1019,Z7114,Z1019,Z1019⟩,(R u108 Z2144 108),Z3052,Z4304⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4684,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1364 27),Z2404,Z3327⟩,⟨⟨(R u91 Z557 91),(R (R Z6744 u4 4) u68 68),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1626,Z2600,Z3641⟩,⟨⟨Z813,(R (R Z6850 u4 4) u68 68),Z813,Z813⟩,(R u101 Z1901 101),Z2850,Z3868⟩,⟨⟨(R u21 Z1099 21),Z7428,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u108 Z2197 108),(R u121 Z3132 121),Z4380⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5400,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1397 27),(R u40 Z2444 40),Z3441⟩,⟨⟨(R u78 Z645 78),(R (R (R (R Z6768 u4 4) u30 30) u68 68) u94 94),(R u78 Z645 78),(R u78 Z645 78)⟩,(R Z1658 u94 94),Z2656,Z3716⟩,⟨⟨Z908,(R (R Z6879 u4 4) u68 68),Z908,Z908⟩,(R u101 Z1939 101),(R u120 (R Z2910 u104 104) 120),Z4084⟩,⟨⟨Z1148,Z7763,Z1148,Z1148⟩,(R u108 Z2261 108),Z3192,Z4448⟩⟩,⟨⟨⟨(R u8 Z361 8),Z5773,(R u8 Z361 8),(R u8 Z361 8)⟩,(R u91 Z1430 91),(R u121 Z2525 121),Z3524⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R Z6790 u4 4) u68 68),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,Z1763,(R u120 Z2691 120),Z3780⟩,⟨⟨(R u91 Z967 91),(R (R Z6982 u30 30) u94 94),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1999 101),(R u57 Z2951 57),Z4232⟩,⟨(R Z1200 u85 85),(R u37 Z2291 37),Z3257,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4620,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1307,(R u78 Z2368 78),(R u120 Z3295 120)⟩,⟨⟨Z501,(R (R Z6727 u4 4) u68 68),Z501,Z501⟩,(R u27 Z1572 27),Z2583,Z3614⟩,⟨⟨Z783,(R (R (R (R Z6834 u4 4) u30 30) u68 68) u94 94),Z783,Z783⟩,(R u37 Z1876 37),(R u120 Z2793 120),Z3833⟩,⟨⟨(R Z1036 u68 68),(R (R Z7126 u30 30) u94 94),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u108 Z2156 108),(R (R Z3076 u44 44) u59 59),Z4320⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4704,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u27 Z1374 27),Z2424,Z3341⟩,⟨⟨(R Z588 u44 44),(R (R Z6749 u4 4) u68 68),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1630 u30 30),(R Z2619 u59 59),Z3661⟩,⟨⟨Z822,(R (R Z6854 u4 4) u68 68),Z822,Z822⟩,(R u40 (R u37 Z1907 37) 40),(R u120 Z2889 120),Z3880⟩,⟨⟨Z1107,Z7502,Z1107,Z1107⟩,(R u108 Z2205 108),(R u121 Z3142 121),Z4396⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z5405,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u27 Z1401 27),(R u40 Z2455 40),Z3463⟩,⟨⟨(R u78 Z698 78),(R (R Z6775 u4 4) u68 68),(R u78 Z698 78),(R u78 Z698 78)⟩,(R u101 (R u65 Z1692 65) 101),Z2663,Z3741⟩,⟨⟨Z927,(R (R Z6883 u4 4) u68 68),Z927,Z927⟩,(R u40 (R u37 Z1959 37) 40),(R u121 Z2931 121),Z4100⟩,⟨(R u21 Z1164 21),(R u108 Z2266 108),(R Z3206 u94 94),Z4472⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z5780,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,(R u21 Z1467 21),Z2547,Z3563⟩,⟨⟨Z728,(R (R Z6796 u4 4) u68 68),Z728,Z728⟩,Z1787,(R u37 (R u21 Z2710 21) 37),Z3787⟩,⟨⟨(R u91 Z980 91),(R (R Z6990 u30 30) u94 94),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u57 Z2067 57),(R u57 Z2955 57),Z4252⟩,⟨Z1206,(R u101 Z2310 101),(R Z3262 u123 123),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4644,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1331 u25 25),Z2376,Z3303⟩,⟨⟨Z512,(R (R Z6731 u4 4) u68 68),Z512,Z512⟩,(R u91 Z1586 91),Z2588,Z3618⟩,⟨⟨(R u8 Z794 8),(R (R (R (R Z6838 u4 4) u30 30) u68 68) u94 94),(R u8 Z794 8),(R u8 Z794 8)⟩,(R u101 Z1890 101),Z2806,Z3858⟩,⟨⟨(R Z1040 u68 68),(R (R Z7244 u30 30) u94 94),(R Z1040 u68 68),(R Z1040 u68 68)⟩,Z2161,(R u108 Z3098 108),Z4336⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4732,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1381 91),Z2431,Z3380⟩,⟨⟨(R u108 Z598 108),(R (R Z6755 u4 4) u68 68),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1642,(R Z2642 u123 123),Z3670⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z6871 u4 4) u68 68),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 Z1911 37),(R u120 Z2896 120),Z3885⟩,⟨⟨(R Z1121 u30 30),(R (R Z7634 u30 30) u94 94),(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R u108 Z2252 108),(R u121 Z3150 121),Z4416⟩⟩,⟨⟨⟨(R Z347 u72 72),Z5529,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u91 Z1421 91),(R u108 Z2468 108),Z3508⟩,⟨⟨(R u78 Z704 78),(R (R Z6779 u4 4) u68 68),(R u78 Z704 78),(R u78 Z704 78)⟩,Z1712,(R u120 Z2678 120),Z3749⟩,⟨⟨Z933,(R (R Z6921 u30 30) u94 94),Z933,Z933⟩,(R u37 Z1969 37),(R u121 Z2940 121),Z4192⟩,⟨Z1184,(R u108 Z2272 108),(R Z3210 u94 94),Z4488⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5854,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1496 u89 89) u94 94),Z2557,Z3569⟩,⟨⟨Z754,(R (R Z6802 u4 4) u68 68),Z754,Z754⟩,Z1814,(R u101 Z2734 101),Z3810⟩,⟨⟨Z1002,(R (R Z7071 u30 30) u94 94),Z1002,Z1002⟩,(R u121 Z2100 121),(R u121 Z2975 121),Z4268⟩,⟨(R u8 Z1213 8),(R u101 Z2320 101),Z3268,Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4588,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1232,Z2341,Z3277⟩,⟨⟨Z475,(R (R Z6717 u4 4) u68 68),Z475,Z475⟩,(R u27 Z1559 27),Z2566,Z3577⟩,⟨⟨Z765,(R (R Z6820 u4 4) u68 68),Z765,Z765⟩,(R u40 Z1824 40),(R Z2774 u56 56),Z3817⟩,⟨⟨(R Z1013 u4 4),Z7092,(R Z1013 u4 4),(R Z1013 u4 4)⟩,Z2135,(R u121 Z2980 121),Z4288⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4668,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1357 u89 89),Z2392,(R u120 Z3310 120)⟩,⟨⟨(R u91 Z548 91),(R (R Z6739 u4 4) u68 68),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1597 91),Z2593,Z3635⟩,⟨⟨(R u78 Z806 78),(R (R Z6845 u4 4) u68 68),(R u78 Z806 78),(R u78 Z806 78)⟩,(R u101 Z1896 101),(R u120 Z2837 120),Z3863⟩,⟨⟨Z1095,Z7288,Z1095,Z1095⟩,(R (R Z2193 u44 44) u59 59),(R u57 Z3117 57),Z4364⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5377,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1394,(R u40 Z2437 40),Z3436⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R (R Z6762 u4 4) u68 68),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,(R Z1655 u94 94),Z2650,Z3694⟩,⟨⟨Z898,(R (R Z6876 u4 4) u68 68),Z898,Z898⟩,(R u101 Z1936 101),(R u120 Z2907 120),Z4072⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R (R Z7693 u30 30) u94 94),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,(R u108 Z2257 108),(R Z3181 u30 30),Z4436⟩⟩,⟨⟨⟨(R u8 Z355 8),Z5716,(R u8 Z355 8),(R u8 Z355 8)⟩,(R u91 Z1427 91),Z2511,Z3515⟩,⟨⟨(R u78 Z715 78),(R (R Z6787 u4 4) u68 68),(R u78 Z715 78),(R u78 Z715 78)⟩,Z1760,(R u120 Z2686 120),Z3763⟩,⟨⟨(R u27 Z945 27),Z6956,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1996 101),(R u57 Z2948 57),Z4220⟩,⟨(R Z1197 u85 85),(R u37 Z2278 37),(R Z3233 u59 59),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4604,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1242 120),(R Z2354 u14 14),(R u120 Z3292 120)⟩,⟨⟨Z495,(R (R Z6722 u4 4) u68 68),Z495,Z495⟩,(R u27 Z1566 27),Z2579,Z3591⟩,⟨⟨Z774,(R (R (R (R Z6829 u4 4) u30 30) u68 68) u94 94),Z774,Z774⟩,(R u108 Z1852 108),(R Z2779 u56 56),Z3824⟩,⟨⟨Z1028,Z7115,Z1028,Z1028⟩,(R u108 Z2145 108),(R (R Z3073 u44 44) u59 59),Z4308⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4688,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1365 27),Z2414,Z3331⟩,⟨⟨Z560,(R (R Z6745 u4 4) u68 68),Z560,Z560⟩,(R Z1627 u30 30),(R Z2615 u59 59),Z3642⟩,⟨⟨(R u78 Z815 78),(R (R Z6851 u4 4) u68 68),(R u78 Z815 78),(R u78 Z815 78)⟩,(R u101 Z1904 101),Z2858,Z3874⟩,⟨⟨(R u21 Z1101 21),Z7430,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u108 Z2198 108),(R u121 Z3136 121),Z4384⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5401,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u27 Z1398 27),(R u40 Z2449 40),Z3446⟩,⟨⟨(R u78 Z647 78),(R (R Z6770 u4 4) u68 68),(R u78 Z647 78),(R u78 Z647 78)⟩,(R u37 (R u1 Z1666 1) 37),Z2657,Z3718⟩,⟨⟨Z920,(R (R Z6880 u4 4) u68 68),Z920,Z920⟩,(R u101 Z1940 101),(R u120 (R Z2911 u104 104) 120),Z4088⟩,⟨⟨(R u21 Z1152 21),Z7764,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2262 108),Z3195,Z4460⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),Z5774,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,Z1446,(R u121 Z2529 121),Z3525⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z6791 u4 4) u68 68),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,Z1765,(R u120 Z2692 120),Z3783⟩,⟨⟨(R u91 Z970 91),(R (R Z6983 u30 30) u94 94),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z2000 101),(R u57 Z2952 57),Z4236⟩,⟨Z1201,Z2299,(R Z3258 u123 123),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4624,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1327,Z2369,(R u120 Z3298 120)⟩,⟨⟨(R u78 Z504 78),(R (R Z6728 u4 4) u68 68),(R u78 Z504 78),(R u78 Z504 78)⟩,(R u91 Z1580 91),Z2584,Z3615⟩,⟨⟨(R u8 Z785 8),(R (R (R (R Z6835 u4 4) u30 30) u68 68) u94 94),(R u8 Z785 8),(R u8 Z785 8)⟩,(R u37 Z1885 37),(R u120 Z2794 120),Z3835⟩,⟨⟨Z1037,Z7133,Z1037,Z1037⟩,(R u108 Z2157 108),(R (R Z3077 u44 44) u59 59),Z4324⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4708,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2427,Z3372⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z6750 u4 4) u68 68),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,Z1631,Z2626,Z3663⟩,⟨⟨(R Z828 u72 72),(R (R Z6855 u4 4) u68 68),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u40 (R u37 Z1908 37) 40),(R u120 Z2890 120),Z3881⟩,⟨⟨Z1108,Z7503,Z1108,Z1108⟩,(R Z2222 u123 123),(R u121 Z3143 121),Z4400⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5409,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u27 Z1402 27),(R u108 Z2462 108),Z3491⟩,⟨⟨(R u78 Z699 78),(R (R Z6776 u4 4) u68 68),(R u78 Z699 78),(R u78 Z699 78)⟩,(R u101 (R u65 Z1698 65) 101),Z2667,Z3742⟩,⟨⟨Z930,(R (R Z6890 u30 30) u94 94),Z930,Z930⟩,(R u40 (R u37 Z1960 37) 40),(R u121 Z2932 121),Z4112⟩,⟨Z1173,(R u108 Z2267 108),(R Z3207 u94 94),Z4476⟩⟩,⟨⟨⟨(R u40 (R u8 Z369 8) 40),Z5782,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,(R (R Z1470 u25 25) u30 30),Z2551,Z3564⟩,⟨⟨Z739,(R (R Z6797 u4 4) u68 68),Z739,Z739⟩,Z1788,(R u37 (R u21 Z2716 21) 37),Z3789⟩,⟨⟨Z985,Z6997,Z985,Z985⟩,(R u57 Z2070 57),(R u57 Z2956 57),Z4256⟩,⟨(R u8 Z1207 8),(R u101 Z2313 101),Z3264,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4648,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1347,Z2382,(R u120 Z3304 120)⟩,⟨⟨(R u27 Z518 27),(R (R Z6733 u4 4) u68 68),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1590 91),Z2589,Z3619⟩,⟨⟨(R u8 Z795 8),(R (R Z6839 u4 4) u68 68),(R u8 Z795 8),(R u8 Z795 8)⟩,(R u101 Z1891 101),Z2824,Z3859⟩,⟨⟨(R Z1041 u68 68),Z7278,(R Z1041 u68 68),(R Z1041 u68 68)⟩,Z2168,(R Z3100 u123 123),Z4340⟩⟩,⟨⟨⟨Z88,Z4988,Z88,Z88⟩,(R u91 Z1387 91),Z2432,Z3417⟩,⟨⟨(R u108 Z604 108),(R (R Z6758 u4 4) u68 68),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1649,(R Z2644 u123 123),Z3689⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z6872 u4 4) u68 68),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u37 Z1912 37),(R u120 Z2898 120),Z4056⟩,⟨⟨Z1133,(R (R Z7640 u30 30) u94 94),Z1133,Z1133⟩,(R u108 Z2253 108),Z3155,Z4420⟩⟩,⟨⟨⟨(R Z348 u72 72),Z5550,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u91 Z1422 91),(R u108 Z2474 108),Z3509⟩,⟨⟨(R u78 Z706 78),(R (R Z6781 u4 4) u68 68),(R u78 Z706 78),(R u78 Z706 78)⟩,Z1726,(R u120 Z2679 120),Z3750⟩,⟨⟨Z934,(R (R Z6935 u30 30) u94 94),Z934,Z934⟩,(R u37 Z1970 37),(R u121 Z2942 121),Z4196⟩,⟨Z1193,(R u108 Z2273 108),Z3211,Z4504⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z6713 u4 4) u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1498 u85 85) u89 89) u94 94),Z2558,Z3570⟩,⟨⟨Z755,(R (R Z6803 u4 4) u68 68),Z755,Z755⟩,Z1817,(R u101 Z2738 101),Z3811⟩,⟨⟨Z1004,Z7078,Z1004,Z1004⟩,(R u121 Z2106 121),(R u121 Z2976 121),Z4272⟩,⟨(R u8 Z1215 8),(R u101 Z2322 101),Z3270,Z4572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4592,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u120 Z1234 120),Z2350,Z3280⟩,⟨⟨(R Z480 u14 14),(R (R Z6719 u4 4) u68 68),(R Z480 u14 14),(R Z480 u14 14)⟩,(R u27 Z1560 27),Z2570,Z3578⟩,⟨⟨Z768,(R (R Z6823 u4 4) u68 68),Z768,Z768⟩,(R u40 Z1830 40),(R Z2775 u56 56),Z3818⟩,⟨⟨(R Z1014 u4 4),Z7108,(R Z1014 u4 4),(R Z1014 u4 4)⟩,Z2137,(R u121 Z2981 121),Z4292⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4672,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1358 u89 89) u94 94),Z2394,Z3313⟩,⟨⟨(R u91 Z550 91),(R (R Z6742 u4 4) u68 68),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1598 91),Z2594,Z3637⟩,⟨⟨(R u78 Z807 78),(R (R Z6846 u4 4) u68 68),(R u78 Z807 78),(R u78 Z807 78)⟩,(R u101 Z1898 101),(R u120 Z2839 120),Z3864⟩,⟨⟨(R u21 Z1096 21),Z7399,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R (R Z2194 u44 44) u59 59),(R u57 Z3118 57),Z4368⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5379,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1395 27),Z2438,Z3437⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R (R Z6763 u4 4) u68 68),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,(R Z1656 u94 94),Z2651,Z3708⟩,⟨⟨Z901,(R (R Z6877 u4 4) u68 68),Z901,Z901⟩,(R u101 Z1937 101),(R u120 (R Z2908 u104 104) 120),Z4076⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R (R Z7700 u30 30) u94 94),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,(R u108 Z2258 108),Z3186,Z4440⟩⟩,⟨⟨⟨(R u8 Z356 8),Z5760,(R u8 Z356 8),(R u8 Z356 8)⟩,(R u91 Z1428 91),(R u121 Z2516 121),Z3517⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R (R Z6788 u4 4) u68 68),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,Z1761,Z2688,Z3765⟩,⟨⟨(R u27 Z954 27),(R (R Z6971 u30 30) u94 94),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1997 101),(R u57 Z2949 57),Z4224⟩,⟨(R Z1198 u85 85),(R u37 Z2284 37),(R Z3234 u59 59),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4612,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1245 120),(R Z2355 u14 14),Z3293⟩,⟨⟨(R u78 Z497 78),(R (R Z6725 u4 4) u68 68),(R u78 Z497 78),(R u78 Z497 78)⟩,(R u27 Z1570 27),Z2580,Z3593⟩,⟨⟨Z775,(R (R (R (R Z6830 u4 4) u30 30) u68 68) u94 94),Z775,Z775⟩,(R u108 Z1858 108),(R u120 Z2790 120),Z3825⟩,⟨⟨Z1030,(R (R Z7118 u30 30) u94 94),Z1030,Z1030⟩,(R u108 Z2154 108),(R Z3074 u59 59),Z4312⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4692,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z1371 27),Z2415,Z3337⟩,⟨⟨(R Z586 u4 4),(R (R Z6746 u4 4) u68 68),(R Z586 u4 4),(R Z586 u4 4)⟩,(R Z1628 u30 30),(R Z2616 u59 59),Z3644⟩,⟨⟨(R u78 Z816 78),(R (R Z6852 u4 4) u68 68),(R u78 Z816 78),(R u78 Z816 78)⟩,Z1905,(R u120 Z2886 120),Z3875⟩,⟨⟨(R u21 Z1102 21),(R (R Z7435 u30 30) u94 94),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u108 Z2201 108),(R u121 Z3137 121),Z4388⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5402,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u27 Z1399 27),(R u40 Z2450 40),Z3447⟩,⟨⟨(R u78 Z648 78),(R (R Z6773 u4 4) u68 68),(R u78 Z648 78),(R u78 Z648 78)⟩,(R u37 (R u1 Z1672 1) 37),Z2661,Z3722⟩,⟨⟨Z922,(R (R Z6881 u4 4) u68 68),Z922,Z922⟩,(R u101 Z1941 101),(R u57 Z2916 57),Z4092⟩,⟨⟨Z1155,Z7835,Z1155,Z1155⟩,(R u108 Z2263 108),Z3196,Z4464⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),Z5776,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,Z1447,Z2541,Z3531⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R Z6792 u4 4) u68 68),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,Z1773,Z2697,Z3784⟩,⟨⟨(R u91 Z971 91),(R (R Z6987 u30 30) u94 94),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u40 (R u8 Z2029 8) 40),(R u57 Z2953 57),Z4244⟩,⟨Z1202,(R u101 Z2304 101),(R Z3259 u123 123),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4628,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1329 u25 25) u30 30),(R u78 Z2371 78),(R u120 Z3299 120)⟩,⟨⟨Z505,(R (R Z6729 u4 4) u68 68),Z505,Z505⟩,(R u91 Z1584 91),Z2586,Z3616⟩,⟨⟨(R u8 Z786 8),(R (R (R (R Z6836 u4 4) u30 30) u68 68) u94 94),(R u8 Z786 8),(R u8 Z786 8)⟩,(R u37 (R Z1888 u5 5) 37),Z2797,Z3841⟩,⟨⟨(R Z1038 u68 68),Z7134,(R Z1038 u68 68),(R Z1038 u68 68)⟩,(R u108 Z2158 108),(R u108 Z3095 108),Z4328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4724,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1379 91),Z2429,Z3373⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R (R (R Z6753 u4 4) u30 30) u68 68) u94 94),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,(R Z1632 u30 30),Z2630,Z3666⟩,⟨⟨Z830,(R (R Z6869 u4 4) u68 68),Z830,Z830⟩,(R u40 (R u37 Z1909 37) 40),(R u120 Z2892 120),Z3882⟩,⟨⟨Z1111,(R (R Z7519 u30 30) u94 94),Z1111,Z1111⟩,(R u108 Z2250 108),(R u121 Z3144 121),Z4404⟩⟩,⟨⟨⟨Z300,Z5467,Z300,Z300⟩,(R u27 Z1403 27),Z2465,Z3495⟩,⟨⟨(R u78 Z701 78),(R (R Z6777 u4 4) u68 68),(R u78 Z701 78),(R u78 Z701 78)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2668 u56 56),Z3743⟩,⟨⟨Z931,Z6895,Z931,Z931⟩,(R u40 (R u37 Z1961 37) 40),(R u121 Z2933 121),Z4116⟩,⟨Z1180,(R u108 Z2268 108),(R Z3208 u94 94),Z4480⟩⟩,⟨⟨⟨(R u40 (R u8 Z373 8) 40),Z5787,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,(R (R (R Z1494 u85 85) u89 89) u94 94),Z2553,Z3566⟩,⟨⟨Z749,(R (R Z6800 u4 4) u68 68),Z749,Z749⟩,Z1812,(R u101 Z2729 101),Z3792⟩,⟨⟨Z989,Z7031,Z989,Z989⟩,(R u57 Z2076 57),(R u121 Z2973 121),Z4260⟩,⟨(R u8 Z1209 8),(R u101 Z2316 101),Z3265,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4652,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1354 u89 89) u94 94),Z2385,(R u120 Z3305 120)⟩,⟨⟨(R u27 Z522 27),(R (R Z6734 u4 4) u68 68),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1591 91),Z2590,Z3620⟩,⟨⟨Z796,(R (R Z6842 u4 4) u68 68),Z796,Z796⟩,(R u101 Z1892 101),(R Z2827 u56 56),Z3860⟩,⟨⟨(R u21 Z1044 21),Z7279,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2170,Z3105,Z4344⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5020,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1388 91),Z2433,Z3432⟩,⟨⟨(R u108 Z610 108),(R (R Z6759 u4 4) u68 68),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1651,(R Z2646 u123 123),Z3690⟩,⟨⟨Z883,(R (R Z6873 u4 4) u68 68),Z883,Z883⟩,(R u37 Z1913 37),(R u120 Z2900 120),Z4060⟩,⟨⟨Z1134,Z7643,Z1134,Z1134⟩,(R u108 Z2254 108),Z3158,Z4424⟩⟩,⟨⟨⟨(R Z349 u72 72),Z5616,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u91 Z1423 91),(R u108 Z2480 108),Z3510⟩,⟨⟨(R u78 Z708 78),(R (R (R (R Z6782 u4 4) u30 30) u68 68) u94 94),(R u78 Z708 78),(R u78 Z708 78)⟩,Z1734,(R u120 Z2680 120),Z3752⟩,⟨⟨Z935,(R (R Z6948 u30 30) u94 94),Z935,Z935⟩,(R u37 Z1971 37),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4200⟩,⟨Z1194,(R u108 Z2274 108),Z3219,Z4508⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z6714 u4 4) u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1553,Z2560,Z3572⟩,⟨⟨Z758,(R (R Z6805 u4 4) u68 68),Z758,Z758⟩,Z1818,(R u101 Z2740 101),Z3813⟩,⟨⟨(R Z1010 u4 4),Z7083,(R Z1010 u4 4),(R Z1010 u4 4)⟩,Z2112,(R u121 Z2977 121),Z4276⟩,⟨(R u8 Z1218 8),Z2325,Z3271,Z4580⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19394 ok19394)
