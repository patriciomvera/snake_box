import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s40494 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 70927023841345) (lf 8191246158425383026700) (lf 155653)) (node (lf 103915728511141) (lf 98965375057948) (lf 8781496945983028166692) (lf 103915728511141)) (node (lf 8412670172896167502018) (lf 1080989262411497496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442787) (lf 891794094777851924) (lf 15772442787) (lf 15772442787))) (node (node (lf 5301985295) (lf 3277077) (lf 1152999578522697742) (lf 5301985295)) (node (lf 132504104607919) (lf 783720902490964012) (lf 17180917802) (lf 132504104607919)) (node (lf 15906513101) (lf 9298239969427482083368) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823917) (lf 114361222430762) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 837756402512576650) (lf 3178821) (lf 90169885884436) (lf 837756402512576650)) (node (lf 4362543145) (lf 1144013270727770164) (lf 8117504248913009967172) (lf 4362543145)) (node (lf 16443482325) (lf 7822284277342989189172) (lf 16443482325) (lf 16443482325)) (node (lf 958515) (lf 990906273405468723) (lf 958515) (lf 958515))) (node (node (lf 125905692598437) (lf 3424627) (lf 1153006175592464410) (lf 125905692598437)) (node (lf 864795044787683500) (lf 1008923977362178134) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 139103322218715) (lf 2023475) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114833147) (lf 8707529812508821061644) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597579) (lf 70926084087873) (lf 122055186694156) (lf 1597579)) (node (lf 1433647) (lf 131950724382748) (lf 129753378816036) (lf 1433647)) (node (lf 180325276262468) (lf 810743593928343580) (lf 180325276262468) (lf 180325276262468)) (node (lf 1099008066820260036) (lf 792718200235491354) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5570207763) (lf 3490079) (lf 103363622961166) (lf 5570207763)) (node (lf 1482931) (lf 1080971124496269356) (lf 8117459201921619902512) (lf 1482931)) (node (lf 5302181903) (lf 8855301941074556616748) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574767) (lf 1112497971423395888) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164998020038606868) (lf 3342667) (lf 8707655917696434176020) (lf 10478164998020038606868)) (node (lf 34638576050203) (lf 1135009370007896122) (lf 8191291226307494019142) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 9298239979323086733370) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 1153057308252569680) (lf 1859795) (lf 1859795))) (node (node (lf 11745419427) (lf 3416479) (lf 9445579727140221845530) (lf 11745419427)) (node (lf 8523341855) (lf 1080987065200279648) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 1112497969007476748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419804) (lf 6493992581253686394892) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1237127) (lf 141303956250849) (lf 7674512145478718750734) (lf 1237127)) (node (lf 131404458745999) (lf 878304192522305566) (lf 936852081955274794) (lf 131404458745999)) (node (lf 745539) (lf 1026937269984591900) (lf 745539) (lf 745539)) (node (lf 7315742763) (lf 1112518860668239898) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840616371454885892) (lf 3359023) (lf 8707754993589701623822) (lf 83418980840616371454885892)) (node (lf 134702859460773) (lf 1008901983371526190) (lf 129754184122416) (lf 134702859460773)) (node (lf 6510223439) (lf 9372062976718496792620) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762365821102) (lf 882808893070671932) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122606218076303) (lf 3293533) (lf 8191291198819703324692) (lf 122606218076303)) (node (lf 68723839311931) (lf 1080969473014235200) (lf 140750776959046) (lf 68723839311931)) (node (lf 1794139) (lf 9298239987019668127816) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 17181335680) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879653541) (lf 107213926793240) (lf 8781587012478017601562) (lf 11879653541)) (node (lf 11806492703664705601592) (lf 1135032459752079460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843297) (lf 806229005224329230) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 9395585036) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 122891) (lf 3326211) (lf 6493992582353198022670) (lf 122891)) (node (lf 7583703087) (lf 1144001176099864606) (lf 1071965570347876394) (lf 7583703087)) (node (lf 1794187) (lf 1144052852273938460) (lf 1794187) (lf 1794187)) (node (lf 62129722662957) (lf 11006271524) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429642887) (lf 3522871) (lf 140747018862606) (lf 14429642887)) (node (lf 1515687) (lf 878307492533633076) (lf 8191291220809935880252) (lf 1515687)) (node (lf 14698602707) (lf 8855446057362144362542) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107217) (lf 990899682174271556) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1017911383462019235) (lf 3178861) (lf 6936714446720102334490) (lf 1017911383462019235)) (node (lf 68723570745373) (lf 1117002671837872200) (lf 122060555403356) (lf 68723570745373)) (node (lf 14698569883) (lf 9372026976508780085344) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 8190993956846249820172) (lf 2023639) (lf 2023639))) (node (node (lf 24741897609229) (lf 126456924258328) (lf 936838887815594020) (lf 24741897609229)) (node (lf 9445602264933595545776) (lf 1144046259834699888) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305041) (lf 12013649934) (lf 15101305041) (lf 15101305041)) (node (lf 141304358985919) (lf 7674692288364302270476) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 286727) (lf 70927023743073) (lf 9445624755439914237964) (lf 286727)) (node (lf 130304812916909) (lf 107214866432028) (lf 108862657576996) (lf 130304812916909)) (node (lf 1026937276964839618) (lf 1144046255204073496) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 55531981545509) (lf 1112503467102568468) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 783713206178758790) (lf 3424537) (lf 7674638246268285353998) (lf 783713206178758790)) (node (lf 132504104607913) (lf 837764098019508268) (lf 7305757426680649449520) (lf 132504104607913)) (node (lf 13758931085) (lf 8855220876281263800364) (lf 13758931085) (lf 13758931085)) (node (lf 139104127590573) (lf 417834) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8043618172539877081226) (lf 3293509) (lf 882786895388819476) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 900827140340645946) (lf 8781587035567761784900) (lf 8120639529)) (node (lf 16443416725) (lf 8855337974269622157364) (lf 16443416725) (lf 16443416725)) (node (lf 2023669) (lf 999913478498795600) (lf 2023669) (lf 2023669))) (node (node (lf 1026915284316102818) (lf 3252619) (lf 8117360110635189665818) (lf 1026915284316102818)) (node (lf 1135011022429913260) (lf 1080981571400237142) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1008927827197329612) (lf 666609714087493644) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 17114816747) (lf 6493947545257412608012) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 873787397950750854) (lf 141304359002337) (lf 129751768203276) (lf 873787397950750854)) (node (lf 61026184060943) (lf 138547794247708) (lf 9445804912619148918820) (lf 61026184060943)) (node (lf 1646791) (lf 837768490630152220) (lf 1646791) (lf 1646791)) (node (lf 9003074083391570215076) (lf 882803943590625306) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161191059) (lf 3309861) (lf 7305793436785970806798) (lf 14161191059)) (node (lf 1482805) (lf 1135014320024813612) (lf 8117504237917893689392) (lf 1482805)) (node (lf 14027448519) (lf 8855446056262632734764) (lf 14027448519) (lf 14027448519)) (node (lf 69826438291503) (lf 990888681219186736) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10551816850382935736334) (lf 3260753) (lf 8191201126827155750932) (lf 10551816850382935736334)) (node (lf 105016045559963) (lf 900825487919087680) (lf 9445669823322025230406) (lf 105016045559963)) (node (lf 15101255881) (lf 9150593972437638709312) (lf 15101255881) (lf 15101255881)) (node (lf 2007157) (lf 16577691740) (lf 2007157) (lf 2007157))) (node (node (lf 15503515783) (lf 3383707) (lf 107762474844186) (lf 15503515783)) (node (lf 17114341567) (lf 1135030260728823904) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862871) (lf 9395658764) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768237) (lf 8117306059743079727116) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208351879) (lf 9482770506747171700960) (lf 9445399576558056931342) (lf 11208351879)) (node (lf 1071961176731410574) (lf 963857191004717086) (lf 1071960072789655594) (lf 1071961176731410574)) (node (lf 1695949) (lf 1026943867054456860) (lf 1695949) (lf 1695949)) (node (lf 8255266859) (lf 98417296883748) (lf 8255266859) (lf 8255266859))) (node (node (lf 116560313360530) (lf 3309873) (lf 8191291195521168441358) (lf 116560313360530)) (node (lf 9002857885867424759956) (lf 1035935128356700206) (lf 9445804919216218685488) (lf 9002857885867424759956)) (node (lf 101553901350691461298487368) (lf 9297969756748374245422) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 70926084202605) (lf 990895278289027123) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 15101075615) (lf 3277151) (lf 9445669795834234535956) (lf 15101075615)) (node (lf 33539064438813) (lf 1135012668542779456) (lf 120960238452816) (lf 33539064438813)) (node (lf 6241869851) (lf 8855464092651374805076) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 1153052358504087662) (lf 16980549845) (lf 16980549845))) (node (node (lf 32438747504683) (lf 107214463729688) (lf 8707854079378573721626) (lf 32438747504683)) (node (lf 12953575601) (lf 1080990367493259366) (lf 12953575601) (lf 12953575601)) (node (lf 70925010313297) (lf 1112485874513608718) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345000124) (lf 6936768482219049484300) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1171595) (lf 3547567) (lf 7674584203072756809742) (lf 1171595)) (node (lf 62126769446957) (lf 878300894658461736) (lf 1062963868517138474) (lf 62126769446957)) (node (lf 5436448837) (lf 9372026940224896368670) (lf 5436448837) (lf 5436448837)) (node (lf 110016824881924623630630956) (lf 1062947929356861476) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1261038683667218452) (lf 3506491) (lf 6936669407425293664276) (lf 1261038683667218452)) (node (lf 1466535) (lf 963877534721294388) (lf 8781641074365243818044) (lf 1466535)) (node (lf 1744981) (lf 9371972905825460846638) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 1062957276212330564) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 55528357437477) (lf 3309933) (lf 90170288537626) (lf 55528357437477)) (node (lf 95509714816837451367415836) (lf 1008922874092453972) (lf 129757136912476) (lf 95509714816837451367415836)) (node (lf 53332555816989) (lf 9372026978707803340900) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259515448) (lf 9445372553860781031436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 59926403964941) (lf 136352529055768) (lf 1071946878649974820) (lf 59926403964941)) (node (lf 1614019) (lf 1144050657881211000) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 806229005626982420) (lf 15101305041) (lf 15101305041)) (node (lf 140204578824415) (lf 8781496932788888633356) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 548899) (lf 70926889590881) (lf 8707800028486463782924) (lf 548899)) (node (lf 130303739076749) (lf 116561319460892) (lf 8707800041680603316260) (lf 130303739076749)) (node (lf 98531217785703672605851654) (lf 810742494416699420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382426180) (lf 1062947928283119636) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7600842271574514024582) (lf 3162395) (lf 8707655914397899292686) (lf 7600842271574514024582)) (node (lf 1080969475564880044) (lf 954870334929666092) (lf 8781496952580097933360) (lf 1080969475564880044)) (node (lf 8707854109071898083468) (lf 8855247897879028072492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 135805524607018) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 33537051025421) (lf 3227975) (lf 1062930883167993876) (lf 33537051025421)) (node (lf 16711622837) (lf 1008913531397734458) (lf 8781641078763290329156) (lf 16711622837)) (node (lf 52232641470535) (lf 9298167918430513791028) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007219) (lf 13959618640) (lf 2007219) (lf 2007219))) (node (node (lf 1368103) (lf 3449251) (lf 8781442897289941483546) (lf 1368103)) (node (lf 4362592303) (lf 1135024766928781398) (lf 4362592303) (lf 4362592303)) (node (lf 1135030266232471756) (lf 1112479277309526028) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16846119099) (lf 7674539165976971395084) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483200005) (lf 141304358969537) (lf 9445795892225754628108) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 139651063988252) (lf 936845484885409834) (lf 91277957943850287122169894)) (node (lf 1712329) (lf 1116991671687872540) (lf 1712329) (lf 1712329)) (node (lf 13208400242012121219110) (lf 936847139119169562) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7748434236364146507923) (lf 3457321) (lf 107761669537806) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 878300895061114926) (lf 8781587024572645507120) (lf 64324987297813)) (node (lf 14966972615) (lf 8486529189186280128556) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332299202606) (lf 999897535378866224) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671579279) (lf 3539285) (lf 7674728321559367811092) (lf 10671579279)) (node (lf 1126004373065261234) (lf 963875882702389312) (lf 8781641079862801956934) (lf 1126004373065261234)) (node (lf 16711950549) (lf 9150666030031676768320) (lf 16711950549) (lf 16711950549)) (node (lf 8121131061) (lf 14899634270) (lf 8121131061) (lf 8121131061))) (node (node (lf 1333091880732508196) (lf 3211649) (lf 8191246166121964421146) (lf 1333091880732508196)) (node (lf 12819226783) (lf 1035953267949748324) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 1062947927746248716) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180221) (lf 9445471633052583362572) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13490266247) (lf 9482770504547611443392) (lf 7305604285601620901902) (lf 13490266247)) (node (lf 26941189365801) (lf 1026907585788018718) (lf 990899676335603754) (lf 26941189365801)) (node (lf 1679499) (lf 1144037459110920220) (lf 1679499) (lf 1679499)) (node (lf 16040943843) (lf 882803944261713956) (lf 16040943843) (lf 16040943843))) (node (node (lf 1237015) (lf 3473717) (lf 9445669792535699652622) (lf 1237015)) (node (lf 466967) (lf 1116999921649516590) (lf 8707746011679214305340) (lf 466967)) (node (lf 1080987069898670284) (lf 9297996778346138517550) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 70926084202545) (lf 12616958003) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 15033958558) (lf 3391845) (lf 9445723839029763080212) (lf 15033958558)) (node (lf 35738221977629) (lf 954873085252239432) (lf 122059750096976) (lf 35738221977629)) (node (lf 8255135771) (lf 8855446079352376918102) (lf 8255135771) (lf 8255135771)) (node (lf 16443416757) (lf 6051171644292049518604) (lf 16443416757) (lf 16443416757))) (node (node (lf 90068884532266470469812234) (lf 107215269134360) (lf 9445732849527552720922) (lf 90068884532266470469812234)) (node (lf 12953559225) (lf 1144040762276560998) (lf 12953559225) (lf 12953559225)) (node (lf 141302345490653) (lf 1112496869630050318) (lf 141302345490653) (lf 141302345490653)) (node (lf 2089087) (lf 8117360102938608271372) (lf 2089087) (lf 2089087)))) (node (node (node (lf 81000834017453136196747268) (lf 3244301) (lf 846754799298101262) (lf 81000834017453136196747268)) (node (lf 7583703081) (lf 1008913530189774888) (lf 14764703786) (lf 7583703081)) (node (lf 6241755205) (lf 8855220874082240544808) (lf 6241755205) (lf 6241755205)) (node (lf 110016824881924623227781164) (lf 98418102239274) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1269787) (lf 3309885) (lf 84672327663636) (lf 1269787)) (node (lf 2023615) (lf 1026927929504596020) (lf 129754989428796) (lf 2023615)) (node (lf 51132995510293) (lf 9372026949020989390894) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419117745) (lf 1112503470458011718) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88255274414894044227608610) (lf 3260783) (lf 792718200034115610) (lf 88255274414894044227608610)) (node (lf 139101174472891) (lf 1080980468130512980) (lf 130856782774366) (lf 139101174472891)) (node (lf 53332555767837) (lf 9372081028500401651824) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114361) (lf 6493920523659648335884) (lf 16712114361) (lf 16712114361))) (node (node (lf 33538393350157) (lf 139651063988248) (lf 8117360116132747804708) (lf 33538393350157)) (node (lf 1613893) (lf 136347495137304) (lf 1613893) (lf 1613893)) (node (lf 2105569) (lf 98416223141908) (lf 2105569) (lf 2105569)) (node (lf 9445881521099734106302) (lf 8117450174931155845132) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1335431) (lf 70926889394241) (lf 120955675049996) (lf 1335431)) (node (lf 1062946280693858444) (lf 123158389325852) (lf 120957285662756) (lf 1062946280693858444)) (node (lf 8486466154191170060422) (lf 1026915279751708700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497681061) (lf 1112479278249050138) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5436219405) (lf 3293467) (lf 7305757407988951777294) (lf 5436219405)) (node (lf 434227) (lf 1026927928967725100) (lf 107763951239216) (lf 434227)) (node (lf 7449747535) (lf 8855274919476792344620) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007367613317292) (lf 846775148047990832) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 51129237020685) (lf 3195211) (lf 7674638249566820237332) (lf 51129237020685)) (node (lf 1116998273120764072) (lf 1080966174479351866) (lf 130855037943876) (lf 1116998273120764072)) (node (lf 14967038163) (lf 8855301948771138011194) (lf 14967038163) (lf 14967038163)) (node (lf 2023603) (lf 1071971067906097203) (lf 2023603) (lf 2023603))) (node (node (lf 11342766243) (lf 3187075) (lf 8191201130125690634266) (lf 11342766243)) (node (lf 4228341791) (lf 1026943873429831776) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001951) (lf 846775145632071692) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492573) (lf 8707556834106585333772) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1543626759) (lf 141304224751857) (lf 6493920524759159963662) (lf 1543626759)) (node (lf 105015240155279) (lf 878297595452440606) (lf 1062946276330831914) (lf 105015240155279)) (node (lf 647235) (lf 1080966172666970140) (lf 647235) (lf 647235)) (node (lf 1108016365720617126) (lf 1112511164086730778) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 46731190542357) (lf 3260715) (lf 7674737325460087685134) (lf 46731190542357)) (node (lf 103916265447589) (lf 878307492130979886) (lf 8707854091473201627184) (lf 103916265447589)) (node (lf 14966972559) (lf 9371972904725949218860) (lf 14966972559) (lf 14966972559)) (node (lf 140203773452463) (lf 16577331248) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14966579351) (lf 3539287) (lf 7674737328758622568468) (lf 14966579351)) (node (lf 1548349) (lf 1026926277485690944) (lf 8781650087062056714310) (lf 1548349)) (node (lf 136354475983060) (lf 9372062987713613070400) (lf 136354475983060) (lf 136354475983060)) (node (lf 7852564565) (lf 15972810803) (lf 7852564565) (lf 7852564565))) (node (node (lf 97318121824421) (lf 86870746972184) (lf 8117504225823265783834) (lf 97318121824421)) (node (lf 70922862567473) (lf 1080989262411497539) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371954918371161194654) (lf 1153019920293822476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224653501) (lf 891789696731267084) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13423149190) (lf 3227907) (lf 8707556835206096961550) (lf 13423149190)) (node (lf 3288719401) (lf 1116979578335592478) (lf 936857579513495594) (lf 3288719401)) (node (lf 1695883) (lf 1135039055815114780) (lf 1695883) (lf 1695883)) (node (lf 68726792478821) (lf 1112503468176310308) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671546515) (lf 3408183) (lf 9445723835731228196878) (lf 10671546515)) (node (lf 319511) (lf 1144021519413788718) (lf 8191246184813662093372) (lf 319511)) (node (lf 102157552558725185994768402) (lf 9298023799943902789678) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722499121) (lf 1071960072789655603) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2885984291) (lf 3408231) (lf 130851816718356) (lf 2885984291)) (node (lf 68723839311901) (lf 1026930679290298440) (lf 130855843250256) (lf 68723839311901)) (node (lf 14832853147) (lf 9298185957018279116896) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 7231763265011608305676) (lf 974935) (lf 974935))) (node (node (lf 33538393350187) (lf 123154631229464) (lf 9445804907121590779930) (lf 33538393350187)) (node (lf 12953526449) (lf 1135039060579942512) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 990890333842407438) (lf 1843423) (lf 1843423)) (node (lf 115457138711704186634747966) (lf 8781442889593360089100) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1171471) (lf 3162383) (lf 990869989521440782) (lf 1171471)) (node (lf 106114751783085) (lf 1080971124227833896) (lf 1062971565098647594) (lf 106114751783085)) (node (lf 6241755149) (lf 8265006128515753967656) (lf 6241755149) (lf 6241755149)) (node (lf 130307900350637) (lf 107764152565802) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 85232590831888008332066826) (lf 3440961) (lf 6493992585651732906004) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 1116991672963498036) (lf 7674737355146901635140) (lf 1515577)) (node (lf 14295916741) (lf 8486340042399976734772) (lf 14295916741) (lf 14295916741)) (node (lf 1153054011731607728) (lf 13289021510) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 95119098552483) (lf 3441009) (lf 936833390257455130) (lf 95119098552483)) (node (lf 106115557138605) (lf 1135023663659057236) (lf 140753327095916) (lf 106115557138605)) (node (lf 105180088500219139439820828) (lf 135801497608240) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8523849851) (lf 7674512144379207122956) (lf 8523849851) (lf 8523849851))) (node (node (lf 59927477723173) (lf 94567328481308) (lf 7231970443788607258660) (lf 59927477723173)) (node (lf 97926681079912863791333380) (lf 1035951066443415576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 1112485874916261908) (lf 7181492323) (lf 7181492323)) (node (lf 2105473) (lf 8781532961585907662860) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 286725) (lf 70927023808625) (lf 108861046964236) (lf 286725)) (node (lf 97318390243469) (lf 98960543219740) (lf 7674728330355460833316) (lf 97318390243469)) (node (lf 954875284611965122) (lf 1117019159478976536) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8634112179769926238370) (lf 891811142442729492) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81605370723245044522893318) (lf 3326229) (lf 6936768483318561112078) (lf 81605370723245044522893318)) (node (lf 106114751766697) (lf 878297596391964716) (lf 1071986461069115434) (lf 106114751766697)) (node (lf 14027432077) (lf 7084333445201925619756) (lf 14027432077) (lf 14027432077)) (node (lf 139104396091597) (lf 135803645329450) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 981871590588432522) (lf 3195205) (lf 8707601874500905631764) (lf 981871590588432522)) (node (lf 4362543129) (lf 1144021519816441908) (lf 8191291225207982391364) (lf 4362543129)) (node (lf 14832803989) (lf 8265006135112823734324) (lf 14832803989) (lf 14832803989)) (node (lf 1007699) (lf 990906279244038224) (lf 1007699) (lf 1007699))) (node (node (lf 125906229469349) (lf 3473779) (lf 7231916395095520575514) (lf 125906229469349)) (node (lf 9298023808194401697964) (lf 1026938372113596502) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139103322218709) (lf 135805658841139) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599019) (lf 8781316788803793485836) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335443) (lf 116061638510497148122693696) (lf 8707863078881247084556) (lf 1335443)) (node (lf 26941189349391) (lf 131954482479132) (lf 130852890460196) (lf 26941189349391)) (node (lf 13490512069) (lf 864786790262095900) (lf 13490512069) (lf 13490512069)) (node (lf 1099008066820260004) (lf 806241100657721370) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1812127763) (lf 3178789) (lf 8707709957593427836942) (lf 1812127763)) (node (lf 1532083) (lf 1116987274916986924) (lf 8191246178216592326704) (lf 1532083)) (node (lf 7449862223) (lf 9298023798844391161900) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 936845484885434416) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10478164998020038606860) (lf 3178833) (lf 8781442893991406600212) (lf 10478164998020038606860)) (node (lf 67623924883483) (lf 1135014320964337722) (lf 114362497499206) (lf 67623924883483)) (node (lf 15101255893) (lf 9372026955618059157562) (lf 15101255893) (lf 15101255893)) (node (lf 1859763) (lf 999920069864292403) (lf 1859763) (lf 1859763))) (node (node (lf 15503515811) (lf 3441021) (lf 7674728324857902694426) (lf 15503515811)) (node (lf 12953575611) (lf 1080987068958376032) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664121374) (lf 936847138179645452) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658419772) (lf 6936714439023520940044) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1368199) (lf 141303956250817) (lf 8117234003248553295886) (lf 1368199)) (node (lf 855780697969049742) (lf 864777999202385950) (lf 990895278289027114) (lf 855780697969049742)) (node (lf 876611) (lf 1080980466318344220) (lf 876611) (lf 876611)) (node (lf 7449960547) (lf 1071941381091909658) (lf 7449960547) (lf 7449960547))) (node (node (lf 83418980840616371656237060) (lf 3408175) (lf 8781541969884674048014) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 1008913530592428078) (lf 130853695766576) (lf 134702859460757)) (node (lf 6510223433) (lf 6862999539014284247086) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762097385646) (lf 1112496872717058108) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122608365592731) (lf 3342685) (lf 114359142055956) (lf 122608365592731)) (node (lf 33539064504365) (lf 1080971125838446656) (lf 8781713137456840015942) (lf 33539064504365)) (node (lf 6376104027) (lf 9372026963314640552008) (lf 6376104027) (lf 6376104027)) (node (lf 16712114389) (lf 17180917879) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416524453) (lf 95666840125464) (lf 9445669799132769419290) (lf 12416524453)) (node (lf 11806492703664705601584) (lf 1135032463510175844) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 53332690051153) (lf 1112479277443743758) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104127525053) (lf 1062926485121482764) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 221195) (lf 3416479) (lf 6936714440123032567822) (lf 221195)) (node (lf 35737416605737) (lf 1144021518340046878) (lf 990906273405468714) (lf 35737416605737)) (node (lf 1925259) (lf 8855211861385427648542) (lf 1925259) (lf 1925259)) (node (lf 68727060930605) (lf 12013830180) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963857191810515078) (lf 3359035) (lf 9445804900524521013262) (lf 963857191810515078)) (node (lf 1515671) (lf 900827139937992756) (lf 114361826410556) (lf 1515671)) (node (lf 14430134419) (lf 9150593962542034059310) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 999906881429028932) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351717) (lf 3195245) (lf 7231862351899992031258) (lf 1351717)) (node (lf 95507501207548606221221916) (lf 1135017070347386952) (lf 8707863122861712195676) (lf 95507501207548606221221916)) (node (lf 16846119067) (lf 9298276029010826690656) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 78074720927756) (lf 2039929) (lf 2039929))) (node (node (lf 59926403964965) (lf 131950724382744) (lf 999889283538305060) (lf 59926403964965)) (node (lf 1597507) (lf 1135043454868357240) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 16577052686) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887647) (lf 8117414146134136815628) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 548871) (lf 70927023743041) (lf 8117504218126684389388) (lf 548871)) (node (lf 130304007577741) (lf 105562444922908) (lf 8117504231320823922724) (lf 130304007577741)) (node (lf 1630279) (lf 774706000279355420) (lf 1630279) (lf 1630279)) (node (lf 64328745918533) (lf 990890334245060628) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 927828394254614662) (lf 3473689) (lf 8117360104038119899150) (lf 927828394254614662)) (node (lf 864788446912544936) (lf 878304193461829676) (lf 7674692308155511570480) (lf 864788446912544936)) (node (lf 15906611405) (lf 6862999537914772619308) (lf 15906611405) (lf 15906611405)) (node (lf 130307497500845) (lf 1466410) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15944730714125) (lf 3342661) (lf 936830091722571796) (lf 15944730714125)) (node (lf 8120639513) (lf 954865384912748602) (lf 9445669822222513602628) (lf 8120639513)) (node (lf 134705007206549) (lf 8412670159695316156468) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056437) (lf 1112511167710609488) (lf 2056437) (lf 2056437))) (node (node (lf 1026919682362613922) (lf 3375481) (lf 8191147086930162090010) (lf 1026919682362613922)) (node (lf 1135012671898681516) (lf 1117010364661170262) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1135030266232520916) (lf 806225706555179020) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114816731) (lf 6936669403027247153164) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1409392645) (lf 141304359002305) (lf 130851279847436) (lf 1409392645)) (node (lf 25841409253391) (lf 138546787147804) (lf 846773490995822634) (lf 25841409253391)) (node (lf 14027399365) (lf 864790088797028380) (lf 14027399365) (lf 14027399365)) (node (lf 1099008066820014244) (lf 1112496870435356698) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10403111059) (lf 3326245) (lf 7674728318260832927758) (lf 10403111059)) (node (lf 33538930286613) (lf 1144008872681259052) (lf 8191291214212866113584) (lf 33538930286613)) (node (lf 14966989007) (lf 9150593961442522431532) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332567834702) (lf 990890336124108848) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10551960982613777399830) (lf 3293521) (lf 103364025614356) (lf 10551960982613777399830)) (node (lf 138001528627387) (lf 900827140743299136) (lf 8191345269503022563398) (lf 138001528627387)) (node (lf 16711950551) (lf 9298167925027583557696) (lf 16711950551) (lf 16711950551)) (node (lf 8389599349) (lf 1062970470351863900) (lf 8389599349) (lf 8389599349))) (node (node (lf 8486285992611741450374) (lf 3408255) (lf 9445615755937240875034) (lf 8486285992611741450374)) (node (lf 12819325103) (lf 1135030264486920288) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862863) (lf 12013633548) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224768221) (lf 90169349013516) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13355835527) (lf 9482770506747171700928) (lf 6493947546356924235790) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 963877533244899358) (lf 1153024867290284074) (lf 8781505959783715618958)) (node (lf 1679555) (lf 1080987063388209180) (lf 1679555) (lf 1679555)) (node (lf 16040960235) (lf 792723697793630244) (lf 16040960235) (lf 16040960235))) (node (node (lf 116560313360530) (lf 3375413) (lf 114358739402766) (lf 116560313360530)) (node (lf 9002839869819446395028) (lf 1080959577409585198) (lf 7305793462074738245692) (lf 9002839869819446395028)) (node (lf 132506252353737) (lf 7084387489496965791790) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 990895284127760444) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1573022) (lf 3318163) (lf 8191345242015231868948) (lf 1573022)) (node (lf 68723570860077) (lf 1135014321366990912) (lf 8707854109065387671632) (lf 68723570860077)) (node (lf 8255168603) (lf 9298185950421209350228) (lf 8255168603) (lf 8255168603)) (node (lf 16980549813) (lf 1153057310265835630) (lf 16980549813) (lf 16980549813))) (node (node (lf 90067113590792198824411146) (lf 102263909990424) (lf 122056126218266) (lf 90067113590792198824411146)) (node (lf 141300197744817) (lf 1117019160754192486) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585337444088922204) (lf 846775145766289422) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445872513899808129212) (lf 7231916387398939181068) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1269899) (lf 3383707) (lf 8191093037137563779086) (lf 1269899)) (node (lf 7583703085) (lf 878307491728326696) (lf 1071971067906097194) (lf 7583703085)) (node (lf 6241787981) (lf 6641611585233067819048) (lf 6241787981) (lf 6241787981)) (node (lf 110016382146554406048989228) (lf 1112518861339328548) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1261038683667218452) (lf 3178813) (lf 7231817312605183361044) (lf 1261038683667218452)) (node (lf 1466519) (lf 1008905281906409524) (lf 9445723861019995635772) (lf 1466519)) (node (lf 51132995625029) (lf 9150620984139798331438) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347153) (lf 1112518863486812228) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 55528894308389) (lf 3342701) (lf 8707601877799440515098) (lf 55528894308389)) (node (lf 95509714830349899516968988) (lf 1008922877850550356) (lf 130856648556636) (lf 95509714830349899516968988)) (node (lf 51133398294557) (lf 9372026979807314968678) (lf 51133398294557) (lf 51133398294557)) (node (lf 1693419988264583224) (lf 5682263784414951669772) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 33538393350181) (lf 138547794247704) (lf 1153011673150603300) (lf 33538393350181)) (node (lf 1630403) (lf 1144052853146370172) (lf 1630403) (lf 1630403)) (node (lf 17248821469) (lf 806234503185203220) (lf 17248821469) (lf 17248821469)) (node (lf 140204578824383) (lf 9445579719443640451084) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889590849) (lf 8781587004781436207116) (lf 77978150488493595035746308)) (node (lf 130304812884109) (lf 117657073008668) (lf 8781587017975575740452) (lf 130304812884109)) (node (lf 127008023060679) (lf 837764092583575580) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604257418382426148) (lf 1112518860265586708) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 3288457229) (lf 3195163) (lf 8781442890692871716878) (lf 3288457229)) (node (lf 1080969475564880040) (lf 1008900883859898412) (lf 7305793455477668479024) (lf 1080969475564880040)) (node (lf 1695823) (lf 9297969755648862617644) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 130853897093162) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 51129237069837) (lf 3293511) (lf 1153002877057581076) (lf 51129237069837)) (node (lf 12953526441) (lf 1026922978950807610) (lf 122058944790596) (lf 12953526441)) (node (lf 12618104422856248672278) (lf 9150666023434607001652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 16577593424) (lf 2056439) (lf 2056439))) (node (node (lf 3154452519) (lf 3473785) (lf 7231970438291049119770) (lf 3154452519)) (node (lf 4362592287) (lf 1144031962425442390) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 98415686270988) (lf 1826911) (lf 1826911)) (node (lf 9372081034554964132026) (lf 8117261023746805940236) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4630683653) (lf 141304358904033) (lf 9445804899425009385484) (lf 4630683653)) (node (lf 91277957943850287122137102) (lf 774706006654812190) (lf 990888681219162154) (lf 91277957943850287122137102)) (node (lf 647245) (lf 1135006070465789980) (lf 647245) (lf 647245)) (node (lf 1108016365720846534) (lf 1112503467505221658) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1220629) (lf 3162411) (lf 8707745986390446866446) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 837765197531136046) (lf 9445669811227397324848) (lf 93091568025198314593337380)) (node (lf 16040714439) (lf 8855464070661142249516) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 1112511165563125808) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12819095707) (lf 3359063) (lf 8117450179329202356244) (lf 12819095707)) (node (lf 9224227824150620029082) (lf 963877535526600768) (lf 9445723866517553774662) (lf 9224227824150620029082)) (node (lf 16711852233) (lf 9298239982621621616704) (lf 16711852233) (lf 16711852233)) (node (lf 8389566565) (lf 16577708126) (lf 8389566565) (lf 8389566565))) (node (node (lf 1333096278779019300) (lf 3309953) (lf 108861986488346) (lf 1333096278779019300)) (node (lf 17114325167) (lf 1035953271707844708) (lf 17114325167) (lf 17114325167)) (node (lf 140202699514015) (lf 1112518859728715788) (lf 140202699514015) (lf 140202699514015)) (node (lf 139105067049149) (lf 792710503452721164) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1376390) (lf 9482761497348356702400) (lf 7674539167076483022862) (lf 1376390)) (node (lf 35737416622125) (lf 1035935127282958366) (lf 13153894442) (lf 35737416622125)) (node (lf 1695939) (lf 1080989262411497500) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 891811143516471332) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3506485) (lf 8191345238716696985614) (lf 2080579607)) (node (lf 417831) (lf 1135002772938129454) (lf 9445615774628938547260) (lf 417831)) (node (lf 1080987069898670280) (lf 8265006131814288850990) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 12617932860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15033958558) (lf 3457381) (lf 122055723565076) (lf 15033958558)) (node (lf 68723839311925) (lf 963880284506996808) (lf 8707863116264642429008) (lf 68723839311925)) (node (lf 14967087323) (lf 9298239994716249522262) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 639588115719241740) (lf 991351) (lf 991351))) (node (node (lf 90068884532267569981440010) (lf 109964249595928) (lf 129752707727386) (lf 90068884532267569981440010)) (node (lf 12953559217) (lf 1117024658312331376) (lf 12953559217) (lf 12953559217)) (node (lf 15101321437) (lf 1112497969141694478) (lf 15101321437) (lf 15101321437)) (node (lf 70927023824991) (lf 8191147079233580695564) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 11543879818) (lf 3260685) (lf 882783596853936142) (lf 11543879818)) (node (lf 7583834161) (lf 1026913083346157608) (lf 1062970465587003434) (lf 7583834161)) (node (lf 7315497029) (lf 9150368779262130241576) (lf 7315497029) (lf 7315497029)) (node (lf 132507057873125) (lf 135801497583658) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 32437673631771) (lf 3350935) (lf 8781343814799604269076) (lf 32437673631771)) (node (lf 1368215) (lf 1035935128759353396) (lf 130854501072956) (lf 1368215)) (node (lf 12544308438262509879316) (lf 9298276001523035996206) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011731837136) (lf 990900781685899334) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 88255274378863047984037892) (lf 3285391) (lf 846761396367867930) (lf 88255274378863047984037892)) (node (lf 103916399665325) (lf 1080980471888609364) (lf 140752387571806) (lf 103916399665325)) (node (lf 68725987057693) (lf 9372081032898448162936) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018041) (lf 6936642381429482881036) (lf 17249018041) (lf 17249018041))) (node (node (lf 59927477755949) (lf 86870746972188) (lf 8191147092427720228900) (lf 59927477755949)) (node (lf 55531042054213) (lf 1080958476085461016) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821457) (lf 135799618486292) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099733975230) (lf 8191237151226128269324) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597575) (lf 70926621089889) (lf 8707854071681992327180) (lf 1597575)) (node (lf 1062952877965025420) (lf 125353654517788) (lf 8707854084876131860516) (lf 1062952877965025420)) (node (lf 8486466157489704943750) (lf 1080958476085461020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134706081079493) (lf 84665818234906) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1204243) (lf 3326235) (lf 7674692289463813898254) (lf 1204243)) (node (lf 483379) (lf 1035935128222482476) (lf 8707746005082144538672) (lf 483379)) (node (lf 5436465167) (lf 9297996777246626889772) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 882803945067020336) (lf 1957999) (lf 1957999))) (node (node (lf 51131384569877) (lf 3244363) (lf 8117360107336654782484) (lf 51131384569877)) (node (lf 1531963) (lf 1080971125435793466) (lf 140750642741316) (lf 1531963)) (node (lf 14430134471) (lf 9298023806540972556346) (lf 14430134471) (lf 14430134471)) (node (lf 2056419) (lf 1071971072536854608) (lf 2056419) (lf 2056419))) (node (node (lf 11745435815) (lf 3219847) (lf 103364428267546) (lf 11745435815)) (node (lf 8523341883) (lf 1035951068926492768) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701855) (lf 882803942651101196) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492541) (lf 8781343810401557757964) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2617368583) (lf 141304224751809) (lf 6936642382528994508814) (lf 2617368583)) (node (lf 131404458762415) (lf 810734803673841694) (lf 1071953475719790634) (lf 131404458762415)) (node (lf 745551) (lf 1135009369000722460) (lf 745551) (lf 745551)) (node (lf 9076870067985174806694) (lf 10335182874) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801155093) (lf 3309867) (lf 8117459183229922230286) (lf 46732801155093)) (node (lf 103916265447573) (lf 954858787842981934) (lf 9445723854422925869104) (lf 103916265447573)) (node (lf 16040714383) (lf 9150666019036560490540) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017742) (lf 1062947930162167856) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12819095695) (lf 3178845) (lf 108861583835156) (lf 12819095695)) (node (lf 35738222026805) (lf 1026927930309902400) (lf 9445732873716808532038) (lf 35738222026805)) (node (lf 136353804878024) (lf 9372081002112122585152) (lf 136353804878024) (lf 136353804878024)) (node (lf 7852564533) (lf 15973376110) (lf 7852564533) (lf 7852564533))) (node (node (lf 11342766245) (lf 107212987154456) (lf 8191291202118238208026) (lf 11342766245)) (node (lf 70922862534705) (lf 1080989267981631588) (lf 70922862534705) (lf 70922862534705)) (node (lf 9371954918371161129118) (lf 1153057303689166860) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224522429) (lf 936825693676060684) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1638568) (lf 3260675) (lf 8781343811501069385742) (lf 1638568)) (node (lf 62125695688745) (lf 1116999920575774750) (lf 999907975236206634) (lf 62125695688745)) (node (lf 1794243) (lf 1144046255204073500) (lf 1794243) (lf 1794243)) (node (lf 59930565189677) (lf 990890335318802468) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 14429642899) (lf 3424567) (lf 122055320911886) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 837768496066019380) (lf 108864268189756) (lf 93696104730989123072213014)) (node (lf 14430150867) (lf 9371810776238875213870) (lf 14430150867) (lf 14430150867)) (node (lf 70926083956785) (lf 891820490371940420) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 2886000675) (lf 3424615) (lf 140747421515796) (lf 2886000675)) (node (lf 33538661785629) (lf 1035937878545055816) (lf 140751448047696) (lf 33538661785629)) (node (lf 14967070931) (lf 8855473106447699329120) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 7305550241306580729868) (lf 2040055) (lf 2040055))) (node (node (lf 26941055131661) (lf 123158389325848) (lf 792723697592254500) (lf 26941055131661)) (node (lf 141300197695665) (lf 1144046255204073483) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 1112510063769780238) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457138711704186634616894) (lf 9445525676248111906828) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 3154239495) (lf 3211535) (lf 9529802766) (lf 3154239495)) (node (lf 132503030849709) (lf 1116999921246863400) (lf 1071978764487606314) (lf 132503030849709)) (node (lf 7315496973) (lf 8855301938875533361192) (lf 7315496973) (lf 7315496973)) (node (lf 139104127639725) (lf 135802839924778) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 85232590957989897477251082) (lf 3506497) (lf 6936714443421567451156) (lf 85232590957989897477251082)) (node (lf 4362543157) (lf 1116999922052169780) (lf 108864805060676) (lf 4362543157)) (node (lf 14295916693) (lf 8855274923874838855732) (lf 14295916693) (lf 14295916693)) (node (lf 1153054011597390000) (lf 16577511494) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 99517145063587) (lf 3482023) (lf 10335109146) (lf 99517145063587)) (node (lf 139101174472885) (lf 1135023667417153620) (lf 140753461313646) (lf 139101174472885)) (node (lf 105181121531399715726917660) (lf 135802302988339) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389615723) (lf 8117234002149041668108) (lf 8389615723) (lf 8389615723))) (node (node (lf 59926403915789) (lf 107213926793244) (lf 8117414159328276348964) (lf 59926403915789)) (node (lf 97926681115941660810297348) (lf 1080987063388209176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504023779) (lf 846775146168942612) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 9445615748240659480588) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 548869) (lf 70927023808609) (lf 8707754992490189996044) (lf 548869)) (node (lf 130304007577765) (lf 107214463729692) (lf 8117450188125295378468) (lf 130304007577765)) (node (lf 1026932878649893058) (lf 1144040757645852696) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 936830091722645524) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 3375385) (lf 7231916388498450808846) (lf 96217938911367)) (node (lf 132503030833321) (lf 810742500255236140) (lf 1153051255569743914) (lf 132503030833321)) (node (lf 14832738501) (lf 7379481350381815316524) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091565) (lf 120952453488682) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 981886983952621706) (lf 3227973) (lf 792714901499232276) (lf 981886983952621706)) (node (lf 8120705081) (lf 864793392365174842) (lf 114362363281476) (lf 8120705081)) (node (lf 16443416773) (lf 8855301945472603127860) (lf 16443416773) (lf 16443416773)) (node (lf 679987) (lf 1112510068198965328) (lf 679987) (lf 679987))) (node (node (lf 125906229502117) (lf 3506547) (lf 7305703371390492999706) (lf 125906229502117)) (node (lf 1135012671898730676) (lf 1026938375871692886) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 139103322218701) (lf 806222408020246540) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599003) (lf 9445399575458545303564) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597587) (lf 141304359002361) (lf 8781650055176219508748) (lf 1597587)) (node (lf 61026184060971) (lf 136348770959388) (lf 140748495257636) (lf 61026184060971)) (node (lf 14027399367) (lf 1080959575597105180) (lf 14027399367) (lf 14027399367)) (node (lf 1062975421309026468) (lf 1112485875318915098) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10134659219) (lf 3195173) (lf 8781496933888400261134) (lf 10134659219)) (node (lf 1466531) (lf 1116999921515298860) (lf 108863462883376) (lf 1466531)) (node (lf 6375989263) (lf 8855337969871575646252) (lf 6375989263) (lf 6375989263)) (node (lf 61030076833839) (lf 936847140595564592) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302559) (lf 3211601) (lf 7231970434992514236436) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 1144016569262653498) (lf 8707800060372300988486) (lf 94905178124558541550665770)) (node (lf 14430150857) (lf 8855337980866691924032) (lf 14430150857) (lf 14430150857)) (node (lf 1728691) (lf 14764703795) (lf 1728691) (lf 1728691))) (node (node (lf 11745419399) (lf 3539325) (lf 8117450182627737239578) (lf 11745419399)) (node (lf 12953575599) (lf 1117015862219309152) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424395685918) (lf 1112503466565697548) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792889672658288700) (lf 7231862344203410636812) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1630343) (lf 141303956119745) (lf 81373390077966) (lf 1630343)) (node (lf 1071961176731410598) (lf 878307491057238046) (lf 12616957994) (lf 1071961176731410598)) (node (lf 876635) (lf 1117009263874179100) (lf 876635) (lf 876635)) (node (lf 8255299691) (lf 1153006175593095194) (lf 8255299691) (lf 8255299691))) (node (node (lf 12080816274) (lf 3440943) (lf 9445624756539425865742) (lf 12080816274)) (node (lf 6936804533563976614036) (lf 1026916381881040942) (lf 140749300564016) (lf 6936804533563976614036)) (node (lf 7583965257) (lf 7084360467899201519662) (lf 7583965257) (lf 7583965257)) (node (lf 9372022478413690945710) (lf 891816092325429308) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606218043535) (lf 3162463) (lf 8707800032884510294036) (lf 122606218043535)) (node (lf 33539064504349) (lf 1116998270033264704) (lf 9445795924111591833670) (lf 33539064504349)) (node (lf 6241869907) (lf 8412724220483030745172) (lf 6241869907) (lf 6241869907)) (node (lf 16712114357) (lf 17181892736) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416589993) (lf 107214061027352) (lf 8191345245313766752282) (lf 12416589993)) (node (lf 11806492703664705568816) (lf 1144039659006836836) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010329693) (lf 135799215833102) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131228) (lf 1071933684510441484) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 352267) (lf 3449251) (lf 7231862345302922264590) (lf 352267)) (node (lf 3288703017) (lf 878296496611885096) (lf 999913472794427434) (lf 3288703017)) (node (lf 8634058124478226382986) (lf 8855446048566051340318) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68726792429613) (lf 11006828580) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1261038683667218452) (lf 3391803) (lf 693635709294297108) (lf 1261038683667218452)) (node (lf 2023609) (lf 954862086377865268) (lf 120958896275516) (lf 2023609)) (node (lf 14698569875) (lf 9298167915131978907694) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363537) (lf 13154803780) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 55528894275619) (lf 3244397) (lf 7674584209669826576410) (lf 55528894275619)) (node (lf 95509714830349899919687724) (lf 1144024269602144328) (lf 8781650099156684619868) (lf 95509714830349899919687724)) (node (lf 9224371956933029675162) (lf 9372063005305799114848) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1693423836756623476) (lf 8707502790911056789516) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 33538124898317) (lf 131954482479128) (lf 11006197796) (lf 33538124898317)) (node (lf 565315) (lf 1135043458626453624) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 1062947927880466446) (lf 1843421) (lf 1843421)) (node (lf 141304358887615) (lf 103363488743436) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 286739) (lf 70927023611969) (lf 8191291194421656813580) (lf 286739)) (node (lf 103915460010125) (lf 107215269134364) (lf 8191291207615796346916) (lf 103915460010125)) (node (lf 56630687899719) (lf 1080950779503951900) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162274341) (lf 12013699092) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 927837190347636870) (lf 3490073) (lf 8191147080333092323342) (lf 927837190347636870)) (node (lf 8855301943827497320616) (lf 864785695783780396) (lf 103365904662576) (lf 8855301943827497320616)) (node (lf 14832738445) (lf 7084360466799689891884) (lf 14832738445) (lf 14832738445)) (node (lf 139104127393965) (lf 2023466) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 33537051025429) (lf 3162439) (lf 990873288056324116) (lf 33537051025429)) (node (lf 12953526453) (lf 954870335869190202) (lf 120959433146436) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 9298113875234985246772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 13959299123) (lf 2007267) (lf 2007267))) (node (node (lf 1026919682631049378) (lf 3408249) (lf 96767358402586) (lf 1026919682631049378)) (node (lf 1564735) (lf 1117010368419266646) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520908) (lf 1112470481216372748) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114816699) (lf 7231817308207136849932) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483134469) (lf 141304358969585) (lf 140746884644876) (lf 2483134469)) (node (lf 61026049810471) (lf 138551552344092) (lf 882802288551657514) (lf 61026049810471)) (node (lf 14027399365) (lf 1008905279020367900) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 891811142845382682) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3375401) (lf 8117450176030667472910) (lf 14161207443)) (node (lf 33538661720085) (lf 1144021519279570988) (lf 114361021104176) (lf 33538661720085)) (node (lf 16040730831) (lf 9298167914032467279916) (lf 16040730831) (lf 16040730831)) (node (lf 110620845065368920025317422) (lf 1112510066051481648) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551960982613777367054) (lf 3342675) (lf 8707709960891962720276) (lf 10551960982613777367054)) (node (lf 138001394393243) (lf 954868683447631936) (lf 120959567364166) (lf 138001394393243)) (node (lf 16711868617) (lf 9371954901322555981888) (lf 16711868617) (lf 16711868617)) (node (lf 8121131109) (lf 1071977664975962163) (lf 8121131109) (lf 8121131109))) (node (node (lf 1384489) (lf 3441023) (lf 7674737332057157451802) (lf 1384489)) (node (lf 12819325087) (lf 1144037459983581280) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862815) (lf 9396215820) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768189) (lf 8707601870102859120652) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13355901063) (lf 9482770506747171569856) (lf 6936669404126758780942) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1008893187278503966) (lf 891820483057057834) (lf 1071961176664227982)) (node (lf 1794253) (lf 1117015860944044060) (lf 1794253) (lf 1794253)) (node (lf 15906726115) (lf 806241101328810020) (lf 15906726115) (lf 15906726115))) (node (node (lf 116560313360530) (lf 3391797) (lf 8707800029585975410702) (lf 116560313360530)) (node (lf 9002857884217955877012) (lf 1080971124630487086) (lf 8117450201319434911804) (lf 9002857884217955877012)) (node (lf 1008921229322191048) (lf 8855274920576303972398) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946225) (lf 1112510066856788028) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1835166) (lf 3490145) (lf 120956211920916) (lf 1835166)) (node (lf 68723570860061) (lf 1144019867797536832) (lf 8781641085360360095824) (lf 68723570860061)) (node (lf 6376087579) (lf 9298239993616737894484) (lf 6376087579) (lf 6376087579)) (node (lf 16443547861) (lf 5460875833932270125068) (lf 16443547861) (lf 16443547861))) (node (node (lf 90068884478223274941366282) (lf 107214866432024) (lf 8707863086577828479002) (lf 90068884478223274941366282)) (node (lf 17248559295) (lf 1117019164512288870) (lf 17248559295) (lf 17248559295)) (node (lf 15101321437) (lf 1112492471583473678) (lf 15101321437) (lf 15101321437)) (node (lf 9335178535360133824700) (lf 7305703363693911605260) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1155085) (lf 3178765) (lf 90169483231246) (lf 1155085)) (node (lf 4362477609) (lf 900827139132686376) (lf 1153035862406725674) (lf 4362477609)) (node (lf 7315529805) (lf 7084333443002902364200) (lf 7315529805) (lf 7315529805)) (node (lf 110016824881924623630434348) (lf 1153057305299779620) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 153935386189846) (lf 3244349) (lf 7674539170375017906196) (lf 153935386189846)) (node (lf 1564839) (lf 1008913530995081268) (lf 122058407919676) (lf 1564839)) (node (lf 51132995624981) (lf 9298194936729743179822) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419347121) (lf 936857579513495603) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 55528894341157) (lf 3162479) (lf 8781388854094412939290) (lf 55528894341157)) (node (lf 106115557187765) (lf 1026937272601968724) (lf 140752253354076) (lf 106115557187765)) (node (lf 68725718605853) (lf 9298276037806919712880) (lf 68725718605853) (lf 68725718605853)) (node (lf 1693423836756623416) (lf 6051198665889813790732) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 26941055082509) (lf 138551552344088) (lf 7231916400593078714404) (lf 26941055082509)) (node (lf 1728707) (lf 1144052856904466556) (lf 1728707) (lf 1728707)) (node (lf 17248821457) (lf 1112479277846396948) (lf 17248821457) (lf 17248821457)) (node (lf 140203773386943) (lf 7305793435686459179020) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1138823) (lf 70926889525345) (lf 9445669791436188024844) (lf 1138823)) (node (lf 846773498580074636) (lf 117660831105052) (lf 9445669804630327558180) (lf 846773498580074636)) (node (lf 7896134315035445444742) (lf 864785690750451740) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134604253569890156580) (lf 1071938082557026324) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5435940877) (lf 3244315) (lf 9445525677347623534606) (lf 5435940877)) (node (lf 1080969475564863656) (lf 1008913530458210348) (lf 7674728336952530599984) (lf 1080969475564863656)) (node (lf 5436465223) (lf 9371756731943835041836) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368015970476) (lf 135805658841130) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 51131384569883) (lf 3539273) (lf 7231916391796985692180) (lf 51131384569883)) (node (lf 16711688377) (lf 1026927929907249210) (lf 8707863109667572662340) (lf 16711688377)) (node (lf 12618104419007622332438) (lf 9298239976024551850036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 1062963873282097232) (lf 2023651) (lf 2023651))) (node (node (lf 6912548903) (lf 3506553) (lf 7305757414586021543962) (lf 6912548903)) (node (lf 8523358271) (lf 1144031966183538774) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701915) (lf 806241099718197260) (lf 69825498701915) (lf 69825498701915)) (node (lf 2072701) (lf 8191048000041778364428) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 141304358904001) (lf 5682263785514463297550) (lf 4630814725)) (node (lf 97318524477583) (lf 878296495940796446) (lf 999895880608120874) (lf 97318524477583)) (node (lf 745549) (lf 1144013269854748700) (lf 745549) (lf 745549)) (node (lf 1108016365720846502) (lf 990876586591281178) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 29139004465171) (lf 3195179) (lf 8781532962685419290638) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 878304193596047406) (lf 8191345257408394657840) (lf 93091568025198314593337364)) (node (lf 13893165199) (lf 9150611975841031946284) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058031) (lf 11811577904) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14966579355) (lf 3424599) (lf 107762072190996) (lf 14966579355)) (node (lf 1126003273486450842) (lf 1008911878976176192) (lf 122059079008326) (lf 1126003273486450842)) (node (lf 16711950537) (lf 9372026958916594040896) (lf 16711950537) (lf 16711950537)) (node (lf 8389566549) (lf 15839158380) (lf 8389566549) (lf 8389566549))) (node (node (lf 1333096279248805926) (lf 125353654517827) (lf 8707755000186771390490) (lf 1333096279248805926)) (node (lf 17114325151) (lf 1080989262411497483) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161194702) (lf 1071955127001006092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719085) (lf 846753699786473484) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1638534) (lf 3162371) (lf 8117261024846317568014) (lf 1638534)) (node (lf 3288719405) (lf 1080950781316562974) (lf 1062957271447273514) (lf 3288719405)) (node (lf 1794255) (lf 1135032458745249820) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 936838887815667748) (lf 1941613) (lf 1941613))) (node (node (lf 5838675991) (lf 3522869) (lf 120955809267726) (lf 5838675991)) (node (lf 516135) (lf 1135014320159031342) (lf 7674737350748855124028) (lf 516135)) (node (lf 1080987069898653896) (lf 8412580084404233699374) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186193) (lf 16577429564) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1835200) (lf 3539301) (lf 8781650059574266019860) (lf 1835200)) (node (lf 35738221912093) (lf 1008916280780783688) (lf 8781650092559614853200) (lf 35738221912093)) (node (lf 14832853203) (lf 9372026971011221946454) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 6493893502061884063756) (lf 1040503) (lf 1040503))) (node (node (lf 1417261) (lf 116561319460888) (lf 140747824168986) (lf 1417261)) (node (lf 141300197728433) (lf 1117024662070427760) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101321425) (lf 936847138313863182) (lf 15101321425) (lf 15101321425)) (node (lf 70927023726687) (lf 96766418878476) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13691363466) (lf 3293453) (lf 891790796242894862) (lf 13691363466)) (node (lf 91882494649641645491191848) (lf 1026927928699289640) (lf 1071977664975962154) (lf 91882494649641645491191848)) (node (lf 5167947789) (lf 9297942731852075089960) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091627) (lf 103358119960618) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 50031738707987) (lf 3375425) (lf 9445426601454356086804) (lf 50031738707987)) (node (lf 2023591) (lf 1080962875944468532) (lf 140750105870396) (lf 2023591)) (node (lf 12544308434414017740820) (lf 7084387492795500675124) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153054011731837104) (lf 1112510067527876678) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88255274414894044026257412) (lf 3309935) (lf 882790193923702810) (lf 88255274414894044026257412)) (node (lf 139100906021045) (lf 1117009265149542484) (lf 9445795937305731367006) (lf 139100906021045)) (node (lf 68725718556701) (lf 135800021213210) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284664) (lf 7231790286609372577804) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 59926672416781) (lf 107212987154460) (lf 96768029491236) (lf 59926672416781)) (node (lf 97926681115943860034904130) (lf 1116991671687872536) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6913040483) (lf 792714901700608020) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 107761535320076) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1204363) (lf 70926621089857) (lf 8781641047976964751372) (lf 1204363)) (node (lf 1062952877763625100) (lf 125357412614172) (lf 8781641061171104284708) (lf 1062952877763625100)) (node (lf 1646665) (lf 1135001672419213340) (lf 1646665) (lf 1646665)) (node (lf 134706081079461) (lf 98416625795098) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1543675923) (lf 3490077) (lf 8117414147233648443406) (lf 1543675923)) (node (lf 417827) (lf 1080958477897957420) (lf 8781532981377116962864) (lf 417827)) (node (lf 6375989319) (lf 8265006130714777223212) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 1112496871911751728) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 51131384569869) (lf 3260747) (lf 8191147083631627206676) (lf 51131384569869)) (node (lf 33539064422427) (lf 1116994971498381370) (lf 8781713136357328388164) (lf 33539064422427)) (node (lf 14967038151) (lf 8855446063959214129210) (lf 14967038151) (lf 14967038151)) (node (lf 2056403) (lf 1112519963803762768) (lf 2056403) (lf 2056403))) (node (node (lf 11342766215) (lf 3375485) (lf 8707709964190497603610) (lf 11342766215)) (node (lf 4228243487) (lf 1035951072684589152) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418591) (lf 1112496869495832588) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889361469) (lf 9445426597056309575692) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4764852231) (lf 141304224686273) (lf 7231790287708884205582) (lf 4764852231)) (node (lf 131403519221903) (lf 878300893987373086) (lf 882808885621522474) (lf 131403519221903)) (node (lf 876623) (lf 1080969471201902620) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 12013748250) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3326251) (lf 8191246159524894654478) (lf 46732801187861)) (node (lf 101716973625493) (lf 954870335063883822) (lf 122057602613296) (lf 101716973625493)) (node (lf 8781650092566125265038) (lf 9298239971626505338924) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017710) (lf 1112518862144634928) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14966579343) (lf 3195229) (lf 8781541973183208931348) (lf 14966579343)) (node (lf 35738222026797) (lf 1035933476740448320) (lf 129755660517446) (lf 35738222026797)) (node (lf 136354475983048) (lf 8412724213885960978504) (lf 136354475983048) (lf 136354475983048)) (node (lf 7852433461) (lf 16577839214) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879653543) (lf 107213658325016) (lf 114359544709146) (lf 11879653543)) (node (lf 11806208975238779568176) (lf 1117018061242564708) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9371954918370892693662) (lf 806225706689396750) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527069) (lf 990868890009813004) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1138699) (lf 3293443) (lf 9445426598155821203470) (lf 1138699)) (node (lf 4362477615) (lf 1134993976845107230) (lf 13288128554) (lf 4362477615)) (node (lf 1925315) (lf 1135043453861691420) (lf 1925315) (lf 1925315)) (node (lf 68726792478765) (lf 999897534573559844) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671546503) (lf 3473719) (lf 129751902421006) (lf 10671546503)) (node (lf 1515699) (lf 878304193998700596) (lf 8707755018878469062716) (lf 1515699)) (node (lf 14698586323) (lf 8265096203806836424750) (lf 14698586323) (lf 14698586323)) (node (lf 13577380161132323012656) (lf 936856486645727300) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11208532131) (lf 3457383) (lf 738675004102967322) (lf 11208532131)) (node (lf 68723570810925) (lf 1080973874818842696) (lf 8781713142954398154832) (lf 68723570810925)) (node (lf 16846151899) (lf 9150666047623862812768) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 7674485122781442850828) (lf 2089207) (lf 2089207))) (node (node (lf 59926672416811) (lf 125353654517784) (lf 846766893926006820) (lf 59926672416811)) (node (lf 17248559289) (lf 1144046256076603504) (lf 17248559289) (lf 17248559289)) (node (lf 15101321425) (lf 1112511163281424398) (lf 15101321425) (lf 15101321425)) (node (lf 141304358985967) (lf 7231970430594467725324) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 3154370575) (lf 3293455) (lf 1062927584633110542) (lf 3154370575)) (node (lf 106114751783081) (lf 1135014319756378152) (lf 15838576682) (lf 106114751783081)) (node (lf 14027432133) (lf 9298167911833444024360) (lf 14027432133) (lf 14027432133)) (node (lf 139104396091621) (lf 108856349188138) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85232590957988797898440714) (lf 3522881) (lf 7231862348601457147924) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 1135006071473012788) (lf 8707755023276515573828) (lf 3825639449)) (node (lf 121510330785941) (lf 9297996781644673400884) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007733) (lf 1062958375723958342) (lf 1007733) (lf 1007733))) (node (node (lf 125905424130211) (lf 3359091) (lf 1062934181702877210) (lf 125905424130211)) (node (lf 139101174472877) (lf 1144030862913814612) (lf 139101174472877) (lf 139101174472877)) (node (lf 105181121517887267174711324) (lf 135803645329459) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8389615675) (lf 8191020978444014092300) (lf 8389615675) (lf 8389615675))) (node (node (lf 59927477723149) (lf 95666840125468) (lf 103365099356196) (lf 59927477723149)) (node (lf 97926681115943859833552900) (lf 1117015860944044056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369789603) (lf 882803943187972116) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841393) (lf 7674737324360576057356) (lf 70927023841393) (lf 70927023841393)))))) (node (node (node (node (node (lf 155655) (lf 70927023808577) (lf 8781541968785162420236) (lf 155655)) (node (lf 103915728511117) (lf 102263909990428) (lf 107763145932836) (lf 103915728511117)) (node (lf 1026937276696404162) (lf 1135039055815114776) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 59930162520133) (lf 936847138716516372) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 113811198828687) (lf 3408153) (lf 7305703364793423233038) (lf 113811198828687)) (node (lf 132504104607917) (lf 878300894926897196) (lf 1153052355081388074) (lf 132504104607917)) (node (lf 15906480325) (lf 8412499018511429255212) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590605) (lf 120958292295722) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 981886983751221386) (lf 3260741) (lf 846758097832984596) (lf 981886983751221386)) (node (lf 3825541145) (lf 878307492936286266) (lf 8707800059272789360708) (lf 3825541145)) (node (lf 14295802005) (lf 9298023803242437673012) (lf 14295802005) (lf 14295802005)) (node (lf 111830139851395718072385586) (lf 999913472794427443) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810742502202319010) (lf 3539315) (lf 7674638252865355120666) (lf 810742502202319010)) (node (lf 1135012671898730668) (lf 1035945575126450262) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9298167940976811344076) (lf 1112467182681440268) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980598971) (lf 6051225687487578062860) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597603) (lf 141304359002353) (lf 9445732841830971326476) (lf 1597603)) (node (lf 61026184060967) (lf 136352529055772) (lf 9445795905419894161444) (lf 61026184060967)) (node (lf 14027399367) (lf 1135002771930857500) (lf 14027399367) (lf 14027399367)) (node (lf 1099004218327990436) (lf 846775146571595802) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403094675) (lf 3227941) (lf 9445579720543152078862) (lf 10403094675)) (node (lf 1466515) (lf 1135001673426501676) (lf 8707755012281399296048) (lf 1466515)) (node (lf 7449731087) (lf 8412724198492798189612) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324271) (lf 1112503468981616688) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 52228882915343) (lf 3244369) (lf 8117414150532183326740) (lf 52228882915343)) (node (lf 94905178124558541550665754) (lf 1144021520219095098) (lf 8781587036667273412678) (lf 94905178124558541550665754)) (node (lf 16711868629) (lf 8855446067257749012544) (lf 16711868629) (lf 16711868629)) (node (lf 9224480056518695862450) (lf 14765416540) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15503581351) (lf 3359103) (lf 8191237158922709663770) (lf 15503581351)) (node (lf 12953575583) (lf 1117015865977405536) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862875) (lf 1112511163147206668) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852565098911132447113276) (lf 7674584201973245181964) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134610055) (lf 141303419248833) (lf 8781316789903305113614) (lf 10134610055)) (node (lf 1071953480082833550) (lf 954870333990141982) (lf 1062952873400696874) (lf 1071953480082833550)) (node (lf 99740291233317385855844362) (lf 1080981565829988380) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 7449960491) (lf 90163376373796) (lf 7449960491) (lf 7449960491))) (node (node (lf 14228299922) (lf 3178801) (lf 8117504219226196017166) (lf 14228299922)) (node (lf 9002857885867424759972) (lf 1026927929101942830) (lf 8781713125362212110384) (lf 9002857885867424759972)) (node (lf 7584096337) (lf 9150395804158429397038) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 1112497972228702268) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140077751713934) (lf 3211615) (lf 8781587009179482718228) (lf 8191210140077751713934)) (node (lf 68723570860085) (lf 1116999922857476160) (lf 8191345275000580702288) (lf 68723570860085)) (node (lf 8255152219) (lf 8855446078252865290324) (lf 8255152219) (lf 8255152219)) (node (lf 16980549861) (lf 1153051258992459884) (lf 16980549861) (lf 16980549861))) (node (node (lf 828759099802173604) (lf 98965375057944) (lf 120956614574106) (lf 828759099802173604)) (node (lf 12953575613) (lf 1144039662764933220) (lf 12953575613) (lf 12953575613)) (node (lf 70925010329681) (lf 806241099852414990) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513900345131196) (lf 1152998479011069964) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1155211) (lf 3514795) (lf 7305649321597894688782) (lf 1155211)) (node (lf 4362477613) (lf 878297596123529256) (lf 13959299114) (lf 4362477613)) (node (lf 1679437) (lf 9298239963929923944478) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630988) (lf 16577232932) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 153933305790484) (lf 3440955) (lf 6493947549655459119124) (lf 153933305790484)) (node (lf 1564851) (lf 954870335466537012) (lf 8707854098070271393852) (lf 1564851)) (node (lf 8043744303020015894674) (lf 9150611976940543574062) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363505) (lf 16577495108) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 29140078370853) (lf 3260781) (lf 8117306067439661121562) (lf 29140078370853)) (node (lf 95509714830349899919622172) (lf 963886881576763476) (lf 9445732885811436437596) (lf 95509714830349899919622172)) (node (lf 1810525) (lf 9298240002412830916708) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515448) (lf 8781289767206029213708) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 59927477723179) (lf 136348770959384) (lf 1062939679261016100) (lf 59927477723179)) (node (lf 581699) (lf 1144050654123114616) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 1112519959374577678) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358756543) (lf 8707709956493916209164) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 548883) (lf 70926889590897) (lf 114358605185036) (lf 548883)) (node (lf 130304812884133) (lf 116557561364508) (lf 114360215797796) (lf 130304812884133)) (node (lf 98530627489893313900199942) (lf 1134999473395925020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 64328208785445) (lf 16577101844) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 927837191354310794) (lf 3522841) (lf 96766553096206) (lf 927837191354310794)) (node (lf 1080961229026328744) (lf 878307491996762156) (lf 8707709976285125509168) (lf 1080961229026328744)) (node (lf 15906480269) (lf 8264952087519248678956) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368016167116) (lf 129754385449002) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 51129237069845) (lf 3211591) (lf 9932455956) (lf 51129237069845)) (node (lf 12416622761) (lf 1008908580441292858) (lf 8707854102468317904964) (lf 12416622761)) (node (lf 1761367) (lf 8855446060660679245876) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 13960110160) (lf 2007251) (lf 2007251))) (node (node (lf 1026919682631073957) (lf 3424633) (lf 8707655920994969059354) (lf 1026919682631073957)) (node (lf 4362592315) (lf 1135024763170685014) (lf 4362592315) (lf 4362592315)) (node (lf 1135028616763703500) (lf 806234502648332300) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 16846250171) (lf 7305604284502109274124) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 141304358969569) (lf 8781713105571002810380) (lf 4630618117)) (node (lf 61026049810447) (lf 139647305891868) (lf 891809487940616234) (lf 61026049810447)) (node (lf 1646789) (lf 1080962874132037660) (lf 1646789) (lf 1646789)) (node (lf 61029808365639) (lf 936833390257528858) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14161240211) (lf 3424553) (lf 8191237152325639897102) (lf 14161240211)) (node (lf 64325524299797) (lf 810743599766863918) (lf 8707800048277673082928) (lf 64325524299797)) (node (lf 14027448463) (lf 9371954890327439704108) (lf 14027448463) (lf 14027448463)) (node (lf 110621361578709332567638062) (lf 999895880608145456) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671579287) (lf 3391829) (lf 9445579723841686962196) (lf 10671579287)) (node (lf 855787295844221082) (lf 954870336271843392) (lf 8707854103567829532742) (lf 855787295844221082)) (node (lf 15101239497) (lf 8855464081656258527296) (lf 15101239497) (lf 15101239497)) (node (lf 8121131093) (lf 14898937907) (lf 8121131093) (lf 8121131093))) (node (node (lf 10920724719606218145828) (lf 3506559) (lf 8117459189826991996954) (lf 10920724719606218145828)) (node (lf 17114325179) (lf 1144037463741677664) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579599) (lf 16577036300) (lf 140202699579599) (lf 140202699579599)) (node (lf 139105067180253) (lf 8781388846397831544844) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 9482770506746634698944) (lf 7231817309306648477710) (lf 13356032135)) (node (lf 1450033) (lf 1008913529518686238) (lf 936856480001851434) (lf 1450033)) (node (lf 1925325) (lf 1135030259721961500) (lf 1925325) (lf 1925325)) (node (lf 16846266603) (lf 846775147242684452) (lf 16846266603) (lf 16846266603))) (node (node (lf 14228553877) (lf 3424565) (lf 8781587005880947834894) (lf 14228553877)) (node (lf 466983) (lf 1116988374428614702) (lf 107764756545596) (lf 466983)) (node (lf 1080978823360118984) (lf 9150422825756193669166) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084202577) (lf 999902477677985843) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 15033958558) (lf 3514795) (lf 8707854076080038838292) (lf 15033958558)) (node (lf 35738221977645) (lf 1144021520621748288) (lf 9445723872015111913552) (lf 35738221977645)) (node (lf 6107586587) (lf 9372026969911710318676) (lf 6107586587) (lf 6107586587)) (node (lf 16443547829) (lf 5682236762817187397644) (lf 16443547829) (lf 16443547829))) (node (node (lf 90068884532267570048622602) (lf 105562444922904) (lf 8781650062872800903194) (lf 90068884532267570048622602)) (node (lf 106115557171377) (lf 1135033563021803622) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212113) (lf 882803942785318926) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445872510601273245884) (lf 7674638245168773726220) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 3020136461) (lf 3195149) (lf 792711602964348942) (lf 3020136461)) (node (lf 62126769446953) (lf 954870334661230632) (lf 999920069864292394) (lf 62126769446953)) (node (lf 5436448781) (lf 8264925063722461151272) (lf 5436448781) (lf 5436448781)) (node (lf 110016824868412175078228012) (lf 96760446189610) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 153935386189844) (lf 3277117) (lf 8117261028144852451348) (lf 153935386189844)) (node (lf 1564823) (lf 1026919680415924276) (lf 8707863105269526151228) (lf 1564823)) (node (lf 64327672045637) (lf 9298239972726016966702) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507057660081) (lf 936857586157355078) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88253503491431971867082756) (lf 3211631) (lf 9445471640749164757018) (lf 88253503491431971867082756)) (node (lf 106115557187757) (lf 1035944475614822484) (lf 129757271130206) (lf 106115557187757)) (node (lf 68725987057749) (lf 9372063014101892137072) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018101) (lf 666609713483513868) (lf 17249018101) (lf 17249018101))) (node (node (lf 59926672416805) (lf 139647305891864) (lf 7674638258362913259556) (lf 59926672416805)) (node (lf 1859779) (lf 131948911755288) (lf 1859779) (lf 1859779)) (node (lf 1843409) (lf 81367283351572) (lf 1843409) (lf 1843409)) (node (lf 9445881521099734106334) (lf 7674728317161321299980) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204359) (lf 70926889525313) (lf 8191345237617185357836) (lf 1204359)) (node (lf 1062952877965025444) (lf 123154631229468) (lf 8191345250811324891172) (lf 1062952877965025444)) (node (lf 8486430125394151096454) (lf 963864884028997660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681093) (lf 806234503587856410) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 5436219407) (lf 3277083) (lf 7231970431693979353102) (lf 5436219407)) (node (lf 1466419) (lf 1026915282369413164) (lf 8191237171017337569328) (lf 1466419)) (node (lf 6376005711) (lf 7084387488397454164012) (lf 6376005711) (lf 6376005711)) (node (lf 9298226494919463764140) (lf 846773490995847216) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 33537050976269) (lf 3162443) (lf 7305703368091958116372) (lf 33537050976269)) (node (lf 16711622825) (lf 1035935129162006586) (lf 129755526299716) (lf 16711622825)) (node (lf 12618104422856248573974) (lf 9372026952319524274228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023635) (lf 1112518864292118608) (lf 2023635) (lf 2023635))) (node (node (lf 6912598055) (lf 3539321) (lf 8117414153830718210074) (lf 6912598055)) (node (lf 4228341807) (lf 1026943869671735392) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701911) (lf 1112485874379390988) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889607277) (lf 84671790792716) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 6051198666989325418510) (lf 1105927)) (node (lf 131403519221927) (lf 783713205909569566) (lf 11811553322) (lf 131403519221927)) (node (lf 876621) (lf 864793387331960860) (lf 876621) (lf 876621)) (node (lf 1108012517094375590) (lf 999897533902471194) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 29139004497941) (lf 3244331) (lf 9445615749340171108366) (lf 29139004497941)) (node (lf 93091568007182266614972436) (lf 864786795295408174) (lf 120958090969136) (lf 93091568007182266614972436)) (node (lf 16040845519) (lf 9298185928430976794668) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 12013928496) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546511) (lf 3490135) (lf 8707745989688981749780) (lf 10671546511)) (node (lf 1126004372998078618) (lf 1008913531800387648) (lf 8707863110767084290118) (lf 1126004372998078618)) (node (lf 123159665344712) (lf 9298276011418640646208) (lf 123159665344712) (lf 123159665344712)) (node (lf 8389566517) (lf 16577822828) (lf 8389566517) (lf 8389566517))) (node (node (lf 1333096279248805924) (lf 13086457880) (lf 8781541976481743814682) (lf 1333096279248805924)) (node (lf 1581121) (lf 1080989264223535204) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 1112519959240359948) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224653533) (lf 882782497342308364) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13423149190) (lf 3195139) (lf 84671925010446) (lf 13423149190)) (node (lf 35737416622121) (lf 1080971123556745246) (lf 1071964470836232234) (lf 35737416622121)) (node (lf 1925327) (lf 1117024657037197340) (lf 1925327) (lf 1925327)) (node (lf 68727060930667) (lf 936847139790258212) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5838725143) (lf 3359031) (lf 8781641049076476379150) (lf 5838725143)) (node (lf 516119) (lf 1144009972192886830) (lf 8117459208518689669180) (lf 516119)) (node (lf 5839167571) (lf 8855301942174068244526) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186161) (lf 1062952878165819452) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1335331) (lf 3359079) (lf 129752305074196) (lf 1335331)) (node (lf 68723839311917) (lf 1026930675532202056) (lf 129756331606096) (lf 68723839311917)) (node (lf 16846135515) (lf 8855464099248444571744) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 6936615359831718608908) (lf 974951) (lf 974951))) (node (node (lf 26941055131685) (lf 117660831105048) (lf 9445795899922336022554) (lf 26941055131685)) (node (lf 17248559293) (lf 1135039056821846128) (lf 17248559293) (lf 17248559293)) (node (lf 17248821471) (lf 1112503466699915278) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711704186634747998) (lf 8707655913298387664908) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 112161729912970) (lf 3326221) (lf 936826793187688462) (lf 112161729912970)) (node (lf 97318524526761) (lf 1035935127954047016) (lf 14898937898) (lf 97318524526761)) (node (lf 7315628109) (lf 7084360464600666636328) (lf 7315628109) (lf 7315628109)) (node (lf 139104127639781) (lf 103366105989162) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 85231410240267290920763402) (lf 3408193) (lf 738671705568083988) (lf 85231410240267290920763402)) (node (lf 9076653869361316282518) (lf 1080971125033140276) (lf 9445804925813288452156) (lf 9076653869361316282518)) (node (lf 14832804051) (lf 7822257255745224917044) (lf 14832804051) (lf 14832804051)) (node (lf 1085498367919390896) (lf 13288128563) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88255274414894044227608580) (lf 3342703) (lf 891797393312661530) (lf 88255274414894044227608580)) (node (lf 139100906021037) (lf 1117009268907638868) (lf 130857722298476) (lf 139100906021037)) (node (lf 105181121531399715726983244) (lf 16576307242) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056315) (lf 7305577262904345001996) (lf 2056315) (lf 2056315))) (node (node (lf 33538124849165) (lf 107213658325020) (lf 8707655926492527198244) (lf 33538124849165)) (node (lf 97926090784102505085681668) (lf 1035933474257109016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 806241100255068180) (lf 7181475939) (lf 7181475939)) (node (lf 9408965512754617893054) (lf 8707745985290935238668) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335435) (lf 70926620958785) (lf 9445723834631716569100) (lf 1335435)) (node (lf 8707709976289488437388) (lf 126456924258332) (lf 122056797306916) (lf 8707709976289488437388)) (node (lf 44535120453701) (lf 1144008871808172060) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 135800021139482) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812111379) (lf 3359007) (lf 8191201123528620867598) (lf 1812111379)) (node (lf 417811) (lf 1080958476085649452) (lf 7674737344151785357360) (lf 417811)) (node (lf 7449731143) (lf 8412580083304722071596) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 891809487940640816) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10478020865789331144716) (lf 3293515) (lf 96766955749396) (lf 10478020865789331144716)) (node (lf 67624059232299) (lf 1116999922454822970) (lf 8117504250012521594950) (lf 67624059232299)) (node (lf 14967038103) (lf 9150666026733141884986) (lf 14967038103) (lf 14967038103)) (node (lf 2056371) (lf 1153035862406725683) (lf 2056371) (lf 2056371))) (node (node (lf 15503532199) (lf 3391869) (lf 8781496940485470027802) (lf 15503532199)) (node (lf 8523341871) (lf 1080987063388209163) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664186958) (lf 891789696731340812) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68726792364093) (lf 738667307521572876) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1171591) (lf 141304224555201) (lf 7305577264003856629774) (lf 1171591)) (node (lf 131403384938639) (lf 837756401438113822) (lf 891816085010481194) (lf 131403384938639)) (node (lf 647179) (lf 1135012667535654940) (lf 647179) (lf 647179)) (node (lf 7449976939) (lf 16577151002) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980732527781374738436) (lf 3391789) (lf 108861181181966) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 963877534318641198) (lf 8781650074967428808752) (lf 103915996881045)) (node (lf 1712209) (lf 9372026947921477763116) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 1112519961656279088) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14966841503) (lf 3277149) (lf 8117504222524730900500) (lf 14966841503)) (node (lf 35738222026781) (lf 1035935129564659776) (lf 130855172161606) (lf 35738222026781)) (node (lf 136354475966664) (lf 9150666034429723279432) (lf 136354475966664) (lf 136354475966664)) (node (lf 16980582645) (lf 17180917811) (lf 16980582645) (lf 16980582645))) (node (node (lf 101716705222821) (lf 94567328481304) (lf 8707800036183045177370) (lf 101716705222821)) (node (lf 96718788228421268288241712) (lf 1117018065000661092) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9371950412022486253726) (lf 1112470481350590478) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527037) (lf 999876089398771724) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 106507) (lf 3318163) (lf 738668407033200654) (lf 106507)) (node (lf 62126769446959) (lf 1135014319085289502) (lf 1062958370958917674) (lf 62126769446959)) (node (lf 1925339) (lf 1144050653250650140) (lf 1925339) (lf 1925339)) (node (lf 68727060930661) (lf 1112511164757819428) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 3506487) (lf 130851414065166) (lf 14429708439)) (node (lf 1564857) (lf 864790093830291508) (lf 8781541995173441486908) (lf 1564857)) (node (lf 14295916691) (lf 9298113871936450363438) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363565) (lf 1112503470323793988) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 15235063971) (lf 3539303) (lf 6493992588950267789338) (lf 15235063971)) (node (lf 68723570810909) (lf 1117002668079775816) (lf 9445795929609149972560) (lf 68723570810909)) (node (lf 14967070875) (lf 9298240000213807661152) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 8117206980551277395980) (lf 2023655) (lf 2023655))) (node (node (lf 33538124898341) (lf 125357412614168) (lf 882795691481841700) (lf 33538124898341)) (node (lf 17248559281) (lf 1144046255204073539) (lf 17248559281) (lf 17248559281)) (node (lf 17248821471) (lf 9529876494) (lf 17248821471) (lf 17248821471)) (node (lf 141304358985951) (lf 7305757406889440149516) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 5301854223) (lf 3227925) (lf 1071934784022069262) (lf 5301854223)) (node (lf 132503030849705) (lf 1144021519011135528) (lf 15972810794) (lf 132503030849705)) (node (lf 14832771277) (lf 9371954888128416448552) (lf 14832771277) (lf 14832771277)) (node (lf 132507057823949) (lf 114354578415658) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 85232590957989897410068490) (lf 3547567) (lf 7674584206371291693076) (lf 85232590957989897410068490)) (node (lf 8120639541) (lf 1135014320561684532) (lf 9445624786226239815748) (lf 8120639541)) (node (lf 14832804037) (lf 9371783757939645825076) (lf 14832804037) (lf 14832804037)) (node (lf 958547) (lf 1112518863621029958) (lf 958547) (lf 958547))) (node (node (lf 99517413531813) (lf 3391859) (lf 1071941381091835930) (lf 99517413531813)) (node (lf 139100905971885) (lf 1144030866671910996) (lf 139100905971885) (lf 139100905971885)) (node (lf 105181121531399715324264476) (lf 135804584968243) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8523833403) (lf 81373255860236) (lf 8523833403) (lf 8523833403))) (node (node (lf 90673421238059478307602444) (lf 107214061027356) (lf 8707709969688055742500) (lf 90673421238059478307602444)) (node (lf 125908377215173) (lf 1144037459110920216) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 1112496870032703508) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 8117459182130410602508) (lf 70927023841377) (lf 70927023841377)))))))
set_option maxRecDepth 524288 in
private def p40494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36663a4946500d65004a0687c71b3243eea4590fb28df2bac4028b00a1f701aca00801f28de206c4028bdd164a0a2433e8685068a51dc0c690fb178951be0359401003e2c3c5d68345100651c26ccd40d0626118c22c845100ce1d743e883a90fe20f8413e86e305061afc34985fb0e4e51bca5d881b161e285c549834500de3662a5dcacb13c62c645108a9d039202dc1a29106a8df2bac40d946ea8cb51f43c087c928c65194a5ccaeb103e2b7aa32d47d0f021f1c0359401003e51945878a17166a0cec40e9471974219f4342818d172e43ec549546580d6500400f881b103e51945a08a0b03aa51c433e8b39296f063487dc16d21f552763a9872f27261daca4e8932a94352840c454b58e960b2aa49c0d7272551f6a3e9492a96704748954f9382363e4aa58ca17102228a246ac3af293121a643488d4a95f0a6415a54ad8eba1e043f754ab96fa201c59654a9934224baa53d47f01d528ee05b8a3aa94b0a841bd830d0e960b22a51c0b91415528633e87caa93f281c05c8b0a91af0b6c3b588d7293b26a44c5549b8e521cb439887c90f8a0dec33e8aee97af218c472832496932d24409880f16812d265eb881d169150cea1980e8a8f30c243a99478916325ec458488b832a222aa4cc06b292f0a8c3c68336949303540698a48a92b1a143e54b8f85460dbc1974a5d81aa034c5c7942314b9524e5a6881f1759524647c8beb9322263a5d4cbeb175a1fec5d44beb902220145f5548f80d20a04a3d548da91a2e844088bd6a91b203c40d8ba8a917285c4028a2ea9131d1c3e454879742200c5d65173949a2b040799172a90b01f41195483a846054aa40c0ed28ff219c4ca42cd85420b32a3ec805100e2cd2a3dc6b7048d514e03591618546514a87dc06b00ce43ec8b0810b1f4551e60da876b116225ec4c9547780ce2f74a3a8aaaa8e70a8418682c8a8cb51cca3254758d0a086aa39c81b100a207c5a68a8d16821e0434287c6a8e30d6c1a18a06a8df2bd458086e30eba0ea43f8546d95d6204457e546b8ed60acca34d43f1319519ea328ba910262cd2a32c811103e2d22a31c01d28c3140c0665423876a508aa12ca2515f201aca30835f068a5092a30ca2515f201ac033801d13ce031405b8f73224f43a40899126a8bf1d2c3e4493992720ef4a2ec86911f9516e2f28588a8b3107402b5457877a50cc076545593222222a29c3a3065d508e035806901be508aa28c2db11ae21aca27c88501d925764bd895ca89b1d6c3a0944105c21dd2a25c75b0e8a0c443ba5449817603aaa23c9a1110d25f6435897d0e0d5116a048884a88750fc44354418bf618da9fcc2db27f20ef2a1fc9a1119950f617182df00d601a42ec8146a8771e343f9543990d6235c16d48af932222ba4abc9a912ad50de4668863110e03a29d6c2db275a2212a1ac0e9077a50ce444899111f150c639f877494c301ac5178a6115ae2aac592942f81e60d248b9c1c922e550b638f82f691170c1c0da80ed116225ec445542b8a3204e407154298f021f1410487c8a84f2d144108ba4a27b038c17b488d881a44f2433c867111950965f194011639508e2d88146a8432e942308459168a4f7c40c875d17c61e043f787f1076a16daa0fc2a30eba1e34393541d85420b1a165c2a10595506e4ec89eb1032273aa09c06728265066a0c923903f63ecaa0cc1e103c63f5aa0bc1fd245550563be832585360c92a09c067282347dc7d0940f83d2476aa06c01500a5502e23d81e90c8219b2a04c9a9126509263c087f0848f091c1768248a80f17940aa5405920e22064b98880a807156408147cf826604bc08382a306621c4c17b42c585420b123e5c7cf0e161f2aa00c2a30f0e0cd263bc30505fe31da9ffc2a3065d4ff63a487cca7f70e441e282db27f34eb447a462b8ebe068c2ff86348c4b1894386862aa7ef34b46b0881d1ac94fd66988d6d100235ba9f9c0a702054fc63a68620a7df20dc1d487f2a7db019c03a53eb8a3a10529f4c0670422123c03b53e792ca24164c48904a7cb0bb41f045178eb2145a9f1c48d00e908ce11982db118a264446d441787d6105a9f0c067091201da9efcbe7174a20345a253dd840601da9edc2a701b24e3a9ecc19f0c714f5e034808ca73b019c9ce53d580ca07329e9c99911654f461f2890107ee4f3e274858ea79b15ec9e5c873279325cc49f53c787ca18341fc53c587ca11cc306803507f1217e42f88baa787192c23253c18dde13429dfc03507ca0fe40ba93bd921222a64a588a8a777156c39348b5933622d29d0d3a111694ee631186e10c694ede323822503994ed64d0897e921b266448653b38d9a19aa9d8c6410cd54ebe16d88cb275b26a446b53ab8382015a9d4c8b3133221b29d3c4810dc212b42675391876a1e049c84879933221e29d2c99911214e8e44993a1933621ea9cfc969129621d29cec48300ed4e6e43888a79312229a9ccc4af0119135622784570999134e269844909a94e5e2b787350f4925364a7894ca72b0e3c14d81c9067a0c929c9c4d70a254e463ae85ad10521fca9c7c75f033e0bda9c6c3af0f1a0cca9c5c4bb01214e260be8028a70f1224202538587260f1235cc75d0d724e0e0d3863aa703067c31a46138bea184a9bfc2fb053205b41a782b2a6fb17d4318417982f200a23b2c7530ec92fd617d830317e9) (ReplayFast.packedGroup 6 0x1c0e9c88a430f021d7438182df0bb21fca381c8d5160a1e043ae846308a201ac0108703165217643f98bad05ce0bb4a38840528fa2ce42c18a0b165a03cc1f991a88e0717642978021003a118429484e70f021d7423184510fe6520c5d6425f882650342308021003a2074381875d0f0223549208b1d071e2d7c297852916ea279c5c584e7060603543ac84d70bb21fcc5d682ed07662b3ca45825f0e1a1d2c31b8af908160cec49c8514a9171d743c0846308a21fcc5d682df29070b9c17687270bf61794a3ec7810f9251f43e24b5f8eba49043c0846308a22f9c0cf85e50bb21fcc16f82e7076a29645af87c90f8a51c4a3ec693041e50a40e3547188b2008400a85fb28821c9c28d841496bf2d7c228806b00d200843a4874716ea100c5de83f3235242c4093931297cf17645d6c7810eba118c22c8bac966b02dc49ad437295d1c0e405881d281a509c5f34413a81a1c0c20994271669104e381940d0626104c3a39199126a2f4ca388fe0926b503418984130e8e466438194711fc224d2a38c46308b201a401080150eba1e041d487f30492508c35f819f288210a49f55423833609f4121441388261c0ca06837d06f6007c0c6831328460f4c0e354318eb650c2a11c46308b20bb417a819b033e1afc1248fe128622a165e9893597ce20245d24703882624d41bd837d06e2503414483130e060ce4033801f28461f0c3d8867d293606340e3819b1b3251c414d947d2906522c5578a8500de09547ea548ba9162b1454b89dd039202dc12a9104a91701a40b689bf150202dc88790450446447aa41ca0113f205b450d547da8d6007c0c68aaf150a09548fa5471803e06345448a0715b6272c58980b702da4402a11c935281a0a2437d942188b211449efc431099924d6a06942727be24d487dc3b502a124d6a06942727be1e043ae87030826118c230845908a2008400f801d0fe21fcc35994210b6e04e487d82a1061e24d417b84e709f606eca5a50fba84e4f7c46a90fb05360ce403383810d0a0a1410c8163030251c4396873115dd5086a06942729064f7a49ac7810eba0a843a58935272b1c9c33e86029797070431249358f021d74150874b0e4e1f14301858909fe060c31248c5832e0a6c3a98adf156e273c52182ff00fa0e5c0698232918313dc3934703a81a509c034947d27be2934567878108260ce4a45837f06ea2a8c87d815103922d14129839127be1d74a1183b528422e2c3f9869b0d661d642c98bcb032e08c446088c3118a21ac431886511ea239449a83bd272a0b443818512a9175034a13947d168a01a49ef8a4d159e0e44209833900ce2be414c82fb02a20ed4a4c83810d0a0a1410c816303022ef439d82b3119a218c47b825d0779521e3a3867d0f8951f6a06942708260a241be837b15462be4512801d13ce031405b806900ce0f1c0378f4d1ede3dc41118acf28ef066c1215471a97251ae3a982ff28d550be00a8054949b0ecc35b819b0499104e209944b281a104c150830f0e960b242308451149a1e04a3187c8a1f72c74582881f161d2936a388413281a0a84187874b058e05fc035940127be0a241f083a7074a2932530c71d0f91293622c84610b7601ac530947721f6522c4028a93149a50bc5605477963a201458750fb80d62a8c5d28a59144a0d2487d5471a81a104c150830f0e960b1c0c1817f0592118c23084510d261f2ca31c5030b11104ea068413284f1d6c920c31728612eb63f994ad17430ecc35f441380d65004a06845908a2518c59a83131742104c5d28b1d15f220245f383a907c20a0c13e8aa3159e13441a181c9098e4902209cba1281a518c59a8313175a007c7f0947d07520f84141818d08252e86a069463166a0c4c5d6801f17a63f841d483e10506104ca43818c966b2cd45d08bd3103e2d0259ad42728e2206c59a4413a8c62eb40359401281a118c22c9477290e51f45d2942710120c4c5f3875d0f02104aa3ed40d08c611647f0947110361d743c0947d1669521ea06846308b22e845e9881f1fc22d043ae878128fb0c4c209c3a90fe20f8413e86bf0a7e14e40cf8413288151dea3e94771036207ca438b4106260f841d48fe0a8ef11442318693163a2be45de8aa328ee2f4aa43d47d28e2206c57a8b19176e2d0454e816d04fa0d0c8ee81c9159551f622884630d262c3c5758ba1172e2a4ca3bc16d068619848ff5471903a207c5d05463a81a2eb4a31946528e151d60339474a8e3520c29c546586260ea414483e0a8c72eb4a06801f27be0c4c14483e105da14fc0e384310df619f4342818ca7bf51f49ef517387c20bb40e34fe1a90e206c4028bdc975b1d240359401281a007c5d691730f021f243e3946328ca2c7457c8a25068a3f8433e8685177a52dc5514fe1974a1164228806717a6509c18983a907c20a0c2688aa3098e01bc7f054658eba51928b9d40d22e64f7ca37c75b28cb0c5c3ba5173a81a0c4c8b991998eb61dd28b9c31308c211640358ba5163a2be45128be7068a20245e9828907c20e9c52c85bb21f7166c07991989b3300740624bad803a03143a49465281a2eb43e487cb0f0243ea5d6d40d0e925194189806b2802019c27b8d990f021ebca45946f28e22c3c5d6834510062e8414483e104360e9c1d29173152551c61898067103620145ee828907c2086c1d383a514c1)) (q (ReplayFast.packedGroup 6 0x2c841a48a2893f31144033845900d23f24841922b012a4a2c2f984d10dd61b9410d928f048e4a440f48a4893e70f5ca29846108a2019c22c89f3029227e42c682150436297452a89f9002a0074029817f018a2c040868a07068e28024f9c3d728a6118c2288067002a27e410a821b13e6211c347818100a527ce1eb945308c21144033858d14ba27cc08881151fa127ce4f98a07063a282a4fcca81140e0d2c4fc4a81869a0d8454449fd93e601f44fe4a5d88a201ac033845900d2412c7c49189012a1e7c8c3918f14ab1bac2684a49845e2a02505c46108a2019c22c806920de3ecc0938095246a48c450585ba947f090c0d386ba945f28cc0e48a3e9427266c4b14a0b906a13424f7c74328dd279e00a89cf8626014a193c29b01e60c9a4e5c29b064d270e47a89a79352269a4dfc54d024e03e24d2cac103922a4a481c09f01f123164cd890284bf097c034909500ce23147ed498f81f223f69d2886c919f21dc479890a918b17bc04a92b28eeb25144cc8922845708aca06441380d251ea12fc06700d223f2115c3b711aa019c0348a4d0456097c3ba89a528ce104c4c78ad28eeb097c0348a4d11aa1d7418b944b0eea1d0c4e189bf118a0bec46749bf88a211842c38afd15d62b944df8aae93871144230858716422acc5858b0f137f09742b7881925752696033806917c62e945678819131f097447ed0951fb60254a1092b2919f097c46a8069149a08ac3ae831728961dd4394870b0e861d0447e8ad316f22bf412e83bd11f2264446794af017627aa47ec29b11aa08ac3be89bf11fa2aec5b4825d10324b1247ec8fd11fe26944c78aeb10324e5a4dfc3c1077a206412e8ac0931f0edc3ae88f911fa264447f895b119e2694a5782b30176058c0e3819105da067c3f8869b28364e5c5cd8b9712731d5c9be493391fa23fc4d2425f91aa01a4526822b285e14d4294825f163a2b3c4f38b8b118a097418180d528ad097e46a822b060a104c5908ad313d6297412f825d28ad104e409841291c7264446748c58682097a3b4c0bb295d1c0e4d488e284bf019c19c833b067a2bf412f8aa688270c143a980670e561da44c7899111f20f0419c834106a60d5c56d8a8904bf05fc10a422b871e0e4455941ffa85e5034209825f0e062bd42ec85e5284e118403480670042007429484e703fe093c13f8285118a24cc4e38939168a273c5058b31165a2d3455b94a30ea60c2c03780d5073e03a47a68d891ede22141159438927327bc18189bf16ea28945c58939159d26fe18194ab100e28bc56b8b93127302e41aa839101aa50d2462c28504fe093ca13875d0f0223549c894ad0d661fcc34d86e314aa0e343e58339137e24e45a28ab7160a231459e49bf80d226e44e189cb137e01f40e4907a92730c0c5249456917f06340e348898336090c432c2df038d07fe12f940d082614a43818af50bde179403489c7029650f49c88429127207fa431c3b1048507fea1386fb0d0a24cc33e86550df2118c22c801f0d8a1d7c0cf88cd038e1c3438d8163031a1f245218339151a27bc18182671602527c1c783bd11ee23e44318865117e22240ff80ed00de0354509493392662aaa4f7c9e7100e27ba580c06900ce2be681c9119012a3dc2546c067139e282c5968a8d156e528c03782551ee12bd62f785d908c6116400f83130512271ca5286f90df619f4342818d038e0bb417a819b033e0f8436287b127dd2b2e14282189547044c8754a9d9fea29668588095260929562318021003e0a843a593950f89290e03583752801278e95692a5083e4a62381c703082524e61d8947692672a344038aa2919b067c31b425f8826503412f8933168223342988bd3100e2f744f1939114aa235458c87490b061e043e487c50eba118c2288a2101e629642ec85ef0fe6290c16f80b715ea52d41bf893894b31d242c187810f8a1f243ae846308a2007427d80c505420dfc39386930bf62f9a49cc1830d25233612f8a2116e2104c4998b4100d624e44e38a5916320a8ca0083770f0e0dd419c8a9d066e2bd41c683ab05f61cf4a578acb119a094c4318adf91ee0ef252cc41304be2dc449c85ef12662d0452180f314aa50f49c88bdd100e50c45e94a4380d601a403390ed206a02547b549c7803a031a49cc0b913c524ce035801d14421c0c5b8893328022c640a489e3018e295405c94a501e62bd41a290e892672dc4510801d06e20df41bd8b19153a033457a80bd00d6019c0a48a5500de03cc7b5425f8826097c381c52f285d0ad61d2942284bf097c20982b50eba1e042ec93ee856b503412f8413003a509c15a80c729490ad62f2801d019a24cc231845900d217640a482b516ea509452c83c70e06508c3604933944a200c517486b8e8e0c4c150837b03060b1a15ac80316fa1cbc517875300d6007406389ef294a0c2c05c8b010ed60a644c68863119a0ad419c834528022c92381c06b10d617bc499870321da1b3c8794703824e1c0a499d1550d9e4502435c0b9017a271a381c06900ce3d342f281132085097e12f8413281a1144010801d284e2d143a98803169a1d743c0939114861c0c38687290e921d2c3a38b2d15be102459c82ff0ed6262c435893312721fcc5d682ed0c6e102c57c8b310a522ca44e780cb07e62d7e05d913495f3035c26b85149273164c2d494931661) (q (ReplayFast.packedGroup 6 0x3b1c2608afd039a10f42199325217219b403f8081094a25844b39321133225cc44888b3127e2eb498f9083235a157c7ed9258a10710fc21d8433022a240c07c857d2272026c81cc4e9018d3f6e033843f087a2c3c0e791ad063604d40824ec7839a42fc04990029b131b945f3c43109a52f8e23f8bdd8bd213325e9cffd012642e257ec1d503e62bf456d4bad80ce4f8a5d4c02508c92a362ef8a8c8fdb1fb42dd4ba58386016a5cdc21b27fe32625b8c6e50fc61b025a4c73f0f992d063c3833096630fbc39341cd898201a40e68b31167a4b52598c1cd00d213042498b31167a2dc2598c4c1039a2cc45a08b9b024a04c45a48abb89062aea5cdc0690926022c00b8075235a2da624193ec80eb2da403a4b4189820734598806901e22d040928b3d16912e4e5878b750cd92e2e18e8b0f06ce2df6459899911d52d1619d816e968307342498ad2964317142bd41cd8982124c21e8433039a4b747638ec51fbe4b540fa866d007e2b5c9eb8125027a04ec098813725b246542518b7902264b7c96b823f0bd20bdc4e78154839b01a42608493087a10cc56d81cd160204f409d81311682128c5a288bb1ffa40147c7866d12c226644598b21164922ee127811d022246bc8d6847f0bd200fc268815500a61b9418983e0839b2b6c21f843d087610cc5808125026207348028f8f0cda25844cc889101f60c747dc41cd89822d24249843f087a10cc45d91b50cda00fc4b0896927ae26644a5822122ee22cc43a81cd000601c245dc069087a10cc5bc866d11762c9601f9398917710fc21d8b251176497c4a5831d113203ea5bcc43f087610cc4b089691332252c448887501f200040384b0f887e10f45874b75a7a625825b8c06916e204c48d6811527c64c7a5b8c0691582022c98f8017022a01d48d68b69889a040a5a6c5f313f1240e21f843b12052d2621f843d087610cc99291ad0cda25844cc889101f60c7492c4b45a00e04448db4b41a00204448d84b3d890601d2598c1d503e62bf69ce932495b707cc0f89004956f23cc43b44c1887a10cc24d849715fa2b6c55b90c1217a4264336896712e624fc26080991eb6019c09a9051167a04545984b3d80ce10ec219857b16634f8c85d4b0589fe162255bcadb024a125c09e813125b22adc8d88961133222445828b2d81324002582c069087e10ec58280fb022a4f8c9954b05863a496a49ec99b12792b6e24d849915fa125c249843d087610cc56d8b012186430485e90c521322c143f1866d2176259c4b9893f0bbe16ec2af9051022a13042bd4b299492054a592c43f087a0884587925e964310fc21e8221161e3ee258ec96716334f242bd4b0f863a073a585c5530b752c162a987e30ba216ea57ecafd25ba077491f4afd83e6076492f4adb8ff2125c24c849b092610f421d843315b619b44b38973127e130404c8b01218642f47ad909915fa019c85d857b0236045481f807520a211349f94b0189262b5a57ec5d3091a154c2dd85890b1a1fa457ac7490f8d2b4e0338ad295d701ac572c0a728052b6e24d849321822b5e0348ad3807e022a567c0a70abe040a55bc43d08664cdc55b92d89583123455dc06900e92ade0f9866c8b7f1d843ae85be955f11342248aab8ec21d742da4aa785d21c8c31a489792e6225a549c13d026a4152546c7e30b752a0628380c694ab08041454a49879a0f7417b4a3b8896114451bc2a7054a00a2519d39f0cd928be4a589690cd928a650b938a944b1dbc39348c99296232250bc13702760bda507c19526f916f64a589688b7316f422a85b894171d741d7943a8fe71d743f94a07885e101a4fec06b065f0a8c19749f98dca13424f9c2bb018927ae5a48b4517c6205c5e949e78bca1632171c2e305be051a4ecc5d30b192486490844693732314492432f875a0cba209c3a907c10b1e50089f300d6019c00a801d00d2282c4f384130292015402989a5058e412c7aa89b913b21794297842f2116031c507908509e22c024ecca0b003a01bc0858b01018a0db41bc89eb01e62a224dcc06700d23d54035904b28a6420c18e8111140d0b1e4d2814900d6019c4dc945307c20b9c52489fd1416019c00e89d9160203140638751058e05fc4fc49d9821604347e449b9829227f4505806b00ce00744ec8f89142e0314580810f1fa2174c7e98127147626e250bc36d06f227e64f5807d01e62aca4f5ca2f146d27660a4806b003a025403791870216044c58092a9018a174c1bc92ab024e28ca4d2c0690569104e50089f308c21144209858d04be01ac00a801d00d2015421785332896032c58089d9134a412c844908b0216172450b49d980ce3f3c7e88fcb0b9213c45b449a580d602548c392a9252a042c2788a0e882728044f38a0b13e6097c5128ba9291a23541d4841307c226945908ad303922a9c1bc8afd145200744f580c514a9269650089e713e6097c5128ba907520f84a46841311aa282c00e8811161e26941bc89f928da03144ec8a55816e2c02512ca0113e6097c230845100ce01a45f18ba50b1a27e42b9908b1fa202549544a018bde50824fcd4b1144927ce1eb945313f227cc5908a5d0be60f5c4fc945313e62c8452e845100ce11645008aa714aa086a52ec06b00ce01a4505831d209629267c48095230d282e033806920de3ecc04a923094030f5ca2989f913e6) (ReplayFast.packedGroup 6 0x45408d8f4f15b63d32481cf5f0222045c5499055208601ac56745db8bba1b942ed84d3155e258c8bb48ef8bba11fc2a98be313b216242ed87490a4a2c043e3489185464e322f9cb37169e20145a344399ece044408b811d20b6411c86b806b026a2b92198c033087610e421984f10afa0fdc064c93f12e6241a040c0750102023c03f84a121ba0cc403f84a100ea023c2ee843f087a10ec21981f30be6049409a8afd1ed23d3c1dc879b0cda25844b3899912e62244477893f120603e41b58f4d01360aa4064847f161d032621d84331ebe15f427480c895fb07cc21e843315fa2c943ca89d921d12c963368b7920ad2bf621f843d086611fc23e90e90cda25a45bc894b209e21d401780708be717740a6433180fe128424f8075011e437c2ee8493087a10cc3f186e50bb6134c226847f155e2a342da9177024a04d429289631886312c6f28dd91b8236142b781f315f9023e03a807f093e127424985f317162d3459e8b69011e04c4198902302224732198c1311b1217a40348b2503e604c4110823f0662044471b8e39232a285c5c9c31302a90cc621e8433204e3efc7ca879b1725023e034808f0116090400b814d0bd2362408081030546158c1984b4d80d2124c59e8b69169a113423f8d8902622cb659681029b13362480b81151f293626088811d23892cf60348d89167a40926c4c0690222045c08e91cf22aa4d945cdc13115c92e2e2ee813d029917ce03a807f093e12747ed937117162e6c5b4849d26c6093c81181f10be61f2c9ba879d043630722f9c5f31b112e6e5b48b9a9deb1e2c3f94b9b83e6127424f93711716093c2498ad7024a04c410d8b9b0f963bd43cd8c1c9deb10f42199367204e47443cf8afc9737124c034803f011a2b5c0988125087a10cc2f986e509a22e6c23e8ef526c240263cf866c971701a4249843f08662b045f18b8b204607c401f8ad7085a0234098931504424734017900924f12e2e24985e908fe13443728be3158201a421e843303e600fc56b842d011a0494098822126e60ee43cd866d17163bd64b4894b10ea10fc2198b7900e200bc8d34b8b9f2a2e2c7df48b39dea22ca8d8c7cb235f086c65e5195807e014a84ac0750bc2425403a4b9b9f2a09047df831d173545de37287e3109e214439f87cd0aba14b42da4b1d887a10ec219879f16390cce1518332a1d31e6c3cf90d8a18b0a8c198509b87d211f421684029d8f086c60d4afd96f219b203ac07f092a01d424984a12136127476392e080eb01fc03a8afc961f154ca314b018fd216d257ec4950942432a03ac07f093a12545878afd00ea04f409891bb158204549a34075892601fc24a8b0f158201a4045801700ea1274047822100e6075487485d902992bf6587807f093a125421f843d087610cc5808125027a04c49a991bb15822bf49a3879f0cda25844cc8891218a03ea874c43d08664d4c9a391bb24ca1e7c5c9495b9322256a587c06900fe127424a8493087e10ec57e8b01024a04f4098900d2376044401f808d04422c3c9324afd83e62bf258ecb1d0cd925fe4bf8706a18b0c7493250bb885e100a77fc01903112dc600c8186965b005c04548a1929e228257ec1d924d127e618e8fba92c71f8c372844d089e2a345b886bb0272069c524407f80fe4b6a43bc5790bcf24f449245d192c6266c492407f80fe124c2e885e7217621dc59684a7094a45dc57e848313f21e7c9a285db268527e624193332662176e2ed89f895fb2cb40498afc95b701ac09a8ace90ef174403f85e710ee42ec56d879f0be64d1256dd0bb0be64cca43bc07f0bce42ec2e88877268a3f6c8bb84a31b124d0a43bc07f0bce1e7c99645e78ba201fc77f887715b61e6c2f390e890ef2b0443b45e78bce4314252933a95b74304252933690ef17442f491950ba2124c43b92fd085a2f8a43bd195200a2b6c2e8847f00fe1e54249843f087210cc0178be3083a16342ac91b5022201c443b88f312160fdc2748590a32b17442f4807f0ba23bfc874c79b268211fc24984d10dca4cfc251933490ff262443f4eff9dfe174284ac47f09264f7a77fc4930b9e11fc9ef4efd91223bd64cc8900917714942db45d180fe1e5445d8ef5264a42543cd85d12642129456090b88ba34ca424685530ba2163277ac8bb00fe124c24d849721d22cb48bb90bb00ce04f40458049008e3bd43cf8eff1dfa46549a24ef5827a3bcc77a9333232b29242ef8152a2ef4cac3cf9336a1e700fc9eb50e9892e126c45d807f0f2a12344ec8ac12179194623286530ca21c9a45dc07f11762bf404c9094a1771e6c3ce932ea12b4c943cf931ea10701a40474b2da1821e7c85d4afda00a1e7c7ff48bb95b601fc249843f08762bf4841892f165a3ff499084a5217200fc56b93d7024a04ec0988221117646b492c8b0f961e0c7445c889701f5420e3ca89d98aa6276257ecadb092610fc219848515fa24bc5968ffd26424be4252802f217200fc56b93d7027604c411091ad11764964804c07127522c3a596c49716592bf657e8bd31fb7124c763c13d15ad2bf657e809920092bf624d8afd01323d6a57ec07f0f3612642268493027a02648048a8d200d24be260932709464c82260c499092e4ce20e6d447125d01fe26081cd00fe426496a809316d23f7a03fcec700ce2cf403f40818906124c2ee93de80ff)))) (q (q (ReplayFast.packedGroup 6 0x511e327864d288313e42828726a87b152407e4b418dc6070459e8b41052950ee20e8054a86b0624a12c01900a5508e243861b0d2e1d24204538b8a0e4e2aa10c7490f91506e243861f280710bc2025395a72a4f8a9f9c20300e54fbe30681590cde2dd49ea536380664d8a9f5c7e30b694f8e04f810f01f14f7617b93d981b2037401453d1813e03e29dcc133020e4ede49789e6a743020c9d093d4a76b123403b539f8e9a14329ccc4770f321b5c338465d89e200cc23b865d0cb615f406484eca72b3bf42765393802e01529c6c15927a94e2e2178402a70f0114014442388464e0e0228054a70319040ac886112414dfe22493eca6fb248445e886127aa00dc1108088a68b4d149ea53738be205429b3cb2500a54d8e33593e709d94d1645e8920a68312249f6533b91e626b299cc45f0d754cce1ef814aa66308bc9ea532988460152992c03f24f14bf62a480faa5c30f6496ec52f02a94b5e217805aa5ab046401580709313157c4c444ed89e20ff226cc4ed0a22028426c52d38fc6213a95dc0450846015a959c5491227027c07e46ad88221ab44ba8912a523070414a52798382014a920c0a702052d361e48b4ca47f08f49eb51d1949205528e6c54d131d2d065a68052959f12ec56b4a8d847a12ec841416582ca2152514c4b500960242507c0a7018d26fe11181ce936706f40e282f6935312d4025808a934311d49e847cf80d61f3a45dc4b91175267e0348a28933700fc02a45fb8bf64ee24c7c02b131d2666398946a93231fe48cc4989896e2a323f6c4b70fd9261e03189be930b1d5c507498389624faa4c0c06727b9072e03281ca83a301940e846318eae18c21fbc3e507ed074e03281d2839f01940e7497b80ca4eda1fdc3e507f50ff61f283fc87eb0f941fa43f987ca0fe2289c7590a25253e3ac93928edb1d4c3b647678ea61d9a3b5c7530ed514563ac85148fb71d543ed47d78eaa1f5a3ecc7550fb103fe03180fe81ef018c07b40fd80c603f207dc06301f510461f3841081f3018c07c42b385320aca15bc299056d020e0308082881f0f9c207407180be01c2497c2a316812476260892e91ff12e456744c1892a1302447c8ff111d23ce4c8891c91b3264446c486191e6218245ec8f3117922ae47988aa913723cc44d488391e6220a48bc99b122d215e4cd8856914b266c4524937929e24da44ec94f1139254e4bd895292ff26844bf496d9342267a4a8c9a112a123964d088e4913f26a444f494b929626ca478c94b11e121664c488589223262448848dd9332237242ac99910a925164cc896c925b26644a24707930e1c1a48fc9850e0d24764c087069237260c38344d9925a1362223c91d088d246648d8446922f246422348df923e111a46ec917088d0b6e46f82da91b7237416d48d991b60b6a42dc8d905b5004e42d801290af215c009486190c2004a42ec85d0025216642c801290ab215400951c5a7da11340814a0787d2281a466c75f119909263ae8248a36f1d7ca2051a7906a51928bbc75d27dd4556035940298ef0c2463b50d78ebe4f62082c06b020904060358100820f01ac083410980d6042220dc3eb083502260348088812301a404847ef8eba1fba5fac30517e90cde1518336866b0a8c19a47f78eba1fda3f8c75d0fe1040e035810289cf0fb4273407380ce01ca201c3e908051fd63ae87f481630a9c05842c985420b2231bc75f0c6d42ee3af93828c771d7c31d46338ebe18ca851c73b26fd427e3af93808c6b1d7c31a46398ebe18e220cc3eb083110561f584148c070fbc301440187d21002204c3e90811101e1f48406880b0fa42024161854a0582045c06901152a9e034939880ef019c03b45218ec21482024c4bb00911c6638c8aa6a13712bc56b50959072509a0ffc7f903fd416e1f49386a08f13a42c449738d5e168c4b8894992e625224c7c05f0216027c4c78070a04f011421480549fb70bdc766c2bd018912162f28484927f155c49f4ecb838a06f4582c133025e0bda242c485160938e60e280529c6f46545c5c1c5037a285c5c5814a973701a45cd4dd9889211542c44dcb846a0bda4bac94b12e913fe24283e909fe10226e0c7d50d5d2e2e50b8069079209f417b804701112de624283e909fe42ea5a6c3d916492d26092814c964b01045924b3d879208ec1494b2d83d241c2592c04305ed2bf657e80c6961f18fc3574afd802e014a470d3e70cd508fe3cf857a811b0b6c38393b511b101fe7ed807f11c24d4424e9322809301a4024823f01192a4e18680c492d30c3c062493f8aaa1c9a497c92f093a127c9aa48e1892a125c36c9336887f157421f489390be22622edc2db11fe238221fc84f16922142219c99b1125020601180ca80ff01fc250807501022a4c2198b691ead10ce03f84a101022a4c84a909d1b96428c24e909f093e429403a8493087e10f421d843303ea17742ed90a70f3219b44b3896912e6252c49f887515fa15f403884e9005e426c84b4b0187d211f42014afd82264134572c13502992b3e034855f02822cb2549c08100fe3f6c24e92ec90df266c43749639d963b3417b490387da1192477d2cd0f324b4a047c1dd1f69020603f808f0102127425090da810301d45b48080887310e408a811b206910e6821810d20a90206040808f00ea01fc24f84a1092610e44778903023a) (q (ReplayFast.packedGroup 6 0x41b29dcd5cb2ba647d4049906d095e2b5c098916902224ee48fe55d39cce398cae8814b02aa17a490c8113023a45a48fe80a7026604bc4f98b25297157461e483d307b2537c59280a52971572eae58fab2202574490c811b021e47f48b48b69241e4fb40398449040e47d404b906d02622b4aae8d5cb175a3eaaae5d1010232042c08b921922d247f4ae591f50132024c907906d2b9f04c484d55cb87a6572c098906d012a483cae6c5e902a9572e1e9814aab8b123c9f653b99cce398c04c80930226483c83692190bd200fc8ca84af27ae05540cd83d1142d4dfe9dc81029ccb11a41fb4e61a946481a48dc0a71cce398c06280c7238a04cc592830f061a4b7402d45478c8207422a2d37f21e512360398483241e126c0308489240e0f942469219091e189491084671cca39840ea95c5049e081c8f286412b9248943e586d518aa3164336860b0c0e0a141438961181e30fc46e8301036e151c2a288b1123557261ef95c78be20552ae2d5c7241d5556241920f2aaa41b424d848d243215240318489240e0f94247922108ce5724ae2857aab9317042e4922502aa0f7cae3c09723e9555624692190a92120c907848f2442119c2248ad321e601ccaaa857b0b8604f490f5555844204942a489411276217c9d280f9001a55548fa954323c9571649d88dd2b8719048f255c1897643caadfc09520da56f601f923eab7710a402c4699a896061a348c691089e1a6231ac1a70c6956e63c085a922ed56de0cd81c6ab6b035417e80e9110a221ca04943f0a261bfca5755b38abe04120d0c029146e068417b55b181a603b2ad7c7830f0a1192ad6c39f0fb156ae00c818c8483090409d9082ab5308940e755a78a8611ac46f55a5891a1622ad1c78110521f12ad0c47f0bd21342acfc7310ed556763bf89ca86670e8c199559b8e6a15d43d254bf809652faaccc7790fb1565e39a830306a61da2acac82707661adc124559381d251fea3f8766ab2320041ca83c0ab1f11f4202558d812a03b4096889f11091dd624b84c90eea167aac5c813060a1d9ca4883c0ab13192c34a55878f021fca590c543164156162a984b708c9560e37184bb0d7d56062e184c8aaff0ed43fb557d8b921b3c26454578bc6515aabdc8dd0afa18f43ca8694aaf323744b0866caaef22c4468552baa564902abac3ad125d1c163828512aae7117c34955718ab21622ab7c4f70a02538a9f5c4b727d555b69e48576aad704c40a654e18d321a4c3c194e0a9b7157ca6d556983f6491aab3c05f03c20564038885910e1559625c813d0115558e22f868eaac304d40a8485782b2215aaafc3df05294e0646e892292d7027c2a49380915722ac4b554578f6e161a27fc61f09fd4a2624d928882e705640b952df8a92245a96cc09f28ad4a2624a849709324b7c944909925b2557609e8a8c89670fac25953c7806a22cc23993c6aab7192c36041858e9e0612aacc1c3037605e4aabc0a505ed555613b9194aaa7519c07e53b383de18fcaa593b2aa77018c3208921113622f4a9d555189124e2a9ded3bd02e5534624f94d0aa7754ec07c554f8aba156ca92554d8c820774335954b8b7a237aaa4c0350c1a0ff2aa3c64111b9551620e805a933b25f44ce4185830a5072328c641122d12ce2598650aa8719040ee93d4aa8319049ea553f8852266aa9ec04507d610a44c1553b801a4f52a9cc2ff0ecd54de1798244aa6b11cc1fb5533925a24eaa98c64703a554be3c683af0fe154b61db8292aa570eb408354a38066528a994c03f265154a611793a0aa4f158c2b095258c2e186c393408d873a065c317808caa47244444a4013912e004a9d9c60d276554864d99194aa3f4f4c4d045cd8b9a161aa8ec1ad02dd546e154816ea76718fc9d9551587d2121c20284030c2e511ca8a9440aa33128c46e4dcb8116372c9eb54e5a9ca01c2441c8831285372e1d88dcaaa2f00fc9d555158ac61192a89c0a7020d26764ce87a2aa23153407c550f8c8e4f52a86c4bb0115542ea718464aa130ebc3c690c4aa0f121c2838402915b00640c541b5a87222b40da404f809e0bdaa82c0a72a07140c06344e78a32139a285c48b0f7a142c2c7550183360912a7fc3ab049553f6247820b00ed53ee440887282cb059406054f9824e263aa7bc313038d53d600c94d6a9e703143a880c6a9e304f425c8ad6a9df12ec0248a1715ad53b628180cea9d717940a654e98bd6163291fc4bb247d539e33e86890529539646783f8a9c7193ca70c64d0e4d537e06280c729bb1d44a0e54db826a040aa6cc09f0216261aa6bc1870312187416454d583c24cc632381592661534e49f87270c9e1192a68c647122d533e1f4848708c9516e274945a8a37146c27354ab890e52aaa66c0230311532e3d78726a993158439354c789161a3c481c7bd0f5e24fc4818726a98b04c492054c3875624ba9e8c10b27a151b6325820528d9528e23894a2a98312ec56954bf896a4f5aa5ec42f00a952ee01f813b026e52e64d98052a96f122ca58c7b70d1d52ae30f8404a94713c41fb4b41840a2d02a4fc2050c3e526e0e09434a933082c9f054938be2214aa46c61f0811522e42988510f021fdaa41c3af0f1a1fdaa3ec44908ae1a4aa3bc08b008e0bdaa38c64b28db1b8c349546b91020302a33c897088d51963028692a8af1534490889b01f1) (ReplayFast.packedGroup 6 0x1aaaaedc46b2bb5179e2f3857aacfb07dc0385381a7021322b3dc859116e0742968d2551fee0794968435586aa0ef24bbc8bd12ed59e625484272cef011420b56758b82054a553c03f154d59ce01f81c5037a59c650b8088acdf1e741b3566d87a60552b35c133029559a64d996678a5e016a007c441001e110cb30831d1132599642f81d0acc7081c0395661863a045407e565f815604bc081565d857e061ab2dc3d7071559660dd815d030d595e30e86190e4d25ce04593d7024a08844b95655896a24ac4918975125a168c2cf81250a1e024420d82210c5a1ac2ab9c44d2ae5594e17f82b6aca31e7c31f8a32ac9f126423494a3137255f2b26c307035d176e14d83990bb5592e1be87ca975301ac2b1832d1751592624087c30bd21a5c2c6861d0c3224fab23c5ef02a55916325848b2b0a3bd4232564380c619040f3831d088e237c44b885f01fa00342a35641891e084c03b56218baa588211fc54308ee08fab1fc475005e0fdaaaac48b08be19d42c745e189521784aaa563d927e161ab1dc5ed09a558e62f784ccac6f4ebcacb5635889a1332b19c13d1351515e3dc8690879f0f3c0df8294a893122ca2b42d185fa5122077c0d7129d039e07782d101cd013e3bc87d6809b01340275631895212ac290562fa6ae58b620f933cac57127c207408181020632b14c4d709e5589eabb82b6ac4b1dacb11c95113192ea65d48106ac4312ac266561f820e040c1d690c4a2d312848b4561d8f861f04310561b8e5e1d9ab0cc5830e921f12b0bc5ad076a1fd2b0ad06d2162183486e4c8b86aa0d6c1a48cf4982b322c6468c1106763052646cc8b067e0d14646560b83fa582ab09c2052b115846b08927d03fa4912b08c1e903ca4bc2b03c47308d24042a30c2a1054e518291cc47508de3b7264dc0fd192f23f40384c938542326c91c8c93069a3042645cc1319160d4464b523999360d1c1a28c1c99370a8c1508c9b19160d7c60951f783ca07c4a0b92389fcf47dcb038fe6a3ef47dca0b8fc92c1f079c7d951f7a3ee3f5ab06c1fb03d24772b05c1e503ee479a651d60b1946324c19d8c9aac17582c64b83471919582e1a0835319155536032954ca82f07a4a0b4efb9e26107c77d5609824a0542338c197046519a633484370ce1375e6eb8d87012e36926ebc0930132375a6cacd851b29581e0fa91f6a8ff1b7cac44ea58ede214a6e3d47f01d936567528dc7012a36526c2cd85012602646ea4d859b46025c6c256059fde025c7ac560390ea01c2b00c7610eb614e206dc0db005157fe7a680971ef157f6afe8fd71eca025c80855fdabfa4abc04a9090abfb026404990cca3ef57f494781f723ed57f60f881ed23fd3f9eaf68fe703d63eb2afdc0d9005157e68a1841f227557de7d5860d205157d604b8fd4abe7026484755f1abe2403c2348ff4abe311d42379304810700f42508082abdf024c8554e6580663992af6c1f503de07cc7d155eb8e6254e2af4c45f08aa579e3af875d0d7557965928058abc718fc24c88dc86d30da41b382fb056d577e089854901f1576e2a18497122d19460328650ab7f00f4208458b8b1611342c855759632111aa33c1d527394f8e083957502054ee625784cca6531f542d14a3388f628cc038522187a60a42903c13f027226ca8b4c03d081d398e4d9805a891b17bc2694489891a483c21884888bf7157c09a85b68913123490785ef09123eac2fd920708ea123490793b92202399c73184d300aa016c01f804120da024c8fa95db0dde0a244d9921f2442054c092813323ca45a40f491cc8bf7123490784891f56399c731842d08fa1014201874d0bf6015402d803f008241b404991f52bb607142f784f909a6148437891990a7917ee216847d0952011420284170806015c267874d033e17ea246c4891f560254836932909123eac04c91f5012a41b4adf922327c653c490f94672432150c24c803f08de017c48c89050919519e2448fab013247d4adf92230932025483694f1243e11bc02f93b922024f8c99494eb024a04c48b4854d28ce4f42994c3e507ce481c9949208a7c7191c8f24e61a56603041a3857c95a715249f144898912577a55dc431274d246e1108aa6891b4ee48808055083a10bc7304489975a48649dc9101123611dc246906d29e2487c2a18abb241e170c9f6844909122b4c9038125026213c48b4857912864f8a55dc48d157641b2246c48d16d2483aaf0c0c90af9555621384cc891b2eb490c809723ea246c9f68073091a081c3cf91fca7734ee4aaa95dfab8a4882aaad3b9175a4864aaa879f0f3247f491295dd8be20f5c0aa5555a7724fb448d9555091a45a483680a7026247124a1c89b12854ee69dc8faaabb7177402d805509a607141448b252bb304fc0a955d390da01c29dcce671cc64ee4ae955d58862016a9dcd3b90bde05329dcce671cc6575483684af0bde00fc9eb919527720552aebc3d902a957567338e63012647d4ae895cb8bde0552ae1c3f7019215e29dcc19b0626285a48dd5cb27723eac9a093ed175a57145b492070892119c90c9221241e0f9448d91f5012e1b6483694f115a600fc90f813100aa170c24b854322d2107403184c9124a570c48b491b975a48640398e671cc65744103814b23fa04548b4891b026604bca5c53b99cce398c9dc95d3a41e026404a91f51c6e))) (q (ReplayFast.packedGroup 6 0x2e5c15a8313289614d4298852b158a2bbc8cc89dd16ae2db40658b83082a1c3405d88cd17621b14354888c816b02d401c81ff17825034230845100d22354589822b056a0c4c562825f058e5af45db96bf152e0de45778d99291e286c5de89910e862db42c78575017a4434111904284bf08ac1e980b48457235405a803903fe2f04a068b39102e204c5db8bbd0456512c1428382816b00e40ff8bc1281a118c2288069016a2c4c12f8bc506462ce440b8813176e2ef4526822b28962b14142869723b90c8e12f8bc5007207fc5e0940d08c611448d38bb70d1e203cab4944b1779097e01c81ff17821fec3ff8bbd172e14d4a1740b583fe2f0446a9453178a200459c405dad322c4a01cc039143601a4035905d00ce3da400e90490226031c28190d8807300e412f80970126019c5009014807340c454b8039158a09ec1914039a0622a5c01c820100ba3f1c03490a7045e4bdc05a832380ba40c454b80390402114422c96d9056317bc26840b580ba40c454b803904021ba4b6c405da0622a5c01c8201049e01ac889817f14e60174589969f27fe0cd44fe8b3905be0e343858a5106020b2405989dd01a650ca02ecfc7063a01a4035905d00ce3e7404a8a01238500e67e39031152e01ac01c833900ba2ce4b6b8aef016a2c4c18e91d4816b01acb51405d80ce40c454b8039067208742318451050e01743478b132dba2bbc1a28a1a8073093c8188a9700722ce413c8283050e2b1453983d320622a5c02e8b1308c61144033821d2db21a3c8c095b9177901761b79452807300e41c783952d9100e650d805d00722bbc7e39031152e11842288067016a23e447b945512da0ac47f5811302164bac89785e528c50ac61bf837317822c4c191959b16da1d44ac58bbd0622149c16589dd170602cc181924a816b093c1e1405d80722bbc1279031152e01ac8d0837f06e62f04589877d1396239447b83c280730edc1278fc720622a5c4da806b00ce0174034829905f60efc47c88f511c61c0c1588e45234245bc7ce905d041200b40ac803923ae190423d8a1b29222f0433796b912c22c4c42a89cb016a1bf4a57549185521e5439b8385295e0c6c05a967a8563093c17d83bf11f2238c03394911f62286c15894af016e2772158c2a900ce007415880c51f09524612782fb077e23e4a2a88e31436042ca5787310e7a2ef45b6852713ba2e0c925c0d501d146062288459099e14d42684fc780d242040338fc7012a28049365113803e2bbc0c596d705062ce2818c06b00ce007c0ea90311f8e4604a4891eb031a5b3412f81f124960afc88956cd83aa40c4a4896cd23d5524681880692102019c7e381d508c611440f681fb04be4a1434986ef012a49b2818c1d508c61144035806720621a5cb7196e52dce2b140e48b13148650043c3833715de0ce41b882df071a2ce4a1882fb177a0efc3989490adcf40c4228846303aa1a4c03396e32dca097c13f940cadcb076c0eb8fb0adc70754231845120621a5c349801f031a06245218b1303922b144d2827f1672099c12f503183aa019cb7296e32dd240c40ed96e6add307540ee96e7ad9a097a889d1130216286ab72c1e103c640c2b71c067244e47ac0f48fb0adaf0cecb6b56e18e6e52ba499c3050e560d043be83c112661e8ab64cb1311aa2f12945c8f5134e5b243ec8ac50d36091a52ecbb72d7a114422c8b9709a2131c52e928aa91f2bbc50d806b003a01a43fd8811178a2e5ca478149158a29444ee80c500fa03cc05b9034adbf1cc415956d9adb24b8ab6ec30d2db71d2ca0e55b9872e064c14d8bb70ea60c24b6d92e3098e2e5c41f96d910061b3c5e295b927222e0c52880d729095b6e5db845108b2134441f92f510062f141d485dd2b0d5b660338069214e02547f556d786a62c4cb5c8bc0adab007c54b818d2d7e504aab4c069056a2b14033945316264774141821aa3bb2bbc033801f152e06340e4834323ba55a47da56d383d2417ab68c549131d5b3e0fd81e923c15b3600f96cb83820622824c06b00ce01a482e8f6902164122b64c6a110161dfcad6569980d65a62b63c77d13955b161d987f4ad872004b60c7790fb55af6130827304e25af2b5fc25504ce0994b5ecac51672269453954298e7e50a2a48d4912a715aee43395b0ad7301ac1bb9400ad6f051c528496b806225aab5ad3d3274a073c0e58445001a03f2903d20700a54e6e9cd8174ab171cacac556b38f761632b58c2f304993f863bf87da950b3f8454256138dc6584ab57c30f0e9e060c1654039807200ec46c5433a8660f12b56c6df048d5aae18882c8ad530c443a2941cad4f1ba4ad056a588c61144033830f02fe085410e941d050a1d3c3a5868ead474ffc19a82df0e165072b50c22105255a7e1b69452ad3b118c228969b8dda1ee434a53ef83c6191c11793eead330eac9ff56978f861a52b4ac1e92d2711ec0385691920a2462209c3151062104ab47c131238a4fb400b844901154e8e3f3813f0b75261e09389872746020ab46c4cb1335208e1dc879d10455a2e09894c0ad130ae40e18186ad0f05644bd56858f821c9a2e7c5530956173a051c0a301a603e2b41c04b0051173e2e785baad03083403b567f88ba1b12b37c3b92cdd56a632395a8923700dc48d45a1896a012c4d48415024a143c2d05655809624acb2a8975088a) (q (ReplayFast.packedGroup 6 0x17362a985cc932326e426448f5865204cc08048d580aa010473145e188fe178235ec4810d7922be1d88244911b46540e194ee90730104b18853c905312c42324827883e4f123ecc45501151eee24093c08b03160423247ad87da2cc23d2c3e70a86127446e46fd8b5a1fca242c55909091b0e2a1857c8d7b1bbc2674527890e5232230d3bd07f10f5625584d08787150ca8c43c186ee530a1dfc6c308ae1af21cfd6df28d257aa191c063063a191caa9423f8b86578c49d823e8613029c08042c78a3e16da134c7f514160ea41c3425f8e7652ba0d7c10b021e406a02ec1970d3e24e201cc06b00ba2f040d7833928022c4c01c8a970692286a116c30b2c3500e60d7833900ba2f0401c87f9045a2ce441d8bbd04be26b45f5826914e65a94af58aee84d30c243b6425f80d601745e081af06725004589803907be0b1a116c06b00ba2f040d7833928022c4c1168bc5073600e43fc806706762bbcb5289dd14e60c0c12f94750d0a09ec127821d158a0f140b1819311f222bcb26425f80ba2f040d7833900d65004589833b15de277444683032d4a29cc3a583b7045a2f141cd80390ff22edc13788510ee60f1416488f901665154073422d80d601745e081af0672500458980390ff220ac412882716722ef45db833d071e0cec1e08305152e2bbc4cb96a528ba29cc13783c4835f01745e080390ff20efc59c81af045a2f1446a882516262ef412f830511f22fac3b6422d807201745e081af0f5a0efc035822d16260cdc1d69372845b0efc59c8395007206bc3fc806b00d2097c3bf88f5134e3f843ec85930d3608b4562826914a20ec4b58814684d300e42cd85f1172d08b63bf80390ff20efc59c8395035e097c47a89a70fb21c0c19288f917d608b402e8bc10d4207245db8a9710720a141bf8bbd15de31dc3988766845b01745e08039035e1eec1df8b390ff2019c034839f16260e3c12f88f50e06269c1168bc50efe567419287d90d36091c562822f044a3d548458113143508b60d783bf16720e7c589825f11f22fac1e041af80ba2f0401c806b28022c4c0d7822d178a20a44138a5c845b06bc1df8b3900d601745e0940116260e3c01c87f900d21dfc1168bb704d24a2c1914269845a5af45db422d80d601745e0940116261dfc0d783bf16720e3c01c87f900d251d454b822d04d2094c47a8ac5134e091c34d87d8845b01745e081af28ea2a5c0359401162600e403380691f9248ac0f481c9251e5ab456241af877e2ce4035805d17825004589838f00721fe40338069049e0c8c47c88f517d622bc38189a70be22e5c1e08bc50efe3f8419287d90b26166c2cb8a511706037c0a383b1158a1a840e4822d176e2a5c41c8685050a08745de8a7302c60c140d743c180ba2f0401c87f9104a2ef4182876c877f00e41ef83c1007201745e083bf162620fc41e8a5c878300e402e8bc107aa0df43dc837b2da90efe035837128010b1e01c805d178220ac5e2883d176e1fe41cd877f079a1f6416386a1158909a602e8bc100721fe41348bb710720f041828bbc84bf0e3c02e8bc100721fe412f83c105f60c145778bbd06fe20e454b8269176d0e7e02e8bc1007201ac00f96b9148650043c38337152e06343dc83ab2826094c562432380d601745e094011626097e01c87f9071e1bf41df405d80721fe402e825f167220c45de872b073e0f0c19189a2873f118c3ca845100ba00e412f8b39106a1a3c46a8b1300ce0ce41a5839f152d0f0e02e803904be2ce44188bbd0e5620dc5cb88d516261df43fc87a50ae6286a1cfc3df0435097e02e88d516261df401c87f906820e3c4468b9713ba0c0c1e0958b11f223dc5de945512da4e5c5b68527170602d606a80ec80bb02d459c839f158a097c19c834100b9097e1cf8ac5178a02d459c83950f2a00e43fc888d109e2134230877313220bec1808aef14e6066c13f825f078526464468461016a2ce4ac88bc4911b17c401c439f807217c405a8b39073e1bf618189dc873f02d459c825d073d118601c80b50f2a21345cb8bc516720e5447a86fd134e2db4b6185270b2e2e0a1cfc039016a1e544268b97178a2ce41ca87790ff20e7c5b686fd077e4e1423046fd978a02d459c83950ef200e43fc88f511ee269c4b696c3272e166c230c339068229444fe8b12873f2e5c5e28b39072a00e43fc85271706165c1e289c30fb502d601c839f158a0f7405a439f978a1de401c87f900d601a44d283a514e60e7c4218281177a091c121872b06121a6c17987671316269c3ec87d70742164cb5b439f874a00e41ef82c788c611640348a3f048d02d65e2879508c6114422c8221016a2edc360868f0d420e7c23096bd058d118601c828307aa2a5ca29866316260724941439f807229cc12d83df058d02d61cf87790f2a00e43fc806b00d2211c4218b97177a1cac05a8a7306121d9c4c589a70fb6164c2cd859714a22e0c1d3822b81be051a05ac03910862ef44238b970ff20a2416380b515de08acad68373935a0c8e5f5876484bf071c0bf96bf152d08ae231845100ce01a411282290d523d4c5d8819f038e05fc54b869703ea41f205ac39f0eaa00e43fc806b00d20a6417f95391316269c3ec87db044e164c2cd943914a203441d381468073118c00a8459003a01a401c940d03fe2f0405a8bc510021fec3ff8b39177a) (ReplayFast.packedGroup 6 0x1bc07e4447828a23fc3e1848b13b23abc14f829b08ea00bc02f8ea3256638842a6844701fe049456b845508ae12ec2c68b7d0bd61be2223c49707ca225444b8433120a111c4a3863d0d2e18141fc841d083e130c2d08e9ea5671f0c245855913cd23fe0a28eb5013223fc9458fc89af70a6c14e8475005e35ea945c43113352e2e14f829b08ea00bc0f68071171638ec43693a501fd4a0e0898e3a9f9311d40178f011c5e28fc089889710e601c40ed8e7e91ff051475a8099026223fcae78eed93520a7c14e8475005e0f9402f8f011e0e39fc776854315ae076c24e84bb26fa191c78c49b5826226a474f80f1083e26d456b84551ded35ee0ed8d7b03953ce676481111c693cbe2b194c89def3884a628df49cdf39bc0f881db1ce939be74b81e51cdd370625c813d2105360e01381869b03112422b86969afb1d3ca0e4cff8e161c6c3134cf9942e51da06ec23d0976192c7e4923f0d820a3c148908301ba0ed4189938e98431d8406f82f6884f30d461786a11841051603d81451bbd074e24587c313b1051621386ef1e1a051421386ed0d8e11d479c849903a612d425c8e8919fe24ac7978f3f1dee171c20f84c883a73ce424c803f05360a749eb82211d12191c0e988b512de1abca788f2f0faa3cfa0a2c4270dda1bbc36381451e1a11d479c8e890c8e0f4c25c84b509260a5c14d829d1b023cbc79f8ef70b8e107c2648925116a074c11096730515051621386ed0dde1b1cade803f052e0a6c14e808b27ae0ec41108cf91cfe35f478c8f1f0c8e074c45a896f1aee3c1c0a295209aef128c6e04cf9807e4f5c110829b053a11d41f2805f1e721264a788e890c8e074c42f88df0a822e2c24587c313cd2e2e79285431e5d109e5c584270892115c25784b50d2618147868475005e3ce47448cff121233e267fc85f16ae3b4267cc3f9083e3bda35ec99107f1109e14b8d77084e4a0cad08d7c884f35dc14b84271afa4a0a213c03f27ae08d4110808b07622e2cade829b053a11d401784810d7a134420e84271e7218e4744864703a622dc48283f90c0a1a4c348864f125e4e4467c874b0f9220fc14a81c1038a5b6a67cc29b053233fc67d869d19f135fe01f80692bf626ca6bdc85f2c0535de01f808b171656f414f829708ea0f94a788131250635dc6c18d7f1af635d424c854d02220c8a941c03f011604dc9eb83b11366372c1ec8294a4571d1c31351f788621af28eed3a5147d2e2e14b8b6d1b022e2a79cd5bd1e71118601a8460a3af07f4b2851c3805a559a8d0c0332729460623b936284d352b41344c8d88e64fba499c8131265322e6458c8ca2df1534a7c512f88da578a889c4972b4d443603294d0a1b31264abe465d888a197226cc3e709b10e7e17f839ea14f1524b30507d8bbe4e8a007c011001d4176396876aa0930ce48fb503183ea505a7f5c1fd2c193f8618b95b69f9308f4ac144ed806613b24ccc29913313f1e17f96de9cfb1284adf4e6387363f82722c2092d393666398965298ef11d4b034bc588e655225dec2ff2b3d090625d824089cf156c2734a1b88f24b524c4c1351311238608792b28bc311cc47083f88b230decb6e43658e8251ba03dc3650b22082403d4591943602545de809306ca00bc1f28061053e0a747548ea30f8617842f4803d0b22163442a84e908aa2404266841d2c7d2f0622b869480f7286c04a8bbd06ca0a6c14e8f250f8601ec36386ef0dda1b8c73f8f1f1e7208bc2538647178101ee1b28a1b012a3c943e18bbd0d2a115cad08365012a286c5de8f25178a181473f83d300f64a4472a4bc58f860a6c14e94710d221a5c79c86c70dde1bb431e84a71cfe3c7c1178bc183a6276445a8f0712de37025dec48109163c025d8c29b053a2e8632381d080f700bc14e829903c201ec0ba4b7d89165a5a5b6c3d305290d961b280931d69178604980951d3e1784751436596da0d9404a8bb096af191c5ab436586ca07545b6802f07ca018414f829b053a00f404a8859116e3a240e5822f1e1a3ce437784ad2b410d96768802f07ca018414f829d16da122c04a8ba103822ef45e081e506ca3ce43238b57116e216401b927886cb0a6c14e82990dc6584c14782950f2a08841db81cb16fa0d925e0cbc11cf92ef6017847507ca018414f829b053a00f442a8859120222dc5de8f391d12079411781ca974302542458ba117632ec477b4bc18bc239fa5d0c02f07ca018414f829d007a216445b8ba10c7a2d5c7444bbda8e218141fc841d274e3c325dbcb4d02a92ec62f08f0c9743025401783e500c20a7c14e8299007a215445184891e1a07dc0ba86ef28c92e5e022842727552e0e43a86472cc92db650d8f2496af0a6c14e81e503a12ce604a92e2966312ac2ee87ba9627181434b4aef91525472562c5590b192a5e2ac945a94e70e94125407b805e0f94030829f05360a7445193d310aa01ec0e54a5d825e052a50dc09314ba286c75a82971b02290a52ec06114ba286e2188a1a94bb00bc1f2829f053a015401b8859112a28fc71d49dd89e227724dac02f0232528ca0289b4947f044c51f4a5182660c241d1814e93070fac4c14a4380aa23545a6966a947f0a7c14d943c9437025478649fd97421aea4eec29f053200ac08c80c09387174c2c449b9890e4e2a375c6eb0d2926d614f829909e203024d2c42d2b1d))))) (q (q (q (ReplayFast.packedGroup 6 0xd49c253b7a38249ac9aa854d2c854ece9ac920f276318fc36691f4a7471b349ac539788e60774907815908c14e569e38f22a70b2424306825aa6fb450c60f91bca6e731bc029512f8a9244ba742ce8509914d8e1779536a5ef24242de86689d6b190475a85e112c2000c9e99542a5b3018c96c44618c1a1182975c54d064545c60e59170a5ab0d4c1cf52838c1a3c62924c1572a8148060558028a3eb00d430681ef0bc1477624a84972545476630691f4a1cb190431f923aa137241c156809f28d53f263f185d710a13ce615082a50e221c8c310818a9e5b02940634c6f838606ec17b42638c7e072a129c26304a631ba792c03307f13c8e32081e327193c7e4c883f49e3318fc2f04f0d8a920454b214f078d964b0a780c6d525893bde36993769ddb0eac1224ed98b622132744c1c31d113b4601181869d9f0afc067425b83de16f4320825b1d693b260f990089d6b07749d8425b90be22a40b9825b27193abe3208173115722ac3374ea98c7e1b34abc4ea3801a030274fc20d00e5392e0f786411c953a5e1f293b29d0b44bc4914e4b9d0a392a744c2bd030d3a165ba938c9cff16f43374e759396239442d4e6f814e031272ac5590209072e03181ca9c9718340f7866a915f26a445794be9c8f1564a894e4380d200fc51b418f831e529414a4e3b85420a940c64e2f83ca07dc8f04e1b88ea00bc0898e1b1c434f2c0384e1b8a92044c2bd4e15a4164d3447f92629c0b0afc700c3d3071537d6226845f0d2937be09881049bbf122c34895550d2d3706ade89b5267d35fe098855922aa041400b8c97276d35ee8e785c723b135e603888cf07ed2e0e23a802f02220c745c180709aeb044408b90e4993749740f0920897172e2c90081e523d1325e11c813b0111307ea518efd15a52f06367936c9763107c9964b8b83ee07849244b57a43213c488040dd847a3704120864b09761b8c36080dd05221c7c1ef87f2962708243e18690952f528c4678a1a947f16b42d8853893bb056423049b5a32a18ae0e294bf047208d44d484b507d656f401f8069146e308420d875f0c5635fa48dc20916f923fe0ac950e888f122ca69429f89161a3c22f8586853b11245e04297a41e078493341cb8a9a23720a2c5430c8e546207fc5490a8646ea03dc07b028a075414f829b053a11d401783e500be23fc14b84af01fe17a45f195a1083a1a140e5858a81ff0a5c25788ff0916051423a802f00be568434284af17c610742d085e9053e0a6c14e83e50b161634274854107ee24049d28855006e022c09280ff1c35072e27483f71212240442f88551236072a14bc8ff0916111c14b8099183d0a5e22388ff091605140ea829f08ea00bc1f282971d464b8c73f82051caa2a5c717811100e2470c43a803710be48fc5d88f18852f111c47f848b028a075414f829b053a11d401783e500be3a24768829700e221d4436885f274a21540e881cb176200dc222822101fa02249eb81310976390a14bc1d5022e04444da82970ab204c44ee9155020a005c1e08088852f0a5c6ba8e3693bb00bc2ac813117362a344d48e151c022ec420f951e936b045c0888df517363882223c44701323c3247fc9b5049e2c4c4ee8f25136a23fc55395cf04424a0c6bd49dd9e4a051410789b511fe391ca78909b2b9e04949418b8a936b23fc257814503aa111c79291f708ea00bc74b811d2b9e01c471091dd10d923fe47f809929e23f240988eec91ff111c47f8ea9136a3a8a47fc447028a07541f2805f13ba325c51f88ff25c528fe14f829d08ea00bc1f2805f023a01c443a886d10be4e9442a8a3f006e386c91f8b571c8523feade88fe992f11d40178ec91d0a3ce403888752b7a217c5ab8f2c93bb11d401783e500be04c45468f2513ba01c408e88ff25c52776098829f05360a7401783e500be21d4436887110be215443f803713ba022c0448455044253140e58dee91ff39d476c8bb10c8e53c442f91131d9d111e0a282091d6905160a2807b80f6377a0a2c44711fe122c0a28099182e307e14f829b08ea00bc97181f129e23c1c54b8e2f0222153464d4a97853e0a6423a802f1736381454b8117018253ec0384c17895e10c45f145a18262455400b808a828b111c0a28e9711fe0a7c14d8475005e53c47578c171c4204442a685a101f9305ea788eaf1d2e03c42ac813122aa3bdcb2f810513522b5c057811709761484a418e6f1816305c2ce8c1e962702646bc95cf08ea00bca78909b154e04941108e3b1af6325c5898e1a9c6b070c0294c97853e0a6c23a802f1d9238d479181f10a9a325c07f4e3b813235e4ae792831e7135e614d829908ea00bc78092e3023a07c4038887510da23c49d2966f06c628fc78f83b71c5e17c4098814e936b3a5c08e8475005e26d47108b13947e168644b88731cde01c2223c29f05360a7423a802f07ca017c47f848b0f864acc22384af17c617a420e858d0b16150427483f712024e9442a80370116049407f8e3a888f23fc3e1848b088e2b5c22a89e6888f23fc3e1848b13b2111c04c8f07256638bc2a6803f053e0a6c09280ff112a24149d2848b08ea00bc02a841d13420fe422f8b12888f23fc3e1848b028a0a7c14b829b053a0a6423a802f1af2111c2578be30bd210742c6858b08be15042ac84e90d2e592471083f70c0a392c48093bf274a) (ReplayFast.packedGroup 6 0xfe41728905124e47d42638f010be2329a8fac4c90b8247d292dc1fb281d47d665991d10df5479e8728eb71d7200fc71a91a11f63014c0dd8fb0a3433adc75c94eea1ef4b04872c09900fd420e0f681db23cd387e092898e80ff543c03f4ac18a924682457c04b096a105ca5f81a7115d28ee15d80ce841b128c0e540858ba6154c3f6407f80fe021492d847321ee0834b478ac1230e46e470f91c10c7e1b348fa91651d3e4b8c87290ed27da05342248a3b029617c46dc908280ff018c87b80851352496c1068ac11c3e01fc92f8549276611cc1f291ef25624a7c9e294531201497e905934d27624aa203fce1f21ee02144d4925b08e608341f28e9f25c6497c2a481150f3e4b8c03f92b1253e48c424f964280ff4b8c031807f03e6590c754926a9c3f43dca608085a4b643dc1068131010a461c09e8131237611cc1f28ac12372150c70f91c10c7e1b3425191f522ca3a7c971879f03e63aa403291789c3f04c42398e1f22ca4f1401a860d1212096c8bc4e1f9c6238cc4464085827a496c23990f7041a0f94560808526564cbc9c292ab23de4ac42518e1ea70b049409e807303aa1524031847307ca4e1431f86cd23ea48348f084a30786089475489012a764d142ba800307ed4cbe2a4813d08e60f9474f92e3022a1e7c03981d5265e4aac91892b10946590a997c063026204f423983e5265e409c48e532f9d524eda995c06308e60f949549347269a153431f86cd094647d446f920b10be3a7c03992e303aa498c941c31d2b51021687b820d24be049460f80492b8202144cd80531e1e3c4c50b830f0626523c8a15261827a3c2c7848a16a4bf2b049a4525b841a4d5a8b8c03f011143de106900ea1cb1b3431f94a327ce3b22106d50f0419250e4a3894315a5392e36592829c3f018c2a6863f29f137cea5180c9128d2ca609289a89477022c00b80c5061a052a4a3c54909e2043c2bc45d18be22ca22cac2212729098e2e884c8841b165410692c104c653c45d6968f133610a48ee8f0708d20f9487292b7257a150ca688925124619448b8426384c601241208469007e53c45d694c11336014c09281370852477451d92b70b86150c6f98925128e13242d186c71e021f4475b8eb90be22924428831729dd37ce1f288c50ca24f147398e7118de476a51dd4c1024a5a2c5d694f11d663ac495a918b183e54e2131cebd1d7600fc5d694c12d1653bc4cd8053257204948c78313061e307ca479120841b098c51d8df329e22eb4b47899b0852130436c846907ca0834996854329a2249449186511c964982106d25b041a4caa6f9c46907ca53c45d6899b1dee10a499b932f26865344491814524bd28eea908a3b092e550a131c2632a3d243e3b0875d0b71098e24a803f00a628ecb478bad29e200fc36c849508d20f946f9890f0a8653444928923118a19449e282631c6a06ec7258e951c3d392e1f2912f22f5387e7498a1727da112456b490fa4e2471c0ee864100ca1b6424a846907ca15340e586511242248c487896f117a13249b5897b044a2c3c0048597081d37ce9b09277041b08342a491ca841b19048fa81dd00ca0f9449088dd117a2584480921f26e225ec76494a300064bb41069152947700fc029968f175a1b6423483e500925304092954314760b940e38f2929a224946f985430ca2387a6f9c5c308d20f94031854d183e1944aed8df327de13a40398e1d82fe033a51dd5432d1e2eb436c846907ca28ec8e3854329a224944628651278a457470e888c947700fc51d95430a9a530409b81252b82088401f824100a6266c5d686d908d20f9463794ef06260c3ca478e4b29a2307c49288c50ca24f1487b4e4ba4e2392c90c5543a9820494b478bad29e24d8479891cb183e3ccca9cc03f00a6266ca7894ef06260c3ca479152aa6f089432381592689547ea8f846907ca2eb4a908ef726d24ddc2a194d1124a443493e5521807e014c4cd968f175a53040928a3b26d23cdc8e98c1f29de455c1878313291d28ee51d93ecaa3f53c49b74595aa1e1652a8ec54d2a33245c4b7550f883a266aa7dc0652a8d16562ca8fd4a9f35a449e254d38f3e04542bd54d1892e5602a64c82b0491530e0989154a6e72644a5145958b2a4dcaa48c3d10576523e0aa948d8a5e033a9b9d37320521b64a7884691f56406481093c50b86125c4c853739b5636bc01f8053038606ec4468fb1942e022412283a502953ad62a496429d2f528c7bf4db9874a0f822cad02926e6165410f95ed20521b6401f846907e21894afb8cb30dee12ec9eb82211d6a3f025dac75b0a7916562f2815507a20f5c0a6813b26e640a436c94f107e2189437d95f71aae52342e38dbb0b2a36e4a7745958fea125c36c84691aae2ed46b485c70b2a3ec474b9032a91b53c48105373807e17940a6813b026e36bc6d59372a8ef5b6c0675475942e53bc044815328d70e94122546988e60fe49f3866ea8cb13a4a9a5463920a54d2a2dc0230189514e31f849f11b908361fc83f70c0a13a4106543d83e61e7c754543387521fd2767c5031d9d505e3c78334a8271dcc18c4263a3c647a48ae849704c5180e0af8602a80b19040ee866c828b01940a2512f80c644baa00c63f0cd94fbe22288c5127a0fd432c8576841b08349e3c2bf01014f064bf895913094ef63e6884aa70b11cc909926b278a)) (q (ReplayFast.packedGroup 6 0x573218fd0792b9258fc81c8163005e563c2b6858b25ea3d147a092810c820c7ca3480950f3e5934afd431fa5023d0c79f92f50d3602cc127802f08ea182c303809526b61ba425695a126da0474038887510e223c4482953509d61e7c3208a330dba25e44718369063e23ca2c5c56d2b1e02542c586598f361e64971908125c9162e01780950ada070402d927915fa005c021804109d20314a9a82a1057a24242de858b28161b1c59e8fdb08623c4a2c5ce8d24ce0bdc3748b3c8adb00bc23a83e50b160fe404a86591e8a3d04b26856c8cb300bc78c95ea8b17563c2c581c100b60254218935a8b1700bc23a805f07ca0254a3287950cb21e6c3cc92f325c64b9425385e92c06162c2a084e928c62462a32c09528ca57ae79e8f3b24f22d34af55465805e11d4a0089650382519457e558f8402581a81cd0792072378c6f0964ca07358fcae490e12ca6428483d86410f3600bcb2e940b2b1e259482b8905014e40e4a9a565dab92438436a95cb2195594eb1f9079005e0f4c10082bf1c020e043ca831b20f61904a348605031a008c0ab80cd03a213a4a3188b6ac7f58fcb24564d969a49e2b24c6552c2158fe83c81d52c0f0afc0e08b7124f1580e2f4847f0b1941e6ae490792c0e00bc23a907f012a43a41fc890b156e01c4b0183d32ca2592478c963f0dd212b4ad094b3152e586e08b92e4a96752cc8a65603a0fe02548748489005e11d41fc890910be22a4b01964d2c3559469718117228559368879267152e1ba425695a124e1592697a811722b558fe8ac811725e5586e017927f1e324a02b09c3d31fd558360f491eaabf757ec9ad5607ab9241e4b0980952c1a581c1ec83c92c361ba4a6f8017054e029402995d1271e09f4b1dc75d077d586e7898f0f2ba1581e83c802f08ea41fc04a90e907f2242442f88a92c0d584e017847520fe025487483f92c26586c7a28f412ba1586e017847507ca15b2b09c02f1e3257ac79d8f3d2ba15836874907f012a00bc23a83f91212217c45483d32c0f1224b0195cb24cd580e32093ef0d8e17822b6d37b26b618fc253856d2bf705542f4936cabd7572c9ac50e98c1a1222852c4cb0de541fe0fd8488a0f319541f895c9005e11d4b0a83f9121216f4454885f2bd642941e9866f20f21b1c32a83f12c2a41fa871d0530216410232ec65d0ccd4296af5802f08ea19541f8961507f224242de95c92bf6429487086c7005e11d41fc890b156e01c4b0190cb214212b408e95a121a9429633586690c7e429486892f521c6420487450a58f361e6497190a5213a420625696a6a0ff41b49f7907aa0f319ac334863f0c8241dc840907f0f3212b437495a120f1580e78c90deabd75724af6802f08ea19541f8961507f224242de95eb2bf619ac334864120e21e6c84055fb83f607f483155ebab9257b401784750caa0fc4b0a83f9120a249c48485bd07a619bcaaa95eaabdb1b5487055eb8cd610f426455b9857e56e2af1c5e50b15570615082a3070151de2819477265d56fe0538fdaab73516cb2e418f8bca063aad3c6c92b3f18fcac8559d8bba134aacdc60d278a2424454885f27df3c8c9f78172a5ef183497b93c4ab231e6c08b8a32aa5b01c443a88f1281e0c74110952d06cd063e59e85590b1637642c4814d02aa063c227813504f2561c36054018d92500278cc6c91e31563e3cd8111146553e61e994f8ab0707ec20e805b03821222abed57d241d560630691e72413107c904557d82e6499aabcc1c100b555a63ad875d10a1559e2189538aaab17040aa55538e2a1882aa4d349152e450aaa3c1e920f5550eb4493669307411454b90d4809b01344c1553b8272054aa9cc6f12c7519be0fd96d28adb017c4848901121616f446e8ab70cde15b403855218c7e1b2c336551f8c7e1b2c335551b9e5e0422a7cc2010529475e08e91d68b6f147425885b6829f55fc0a75465920a5192a60c64120ed523e306866ea81f0c7408896b52ba54fbe0d696a0a7cf114c22584d0918300bc23a890b156e01c4480805f07ca18fca29856d28d1140628088c0a76f0afc73751b3a66a08348d953b38d963c629d8c10b041a574a9cbd143237a47349a85385863a5ad2780c0b302aa2fbca5280bb185d01fe780807f25594cbe2f285030b1505460a8932b87460dc449752c98bca162c0a78591019d497e2ac8deea4b7029429051a182321e645194fb1893a072a03fd53f1e0201fc8d08f131e1e3ec28d0cf0124b601fc01f943b27653ec601f8e351f6101fe7808f131e1e01fc92d81f507e23c0492f862523ce01b410c84bb15ae04dca7894ef2592107402d83170626327c1398cb30df617c429f91a10a794b26a77807f03ea3c0492f91e709762b5c0988475005e0fe44858ab700e246540d68313272e05548bc85e502264d2292fc03f09762b5c09b824100a63c3c7898c6ea4b73c049ab51f58542032a8f3c60d241d152e322854b11b94776a8d80ca9e03543c78051a189b6148287bd1570216474a872c30d05ed3c06a9f90f721ca53c403f91dd23ce3c048d051d99d62388c8e68df6a34311d401783f10c4a476437b8f0707f2241449384c9234201bc62951a18b8200bc0368cb30bc2087c31f92bf02aa171c1eb92c89e0301fc87290f723ce496c25d8ad7026e01b410c804929e2477423a802f07e218948ec91a11d6e) (q (ReplayFast.packedGroup 6 0x5934ae8507f82e6437259cc1d51672079483f90a5038222cc8b586ef1d1a3a528b5d16b1672079404a9266a2d72ce4872c1e520f5429659c81f7091141fe59c83392c2141c63ce857e9dab1f0c589891b1bea1934285862696732ce40b9907f03aa4bc476a8ed30dde3a540e091fd03c24912831d06303c241c283fc18f167141e683681e120f53d2e74881e11cd53d2693981e124353c8e8be81e122d52ce67918f4916713cfe0298f3f176d3d2604a83d302aa3cfc0e082969e8726cc46a852f1e593cfeb338afc9e470754850907b03c2581c8364ef98d8e1b8c264849921bd3a560298b4d05293a4e3e1848b0d2d15ae2b583f68fdb129c2a681272651050e0a187ec9cdb0ea43604659846e196272fc2a723e922ce15082a5030d197621896208cb308ec17b443d854243920b9c1732a1e10f2305cf0f083e3be221ec173007e49e40b9803f087a022455395bd005e196430583df0cba0a4c0de81c51166478cacd92228cbb19640b9843d154e56f401786c711663cfc2f086411d263a5472f460b8cb205cc21e8aa72b7a182c0178e6d0cba3d2472fd673232919660b9803f087a022409b8aa7192e56f432a81d503f607a47248659214a0a2c1ef86f28cb3399c4d9443d82e64c940b982212b7a182c79183df087a41fc32c8e5f1e85196632c92249e8741fc0b995bd005e22cc83c926a9cbf05cc83f95bd044200bc23a84bf1166397a21ec60b02e656f41108f2307be00bc23a86c70de241fc4598f3f07f21784482843d0c82249c935955509913c8e01784751e860fe4484885f1e46479c0fd960c9cdb3c847368e4b1e95492638487130eba4ef2914d4f115ae33e472e81311c2e4ec46f552258c1600bc23a8f3f07f2242442f95671e4748a47919286a3c73a547498a169183047408891b88cb305cc257802f0c7e182c23a83e523c6568424490e9278a19644809271244a230492e5225ac6626a4098917b041a49da8f3d2250cb24a028f1c6c70de23d0c2f0515da6a232cc9a44f198aca1192459c63f0c1600bc23a865d07be43a41fc93b30bc2242436388a910be499c9f784888cbb18fc7a193b30cba17822d0c8b30b4132ce0a2811d2ba522ce2248d7e8cb34f1445988fe8c1705cca87860b02e6196421895168cb3182c0b98aa70442573cade94f1005e11d41f28cb30cb2397e79f83f91212217c9118f2324fd32ce02f81fb03d2397c8f1915d0c7e1b2465942b18dd20ac26e0d2ed23364ec48954cb3894654746bb4659805e43a478c460b8ff205cc32a83f10cb249246e0841d007e53c4ade9517192e1bcc305862523ce1fd46598d6926b23c3c02d87d5037a071413b8f0b2ce13706924865902e656f4992802f23ce3c649ac46598ff205cc32a83f10daa4e0c20e841f007e53c4ade89b52a2e370464b86f3266a1894ac08658a7071b543fc81730caa00bc23a83f1249200fca7895bd136a325c3799325123a1fd431290e907f235a448489050b7a249c33487ff099149260b981fb03d24c948f251e98f36500272fc1fb03d247a249dc93b1641397672e8e5f19f142960ea961305294206306946894ab0f4c52a5079ab36484a81cc5c709913f6e2b588dc9e87183491248cf88ea286c46784ec831f0f4cae54173831e10740b985ef09a6016c144815495bf50fc56f4f3f8c1a488a757c387296a0e02653c799280115b6a25818a82e7063c20e95792b92329c9ad8f43194e479c2b6802f08ea05cc7578f3e9e8b0a0c0aa4eafa5c61e6c0d68eae9e7f329c90741739e8606b465391e70ada00bc23a83d3241e3cfc5e2890911523abc0b9879902aa17949314f3f89d215b46538f43241e06b48f3802f08ea3cfc757ceaf24cd3d0eaa2818e9e7f1e543cc95e32691329e04a818f083e10745cbd383217d24666ab8285194d030e4838881018523ce04a90de8cbb1b249ad465b8032015232cc7d50fea35a22c5c04524f115b6ac1818e86d34f242be43318e3a1f1218fc5ef17cd063e0c79079038257520c7c36906620c7c83c95c9005e15b432d818f012a4d6a0c7c475005e19742c586c7152e025432c92e32ca24d2493380710c8221c4a3489050c0a54d427481c12a5a063c8de458b812a4b8c9ad858b24cd196e87090452196428483d95ed0b171904ac8456d8ada19742c5865b26f61b2c9ad465b812a182e36493588b170254971935b2b3e4d622b6d0e1208a437cad390a086d315b432d907904020f4c198831f2b92195401781c1172e4a4414586c70dd208841b4858b152e4cb49b5927126da128401e863f1e321814b658eff02ae4eac9d090a52c11162e0178475221e45648ad914d0c823c643cc866d0c0a2584b6593d324910da61b4856da0f2572432a83f10c1608041e981c1051608ec2c5856c8cbb02548a1465b86620c7c8228a9721aa0da483d864120f2080419895c9005e432caf685e10c0a526a305c20107a61954379929086630cc4b24458b803249e22b6c1c12d96061c15082c12aa6162a198c02f08ea0cc41fc89090b7a07a483c9547063e443cae49281012a499c1e981d525221b1c2b6860a866307a483c9547063e443c04a926703aa181432d86650662182e1b49270866311d402f83e502320cc4a51890111ba07042a48543299a45eca6d92768c0f1794b36458b8382550a2b6c4750f32046432e436987a6) (ReplayFast.packedGroup 6 0x1c4ca16498388aa11246ec8af50b19063e7f5818e928b38bc97145b7a21e13c493845b3a6ee4dbc9b4814524f9142e15f838089fb13f405480c689271f0c997431f81ee03ec006844503a106fe03e92fc837306e4088811d239106e68ce811325cd063eb05924703c247fa0aec5530b6d055e0df81b905ed03be07781570a16057418f8095031e2a5c249418f812a063a18fc50b02ba025418f85b291fb07840fb92448b6716cc0ea83d325220a5a249c31f2691063e18f914282bb142c0ab818f01de11d41f2805f208a260c86a94a309e2075408c8901120e4f240ae90cb09022cc486d85432af615e424985c10f75057607781571bc637844c1818f097e23f41e983df214205740fb8b41091123f6077815713060754285929120f1142e0ab818f01de1bbc37186ed02ba142c04a95488a1703bc0ab818f0dde1b8c376815d005e075404a806f2692450c9ac850b0cfa23f42d9c5b325c523f68a194a3120e2204484885f09e20f4c700838705525abc18d80c10516499c00682212a6119d6a5189072792307c4a381252ce9142ea518901094e02540ea847507ca017c28545b383ca499a285d267052e051432381c1299a4d4446e94db0a9246f20aed04521aa432c86f964f21c1055e0c780ef0a1619d40ae809508ea00bc47e81570c0a0fe44858ab700e20c7cb284157863e23f404a8475005e450c7878f1325c6499cb28807110ea21c42f2885f11e224141fb84e9053e1e540ab935916822ce42444157845e191c99893d50912055c8f3415d81de063c28580950cea05740ea88fd0b6607dc24481c12522079430e828f11660f24a398e8d16825964126415d83aa122ca38947d2b42057233ac50b012a063c24580ef08ea00bc36386ef0dc61bb49ac935b094e19d44a286050cfa0fe4484897513b24d4493387d5045e191c3574945812a122c23a802f24ce08bc32389452ca24b8c038940f10e246f448285e50ab2411c1fb4945891600bc10487c31d26276422f9351134225146bb4675831e1bb428580950dde4d6c37193590d8e122c23a802f02ba181433e83f9121225d4933822f0c8e35dc4ec935082bb0754933829703ca0704b6592e302ba1f0c1e98a55049a0eac1c345b3863e4b8a285c18f0b66142c86545b39bc637840779045031e11d401789852142045c2d985e50cea01c443a887111e224141fc83f70c0a13a414f8795162608148368b39855a0dac1db81549627122cab985888ceb07540fb848903823a522d9c0ef208a00bc23a818f130a428408b85b30c0a0fe44858ab721ca01c22d9c47501de41140c786e321be1bb487085e509321b1c01789852142045c6f18de109164394038887510e221bc4788905124a0fdc264903909d2436c2a985870f2a1ef43d786750d0a07fc3d6846529364284822906d059a0ab41b583b7101a054c2d98c94930b122c10487c313b2436c24b88fd0d8e1bb48709039124a231448fc3f907ee18142748dde91fb0f4c10487c307162c4cb578b6c831f03bc0b990dd22ae02549ab88fd26d22a5c0c7961091fb05cc04a9357190a05cc04a93570bd259b4b0848a5a0c607940fb905e834306840d282f68c93045c97345f9a25a04748a740ef805e11d459c907f114a03bc30280950a160fe448488a91e1e3c4c79f81ad038255f2077c0ef0a171bbc18f43ad808a10a402c946f0a7d03be23a802f075a02547878f132692247c8138095264600f425083ad26923c4c7888f0f00f611d401783e500be13a427584ef01de283c9ac91bd16821524089848900e221d443688711152243446e89051cfa17e41fc926702b2470c324809b12fe032c4ac82a9130a05ba1d6c8fd08ea00bc58983ad0a1613a41fb890b012a2adc97191bd022201c2285cb1309162bf406781c1038a5074b6d95630a1523f603d86e308ea00bc04a8f131e1e4d6447e9349204e4c8c077891f87ee242c55b8071022642948de8155141e14bc52140ef894e3c4423a802f07ca017c27484eb09de283c8de8549022601c44368879121a237473e91690c861914352891f010624dc09380ee91fb3c4c78790a5280d1f3e3e78102914b41fc59c8475005e0f9445290d511fa120470290a120f610c49d3962121be32cc86d4e05831e23f659c907f114a435423a802f219623f4850811d00e221d4436887110de22a49d28905124a0fdc2748a0f20ae381476a81ad038241b483d90a702b2026c8ee4ed59bc6378423a802f00a62d3483d91e30525381677c86ed0b92438247ed07f0412378c6f083d31e7e59b40a588fd05220ec47a148fdacda170459c907f2196229486a8475005e0f9402f8ef90dc6249449190df20f621bc46284990c8e01c47ed83f6914b378c6f088a50bd242940aa48a59672229447e40fd81fa00340e848fda142378c6f08475005e42940a58f3f02aa04940e081c50ba6537c86d809b014e415c088854d00e223f407c48a5967241fc23a802f07e21f0c10490cb1bc6378479f966d1c0a38040d685c120da3b54154907b1df2056449288a502dd47d617a824ca3cf0814b6549c38aa6270a723c475005e388608e8e2115d71e7459043ad8916391c57583ad16264314497864f0d1d478e110940ea2fb0824a2b516b88be163a83fcb3902e641fc04a9357190b10c4aea85ef09a61ba4142827f26ee3214117927ca14b)))) (q (q (ReplayFast.packedGroup 6 0x16cc2d080710ad635fc0dc456b852e00fc93c9195038a26d42d995bd29e224740438c9702e601a41ef827d27ae02242298137026228dca5c856b1e2d16ce3039476852f021ca879325052e16cc0b98475031e2c4c7a483d31afe19d479145b382e60a5c04395bd29e211d401785a100e217e41e98d7f21ed16861f285b310d90a5e99280870c0e063c04381732b7a4ddc2f281550c0e16840369325010e08742f295bd29e226d448e803f192e05cc23a802f07ca0f641ef86f30c92088411a88fd1d2239ac14b8e4091fb053409b8a17130a1c4476b87c7192519261ef83d9007e325c9eb8089051e04dc0de8985130517e62fc81190c910a5e02f864702b2503c9a2854d25dd021e14b808707a60824ae08f131c6d021e14b8087232a0714ade94f1007e49e49718af528ee4d6423a802f07ca45749334297807e49e464b829707a60824303966d1afe570471b85c10e260cdc1c38795167238fc70d8f28852f021c4da83f1133646540e295bd29e2247401f927928ee0a5c47e8d7f039615aea7895bd0ad64dac97993711c8e4dea2b5c03f24f253c4a878475005e0f942b591e523fa4864659921e8ad715ac922928124ee391c938456b88ea191c0ac8b570ad6249486c92f5170647522b5c475005e017c1f2886f118a245c2b5807096af471c5c192e491fb46540de81c5007e325ca7895bd0dda17c499995692916285c2998e5e852f46540e2803f24f20f7c13e828305124f5ca3e829d1b9633fca1080ce810f4c9404388fd052d2bd6992894491fb021c99295bd2a1e23f41e986071afe2bd48ac8bc103c22d5a5e0c4751ccd2d5e23a92750cea45fa57ad5bd07e2266ca78803f192e4c9447e83d31af6181c04389b52a1e11d40178af507ee32140f08b5695eb240423a805f193632140f0864724321e9490f48fd810e4c940e5c8fd23ca07948fe4087aa1e021c0e586072a91072e043914325c64c94a878475005e00fcade8a97022e01c443a885f039604c45e0808902a608842f28e1483974c94ade847525c6045c9ac94f1136a24741f291bd24ce027c5c192eb02b24832043d5bd010e072c3039159264a443c10483d30c8e53c402f83e5091245348a98af510be444a0e5c1cb0262052c5e0c03f0262022413e80528397021cade91592b7a53c404389b5123a11d4017805f07ca2f0471e807110da2adc87881cb0c8e443a0e5c921039615248a54bc1aa1e00bc23a83e529e256f44da891d010e00fc64b95c917820fdc27483f90c0a1fd499285e51aea36040aa4d758ace44046e0910e9783242c5e08ab70c8e01c46ba91069783017c480890b11ba2adc03890f1022215348944087a64a56f4a78899b007e325ca8783f1152e021c1e986071af64dac5e08d7f8262052a5e0d50f152e56f4a7889b5123a2f04642950f136a53c43238dd89af71bb46ef4087aa1e2a5c01f95bd010e35ec098808b089235fc9b54e0f855a4efa6bdc0872a1e2a5c01f8475005e56f4ae48e8d00e221c448283f90c0a4dac2f28d7b011602240a982811c1d35eea878a972b7a00bc23a8e8d00e221c448283f926d617941fb84e90c0a21bc49294f1136a24740928e8f0d8e36042648e5d1af615044c74e8f826e179424589b529e20a7c0aa85e507b250c42c485390aaa1482746c1170216467a043d50f007e56f40438e8d0262022c99984491afe3212746c08729e200fca878475005e45ec085807110e224141fc83f70c0a13a4746898f024a022c0448e0f1b02052a707ce0f28f93a362a69276810f543c54b93252b7a53c44da891d08ea00bc01f8647010e04c40458089089208846bf933317823a34492896f09921abc2e0815307b209e4162828119222fcc63180d305fa166c1d0958c9d1b21bc45a807111fe045c8fd40878c8e56f4a7889b5123a543c23a802f07ca021c3638e8d07f20fdc30284e91b0237666ec81549cbb122c2c387bd0d0a1bb401f8c971cba09fc0294e5d807e01a49eb8e8f05152bd623a802f07ca23fc1108af50515376654b847507ca17042f284c9124646cc9b08fb1238d360637689b529e200fc1ec8281050e4f5c0448d81026e0524a188dd90a721484530c70f14c1021e323950f152e4c9401f8c9729e211d401783e52b7a021c045808926661fd474683f91b82181472e947d0bca09e40a940878c8e543c54b9325007e325ca788475005e0f94ade80872b8e1fd46e094071cb93a3e22981c5037a51bc51b8c210a7139768b393b1242d37063238475005e0f940ac8dc11706472c8ea91c71c331f5436785c7084f17946b04087aa1e2a5c992803f192e53c423a802f07ca56f41ec83df02920b143fa8e8d07f20fdc3028087084e43cc11a92291cba4ec470c442789d2112422b8dd90d1e2f048fd81171e01021ea788475005e0f940438dc1022e0ab42134e8d92162adc03881171b81399e90e867522d938f68938111023a43ba707c2790295381674781e11cd1377e3dc917d19fe1fdc42785351095372e6be96db0d2132562f187b7109d321693f910f2502593c9384087826e021a57ac03f011204c4a7895bd190a2bd4b394087a9e200fcade8131010e32146e58af59d1a3ccc71f8f3d15ea383a642ce8b1c7a383479d8af51e612ce674681e11ccd2c4e88881e122052bd632393b094ab01c44d0d3a911fd1ece3d99684930b) (q (ReplayFast.packedGroup 6 0x128c4b941658062059211fc46b047d46760329344a32f128cb2a42b1895a0ac28bfc22f130d1f6601f81310fb253128bdc507141d45b62cc92eca2cf18b428787e327d612dc99c515d80b64e4ca6f817f018945661ee81549e570f9ca29447d88fa3caa818d031248e076c947421184221a4a8a5c4570d1d418e23e9062a25b425429e51298f321e7c97a508383ea420a893c119279a286a889d31725321b5c98d5111812640f2887c11d1ae9441e35b83b30fe1440e049911aa2030e941d88152a1e743949fa8d73a1ca35ca69bcd3727ea43948794d379006202c3fe8d36a1ef0ec41254d73902e35ca872c81d100e4392879c8030ff634ca872c8131ae143661d88c209d5f09f41898db887570b7c1e383ab1d5d245e017891700e141fe218805b0bde134c13f819b20fe266c12150a79bc23adc0498daaa0ff0e941d89646a0f3024c858506d84fe56da831c42b2c713f8e3db94e89ee7501ca768591265d20a62af806b07d620a27a3ccff0d1d3d0e03595149e5710b4b104ed7826a45520a0c1410b753aee2ef92d29d631ee4a3f44d18dc21342475c31d2d6a23ac1b145ff834617fc31b4eab83ae54da74cc08701dd39c642191989c9b204c96a4e23856655dc0d94d6585fa02ec15b4c8b8eae17d49e04c37853a1b0260acc15191630dc614833d185530de1a78343186d34b66968e231a52202c6b24e239012208469c4d2d903a206c4018d2c9bef0afc0c64c7b9fc63dcc0878f8a98e34f5c1d8808a8b571dfc19245a78b56169c2324c6d83120c3c6378b25240122f62f196b29137226c139826118d9226e638825d18f503f644d88bd01f9379627480c09b6b02546f04b138a0e397a152cb13012a378404382a51a1b00fc17482e71c860914680c45327ad0a960438b13013200fc6da8e2329e23ac42a68ebb20da418c0178469097e12ec56b8e71024a34040f28e4d00de3a647a182a50c163aac2e18c1f2b8637dc2748e5e9a030a8415380c523b133de02584b5082d2c4e6d5906d20c6379404b8bad1fd61c7c38882e905ce0b7439282eb05460a8428695c516263aec795820309e239a4b318ed70f9a0ab46868cf70f3a0d047a383df1a013796ae2906d20c612fc7d58de4a0db28dc8368de5012a4d046d8506da0da28dc6f0506da0da526404a8daa837f4e940df96b4a0db28dc25f93411b29418e77490631d360264ae28d9aa0c753f40438d9b20bf02546e7504785460a841e98209070140be2af82a3054e3d227f5c2a1054e03127a1c20f1e853f6e75b81db1d150a9603482a5054e0facb414fb18c96122cac24fab810e01fa7a5c2a30542081c1e983809e9304d40844f4385460a843e183889b6b0a8c1538db49c9b3d0c72681e11ce13d0e0f681db1c913cfe4ae88d0946f01a451b4f3d8d1218a2798c8a702dd3a460338e909e53107c0774203840622ca791c15902eb00c40ba4f01840a22ce0e088b29df307840fb8e769dab08f425d864b0dc61afa748c3eb054a0a9c9c34a37807e28da747cc3f068e30da5c1c02f08ea07940388b8310da00349d290a6996707946594e8d88f211d49804e6b891653843de86909ccf0c749274e5d8e9e1c9a649c4731925192623a86489c9716f48894e4188d6576c49294d09c7f081c9f04dd982b201946ec40c381860fda48bc91710e138de2f187b709160a7cab7868e9c2b11ac86c4ddf813e470a6ecc09f063a216445b85b29b97077c18e85b2994f11dc653496b88ee01944b54dc18e960b32043c0871b0310bc4cd40879b02021c7734a5583c229522d0c54d239a4f4421b85a09b0338dc034803f1b0228de1f48a369b6b04c40458455021136060438ee49af711b4235930e9aeb00b4b3e4c9b88de11e49a44c9783c24732649c47b08da3fba642c125239931de21788d48bf317e47d281e923bd17e60fd85f897833fd489a930d235211ecb684ba1950e05ac54c49838e3a1f1a315c3d31afd17e60f18fb68b6705645d04175855a05d22cac02d005643f2055c117055a4e6c0384087a64a021c8ca854504ee01ca043d50f010e56f42d98db51b6e02ac8178faf007e1654a5d80888b6700fc2fc943b0c562a9c11080870b663eaa315c087201e02ac63b8983010e40a47d594f1010e18aa5abd209241d2c4e7098e1105ed26d620f933e8b2b16547e2462ba78a241449386cb037207e40f18fb51f7e181ca688fbc8bf302ac04390288b674e547e041b9806a392a055c0ab29fa021c4da40ab837253f404395bd205646540de81c529fa021c05584690c9236946d185e52ce6285c13e815281570fc40b191950156021ca7e862b2b7a53c448e803f192e17e499981370b6502ae0de81c5007e325c098808b011209dc13f8b1328fa0a7415380ab0e8e0bdc38a86268bf323f42fc900e9627115409881028bf317e47cb902100c60f942a68b1311ba2ce63238fc09627248c81c902c95eb0fbc225845d0d2a48ac34949b5a64a3eaa4c1c9b5010e23f248bc90507f923f6807841f200519262348471201517e6367902c8b6736ac6d789b28b43224c9c6456b8932125c8124087a516021a14bc10b232d06e625791f6810f05cc01f808724f206e47028f4b1c6d06e614b803f1336021c64b817303720f4cb36814b0a5e04dc72f8f37297106e601784752b7a05cca788087007e0a5c93c9195038a) (ReplayFast.packedGroup 6 0x33cc676833b0e625042639c30105460a846398ceb199e331c0ca83410e6e388a639c2a30542204c72692f50682330a635cc6b18e6393463a5411832a388a853d40116d2429a671c7fb0ffe338aa00c5e11e1e0a9432a86f6946f183477245e1946e1ba42f0928b214d3a6e8748ee4946f28dc2f08d859b0a3a6c91c8f0ea4c3070496b52399b6a36aa74dc0871d3536166c294010132504251bc5e105d20b7415082a70caa1b8c37082a51b2a368c25d803f146e48e4045812523fa498471891cd018a381a2f0c5e10caa1b84a0cc2a51e1d17862f09419095a120c218963897bb10c45ee54199e1e025c6f08fab146e3b92a08cfab146e3b722f0ceb70dd22eb438887230406188c78a8f271d16080c3638feb0c823a44a0a8ee521d2182ca0885e1006a37aaa0ac42f20b550468749180a81f3d2c7604b0187ce12845804e9b9f5628dc74d540b895a418aa00cfab146e366a9fac6410c1a107c2f045478b620ed406f87f30e3a14821cec39d01a650e207ac0f50a8d47fe30d91fea7df4fbc91681e91f954fbe0ee81f51f6d4f568c5810b22394f461f683e90896163428653cd8f261eb29e1c3e908961a5431453c1a2d62df2118c77f04614ef64c58764a7571cbc3b24cdd99ba4eaa9d8c3a90fe54eae6218c4b0ade316261bc64b186d4e9e7c68ff1021e3dd29d1d565048d43960878f8899cb43940f793a299bf0e9c1d2917099bb3374672857119bd33762ba857319b9351603f929a9883351462053a383ba3e7a9cdc8fd1fe9420e84190e48b6f16dc9294943824e250a8a8c48127bd446e7bd913f0132446a7c2d1510226043c7c25151a03e042c8a853958896117434b4c49890e1022620cc55188215bc624432787320c9a2cdc59b07425b0201cca1d007200a284ec4532cfd023e946808f25e1317e40887ff18bd023e0fa808e9a8b35142b885731a9535166a285751ab140ee881900a887340ec9ca909d08724e6c04b913ea13b427404b92e2a73710e4086809723714e56946911b021a462281dd3952076025c946811b022a439a81dc4392076043c8265395a5c6046c08a90eca71b4a3408e81151f114e1e224844d0b7536266c492eca7074bd497685c725c53186121950d048931460f2940e887b0e940d2843c989f20146304c4d989a313c3fd8c50a6734c6c74c902c92b74ce440787fb18b518c64ad8630a6f7021c7b18f939d3242c271ecf971fca045480c4c7b8896116c2c442979f2631ec71e8119052d31ee7c98c7aa38f044408e91c6a6e344ac7f2811925c945ae227916a9a4334841b0834d1931348665e83491a414d8eafb8ff4a68b1d6c3ae884891df4cfc47792f0a67f1e743cd930ea673316462e880318c149560f281fd24a94cd61f4932d8cfa18827dac1c91f694ca61d2875f034e10f27dac34900de3ed2992cfdd03ce3eda7c9d3251f263dac08a8f7a9f2704347c95325822e38f297ec5750ae62daa979c79f24514bbe9a49019265a3ca498643338f0e0cca973d5ff1ee1440e7e880971ebd410e88190428d9b1b34461d605013257ba366cfcb252a02548424325864a4a743659294864b1b643669308833b11dc23d8ff0833306740cc4231872e09540e48231064a23944614e8588da3a125ebcbd710b517469b185d0a50f150c2e19286a2bb0c5c0e3496980b64e4c4b4915c8caf150c2e1847109e2528c4808907120a1e949e489270aee195c8e152d38cf61f2a964c6b704894a3e3cc8b20a50f0464237802b083e13c4ae149c38a06270a939c47507f1491e2388674a45703bc7f2466791be4e0446e85bd1202199c2b783f4a4534b3c0b98fe491db05fc8f24199833200a2475c72d0ecd0d8e0ac831d11d60d8c12c8f3111d91e263c487eea44b1904b32522387ca11c40a2521f805e0474a7246eb89021baa487c19b049505de03484bb278505c602d81c5037a05c409f813918422ed44d94171921e054c5a68054800705dc0018170a437183498652198c8e54a22fed1a9063a494a0b0c5fd02c11c86390871b0ac9485e185924a963311cc9e29081120e111458c5081806a420278cc70b0e3618a2633ccef00fa319a300c02702c21c8438d86011e3112a61f584a908c9483e9e488b8a41305ac2444b45a5fa00345a251ff87d2553ca8551fd82622b5a8fdc0fd124147dea7685030bca3cb427e8521289614e241cc3a707c110b621688391349479e09894ea89a312042684b01807a25aa41ccb0109f217bc831805b297a0d9441c509b822a00d4a5184f1213511860ac847308c125e64ad89789fc309dc7f051e5861e5b6a86cc19b21b1478e150830f05ed477e1cc9414a3bb20b48834cf586ba0d2c67a515988aa115c3c950e5a832504267ec33d06ae0d3c67e4fa39a6e4fd48728d34831f4bc40c78fa303c63ed24a1c471128541262f89158a06341248184d378fa234da48bc475122d3f8e2458fe289a312b42684af587d22bd24a3c471128d4766236951ea3ab1b649d151cb88da54826f9c4711be5472628192c89def1b6477b4f078db23c1a8e1c46b29a10f3e10083ce92670e3c499510d87ce4432560c471158113662a184d8a367075cb434e71862a39c26b2c0a72a5516ae39e8d6487370e6c2d54d7b88d235ea2cac02f0b293a362378e8ca2fb1bb48be4085827e0212276c47109d93c561528f1492e7))) (q (ReplayFast.packedGroup 6 0x59e43a687490a12148409a907d0b6231bc42690e907ae0a5c10f8fe7183106662f7843109a606642168de990860552500d08319ca40a2216c431033217bc26980df04f622ec5da853f09b658c4813852100aa41f48248b248333037c2f7843100b64e4c5da8a01085a51bc29f84db2c62409c5f184cd0a421434225813f0332478c06249ef8a6e27bc29e4bb58ec22ed245dc4552c6904f609e88ba9bc31ee415f820f2cb536d61078690845735746af88131a4d042e1158db5021646f26dec09320a536d623f810b022e2f7404380950c0e413260bc6b310992f760858099231911fe08c822b021646e404c9189010e025482a422b82160464059806d045611fc14b465d92de35da23fd28b0bde055482a83d301264622115c47f0bd210c4a758c170cba2f7402d815509a611541d39603045644b26d8d19302e64bc26cdc6e32b11364e05e94ae9b1f0c5c29e46778cee1a1c2324d4b9cbe24fc24584fd2996163a685c7c3278133ce1868313031533b622e844b042633ae60586948cd719040f1866a99d3302c109939480af006c02b4ce7889601da66ac20f1bed1ed63d487b50f59304e29a8b2a98171ec43df87ac9397027c2a484f12946240448393a511024f24730477b8a9e244a197cc0b065e304a383c1970d5224e2095c399139604ac45088e88bef1ccc3bd85f70e0d199e1f2846b0ccd334623585c30a864e02667c42f02e317640b84ccb83de4a32664c8310fe1331e3be8326998b310c61780bb17dd330e2ae87df22b216ea65cc8e11dfa13b22adc4ab0ab6119265acc71048932c616f824a90ef11ac43b84c8993f1814a5b4c878a8611dc9cc87990b8a55b44b34c758f3e4bda2c2c64103ce40222c0c5850b0131ae18a919898471cbc26b897e97cf0ec49ee49af8b56510c1684937926e26ba070c7452d55036e07080da96270dec41d83e0954f254c468451581aa135c05d851501d7511407541b38e7605acb1381b2934b1e24a5686948b67077c2d94963883a133a490c49b09323d9a392c3df1d751c8e34782050c4d188e0328647093e24822dbc62728f90bae20e80ee85d3079c0ac860d0c8211cc9e29081277e24241a39224840755140774165806e0ba431181650b6e366a0b2c2e9006e0594311902f1c523adc76e8e79010e373c1018e911fd62eb4a078f4b1db60bac77042e985d20a94787862382ca09ec31142e982ca09ec174862388625672174c1651d6e40bc0b98dab1d6e05cc04382031d223fac7a58bad05d2375474086231cae38c47038b011e050ba638880370e4a143439186550c523adc043860b05d2380c7298e2d1d8a426c77942e985d236f46f88e0b1bd237ec175c03d022a31aa174c47305d20b9c16e82eb134a3a1c72d896302b2078c3068e0e934b528c48393c9134a393c5f381151c2d2696278827b054218346a48d0b055a131c4a38e2682cb2a9c0b24657883e195a0b2ceb702ca36ac2db8173283116de75b8087006e417c76e41659d6e021c01b94fd1d223fac7a58bad1e2a059476e8dcf1dc63b6c7708dfd1cf23b04236806109360f9c2e1854302361e7c320957482cb3adca7e8f150e3e3d2c3888bad0f9a00dc7f587250a1a1c8c0b286291d22182c74d89a518464f1448488a91da6383438887250a1a0a8415681751a1605642db46239b463a447774165806e3adc78081c11e7100de75b80039626021c2158db508562a9ca5e8037204e10bc02d81ad2af22de438f871105460a847038e571dde0f9c00183d3070a411c0aa85f10f89000e5bc8f03023211e4015805f25c63be46ba82ad10ea21b443888a910fe05bc001800d0c0a05942748a0687ab17741ea448d8a6614bc429442b8c464d046d1842b0c464d046d1827b091931ce451816e98d72f9c2a4849507ce0a94236896b2c8637ea5f3c49507ce0a942368e491c9e3ad470b4623a4c20a9432a87230e2236ac3119414954f17bc13d8be6946f34dc8798d3a8e330524045427b8e323adc13d8aa71e6a07d451b8daa954f1c6413d81d50caa0a947ed8f0f273a36aa51bc27b11670754039471984f61c643778a3711662a9c6d881e31b252a9e13d87190dde22cc0b181fb1c0922ce38c86ef04f6075455388b31cd12a9e51b827b03aa22cc5534a378e32519c13d471984f61c6451b8655054a3a0472b81e129fa368a51bc71904f628dc4d2c06d0e221c8c3118f1503aa1c7c3928f4b27c24ed474d89a51fd614343e68c2303c607e473b4c239c9e37ac72d879f09e2352a51bc7191e2a09ec51b8aa79b1e07a47244a3784f63c540f181fb1b2526967288d9b03f2503a38cc27b03aa22ca13dcaa7010e09ea2f0c4b90ba604f4585427b98e62a9c2f087230e3e1c4417382dd146e1bbc37887190fe2466413d88b30c46269479a8f411d3632c465c8cb50d52201c6438281193d09ee51b8aa70dde3cd413d8c731bc208bc745427b954e0a14143827b146e178438c82e70e3e1bc43f886ef18ea058c10087110e3e1f1c16e91991da631ac6114c758e461c4431189a51d360b74388919919aa339c67488071e8128de7879239154e31cc3638203175a0a9431f86550e461c4431194151fd612247938ee51c1a28dc8c04c738bc23cea553c5e128020b9c85382e9048a2a9a611c2a3054233146658345184531ae15182a118d60c046398cc919a2) (q (ReplayFast.packedGroup 6 0xcb47cb8cb905564062046c2a71efe36bc30f8ff51b5618743028fe5011a406423884f109da046c4808907121a4f241fa8f9700d6092438e864f0ac60feca848fc1028240842a19223055e15e4815868b0d02170c2598e53201d05067fa8471026a05042e085df0afe1e748164141828216e49c385bb1ec6143c41484ab02b90fee302861f1fea0a9c7bf8fe5011a40641fa8f970492158c327806b09da241c9e4811b09e211c46d78dab0c3218741fd9021026a546c01283fd0f261f7c81683ad201e1204255846487fb1e5433b87a90afe12ac81685c9201d0fee7e086050c3e3fd41538f7f1fca023480c83f51f2e09242b1864f09da241c9e48901023611c49118aeb055e40ac81686890fba1e4a124c6050c3e3fd41538f7f1fca023480c83f51f2e36bc6d596570ac236bc302861f1fea0a9c7bf8fe5011a40641fa82491f2d0fd659c8cb8875b172483842af89da241c9e4811b09e211c42a18aeb0af2330481685c30f2a1bac807408d9b5e36ac30c861d127e023412482ab89161ebc4f34249815e587a046cdaf0c3218746d5893f1fca0a9c7bf861f0c0a3e5c04f810d1672092438e864f0f5e0abc48093a501ee0494155941f01190abe7bf848b279e3f0459c810d09163fd401983fd07f610d421b95f1083a244c2f483f5277222647ea8f6310be07644df42aba74a2434489854d2042174c58585e10b9e16e42588f630a1e0576801939b22d1023612487af0c9e1ddc7f28f9716720a9c7bf810d013e36bc30c861d1b5624fc245861f1fea00cc6d68da90c0a1e4c3e881992be2403c1d689091202241c4ba93a51102244c07b877b087611142a681252042174c66187e90b0e40b481584e90d9e02fc060815d0d561abc06982af0556023480143ad80664f3c1fe42499fca3e5c59c82a71efe043404f8daf0c3218746d5893f0916187c30287ad2cae3f0419a82490bd212a41d684570ce65682254c5e91b5e186430e8dab127e122c34484f70b0d0eb61d690210a3212a42329003095e12b47b1917f2055146622c8a890f7607647ea43ad9662156c7ea81d9151109266d58daf0f5a3dfc04f893f075a24049d2891301ee153409290210ba6122c28084e70a32173400e85b91f62092429c4b39863a3f021d6d5f11fea00cc1fe83f909d24e6c2f2944907590fd624082050dde1a52153c2a70bb20664a78900f07ea3d8a269cc6f2bc90fd66d78dab012e3f54102927909a60064020804322023a2417b42a78c3e3fd43028d4b203211c41538b3919a213a41fa8905124e021c7ea90211b5e36ac4cd8199111a10a4807902b123a170c36984c899a32ce48ca8183019d2ce60cc8f6320422ce46a590189673403c30f84a500c23fd41f28daf1b560a9c04b8fd5040a07045a08e9520561b1c59c8cd09a9736bc30e86190a06352a153c41d13360664abc8f632bea403a057c2a7015e595a72bc49720712a8e8a485c5228111fe23f8aa32265394e2568e5193de46dc35d4cc188e257842764cab907631aa273c50109cd20964128cc1195e200c6554e4fa53a392619790b49c633e4c8474cc19012206c6604825997632fc4028ca884932094a1882df049138b6176863713f9389e31382050c411ab624f86ac85a70b4c49c4e238f021cfc41287c69c2f11fc8728fd091d70bfc4754e0f8176306256fcadf1b251cee1bd883d061a0a046dc44b995aa204c56842d98e56562c3b382d729010ade0358041240106ce18594a709e905062af84b90281039617e873b02d60adc0d988d305b2219c07244f58e5e1daa0e6c4d72496073427a4e0d8e5620443b34e0b87460f8249ac2fd016e1cdc1af8934926324c444780e6954f0acc55386129c0f03541684e0581aa2cd2701c4991d0923b61bf88ec9bf709741c883c492f30c4c14183e08dbb05fca0e405d8d3e01744bc86dc9bef0d943484df18e8239c26f4c30b100a03549258885111e50244cb85130dfe1d9a090d6c7024222744744ce58e8631aa091c1210216048a095c0f302553076a40876a98330bf4b704c118aea43ba5f1c0bd017227221cec757032e0e7259ac73116692f0606985da8a3b529c5de4425861a0de41f0404d884a14745e0804d062a14f25e0c13f075216e24f7c6bb034e1b0245dc4870c3e1a4a432c7e30dce4fac29688508dd3021c7ea46e5890e100a2d8c5ff0c6e0fbc01444d58722064c18081b489a7070493c8b4d0515120e987921b240910b694c822324a50cbe111822924ad06662f7814d0bde10c4269805b033214f46f489ee811f023c81881f32c1d066609285ef0862134c13d84d500b62ed483f80df03321c3c386963117c613348a8848311761ba421682190dca148446681350b621b1437a876f0a7e1d443a48509109a0f5c7f392f1052e0cbc60e834718211b96218805b01be17bc269827b176a066438788bb0e1a1ba437288648dd317bc21884d304f6016c0b886e90a42427cb3c486581be17bc21884d304f6016cb3c8b93271d1b961768864885b409c2f780df03321c3cb18915108622ed402d84d304f622ec83184cd090641fc26a86e517c61c340928521119a04d42d886c50dea1dbc216853f0a122f0245dc0df18de409c09f85208dcb420c672442d886217bc06f81990e1e58c4266848322a22f8c38684d304f622ec02d8bb50dca54e43b7909f0a7e) (ReplayFast.packedGroup 6 0x18ca39dc313004e1cec0c6906c93430b849f2492f87de0fac59f88cd14d5227e00d8052905329f44008a7e8fbf11741f7845307d638b23bdc181038d1dc618b89748bab17543f947238eba1e043d646ef9d5e469c84e46eb85fa073605d81cc8d5729ec4088a70897312e455c4699905229f2254d3d70ce50d9e1f783e9004e1a64105c7410c4d013602686ef07d253f43ef8ff4809b093c254836702ca0fbc22e844b0042114c391804d0d26531c347820504161aac0ea8723049e05941f492cf2632494c244930d1fea1bac23c811d0d3e26846ba46ab88ba112c12784a906ce05940268693041608141fd87230042114c1f794c707d618cc1f483e317924b3c98c925309124c347fa86cf005a11e49828cb316624c4a026c45d08960fec1b386ab0d2a2bd439184a907da595c44f804c8e470fa4773404d87f60d9c3558af50e46117422586950f5e0132391c027289615861b28186809b117422583fb06ce1aac34a878707d60fbc31984a907d217a402687230ac22c9c967834914611c8e5e6880317a115861f4869d263101361fd83670d5617a422e844b0d2a1e1c57a83eb07de18cc25483e917aa2f245f08b1b100e2d0c3918acd04fa360c03b94a5009a1584511472383921aa492b46ab87de0fa471386890e8216e44c186ab06d619ce98c9253045e42c21b5cacd15a2203c56a436789520fec22e83e908a60fac37195e70ee23b941b38e51113e1c8c34585b90e1617649d84367937e0fa477283eb09524b3c229845d0dc6579c1fd845b08960fbc01080250d26531ca36868f03aa082c98696db09121e547fa856108f235d443a887311e24f241b58b21055a4c4c89a877b0c6e0bb4497867306ce3d242fe477b88ba114c3bd86ba937f0fa43b88ee50952114c22e86e32bce0fec22583ef07d60b8431b86bf0d761c8c4c1889f0e961a4c13c82770631260e22e844b0d2a09e42dc472388ba112c1f783e90f5a1e0439186948ee3114c22e86e32bce112c1f783e907d6512c4a3897505c20c5c3b886370f5a260c35d87810e45260e22583ef07d20fb46c1862729c125d622e844b286246643a0868e928f0b743889198913f117422583ef0042114c4818781291112a61f48ee70412112c1f4801b08a612a4377889f04fe01dc9eb8a9c9147025485a47e98fd22f3a44fc01b28b212a437794fd11330fa49828ff5012a4dea414ca6b102629ea3f4cbcd10262cfa3efc08707d229623ddcb2b16c2204c5b144a9849e0594254477b804a1e04a1080ca8dd707541fd8bbb0dd62d0c3bd8bd5100e2f843c0950928be19cc57b477bad521cfc57b87ad0f0e19ca375c2830b2229e40b58af68b7316e45ec8bd510262d0a355c01b08a609e49eb468b8d162e9c5d5880f1745158e516856314451a2e3458bd910362f92345c81510222f52339c3fb06762a2c58d880b103a2c9ca148b1e86d71e541fd8a8706d62bdc405881d160650a457d45e9955a2a844018aa48b9b1734405881d17d117864018ad88b9f173c405881717d9173e5f0880117b117365a78803168d16e62dc8b4b101e2d1a2dcc81d102e2f922bfca2d0ac7203c513456188b60fa4012856127c64b3408991928ac3116c1f48025023a04449f191a48ab7006c02a4519833e18ea27bc74b031512ce5708347160d12c625881f903be4a12258d22703ce47aa19ec4b1067a0d0455444b1951e0d2c5a544af895e2a2c1ae8b22895f0d0c1a38aa8895b1d7c17882f50eba090c36244ab801a05ba21bc9c113f602dc54343fd88964fb21fdc3fb00da0ff21fdc43707f64b141f4933889531174225820919d50d8e18e815906c609b412e816f2d6a228a240c5930a4110de00d943a886b024c86843fb87f60ff622593ed20590fee0cc809926b50c86086832087eb4f2c2be432188e200cc4e542b3941a2c1c1a68b4a855f121c8ff424981aa0c2cac9415d9f223de4087900a82b71b5436792c6828b30c4617880f18650506747833b06a630ea096c48903f607e47f240a3822e35d2046c70f130501361538cfe807700ec810861f1fea0f9430282a71efe028c80c84ed120211c40468fc1028a40ac32584f1120e4f240a08905124e24b42a1861d0c3201341078daf1b5604b4224844d090219fc80784970b86251c7cb80af11ea040c09281310b461f447288c3713de10a446a88628283150c3ca87b90aee1714816412dab121b1c370900f2386409c9cd40a38c3e023430c961d1b5e18746d58605054e013428095e2807700ec7cb808d1b5e181430f861d0c320a9c02680af29b500ee01d831b011a0a9c7bf861f1fea181465c81d3203100ee2c9808d0672187c7fa82a71efe00cc1f28dad1b52058c3028fc100ca0aac7cb809f03a6406427884ed19722b042a4810f1202241c1908cc1274a220405f80c101460bf439b82b31196227ca1c812d0076056c42a404d841e3fd47bf864f0f623f04032814102ba40642768901120e22049e48249204215743c987df0fd240b48158647009a3e5c155c1352b650136278847100660f946d78dab013e15244a3810f018223742e085c90552127c8078383009a400a124c92d0c9e488c81582490f2611342b1947f1f2e40b42e289468493150c3e8878b0fba40b42e289471f2e37bc0828f63024a12942d1415d9b5e36ac49f82aa82833dfc7fa831b0f22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcec59c4cc385622834660804d07f60fbc1f6875b0bca2864410880d144628c413d87b31c4533061fd845b08961634516858f102614c45134c3b8506014a61bcbd517c21fec5ec451d81761472618c80517a92e8622d874327a12d7e6fe87b2967301f484b44f7804e1d1c27b4b3188ba114c1d28e6c9643197c54c4b0b954a203c5504ac18512014a241c0d3135d0ac602683fb08b6009415883fd09062b041e986fb16160de41b7837d020e17bc22d960307d2009459080c508fd2c865168a2710222862585c04d05620f4c1f4931707fa4fbc1fd82b107fa01341f48ac1262e0f4c37d827b08b60fbc1f6802513f62c2c1b881071dce3fd48d487b302264c32585c45b07d2580c554879926192b0615883fd009a0fa45608b0b1542288c0378ff707a64fba585c2b1009a0fa41e9911295eb16b45054ac189060ac41fd845b004a0de41b7837d020e1a2c2b180c507fa116c1f4847f2c060f4c38c86cc9513179423f4a7f804a0312241c2b107fa01341fd845b08960fa4012944b18d60c54a18874309060dbc2c78107019a11fc5608a7f1512288a560c483009a0a1c54ec1990df5120e635874128960ff402683e9004e063424185f98bf24c5a53fc44b08a629fa241d44b18d61d04013818d062a50c45548483153129fe9f38535099d120e6358743062a50c402683fb08b6112c1f4801b262e1e642418587137f14d402a499f87de0fac4df42b18562013444f83ef07d6233437782890de90ac61fd804d07d229fc544899f262e1b2498c844b056129fe4cf8a7f0506227a53fc04d08960fa403b8a7f1541267e02683e922262a741fd801b08a62b0457a8bd90f965684366899f1d5e014a57ac3e908a61e6c99f929b1fee568404c930695830fa49674a9d809a0fec22583e900ee2eb4b2588ef17b12a2698b86d5260929fe968932503d2495491e4a7794fa2f0c9048afe94cf2eec3328bd888ff11fc9d34a5994b2299c5d787fb1755299e402881117d929665f28be90ffe2e9a38cc01b08a61c624dec3a518c12556069893492a31d2428646e196ee2dcc4018b7e8d6b0fbc1f586b521750b3e9718e67234506de0799192836306dc16781b082d32e840b3816915e1013602681ad113d1aae3558bed101a2eaa355c81910022eba308c3af292d17f63558be5103e2eaa2eac72d0bea589430844a997d220045f2436787f61aac40988012c2e2fa2197c3fb16962d1c3fd8811169e585c59b42139c9e084c197822f2459084e83982252109073655c8273159906ae1fd8025018a0a5c5118a311006289a0d3c5d92b0d01361fd81ab039a01340d383b7062a0c4c1098a5914f9069e1fd85b90ee229e4535881714f901360e681ab034e01341f492991dca3b9c1fd845d08960fbc0108453004a240c60592cf0772084c36893190d761e04a2f942109522b84597836713a112a61f48025062629a453789bd06cf032c5af421394f20c4c5a141cd809a0fa494c8ee51dce0fec25481cd18161a1496785d507722a3a0e6c4a904264e540e682f986ca0d9a0e6c3fb009a0fa494c81ab0bfa4e5417c83ef07da1a64187877b0dc22d1c5708a8f0e561fec408835d169e2cdc96783831416507c2d4874d1666073459746e19026099c55245fd9696099c5544213895206ac0d3865507f61a042fe8317061e1fa41098be517862bfc39885f50dc1084e0d584a90d0217f418b83fb04261aac5a3886990222cda355c81310322e9a109c3fb095206ac34085fd061e01341f492990d56084a3bdc9e910262742355c3b915c20d7c506421387f612a40d381ab0d0217f418b87e9061e01341f492990caa4b3c1098ff5012642c43558b3b0bea2b845a387370dc318444a8898d17791aae02683fb0036114c409880117d25a349eb86b70df117f60d582f9034e01341f492990caa0fec53b869914d629f453a944b077220642fa873314d226f453886110a62255453788690ed112a60d5801b139d06ae0d3804d07d24a647728ee707f606ac60592cf077212a434285d514ca2a3c54d86ef1d5e469c98c8a830d522ab22eac3e91dca3b9c60592cf009a4a640ec925289530fec02683e925323b947738c0b259e0ee4a1884a916862d1c36d86d10b9a206c98293190f022cdc3ef85d489530fa4967804d25320fec22e845b08a600946dc83e10d7e0e9c1d1931902121b442fe8b1a8357069c02683e925320fec22e844b035625d434a868f0d1616e425482ed0ef62a22254c04d07d24a647728ee70036114c1f0814919da022c25441ab8d561b840d586b707d2013494c93051052267e00d8d0083570fa40d586ab0dc24c140d3804d1dca3b9c84e906d111a0fa494c8829812e42c2355c04d03321be2254d0791fe910b61d995008357069c02683e907f6006c2298a7d085a1a64535919910521c2c8ee8a67035612a2216c1a7009a0fa494c8ee51dce0fec00d845315120f8435586e103561adc53f87fb0ffe29ec5388df1029233a404586cc83570fa47728ee7004e006c53381ab133e10b485846ab809a0fa494c81a715120fec37c9319153a29fc3f894330e1617748cc86aa953b0fec1f487ff0faa29c42ec9312951329dc1f4801b08a60e941d483a714ce29fc84e80910d52392252cc80f14f5069e1f783eb119a18dc0d38a6707d2013400d8453085a4f5c85849bf8d66) (ReplayFast.packedGroup 6 0x2bdc05b89e48567116c225858d0a62163a0f4d44b024106de0db8bd910422eaa0dbc81710322e8a090c091056201341fd845b07d200941bb810703d20acc0db8b1f05360e3c19f847f0b7217f45f29317133e0ff43cc87e90eae2a24059839b024203cc52d83b52c2e16b40a386b70ef6034425c8303032e09749fc447f856602441bb81b7163e0cfc0f4802508b6041c1fd83e90ae216249c88a5b01e638a439186110e961f1a0dbc2b303d217cc23f81b7054217e63a587228be70acc1fd8813056602441bb8b23067e0fec15885b907fa09ec0f4875d004a116c083804d07d246a47fa92cf01e6042c1c3838514be44d41da82bb057e2b2c9b342b383d20094048845b06ee041c158804d07f60fbc1f483eb168e2c1c3a9829b0be616e45a582b3262e267c39587970f3220443f48b371c9e291419783b50a8e16b434d86b716661fcc25c870b032e188459d85f512724bec98989590a2225fa2f9c2b1168e07a402683fb1c461c8c3a58e2688ff17e453f41e9804a024422d8377020e0fa41fe8b5f03d229fc23f41e9856221a45af8ae1168e0fec5a787fb169617cc0128583019a07a25afc3fb056221a41fe8b47169e1fec5a585f91c5921a61fd82b10be612a443485e516be29fc0db4b5f804a024422d8377020e0fa41fe85f908fd21a61fd84a9056217cc2e680250122116c1bb8107009a112c1f48b1f17aa0cfc13d85890c221f1c1bf8cd11ca51f1e1f483ed19d21d2430aca7f0a19184604883ef07d20fb40128d4b0b061ecc57d80cd16ee02f46ff4589812201341f480250f96352c2c18afb019a2ddc05e912486ef0244158804d07f60fa401285890b9a17cc1bb84a90f0e1f1cb0c80cd036e2ddc57d8bd5017a0d446768b5f22490dde1fd82b10b1217cc2e68091009a0fa40128b4716862d3c3fd8b4b0f0e1f1cb0c8ae1019a2cbc39881e9017a1f2ca43833906ee185459d8ceb151d17ce66085f28b130ac41fd83ef07da507c50586110b1217f45a3886916951626048804d08b6112c1f480250f8e1d2406685890f960ddc03b94db08fd394e03b847e8c2339243084e4f960e03cc19388e9113a048a724c45b004a041c57a8102895312a4409880717d938b615883fb05421d2c3918b4f100a2cdc012809108b601343e3810715130fa454445f9809a0ac41fd844b07d239243e5837f057e38b403b85f9100e2a3a724c2a10e961c8c0128e4f169e20147248b369c9f0a843a58723004a3304724c583018d38b6150874b0e46112c1f4837f057e01dc2fc8aac9c4f29fc04882b1009a0fa41f681b715c20bfc39881e90f960ce45de898d287e364c4a88b2e83d30fec02682b10122388c0f48b4f100a179459b4e2387d209ec7748b430dae05920f4c7810eba116c22583ef07d20fb401287b30f5a1d245978589017a4e448928103068a224458341b787f60fbc1f483ed103e201c40e81b70e9214342c18cc117461d743c0827b0a0106de04881b703d2360c6f8c09108b600943e081071bdf536c5054daba4a2043c8ba41e98122112c1f48cc3009a0fa489b87cb08b6112c012810706520ddc88480771eea536c0f4958715591f061f4844b198506de048845b08960fa42c487c1036e44941a8833f16062b742e98a0a836f116c1f480251b064e4408188911b5606dc56e80bd161906de19f81b69b5728f405e8a468f83116c225858907de0fa41f680250f822d7c6c1875d2722507c3d9810304f638a452b80f31635360e5bf80bd16052d7e1f783e907da37fc5af4d4b87f602441588b470ae2160c5bb804d07de0fa41f682a10f8e2c7c19f8d0113d202e46ff87b32249340601280c68f8f1d2c3c383750f8d334622583e906fe0afc03b8cd099d300940668ce899db2ddc02687cb01220fa401380250f8a521c3a58bbf15f6033405e8ce906ee06345528ceb82da43f2674c3e908b6112c012810719874fb423f457188b6112c1f4802519822e9c3ae8781198609ec3d687490e9616240668b7715f615c405e9132833b0fbc1f4819c96732ce4410880b175d15860138561031933462fc8aa49987208440f8bd4998333045d78807174d330640f880d17d12ce65f0880d174528be29a855a8c2b2cec0b183ef004e0fac570818b1f8e23344688b3f12a617d430a4a0d87661adc4a0c27f2a010e6e00d845301164f5c35b9616833b1d043104091856201341fd8a0d16720244513819d103220345168a310e7e1e043e2419d8122289c0ce944b1409067650c8091144e2ce41588a0d009a0fec22e844b07d20fb4229802505520bec4db80c5033a28b43e5873f067214343e295a314222ea43c38a310e7a02ec3b483811412202c89b913321d6232c0ea84770a921c0c2bd839b12821904517419d855202445138b390562283402683fb07de0fa41f68795100223bc5188385262e507c3cc8743226602ec508409196720ac4506804d07f6116c1f480270036114c01283051026207c403881d145a28645188a230f96568caca93910f024c5ca4383390e921d2c04889ff020627d401c80cd140a0e4422583e927da067412e807d077a3d6482790ad207a23e42a488e32146449a59cc2b1141a0fec22d83ef07d20fb400d8453004a33046618a27103e201c40e8a191462288c3ae959527221e0413d809113fe040c4fa87b30f5a22443a58a09140a)) (q (ReplayFast.packedGroup 6 0x58c0b386250d022aa20dacaff05fe1cc43b5898d287e06d46cc42d180ae2d2c1fd80eb0fa2065461b8a5906260a240e381630292297c24189ec84df1174229889f0512066c36285ef0df1064e0758be515fe1cc41fd87d1032a30dc1f783eb119a1ad453e8ad503260964a3c41b5817627b20cac8030ffa2f92075c7d107f6065407581b50a620b4407082f915fe01341f5852b0a6a2e445b189ed07e60bf45e1944d04de2f3a070c5310542038217cc3fb0ffa03ac0da853105a201341f58af70a5614d45c48b5d13ca0acc17e944d04de2f22168cb7b0ffa2dca0dac1b50ffa1ffc5d141b597b220245d540eb836a0b4429a853313da14b45d5944b16f62e4457f859701aa02ec17e80eb129d0b460ce81b505f22d8a137c40d0a2906d61fd87ff08b6112c012855b0a6a14cc4ed944b16d6161c57680cb0176453497e8a1881c31d6c22e845b004a1d143d6879306da031c07041958fa2015c02683fb169615c43fe853116862cbc048c19d0a6a2cec1f98b2a80af01341fd83b700ae1f4440085710952173c29a8531033a2d8c5bd83f31785015e0488bed07f606d41db8be5060a015c5e1872d032a09bc4ab898b0ed506560488bed07f606d42fe83b717ca0c1402b8bc305a21eec2948b910b72132c39687532c2e54bc52f8b2307260a6c06b88d707f616e41f783eb0322065431d86990fd2065c37c827f09710b465f2804d07f60fcc5bd905d1316265c4ab940904de585c52f952f16460b442918b9085a31d4c06b85db07f60fbc1f581910c761fa40cb840d0972145c2c996c484df16e434d86b70d6612e43f481971271015e1fd83b7036a02445f685fd17ca0c1413782d100ad06562dc819503261fa435a84b885a30fec2dc83ef07d623343f482d1032e283425c42d197ca0fec2dc875313da0b445bd84f5132e14ec1f585a90a8e282c52f8bc116450b461f783e907da1d349f8941f0c4e1a04591816303060cf44cc8afe84df02440da8be5060a0fec2fe85290a5e27b45c88b7b036f03543978c1c836b02445f683fb07de0fb41f582d106ca1d04a26819d14fa507c5e781b717b20c04137819516461d5c295829b071e2e444f680d503690b46048804d07f62f0c16881b70a6a2d8c1f9853116f50b460488bed133e2f3c3ab944b15fe0a6417d82f916c614cc5bd818b28de14b43858b9113da477406a8ad505a20e440cb93ac83172bfc5e1802714fa062c90442f9a8962f0c026802707e62dec3a1946f031629da048c3fb103202441b384d506ee1aac0db91070e1651bc17c447f856611fa26ac09106ce0fec02685890c2214c43bd84d50b9e14d40ce86fc89ab0fec40b804d08ba114c1f5852b15ea585c0f487770a6a1354a26819d0d7d135634d84d516ba29b45a88b5916a62c24359873509ae0a6c6458b5a89ab0acc359879707e62b1c53a8bb313be2e1426a8b148f2f2af45378b6f13aa2d9c58684d584ae1d5c06a84d48ef701341b285350dfa07a4385946e8dfb2d945e383f316fd18461fd881907de0fac3558ac30a8e0e445c087590c22512ca3788cd15da1d0c5ce829905f62dac0cb89db01aa58da308c3fb05f206da2c4c09106ce0fec40c8377036e2b0c527858905f318445cc819d833a0be226ac29b09a918463028a71004e512c0c5920915d916261c883fb10320fbc1f5944b28de23345768743173a0a6417d8b6b0eae065c4ed959701a64eba23fc53516b90676340819c86ef0244517836787f6204c513433f83220fec2dc83ef07d618ec3f48197032a12e434c83b3128102460488025067e512c062433f9a0202cc1ac83fb10260edc1f783ed0b7217f4254899f0fd21d5c2848523283e27a45c68b1f0606035414d838f01d222143819439198e065c52d84b90d6e0d9a0f4c3b50df902461fd881308b6112c0f48091067e163c5bb857522990cfe1fd85fd10260cfc1bb852315f62e344f480d512690ace5dd83f316e5024623f81e928960acc0488359009a0fec1f586110a6a16248a6912b1efe1e64b208b692c5d184615980910be74bf48a6447f83d20acc048847f229916261ac83fb10322d545718b5105f65b8429589d311a62d4c4338e0688ff4bf42ba811316fe392487841e983d2512c1fd8813076e0cfc1bb8b7701721dea1bbc3e907da1d44286433f87f617942fe41e987f607a4048812085632bb405e8b6a83d3204c1db8afb016e1dea090cbe315ce02dc4ea411f96e602f457b40918a622e82026c3fb07d20134158809102420cfc0f4837708fe0acc2b89317023e2fb43cc91330a62360a08fc04d02420fec23f8589033a0fa40488377056607a422d802510020e5457f8bc305f60d444f680b704be234ca1f889d11ee1f041de80f1020604c4888811e8b130244090847f06ee0acc0f482b1009a0fec1f48b4b15c24c5c3cc9133016e27422b8c6ab169e2d2c3ff8b3688ff0ddc19f81210eb60244158804d07f6116c22583ef07d20fb4012873f08fe16242f987ad0f6615c22f9c27b1672388a2b8c787020e4fb42b845898bca11fa2b8c57102163f740868f8c8ae3449487581111ee911fe090873f06ee0244026845d08960fa422987cb0f8a2ea4661437783d229fa19fc3770242024402683fb07d21cfc3c087230f8a0a8413d8ee928c205946fe86d7067d0dde09081e9004a03141598df0867f) (q (ReplayFast.packedGroup 6 0x4e4163412b836a048c22e844b08a60fac09582790d7e5134347812307d606d422e8453025609e435f944d004e0a0c1e9856d043904ae0f4812a84cb2f8440a8bae83d3048c0c7d44b0ac104ae1e980eb08ba112c0da869502465aa40c7950908b6163453f812a836b0f4c091831501d6009c0ce828705124e540c48ce70369063e5568b0306ba063a0dac45b089600942c694df025654245568a3106c2063a095c45b004a041c0f4818f02530a5c4fd412381d60fec0958811024604a40da89db07a60fec407845b004a05241fe8103136e27944f882870502062c4e089c51f6a27320dac3fb024604a412781650256203c0da832f067a0b6c13280d314ad0cf6012801b07920f640c88327186e1d7417b80e30a522352197c68b064f0a2444f42db82560c2c091812907a60fec4078753036a09943458c3714ae39244488563163603cc14d877d069a0e6473a42658036048c560812883d307a44fd834d151507a61b0834b141106d600d814915821a2a094c12307f604ac408875301d6015c1f783e9003616e45a78b3713a20c2c0948b07053606d419783b50b5a07a434d86b70d661b8c91f8e49028e1c2c25c87e90c4203441cb81971676236c4ae8938836b015c09583fb10222cdc4e88129160e0a6c18580eb169e048c1278753148a034c1cc8265067e0e64069829b06161d4c16d8867036909962dc869b0d6e1acc25c87e900fa19c2094c0eb00ae09945a7412387f604ac40880eb00ae048c5a78b37025209962ec8a0a84671d4c18580ed110a5024382943882530fec0958057024603ac5a785b90ea60fac583829b02520cbc2a386b70d662ccc4e884b90fd203541858397032e5142094c05702462c1c0958a45025227420dac30b01d904a6069830b0ea6513c0698399053603ac02b8b4f07f616e4a1c833f0d6e1acc25c839d0fd1048e1fd812b1022048c0948a190ea603ac1fd83e9029227d45188563141226dc1cc81b5027a0a6c18580d30d361acc4ff8a1f00fa065c5e0823312be095412c893913f627dc50e868103021892094c0eb08b6009450c81490206062c518412387f604ac40880eb08b60094094830102462964576835f04ca040c0c541238746116c012814902062e3c18081490e320be41fd880f064e048c5314327804a0c04062871908964fb41fd813d14162c2c57b89e507aa01bc05b92e682472ab44f883610616034c091430187460c341b683e0824727c40918b0285f3009422d81030746112c9f68301066e1e345568a6315b201f417c430187462e3a094c44b27da0fec0958811101e03ac0948b1116362c9c0a48719075229044e6830b027a2ad403e81b50d662c5c17c8a8b084a2b7414c835f016e0e744658c1885f301bc12a8f54836b50cc2ee86f8827b0ea438c801b0d6e092c0cd80528253009422d8107027a0d3414d812b0ea603ac1fd801b036a29640a48a6313e20e640798cc70616034c47488e510b622840c8812900fa26f456c41b5869a0fec0958811075210940da8aed029a099617f83eb0a8e276c7028b80836b0d3422593ed003600940a48719018a09940da826f147a26ec17f80b71832234c433924b149614a402a426f81e601f47a7810b2069099600d8264836b00940628a39138a2ac407980b71ed640d404990e6827b0d3414d83fb025620443a980eb003604f454a8aad02920ea451a89c1073203cc663830b01a6239c47488d9114206440948c6100fa2a0a09ec02508b6041c22593ed07f604ac40780eb003601bc13782f9075204f40da868b159a0e240a489a118c10be622593ed00de09bc00d8a5915b21c64132c2b500a504f622593ed00de09bc1fd812b1022006c09e826506021c6417c80f31e9e025c7c884cb00a90c065618a0d14e104f622593ed07f604ac408845b07d63e2407982f90b1a2b0c5278fd10d6e151c97e9433048e04f429e42f982921c64a3d8a38836b0c34150844b27da01bc137868b186e2b3438c875d056a4d9a095c0eb00ae11742258b4717d20ea4095830d036a10941f08aa519ce0db458f8a2700de0b445ea86950cc609ac7eb42d1803601bc1378ad10d6e4e8cb62426f84aa07247d941b580ae2d1c1e980eb17d20fec1f48a2707fa06d434581490e32392452d8891163e03cc1a6904d1f1601f46d8898306d506d61fe8a27050e0a045528ad12a123ed458f412b95f6015c5a380eb17d20fec00d81b50d1604ac19c826e82572bec09589e9183202dc513426fa34e014a0c5c3a9292d04ae4f480eb17d20fac09580d301aa296c2a38b8c8257234c4338afb05fa03b2091c0b7025503ae02b83fb0fa203ac52c818b0ff62d1c0918afb036b052452d89e912aa289a095d4372dc1048e075805707f6062c3fd8b470fa229641fd87fb08b600940a48a5b020627a451380d302462c7c1d1836d27fd048e3bc834d064e03cc09588e90b3a22745c681230aea148c5bb418b87f603ac3e88a5900ae116c225802516962f940c581b516f627b4185814927da297c081858f145a031c06980b9052e03a419c836d110a2c8c381877f064d06d63e883fb01d6064c52c419588ba116c17883a32799062e07583fb0fa229640c58b7b032714bc2ad418b83262bfc02b8b4b07f603ac3e88195186e29640c5826f05a1062e57f80eb17ca0fec3e88195186e0fa453e818b036a) (ReplayFast.packedGroup 6 0x2e321acc31306b21cac07087f906e61de407087f9073226ec1c889c50ae6436434d89d7078b165c3eb43918d5256b21acc77901c21fe41f683eb061638344c58995134e219c07680b501a20b5c3ed95990b261a6c3548521157e066c53942d981c21fe41f683eb05b2210c423883517d22ebc2ad89f1061638344ca8867129a03b405a80d1172a14942908b7f0b2615bc2e542d98a2a01741ac8b4f05b2066c070805d0be2218c0a942d987d20fac56c825d05b2278c5b242d995b203843fc89f106060b646fd8be911f214b4a2a80b517290d6607087f9105a29341ac8b4713a21cac1858767132a219c05a95b11666148c522435981c21fe416c8ad113d209741c88303078a23e4a2a80b52b622e342918a5a85b303843fc83050e561d9c4cb945d1bf6271416c835913fd14562ad805d0b72114c00d93d70336145407087f9169e27c418185bb108214a45f48b950e5616a22ddc45300364f5c0cd8c7101c209ec426875b062e33e22dcc45300364f5c04580e10ff209ec1898843106a43645f48b950e5627c42d6c30b0b5303546e34589996a091a2c2c305060627a22b9c19b21ed148e02b83ed07d6037c29085d71db10bae65a93d684ff2f0c59d8bbf1c9a2bc202ec89f0382017444f828900ae1bb437886e708960a1403b827f08a6006c9eb83e90912156c20e889901de00d4807902b26c640a47e081e32765015e02b80e11695082e07080eb17d9081e22e844b07de0fa4105874103021a54310405d88ba112c2b9868f113e06b41f783e90036114c1f588cd0b520754141827727ae1afc02e93170b1243749bb8981040e122493e92f1006a08bc0ac88ff15aa2ae445b83531e61017644f85a90ae601745dd8277159a0fac1f788cd08a6117435f801b27ae0fa433981c121d10176229845d07d60fbc44f88cd0b5209dc35f801b27ae15cc2c287f908960fa402e8bb3158e1a7c98c83fd0a4640ac17584ce80bb0fac1f7889f119a093c22583e90cbe2f3c56a805d0d3e12fc98c8523130243a22d4c57308ba112c34780770b12166e2cd8aa916422a822cdca670cc619845e14589a052021c1f5933d07d24c5c22584531e5203bc4b193568b0b0fac1f788cd08ba112c347845300ae03845ec8b4b17862f3c141827d15522b5435f86610d3e4dda2b9c89f08ba112c1f783e908a60fac2b987f900ae03840758b4b17da0a0c13e83a90d2a233431086bf0e161fc22b9c3fb113e117422583e90ae61a545e54573913e0604141820b292515c634f8bd08adb0d4c1a08adc8ac7197c9ae45618bda4f9a2a5d301012a42b2105c3ef07d2082a291c3e90036114c1f582210d3e4f5c98c818f01de40aa055c0310155145e7f590a48a2b0ecc964439b90660e6a0adc6db02b513d60ec928289e71cbcb1444d58e7a364a265c4770b0912e6185876a86230c4458944a98dce1c92218c2092d3510961f38622882711dc947440d86ae33d216dc3b705b50b1e40582c683d317640f4439d805e49ca1ccc7ff0b350e3e0c08fe086ef1cfc655436d87525322070c79501c10dae1508c6c86cf077c6ec436189464baa11fc543047d0d360328eaa818700cc06140ab83ee02aa1a5c4712b850cfe23c8cb2867b00ac8d0432f885e3d0a16dcd3721e50b1e3638d72856311e489342799e023432132c111170506763ad9248832b128c2a5418f936a4d620b4c4771d9104ae7f58a4282473c045a0411f87de0fac46640e58a6a1bf2071c16914ea29a40b68a64812314c459780910099038602b845b0896048c07080e3166e1634a258ae107f620545a1802513a2039459780cb0ade02ec8a640e5833a2cec1f483ed0e861434a3780b301ca29aa071c05701c2048c2958b330a622cbc4e884d70e6a0feca258ae105fa381c05d888701c650fc3ce876881c724c427940e1824603ac22d844b004a047c29887190b1e031c09583d301c2038c38f85d922ed038622593ed0a62116c2c780eb01c22dfc5188b030aea02f413240e387a60f1c19c80250a62116c0a481030e320c543ad801b0a56038c17b8191292e0654a25818e832b009429880c708964fb44e68b0d141202e42ba85ef2235063e01280c708b6040c0c78a3d1392281457380f3017230420c7c29b004a031c22593ed032a0484132857513aa291c5b382fd01a630641cc818e84cb410c7bd4195853628444fa89b7142a0e6417e80d31c1e063e3ac93ae82570094063844b27da116c0a481030eb6006c14b8a310752104c295824f01c60594a5c411f824603ac22d83ed08a60fac08f82ef05ce0ea41d383a3032a0f1c5d78b2714c616ec3a2852116062e541a3916c823f04ac091831507c2009408f818f084a03141fe812317420dbc0da833902562a7432a826504f228145048a110e6e1df42b787a71346238c70789b684f315cc090914c84cb2e840ce804d173228645b582b125fa0fcc88d843116a906d622d844b0b19063e0758123025606749ca818f28960e220c7cce7004a0c042b08a01155a37bc0c5411f8256048c08f8ce707f606d422e844b0d2a063c50041b5952a2054550411f8256048c22d844b084a163453f8ba1062a0fec63589750e8206d440a8a23023e17ca0dacba314320ac45cc92fd0cbe453a095c01b025630ec673412b87f603ac0da82650792048c0958cc90e1631aa0f4c45b08a6)))) (q (q (ReplayFast.packedGroup 6 0x8b41198bc91776065c35483910bea18c44d6423380ba013c229845d01d61b040da826f040e112c34781e9031608b410586a1258e3c1c2b092b0845b2b345648ac70d3a0b620f4c45d08961a3c10584530d82006c9eb805d108a4f9c0f4822d159a2b0c5648ac70d3a131c2b1422da7ce114c00d93d700ba08cc5e486a9045907a6229845d0d822f845d781e915b109be075826f04150be634f82d98cbe4b1a137c04f0be22122109c07d212503ae07583a900ae09bc41785c10fce1f941d7802508b60ed4084845300364f5c027805d03160b641098ab9159a2b545688ab51e0e24ca109c3eb098206d4012845b02120fa41f1821308d20be403e908d212641bc843904b00ca191c20f854d27021a7c3658bcf167e2f344998b1685f306d452b8a530d3e4b0a16cc18b08a6006c9eb8561230e4ac484492ab024e064451c426f8eba03ac17383ef07da0ea402b87e10e4e013c75240eb809e11741f7845307d603ac0adc8cd0d7d03ae02780eb01c2056c41b826f0fee520c38582f905b22b342638ac285b3013c9f3845300364f5c02e844b045a0b64847822f012a4fb47d942d98132025c16c42f9809e4f9c229801b27ae017417c819104590be60278acd156a0be418980e104d62a0c1eb92e3068e1b74558426f809e03ac070815b106e4f9c1378acd1586131c229801b27ae432c17c809307fa403a17cc05d255909be0da804f27ce0384229801b27ae0174119822d04de0be404b807d012a295c1eb805d08b6112c09a93ed144616349c6910285f3013c02e93e704de114c00d93d7211e026416cc22508a6006c9eb844b27da3d4a137c45300364f5c0c8c1912112089483b419184520642116c44b045a4ac4867809327da404a116c44b045a424c04c93ed1ecd08b62258097045908ce229801b27ae0174225826103d22e7434f92b1212608b604a93ed1fb107a613084c7039b4ac40c89088836b0fbc1f5851882b7013c0c5815a832308bc918418b839a09741308b4282b70174027845300364f5c07580e10ac24ab402e844b211e02549f68fd481d7013c02e8bd901d6015c09e856115aa2f64130845d08a6047c35f8bcf0d3e4ac209ec4c70be22eaa075cad5009e2f6413080eb106e4f9c5d584c700ba116c22583d7251a28b49f6858d1f9e047495440eb95aa013c5ec826108a6006c9eb805d08ba112c1fd80eb17ca047c1b286bf179e1a3c3fa815b0d3e0f5495840eb87f62b545ec82610fa21d8c34581490afe392452f82f900fa2c8c079904a809f013c4f6804f0ab60b645c880eb045a2f941f783eb119a2f3c02e80d5027a015c5a587f903162b5435b80d5031610b456a418b86161d5c0cb825d1bf64fec47c870117d60e6209ec0eb0ab6013c02e8025106a0ff40c5852f0736052409e85d9145a39240638a5f15aa282c1378b22831703ac1d48313009e156c16c8b91045a2f9406a875d07de0fac4668bcf04f6006c2298539036a0d642c985fb03d255940c582f7149a2c8c0c88ad5072e08ca1acc835061603543ab83e907da4ec4a198a0b0e161adc591850d15aa0a6c1cb80b3032e4eb490b422d8a6620b45bd89ed00ae512c63591a715fe1c2c19c80bb2762164cada40eb809e0b645c8855b04f60fbc1f68bed01d61fe428a8b4b072a08b45f2875b0a6a14cc3b78bab16f627b4393859701aa1ddc4a789370fb508b65a58bed01d61fe43b18305109a14bc5bd89ed06b208b228ac04f17da03ac16c8b91108e210c5d58be513da165c07587f9061602d406a8885111e50244cb85130dfe0e6216cc55b009e14b4294852513da2f945bd82d914b208b44ca886701ce02e451642d9809e156c4f6852d17ca0c2c2928b7b05b21fe441a822d0a462654b5d8a5e85b3156c29483eb0a8e0532027c0e1009e17b416c424981760922257c4af150d037e1f683eb01be1482240c45b004a041a1e2cbe90b2e2e9a1ccc30b0ecd0c0e1858303168d0dce39b872b15f50b6602782d78896114c9ef404f81c2013cae342d58036114c4c2814703364f5a027c55b0626038442188470036114c16a827b27ae022c86c837308b60b643e885b50336013c5c685971e66285a027c05d0626038442188470036114c16a8c7104f64f5c04590d906e60b640cd87f90e560b5c4eb8597277a03843fc89a71cc6013c4e6869b1dd90b5e07087f9061638344c58995134e219c07682d72b321a6c122437381c21fe45d389db17021cac2d64359932a219c05a42d587d20fac070884710860c4c16c87790ff20fbc466827b00ba0d645ce8ba713b61cac18587671316255c4d383911586066c1d2824b0d361b7cacc82d5074224e45278b9921b24fc429c435987d6038442182d90ef21fe41f788cd07da0d645e689e1061638344c58995134e219c07680b501a20b5c5c384810fb50d66070884306260b643bc87f904f601741ac837307320e4452d8ad10ae6436434d83c517190dce070884313d20c4c16c87790fa201744d6945501ce02cc28a83730e521cdc1658afa8a2b26b4a2a80e70166017422e844b02c6145457d96af02fe2efc03b8aa50d2e1994afe4515935a51544d5943f0b560bf45bb80b50a4a2e321b9c3eb01c2210c4f489ad28aa039c05989ab12da0c4c3fc83ef119a1174229906d0d8a1bdc32a87a30f420ce42b782c516ee2bec29282fd016a) (q (ReplayFast.packedGroup 6 0x4a40c680c728e504a6124803881d700e414487f9004e1c243a3874b01d604a41038233031a092634283fd043508ce14487f9045b0c4c8b94207851209ec01c8c0b0de904a614483ef07d6233413d831308a61bbc84e83c703360be2075c0390e961d1c384828907de0fac466827b004e0db48d395950d360ce41fe837d181606345008a9b150e2a0c4fd8a9905fe065c26a8f3f127101761fd83df00720fec41e883f107620ac00d83dd079a0f5c02983eb07de015c31993e707f613a401c845b07d2114c02e80eb025207a45f08bd517922eec9d5898b12ae1c1c566890f033633e403f8ee683d307a495691d526ad07a677b8f07258104a6388871f0f9a56946c240eb8072195407594190f6903ae17a8eb91e26071c04c93e91b5d017601c83ef07d21d1c310805d0c4e03ac3da8129027b375c6e48d97012a3a9a094c01b08a654049eb40eb84f23652070c02f29c901761f783e90c4e4fa4310405788ba008400d8453004a0fac4f785b10d75013e0278a7904da2d0a027c27104e629aa01cc89f00ba1174229804f01d6066c02b80e1027a07a41248163045a0e9409481810072081c08f88310d76091201cc0390cbe2bdc1af8a2280732bc41af8038840f03843fc82a30cbe2efc1cf8af0825308b4124816303d204f413f805701c21fe4027844b00ee166c10382d9109208cc070845b004a0ce41928663029217ac062810302510b662cd816301c2112c1f783ed106e0b6419c879f064a198c54a84af098e507c448874d2ae24d22192caa106ba2bda16cc0e10ff208ce119866305472bdc1cf8bd484672a1c1cf8aa4845b09240b181e9027a015c07087f9009e08b42cd82070466198c5a18af725aa2f52119c0e10ff22a1c5528359073d08b612480eb0336013c02e845d08a6060408f82a30d7603ac02b80e10336017415187dd009e015c09e824904660b64070822d0caa09fc1f783ed0ede361439342d9809e015c070822d049207a409e865504fe03ac0cd805d08ba112c1f783e907da114c03b9681030208cc08f82a313fa1aec12195090fba01fc1928ec114490a8e00d84530b1109be0498da28493013c09e865500ba0fa41c886250b3507a609e80eb0336013c02e830f03d205fc0e34039804e006c01280390cbe288a0f4c45d07de166c0c1874f278504f6027845d089604f4347869505b207a4187818483d3112c027845d027a015c070826f0d1e081c42582d92a120c9413f82d900ba4a3402b804f08ba112c09e868f040e0dcc13782a301d6038442583b3045a1fe40cd83ef07da006c63095010a461f74393874d03d209cc12442a385420a8c152832525c50b66075804f00ae0384137845d089604f4347820710960ecc116819b00ba006c1218c612a021f7416c838502620cda16cc3ef07da0a8472e424993a22b845a38b3304922cba09ec26f027a0b641cb830f071601741c8439781d6066c02e813d038d0e4622593ed04310b6616c92f104de015c070804f062e0c3c425950906490d665478353150d0b6613f813d01d6066c02e821705b10c962b684b285b3112c03b82d884df04f4075819b00ba53da09ec27f01d6066c027805d08ba112c09e818100ee1a54137831305b30fa41ac95fc84df112c027845d027a060434a807704fe015c07080eb0336017411695fd03860b6209ec04f00ae0384192822d08ba112c347816304fe03ac0cd805d08a604f41c8817f04de047c18b89fd05b2090a137c0e107de0fac42586b904dd08b63ad875d109504f60b1819b07d20e440bf824700fe0b6498e9307045a0c5c09e422d8da608b21c8c44b004e01dc0c695fd061e0b62192c45d009e112c347827f01d6066c02e83e906260c94539835980fe3bac16c432586261174027844b0d1e09fc075819b08a6579c15a82d99e2a006c2298a17011509fe02b80e1009e1582137c27f0e6603843fc826f167e2d1c57086132c4623aa137c73317ea09bc5e68afb06a62a9a137c73301c21fe43b38e4d13262bcc4a986128467058c2cd817f027a197c13f41e997aa2e244f28af704922dca09ecb4317aa393457b405781d6013c22e844b08a62f640f495e700ae09cc5a583a504de156c09e93e70a5220dc119871f07aa45da09ec04f17b203ac137805d03d2015c1398b4b0ab60b6409e83fd1b0a1954a0c413d97ca27b418583ef074a0c4c229845d2bce066c1f682f7027a03443ee87270e52307216cc31308a61174af388310ee20fec4a394ef07fa1b5cafe426f81d6013c229845d03d2066c13786ba80af07a402780eb033611741f7845307d6015c31b86ba827b0ecc1fd868b0a5208ca02bc0eb07660b6402e8165009e114c22e81e92bce2f640cd813d00ae0c4c17cccf9048504f609e92ac85b30594027845308ba07a4af380eb0336112c9f384cf04de27f42948561046509be1f783eb0c6d08ce0cd801b004a015c1898149227908b603f83252535082e03f930683d3017407583ef07d642ec5e7804f17b207a434e842d17d907a60278bd901d6066c02e81e904e651ac5a541e980ba4b0a075c04f00ba117422980eb0d8207a45ec8ad517da098435092c283d31174027844b04de081c347845301d61b040da805d03d2062c1058be117a22b6417c8bc68417013c075845308ba1b040da826f040e07a40c5844b0d1e082c3fc805d0ef2) (ReplayFast.packedGroup 6 0xe402b80df07f6038c5ea880717c24e4452b83930f0203ac57b82fb009a041c5b982b316ba14a45c480d7293a2ef42c9899714161fcca2e8b1b07660cec0c583bc820f015c01c83e907da1d242c1861481c7037c02680570a6211fc01c805713ca037c2988b730e7e1d6c0758af700420fbc1f483ed06ca013c53c816502521c9c0b180e30d123c62075c0df07f6008401c82a10e961c8c0758b4317c2201ca258bd481d700e43a582a10e46037c1fd80570042006c4df85cc81bf17c402b40cda30e0c74918408f84ce09cc550405780420552012c07f1fdd008602b808f004a116c1d181070036112c9f68021019a01542f2852f004a28440638296819b015c1d3814c80af015c047c3d7009a00e41be837b019a112c9f6802107de0fa41f68025018a023c3a4850d0f86037c5008629086e2a640ad860d1c2638443d940df8072008422593ed019a0dec1be8027011e1d241f48025018a0fb428687c307de18840c6408f804a03145088a91024201bc7b78d8d1ee2362c0ee8c0b1f01015e06680390036015c41f89cf07c1015e066844b27da008401c805716d6284463d808f16fe037c1f0883d0ac22dcc26392e3004a031ca528121223604747bc40df87ba0c541fd880516ed023e02b8c7b004228440668039003620ac1b6958707c205343e59565026a023c268843880af033401c874900ae20ac39182dd07c1015e01c8749019a112c9f683ef07d20fb400d8057146203aca52850d160605344f880b701be064c2c981b51b2a2be40298dd706261c9c3d583e081bf015c01c80eb294a2c0c1f483ed0e9227c417e8a31016e0534286844b0036114c0989565026e0ccc06f81ab164e2e5426683452b6a03542998b35078903ae02b80cd007202cc04783e10ff220ec0758be913e22e541859217111e265c3b6405788a6006c0b581b100ae4f5c01c80cd011e0f8441e859308ba0094062814d054204dc99486bb03d2140c0e441e98f6a0bd412241c9826e04c401c93fd05aa227a02bc039019a023c1f0883d0ac2015a047c0251525015e01c80cd08964fb422e801b004a0314029830d11da21ac1f0883d00ae1a4cafe81e9011e2a820d8c59300721d24066844b27da0fbc1f483ed003614340a681b1036a3654029831307c21eac09e8726836b033401c845b004a4f9c41e83e127c60b8a0d8c3e907da00e43a4814d0a1a04dc0cc81ab88a6006c9eb80cd08964fb422d83e900a60c4c757819b1fc6071c6c2807f1dce31ba0b5c0390e92033422593ed08b60fa41f6801b08a605ac286814d03264f5cab2813705ae014c1898eaf03363f8c0e38d851e6631ba0c9c3e907da00e43a4850d0896114c9ef80390e92033422593ed08b60fbc1f6801b08a636540298055062614941f085b50f563ccc393416b816600e4066844b27da116c2298025018a0c4407585b502d6140c22d802527c636220b5ca19144e26dc6f48a1481d714942ad40cd87be0c9c06683fb032603ac0b5880910062e9a0b5cc31174503ae075801b02d5064e066824f02ca00e407587490e460fec00d8baf17c2206c5f4816b8a660152075c0cd049e05941fd802100722dac0d58b731012206c5bf8b770e7e1c8a066c44b27da008401c8025036205ac0c98b7f14220ea4ac38e4901d603341e985d3052d06c601c83e9004e0fb414382890356160c3a4850d14fe0deca508590835700e414382812656112c9f6802114222c345488abd07a63ed20b5c7d107f6008400d8a2f0dc2059e297805482b70fbc1f68deb1bda1eca071c1ad004e061c1f783e901c61d1c314867d15ee059c55041298b56234445881b081d73404a52405d82c60fbc1f48afb02d6059c5df8aa50e8e3cf2010c45d07de114c1f5805d0ff2227c0758021025209f40ad412996620c4c01c845b003600941f08371020e04a40cd82b518c2559409b82d52762015a094c45308ba0fbc1f5815a80431fe401c836d036a04a41098207046209b43fc812904260ff4229876300720db43fc845d08960fbc01081c90bd20df4476897904360bc417383a3120612040d541c984aa3f6491d932b00de072450442138ec606d401c836d08960a0c13e80770bd208c413683d30426070411942318bc22b32094c039089604a4141807704924cac13e83d30462509c5684231836a0db4118826d84da15c45f0426d8d421aa45e44249a84e2a92119cb8b1f5e077c7e2423183820ddc5c58b1f03923f12109cfe903822e2a094c129040f0e94a804129807204a41be8371067206d41b6820717aa2f345f48ad1163e2a9434e81970461081ea138038825306d401c836d0626006c2298db907c24f5c1d3942717aa2f345f48ad114b61a74130821281d7227c02e87f90072112c1f783eb04f62334144909501d62f34094836d04662fa437a868500ee2a9439d8ad10d52095475f8fd92476302c0f2928c825300e484a828907de0fac466827b062613a422980250dde0dec1fe837106fa0f1c57d8a27019a2c7c55280bd05a201bc84e8d8d033633e415a40eb8072227c84a828907de0fac466827b00ba1fe4274801b01d61c8c09486ef213a0f1c0cd82b518c2559438c80df0a7104a601c805d113e03ac14483130ff213a401382330252081c1bd837d05ea22fa119c67d0de9081e02e889f01d61fe4274820702530a2401380250466))) (q (ReplayFast.packedGroup 6 0x1f0c6da445d89ce595a22dc6db1ed10e8e3e1820f057e0e241c583a3066d114e1078e928897192c36f86ba888f1d543ac8774887b52ac2978526886f0814371864b0246070438487132bce557ca7c87c905390bd624586df05e910b6a788f62884b179499794ed0a061edc3de82bd233214e21ffcf611b4e22321fec4bf08164e6a1fdc54929a50fce234846b1fe10fbe326860287d31edc2f583df109e1f941f488d487db13a473240df81be16c21f5d52508010fa624587b705ea17ac30d861707fe58f21f1c48728050f760988ace87ab08ec52e82f6866b122c281957106690b46168852f11a90f163f583be877b17247b443b388da11ac80d43af810e41aa1d0c9f316490e7e47a839b849e00dc63b4399841248821cbd0e10d9e437a1cad0b329e24c521c9c13b22e10e460928ad686f736047b04373823a2baa1b8c7c31b350db64cd90b080af013c02b436ba0ca528c81b43679a8a42421b1c85d088a59921afd3e1085e4b5c0c0905a86b300c442b435590c210921a8c10d013e018c0ac831d10b22254489433b89fa496a19ac9c323920b8ca3b43338a2e0552193c2e924e10c9670e8afc8623597cadf42f9896e0be2181d311243a4ba4174927482db04540b6425184a2334a17fc3b52ab50bee00c8041087a061a17cc55d0ca6086a17ac64b29610b9e3db93451c6d0b76018836685b325dc6bb42d796f242c216ad07b010e48da169d065010e47b2168cf2d14760bda15bc4b72bce4eec10d42b580c64b7a065c42f01950aa637182a885670cb48ac41e9807a07a2154c2090f625622065c507140e016c9c9818301950a8e21793931501006e00d82b68543006c33b42998036160214bc01b27b10a1e00d8be681b7006c06d4177803605da140c01b0b4d09fe00d836a84f3006c7d8426d8036390a131c01b088d097e00d96448493006cad7424580365562118c01b2711086e00d846482f3006c0bc4029803600a2109c2191951081e056965683d308bc32386ac8393077c99840eb806a03aa0c5c64103be062a0dad33116ea472a0d8c0c312122404454890d10aa05bc73e809d111506ae63793668353107c6f941a789e215e207dc89301f5068e3c883348343150c2e1857a832f003c786419380620ab41b1418b91563c8a0b6c6470a920c7407ec0fd084905ae3af963a82b7077c79141298f3e11b43368b1d04c504863878564823f067c8db410790fe3a8a07ac45f193d03ae239864102b24f14484890110be237407a885481d3043c4e540e5803654bc7d88a0a81c70c3c0c18d7c81bf006c0d181a9005102ee00d83b3034102d63a08505080d0246015810b00e1023e60b885281170254843405d812a423a02bc1f323f1013e0fc8cca809b07e40dc403985ca0bc41f04027abf24d2465c91bc80430e842ce96c08037006c06f83fb00ae008401c80270ab614d42978b77100e2dfc9c8814a804f015c2f7855b0036015c29a85290b0a00e402680270e8e01745df89df01162e12013c01b004e037c1fd803907de0fa40278807265a2efa02ec7470e962bc2027c02704f600e4391804f178d0136026805d017a02ec4db405d809a1ce402e89e90172289a02ec01b004e09ec06f83fb0072201c3b5899510ce017405a8b950bf22ba202ec02704f600e44e485f913e1013639c802704f600e4026805d0ed62654433808f0e461d2c57492171391023e06f83fb0036201c5ca921713e1017600d802704f6037c01c8afb171a27a43a580d50e4603a45f4888710ce0e54a5488fb2c52159c513805d154a099c1aa405d86fe5252026c02701be00e4154804d171a27a406a89af02da01745528a7b0d0a0a1437d404d8e72006c3b5898d132a50fca5488672146097c19c8351142a009c06f803909e6381c2b394951381006e01380df009a015c010803901222d1c00d87490e8e1d2c5978b3b15c20fcc17f8b2b0a522ccc4e8808b81aa147200dc021004e09ec01c8723169e013c59d855b0042009c06f805701222d1c396875307f6006c2978b2f0a522ccc4e8805309ae035418184b9035a52744c5892f0faa1f4c4ab85f505a625f2027c02700720fbc99a402781be013402b8021009e009c59d808b0a622cbc1f98c1281170084075802715c2013c59d808f01be01341fd8057007217345a3878127220bfc0838a45165e0fcc59585291666035ca4e8593295a1f7c3f94027809e023c07580df009a0fec02b8039103a09cc0b280e327221c8c08387290e7e2ddc57d8bbf14b60fcc14c82fb07262d842948b8d0eb2035c072811f179a056c56883b3004e022c0b68aa507822c7c19d8adf144d009e0cd8027031a09dc00d8c60811700e406f804d02ca1c8c39f8bbf07e6114c00d80572722022c09080ef0251056e0cb869f290904a65df80390f02037c22583b304ee1fc403b8aa528e219847d641218072015c9c880df02ca1c8c39f8a5b08a6006c045906100fa2b441d981a681cb023c06f83fb103a00e4075804f01c609cc0b287230e7e2efc57d84f7241229ea071c0df07f6202c02680570042173429880e4809f023c06f83fb004200e400d8747009e059439185cd06ca014a027c0390e8e00841f783e9009e09cc1358129151d023e06f83fb004200e41f783e91686038c5ea880717c204843a3872302ca013c047812983023cf2090c0211686) (q (ReplayFast.packedGroup 6 0x8de7e5911523064a5c2378c96832704340c941b1ab8a02b425d803f27ae08841ee80dd011e06c497181bf201e08dc7b98e8d047a4784901835122c908f6933802d18a246f211bd2e30aba16c20dfd2951f9e48c48c3802f08ea31420d8c08f015a085425d803f27ae088412083dd27fe03740248079232a071c18783130362026460a8fe483634a347ea846f037e0b4c01781b0837f48dc0168c51231906c68ed8c5122bd03766c080ac811f02b402482410976102c325824f0dc608f476a80dd2aba2a3412f81652bce556c31b813119f21c6c39083d90fe605dc149868d062e17c404740e586a63502056c579049e1b8ca7e8165015a06c407281bf073259b411d82371e260b420dfc1bf083a016c9c981c529bd06fe1548f73201e06fc86542a98ab6071415441bf9d3206fa0d8c0ad0af2093c0b286e30c9603940d88209073259b411d82370b120b420d8c0e50af253f40d8809509650d460178c5085ff0474089904c836302b47b98579015a0394127816503620aa6029801700b62bf497094de83631b8c32581bd038a57240d8844908a2537c00b8023014a579c371851702960a1c17f94b88397168c0938f96836353f40e286e30c9606c4a38868f05065b6c0aa948d12d106c61f981ad0c0a33fca448d9b03aa12241fe8ff513ba3f02072c9b9015b15e41278165081653f4371864b0362121c072891b04120e6421882a916da508ca388d9b047608dc0e2811f0f2a05841a887f30d76116405681cb1b4a39647828e831c123c2c790854303c2171415841cb8af2093c0b281b10dc603941cc848705520824a388b6d038a102c11b81610c96047c11d843128460d443f986bb08b202b46cd8795123653f40e583c51b86376c6c38dc51bba150c2e181e105610f1612781650dc60e6424382a9041251c45b681c5081608dc0b0864b023e08ec218942306a21fcc35d8459015a53f404a8dae815b08ec05643518c2e121c371864b096e0adcaf3801d002a1964a159524815b1964a928b25015a00a20e5c3c5012a0f52072c1b1090e15e4127816529fa102c072835107d22de421783e30396100c3028dc31bb6361c6e684e9006211ac08c80a287d3102c1eacdbf03950d4607281b10af2093c0b2840b0dc60d44a5e92d70396005c02181c52bd21f3a1e2d4fd1b1a072e24386e3085e4b5c1f1839b0806047c30b81ca86a3025401e806129fa0f9c1a840e5a19606c407285788397072ca204107890e0b343a880ab8c361022051c2ad014602ac0838870839708ec1e240e5807a018497194fd07ce403c2448f132286499c2da8159085e01ac243824f02ca1b8c205840511aa181430b823b02662cf405588cd19360efc1f480e51ca906c60d8857929fa12cc86541b18af2093c0b294fd0dc6192c0d8891b04120f4c1cc8b6d038a072c1ea85898e121c542db95e687ab08dc1ea41cb839616242dcc15d0216450a0e5c03d0396162604a8f7f1fea3e5c2c4901883970f9c8a1900f0912499caf88ddf237906c62bc94fd0b7206c40e580951fca53f40d881cb012a00f403083e71efe046c2448fc1203200c415681df02b216ec00b809b00a621540d68c7283974b8c8a18117201d06c6a7e81cb012a06c47f245bb89160b3a0d8c1cb29fa093c0d842f58bca312a0d8c0951efe0ff401e806107ce1224af88ff51f8200c415681df02b24efc30282f5203213c40d894a285eb01ac2ac827905ea1584810902d0b8e179461641cba9fa450c971900f0912499c98295f103963a642b682ad02b201c4aa28aef10e916e601e80610af253f41f385b9012a0d462dd84891f2e3f941a88fc08b7702547bf45b9807a01841f392e3228616d6244926706a246f2070c47501c115e6ae285788b6312248a19267032646f22bcc5ab0af216b6afa8f628af30254af9457388ea15e4070810b0ae6438a2bcc475081657e42bc90ca8b57403c86585a981264ab22d3c68d0492517a2cec06506a1166e4038c5a8b1311ac20f86748327075c0c944ab89e20ab425580c0877b0ef404c904b2116160457c43bd883e11a481d8f4d1e9e19d40d483d70779116e04c845a86c744fc8dc91cd268d0d460188159063a077c1a8809f06c5161627881a9098e310a2c0c469083e19d40d483d70b924b122bfc0931f4d0b3e2ac937e837f2514971930124063a348d182cf249e04746ba81bf10d915e604992ab22de461a2b9cf79012644622b8c4f1208115be23c86c28adb00b401590fe84bf1b8c034823d09763b5402482412ab646dc17a825e8acb122c4e14563822a3e4219dc40b0675158624582cd0ea21ef42c7455d82160444876433baa060cec212430982620c222adc0a729bd151e08e966e856f0be415b452d8b8a4052292c1ed03b64782291c20f278d14762b2860109ca00a228cceb129ad0a9e30282a707f200d424445158152029c2b245078d7e27f412144f389e63bd2090c24902421f2227bc06b2a4e086a058c6010052139405844f385da46dc4fe44e7a6ee1b3c9bc44d78c9e140226ad29900fe423a268c11120a9133e15f80c485af0b5c86a44cd931243821b6c41d083e0db2260c50315f912e610281c10246014c17294f48967021c9bd841f216112bea5981192c350bae01f82ea88ff2234389847e8903335415f945a88ff223425d817729e21c5c8fe856488cb) (ReplayFast.packedGroup 6 0x12432586e3040a0a74af3812284770124102823a82f731ac2db40db81b61482099d44b18d60d5a097d2c50ac610d480a408599e602141f04103841e38ec0358103058205ec797827f065204cc0824103841e38ec0c6838b0702008c3df8329020604bc63745b18b6210940ed92650b8a498a2e5ccd90ffe336a2ddce1715f10cae02295ba86331ec419583828573070c15c83d1063116566ae85951abd16de1b282948b6b4c042e293028b6317242e3926f03b6405a2d4cf851f3a042c87a45a38b4617142e492aa8b474ad42e392a88b4335846af88011a4d16563fd8d608897112c97143479a3234141a38d328b13114c9ed44afa6e212bc7bf811b203115e62e485c7202e0254869422b845615e46b1881d1a5515e640b8815101e34a21a0c821101234ea0a0c141185230cc1a08c2a8837053441c8154882f106c294841689a310a4b3b42ff812a0bfc2684565805e35e22b1d2c5012e02647b4452d989a317c6278c5c8a13142406745238a464b8a135c3e9201d099e296826b04ce095466b452d8a5a322412e8ca08a5b09cc1308c828a474a3404b80991ead147604b851581323d8a1f6d00f07da4c1227cce3d238e466c08992e4805305ec0bf802908a21a4a218c43125c5114e1da83b10d81112e225900b02363de2225c11d022e44fa218c8c10ac6402a212d00b0a5a4032081cf2f0205103610286e305290fce23783f2880b1a1ca448249003e061a1e2cf7f204240641e28ff486bb34b49fb8d5d100e349a1abc4051946103468383431a350b1e69b8a371f460b1c4078d3886a70d4c1ab8d11069e34aa1abc35d06ae340a1a9cc8f195a0d4c64e4405876e33f465140c9823603221eec04b19ee14a420d42bb857631e217dc11b01b9068623581a0857731f44008c7e83af026495240b185fa2cd2024d0270092023c99140498912571481382fb080a021c04781d7016211a401a82bb013200fc25d93d704422b5c092804929e2021c9519185245e47346289117047a4a3215dc08f200502c60439003016202649498b79254102c6016846f0caa0a942b38099007e12ec9eb822115ae04dc02494f1010e01a43259293230a3a849178487299e3144a77851d01624a34124879105760f441c242fb87ba1012064c4710191075e17d8fcd03ae3ee2205c08f01151016ae2833a87ff10bc11b92d7297a010c02081c70a42363a0d3c0932081032627680c9034d0cee813833a87db4d249ad8e4726a10fa604990ca87ab432c1d1d351237a049c9cb4351876a052a120c2411de10cee0479323011e400c04a90be861f46dc1df42fb83c207b4917408b81162f4c94f408b81163d6c04b8fcc8117026404542cf892e126c85e42419b4202546e9423b83820bec93c4237885e13e43724223815e16ea056c23b07920a42047c08f27d202b411b822300d212ec120808707ba53c4136803f15ae22349eb81250e263b7c7858e331b4a3a9c7418221066e11d401781db239a314470492e3057e133c10783a309020e2428a82a0844708dc865822306a20c3c1ea4223811e4fa41a8830f1b2a04f4245864b0446114c3e186190c3a24fc4f34223846e023c9f4833b1ef23d741a8830f1f9e088c97182cf1f2227e4086809f130e403413c8085002a4ffc0298ab30376090a167c08f27d20d441878d95027a122c2ac965f059e005c0298c6f026653aa19dc08f06a2159419d4351846e432c047843706a20f5611b85a8878b17142a180dc86a308dc1a843718be206aa1a8c08f27d2403a111c2231f7508de056808f27d2192c32a82a5046e01e425d82410092021ca78803f15ae223471a8c210ebe1d74af3844b0d8e0d441b880991d710dc61b68655054a12541ff8d9d1b76171c23484c9124a23142f284252c020fb46c6435189761954152888d007e4f5c110864b2bce01e41b694f107ba021c9f4847f08ce19fc6d780991d3a3acc7128e731d5a00bc94385c30a86044c628834b1bf24a342748522846f02b411b8099012a0db4718430f8c961b8c48d830e846f19541528495015a023c9f4864b07fa0d44107823709160dc422987c316fa04f436686050c3218743638469127e16342c785c109d23c7a1a8c351011e4fa40d84351811e4fa411b8fd5061f023c25c82a98382130211bc08f27d206c404793e9086e3f520d8c0971ec506ae0538ecd029a294409781aa81bb13c4019834a815b506c047c0ad0362590406e808f009212ec1ee94f1007e2b5c9eb8125044208f411b82a923de3e9c87f920322ca4834292847523990aa625d8ad7024a53c41ee82a9201e07b41878475272d0c3e92791a32606168489842a9a52a3f3c91891872556446423a8c96846f02b4024808f01ba06c411e84bb15ae0494a7883dd2c82090403c8655054a0b4411b830f01323dfc1548d911f0e33e460f83d1280e3ea2187d6411f420b4c87c915f23e611bc2ca8bdd0b02027c2a691cd01f247c40ea88950f86241448f42d1883e0ff404c9298846f02b4024808f036208f4b20823701323dfc1548655054a12ec56b812507ba590402482411b5e3e5c67c8c1f07a2501c80c42a981ba06c4b20825f81323fd211bc0ad0092023c0d8823d046e48da11ed195133652440e34237815a12ec56b812529e20f740d8964101ba023c11b911f231a08f40f08fd4847b11a47ea91cd2579))))) (q (q (q (ReplayFast.packedGroup 6 0xbc411140a58eb6512ca3782631da2140428d4059a7d2007402c9027003606fc4d086390476029430f84870a4e1a3c327813d2881029600d81bf0a46029407181d507d9038e348803b07da07c495640a5803a006c02c81bf204e0514366812f0a46022ca1982d101ca029412881d50af21654297832501c612bc04c83c484a309447058d2101bf037c62b425186260c340e6cb711c69051663581450c3a1a440ea86cd0a4604bc0e683ec8497404c04990ce839b147407141bf80b2081400e81a58792070493c828f034a0932052cd3f1a861fec6a04059a7d2409c00d801d00b2081405281bf0c3e121c3478789058e04ba0dfc205003a091c0ea86cd0a4604bc1639483037e05fc1f680e30772226c1ac825919ad06fe36683ed01c60d641a340e3a57a4adc7238fd4814b08140ea801d028a022c291812f289602941f682d101c6039636d86cf2585038e69280e51a11029629a815480b3006c00e86911bea4a4402c87f529060ed4b62852304ce02940718356814b187c00e8053002e042405281cd037d029602e803a80b3006c9488059058e4b1400e824704cd0166348861d02f60074348861d23320b7c3fa82e106ca512c12581870032016429a83b3014a09441a9928c82670d9409992f5251a4e0c128426984d20344195946f08521c3484f967684d30604195417d8fea1fbc16f870b2331051613f94aa81bb14ac29a841481a311248a540a5861e0aec2d1401b80364fa41d4813c8037083c348861900362df426b916a804f0254870401b875a4fa410786910c3e18141d48269078e0e0c0be818318de006c05280d10b520e2418d83370f1e1a5422880490d9a158c0a6934f2292009c2e080dc814b029426740d184d20f1c10793e9075a0ea41c18c6f01a20074348817d0036060ca19861d18d6187c302816301161b341c483370e3a4e7c1de814502ba01bc2b94145828a037c62289af17e1037607f80dc877b0ef404b809515f23f447c48e170b090e0e13483d1078e4d9a134c20f07521a4430e801d04d251bc0c181bb070654bc16394ff076509a610783a9003a1a4430e83bf05be091c8cc83b304d20b1a1dfc3bf05724d9a1dfc20f0d2218748cc94252d110ece13392c4875b083c3488619053a0074195909f09a10ea610783d325210e061d4958686e707c42a34359812e116a02bc24f00ad0bae04382ea868301941ac42e78bc60b9a0cbc477032d0cee23b8f0c836b078c0da4233867208ca074c03301d10c3e40a8340859f11d42b2429988f20dca14bc47707f509b6136888c84f312d41ee424188de0eca05ac42f016908ee30c83ee8423122c48141d78bae21920c4c6cb1c0505de3fc88ee824711ac1d6411f8ea6308a06fc76312b502a62539218811f11e490f4085859e4c8425290b880930a5c0a3401f8bb254ea00ec0850092007436f864b011e409c108801f03ad021602493e9204e007432a808f09c6048c34380490f6e11fc19d401f80924fa402482050caa023c81384e30246007436f864b003e20ac042947d0d76556c2ff827d0311021600e801f0caa023c81384e3024620ac36f864b1ca212ec120801d0caa023c81384e3024620ac32586df1ca2116408f868700920f6c1e582050f52595c11d8b25077e037c2ff80a90a31007e02482050816007602493e90caa023c81384e302460a6402484370f86007403484bb04f205dc00f8685007e50d475793d6803f409c32a808f09c600741c08048803b1954047902709c6048c21b87c309160a64024830f04f2007c00e946d0109007613c801d096e1954047902709c6048c3d780490c96186433e95e708b90c3e0479027086e122c024830f28da022a187c655011e409c2718123086e1ebc14c93b10f8619f418784b9134246dc12183be89731954047902709c6048c21b87af05324ec433e80490f86047c26084b8886f012432a808f204e138c091843709e60e0625d838082ef19f43438176886f023c813808b086e012208fc11f04fa0efa1d2c20f0b4d0ade386871b0f910a6602493e9074a0adc04790270caa138c09180690c9612ec14c8154874b0adc0248655011e409c2718123074a13ce341847e874b12ec32a808f204e138c02483818c960e9215bc08f204e022c15b81c100910ade02482b70caa023c81384e302460e043429434891f16c42d14381856e01243258211070110d6a25840d915a014a108c48f04210e0632a808f204e138c024864b070212ec1d2d5e711190e061c0840d00910ade32a808f204e138c09180490c96186430e867d0d0e0e9425b82b700d210d408f86bf0336070428344358c961954047902709c6048c33e86870092186430e83a5056e01a421a853301150e9602490270caa023c27181230cfa16dc34383a502ef192c25d817709e639422dbc655011e409c27181230cfa012434492908a67409c32a808f09c6539c09144e3854a3bba122c1c3164a09120ebd32303ae400a21ac64b00ce123c15b43a5a7d2022a187c2ed07520e94187440b8dbe4a4215dd38307720d1c6998a0b0ffe34d2091c04927d2048a128c43504a20aea091c0490246409c047840b111a368475080991de110d66578c9d100232b2129d0011ffa3ffc2a1877484a3094c128440b82460e06813840a868f0ee41a3432989c6036a160c099258909fe29985268247) (ReplayFast.packedGroup 6 0x58c23a8f7325c607dc1d191430ab20ab408b85611869088e00e935884231fe41278165002a12220e6d305037f0074090848b0ff2093c0b2801502c607340df809521b506fe2e380ef098a06fc47941cd839a025485741cd8ff2122c0b185c71146070e36781bf8faa109a0b1c7890fde52b47a3415f89161f0c1048df513cd048609087f9049e059400a815f25c61fe40b1419f8c8e08bca6a816792ee1aba090c1672042059c80c815f02420f9400e87f9049e059400a805902ce40ac2a184891ec63f940bf8fc0824300743fc824f02ca005402c816720561f5436781211fe23d642a1815f1fba1e740cf87f5076a52b4b628c66833f3f745ef817f1f6d063665f8295031a34d20b3c09521b602543fc824f02ca00540af819f21aa12240b390a0833f025402c81210a96425c0c7c02d03ee38820afc01d04120f4c1cc8b6d037a057a0c6c34f23ca345a0bfc4a702b2191c11781df2339059e0fb8e4682c70fb424481f7201d057e12683b1029505162a482b082430b4c04a8fa480fb590400e807d010204841e883c7027a2c94a5e4133816a31aa090c01d00fa020400a80e50b82040681383fe81cb007406e80e3058e1fd417682df038e4b5a071c01d02fa168429885350dc9037607281bf25590206243820907a62694163944b1c0101f600a808100fa16aa05ec093201d01f600e80150102096405e80dd2866038c06f813d07a20f1c59286cd00b2147403e81490b820de41b7810115f2523402a4101803a00cc70b81050202113422f93930d1e409c20e8605123a1af203ec015017a0374040801d2866038c0a4825900fa32ec65f81038ff632f203ec01d048e01f403785ac81c7007412c8595048e051206ec01d058e0d443fa40bd802a0204366801d04b204f4a258103024231ac18a8ce5078e0dbc3a08b25019e034405e8535029203749c9808b02020ef42dc8cc5228502f61238259017a168c2bc842501c6024c0c88cdd218d02f66af8d0f1896351c2ba80bd2235048600e824702fa1b3412c81330242168429a805b06ca0c5c0e380d1033e010c20b808b02be063c20f819082bf350469288011a8505162bc80e3032233bc6718cf0826733bc678880119ad048612c82470af2038c0c88cef1032172a081d44b0d221d04635838a8103007410483d30d2233fc3f782c70e8205ea00ad3e90029006e29388bb0f06508200ac145025e051400d8103002a1ebc3e187bd09fa04f4393965702be39ac192858302aa33cc20d40158206006c0a2801d048e04cc99580150902020415e945f07c21e141d39513051e09640bf812109f2306a090c4f900fb3094606825500fa423a040c481039a0074737812103fe409c25e808082430074a568523150a09640b1882525a61a3409090270979058e247818c802b040c00d801d02c6060c15f945f00a61e1400a8045097a0a820b1c01d00361a24081902704fe12f4adc84048267040c00d81cd028a007412394ad04c604cc29181ff204e096425e80810e96088ca2f85a70f0a099ca8980a508624e3417f910281030944737808125a61a34090c1210435020604095ab02cd040e00d81030f8607340a2801d295a409c2f2826304b2148c99594a5134218e411d81630cf620940c681c30686345c4028d128387347c4028d22831b34741a18d0e830f061c60d8c91068a32620c3c18706b60d2467d418798720d0c6174163803a07fc81384bd027a0842081c01b030e0a3c0dd81c3028a058c00e941b04b2040ca52818d14c20f844a883a70a460a7c22582bb15f20264aff42bb8236045c81d429f97de30346218483185d063600d81cd028a0074a5681630672083c1e395ab031a0154011829f029214a409e913c853f20942478d5d1332343a081c01d0036061c147902721ae08ec0a28259039a091ca56813d0376070c0a580a502062c1421c4103827a083c08182670b750a3e00e81ff204e12f4a1a83a50819061e0c3827f80361a1c0e68145003a04f40ff9027097a0a84124965709c2139426e853b00a208c20c3c01d028a096400d8689048e09fca529425030d09fe30e861900361a240e68145003a52b409e826703fe409c57c84bd05423cbc70b80a4839b0734a138434839b1a241b2943128960732134ccbb100e3282131cd2d06ba098c40f880d1add098e1ae8d2d1a6a2014698425981ca16aa128c68704925222099c20f0f6204cc24041bf8da24d620a2c205003a06fc0a242238f0e0dd43e441bf87920704b2691f5051d069693d81e5204904ce15f850b018a033c737833709be0bc4b2b40e3a69a17149aa40a598ae166c61e40599d1a19241f98fee80374fa402c848b0036007405280e31342409c25e8639047600e40d2858f037e04cc26b868e8267060433c8132837f029402c848b0036038c01c81a50b1e268400e90270c7208ec26b8694834b122c22f85570aaa595c34740e3803a029410281a4814b051409780590916007405282c713d61d743c487ef134a1a3c38e870b0e360604131832b097902960a280590916006c00e875b014a12f412380e3037e1a3c327864d0bca140414f41bf8eb6122c30c861d030219e449f8133a81a086a071c01d02fa122c34886950c3a038c2f28132814b007402c826909160a743488df50d2a186430e84630c9e02920a2c2052521038e32790c5282e)) (q (ReplayFast.packedGroup 6 0x577a023d641201a00749aa8f0b1e120e6402392650442295490640af8096048400e80af01fa047c0b395c5202d059e07e816703225714976879d0b92126423486db1b123e542a4857b279224a4a8784c8832357148124167ab8a3fca08fc01d0242012c05780fd2b8a021c7e940fd81324bb406b811f01fa058e0b180872569058e13280872315047e0369365239e17243ce81a51c3502be025964120420264090804b015e03f60439234815f064432380ae81af021c94b40af83221264057805f0242590402c804b037e4ad494b85a323160f942a4950f270101a600e8068815f012c090801d0d9e01a604392be80971fe400e80690faa128c06b81630da2012c07e80af023e4b8c1dc819f036600743fc80690faa058c36884a301ae012c07e80af023e4b8c1dc819f08ea493a08fc48b2c82047c6d28da31f7608940b38fa7041e11945be8d0b0c32135a08fc01d08ea088c927820f03b6081a07ec04b00d2058c368824f01ae1f5409087f9003a5a3c5cd925f2a5e316c95992e30772067c69a83011a2e03f460480b71ef103f69718117221502be05783e500d2058c36880d70faa1fe400e811f01fa4b8c1dc819f036757147dd40fdac823e447dd80630a9a03f208fc0af07ca012c03481630da2035c25187d502421fe400e802f023e4b8c1dc819f003a1fe424592e303e2081c1dc806d00be093c10a91790a9a0444038886d11ba18f40d987f5290650cca5682df068e061434741b3849e34d401f8e3502ad067e1278225033e5b1469a89a10471047e09087f9003a08c406b804b00d2058c24580af07ca047c36887d518b6042c249910a823f017c36884a30faa1fe400e822503b603f40b382070a9a083c8b240af809601a40b186d101ae128c3ea81210ff2007476f811f2d1e530c5cd925f1fde44c4a978c5b022e4b8c1968223015e119208fc06902c61b4406b84a30faa047c7f793e90445047e06b91a30a9a01a40b186d10faa04843fc801d036e4b8c088811f25f206cc92741b78a9a018c36884a30faa088c927820f03b62a7c07e404b80d2058c36880d709461f54025805927d2088c2389263036e482a111d203249e06de11281668097058c06b822725c60ee40db80690da2093c3ea81210ff2007402583e504465a3c80584250a86208c3ce89b1127a2bac2bb844b09d20c24067952f060234d2111c6d10faa04ec111926325c6171441189b1127a2bacae28430844f06dc0b180d700d2590402c900b1fde150c1f28fbb0447019407e41b780d2058c36880d70faa04843fc801d1d1a06dc11392e3077207c4723822304a61fd4a4194330fde52b416f83090e160b241a34253849e007469a89a124c608e6127822528d633c208fc11f18b5089e1f286d10faa1fe400e82230262089c11c94830fde1e2c0824239a4c604c462d81192216531422a8ad6844f017c36884a30faa1fe400e822503b603f40b385410a86482c082820f2a5e32fa111c3e500be04ec07e92630da21f543fc801d22f2044c1188c5a81fb1b442518647044a03f20dbce8d0097035c98085b501ae048403481630a86493c02592f903671b443238225221a1972025c4b500961b443ea864712e5058e0df80d7255904ee07f854d237103f6a8c8d76819b07943239187019a153408880fc823f1fd4b62813b1451035e03487d502421fe400e85c70d9e06cc08f81630fea520c3f796c505de0e3409d871d0eee28a429085e501ad058e11c811f82421fe400e8231023d035e3fc81c31a3a33846328d5107720eec14d8225044e1d6406b8bd6823f058c0d980690d9e1f540908c09036e571408f41b78d9e171c3ea8d61083e350c29a852f0a5235bc6a78d55061606da08fc6cf0faa02642e38d61181211a41118bdb07ca367c7ff950f1a86094cb278e410a6a14bc07386430c8a35bc6a7811f110d088e251804b096a09e411193d70c5a1324110841d0d6226a420a8971024a143c4a485a482c704843fc801d0462058c11cce1900d1058e0d980690b8e1f5404c82392b8a1b3c813824f1fe2058c7f6894b12560ff470a4239ac823fd211ac429115d088e8cb862d04f106ce03485c70faa04843fc801d036608c43678426840f269465f41b3840e06fc03481210ff2007411886cf0b8e1f546b08223133614d42978529181235bc6a78d5501ab03540d942318fea5b141c9422393361074b2792b6840f0484043929880d3088c0c8801d2b8a01a20abccdf07c101a604c902a808f0e6411c823504120f4c14a8069079e055c67c804728fa0a7411887b1040d06fe04381208323048400e80872585048609081bf03224324955809304775714806419f99e250cc66b4191ab8a06fc090823b0faa128c0cf86d104aa09bc0c8816720ed09be0df823b033e095436884a30faa08a40498fbb02cf191c0b391b284b30d3483b42558ff209546ea801520d109562bf826f0029067e11d81bf02421fe40b2801523de3f3c84484a30faa00749188259033d08ee0df8121003a092c95842118c8e08bc16c81c8837f571428e81be83873584a198d26837f04847ea812100b9058e7f88fdd10463f2a090d4fd037e403c0df801d02421fe41278165002a122c3fc81632042171c0e1902a839b179419a41bf837e4d440df90cb0ff2093c0b28015024206fc00e815f039a084411187d50916) (q (ReplayFast.packedGroup 6 0x4b2a0d2c651249a39ec8ba836d04da018c0c49256833f1b6424b9073216e37446e7909703ba1e7c265819712ce413c9e483710342046c81e401181c6025c0c880f3014a150c36c8d7b092e067c0d294bf1336088420e91c3124a22d40089252834b189483996150349067e36c819f25f506965dc954c833f150c24b83e706da470c492865124a506460c8807f01c6025c86a419181c6029404b9027031f01fc0c7807f20f5063e1f286d900ca1904720841f217d063674f806727da3fac224844f00e60c944b4852f035605341718453048a4d9a06dc53f01b614f2071c0f301c64c120c3c34d249d038e9a49027014a01fc0b380e3219612942a1847307ca05f4130932326b617c45a4808310f61944933417d8a86129423983e51d3e4b8c030810524cd038e052854300fe05f485c906920ee1274071417d814a150c252848924ce038e306803508e60f9407140db89b6036a0b3c1670db2409c07980a502fa02647fd8ff11b3a3fb42e1854307ce1b342f88187173e09b41fe81891ff1061e7d281ef0db217c4109417d82ce1b640528497204e03cc64983e500fe026404b808b2076107c2a191c3124a19447a94167a01e059c03f83e882cf409c0798c93014a3fbc980930b25f2017c0fa8543093a1b340b39203005a05ec4369693023a044c97191a307ae35fa0bdc7a50c82493a0b3d2f907ce07d402f8edf04da4c24795943d1d5221b4971879514360f5c898899b057e1234067415f924a470a0a4c85121f6522a079d34101e6360428e41219aca0c42008c1dd0ca20044aa0411f9b0257f2082c6412a96132a081d31f235a065c92c40f3a68203ca080cda30126375207ec47b08ee402a079cd8104d5039606f900a81c70194320825b11bd028e08b80a281bf024c86340d783ea07747dd40d380460ca2058c1ef03ea3e9a052c0a52579013e0278c74814b4d4404b80a50157436c03f9312814b4d449a0809701320dea03ec0c1110615f2034c479031d006e05280690036011c32a82a5084601f42f287f9003a07fc1f18d81097a094203ec07d0f62360409e806e814b006c0238081a836040203ec07d0d124f8203ecc490a5e416a037c2372a4a0f8a034c5c7003601bc03e8047003a02040794015808e121c3fc801d058e27ac3fa806904620bb416f84bd002a071c95d4081808e1fe421e80e5045a4b5a03ec0810bca195415280470ff2360403e4081808e121c3fc801d014a035c3e883d10b2a466467280aa80df006c00e80dc8037006c36787d50b8e007405285e500361f54367801d0ff202042e380a501be52b402380e31ade0adc21e806f029216446348c5b1812345c06980b1068a4cac691406f8faa1b3c3fc80e31ade0fc400e86551a6a0c140378d690baa35ac31a909f052501be3fc80e30d9e1f54a4c8689197e06340378fe481c7121ca138377052a1a2408f40df8ff2007406f943302fa040a06fcd71008e121c3fc843d01c60b1c1ec814918d2037c60480d3126a345c6be94dd0811038e1f8944b0a6214ac68b8c091a9e355439b86ea814b1fe46b09433295a03f200dc0a5008e02042e3801b020a038a08fc5310a6a1002082c68907c5040e02384870ff2007408140e3808e171c05280810036038c14192d681c71fe400e8047014a121c071810393d60b1c034808702bd038e3fc85c701c6011a079c7f901ae50cc099859481af1fe408f401b82ce17943fc8047003a5264081801b03fe035c1f194990206121c3fc861b02f60944a44812108aa1e1c0a48591020a32640c38c63183603cc8cf41678ff2011c00e94990206006c06b8ca882bf108c25e401b89fe006a081c4870ff21a4430f861b02f6035c65d8103040d047e2d080fd82fa08aa052c04729321fe400e80a481af08cc5c58fe8814b40ac04a8087072d020608f8047003a08242e380fd0faa035c21e84870ff208244d283d30faa0e6414a82070102509c4dc806f075652646d7839a80df01bc05241218ff209a4103411f8d9e03f60239499003a40ac04a808721bd035e3fc81c31ac20edca5696c5045637dc14640698f121fbc3c5821a8097075434a404780964d44023812123ce011c0258121003a01a406b80fd25da1b6c0c883b9007e2eb47ca8fbf03b2089427a93d3118e09d40d6805281fb012c0238069037e2eb47e940d7ac824082034c04b024201a404c92ed08de035c0178087231648d4057c11103ca0c746288071044221d4436917110be4e94092831e80d3026402387c3003a057c237848b0096462c95f80690b8216342a08df5092653ac0ea8e1f223901a624986cf27aa0bd2023c04b0242011cb47805900d24c0c9a3900d005e02bc976811d010e4aac0f8807110ea23c41b9831b06124504a878a96815f5a3c8069347003a4d54098862b24ca4aac0ed91fd08aa531408291410636286c9d495a880d30484023968f009600740578069202e409407e964f0fb23df207ec1312d1e107c4d4900080d304840258047015e01a404380fc80d3026409880691352021c95191fd083e1154b2794c5223903f604c92b4815f5a3c7f9809901ad011e0258121015e4c0c9a391bb01fe08ec9a3804725da00749aa826524c9011e9a3847107ca5904806802f24ca00749aa9641201a044c02392ab00c6076c323807110ea21b442f93a511ba25ec48e800d1652) (ReplayFast.packedGroup 6 0x24a7880a50202409c5d680d900aa04bc6bd95dd0bbe2b942c98137072a42a4827909707ce1254856833b20e504de86a9057208a03a433a83d7214104be1b690be80ab00240808bad01b202946bd85df15ca409c09789e3026e4a644f18bad1af6015209bd2932542461488b80e90cea0f5c94641319cfa459c8b44055a56e463488f805501d24a32097c097014904060808fd5001253c405280950202423a05fc549013e2b4c470857d017e03048ef82fd11ce5154ad8410180120294a78851c81eb025426a40df87a20f1c17b40d98bbe05541eb80d8814b0294ae280df26b5038697187cb2252045462c826104e609c46138c3f1d5e303a06fc0a5268257740528bad00124d242ef8ae5204e4b8ca7893052646036e1f29357219646f4250833b24cd03662ef80671fd64fb455780d380e6038c10b40d1894e127c85c40cd87ae177cab040c99b7a2b6c0d340a5a55a403c00494f107d1024680580df25510206080816480d70b0c28440298a8605fa004c0112b8a00440048d81025e17c40404009a04e002401482c1205900260088009005101568c692b70b02447a004d5dd0011012e80c8f97183e3dfa004c0092532097c004c01d00aa00244f18fd50caa0a9417386050be2122c3db8ac5265e11a41f2802f073a0254480890b156e01ac95e918d223e0834048863d0095002600e8655054a0b9c30285f109161edc562932f08d20f9448e809911fa029400490011eee3f7c7c7809f021a0d847dc4009a0421b4c30284691f2e3f947bf803b0a9a027c086803309120fe40f582ad120224149df93a5121a249c00480f909921664b1540a59f063fa48128f9b0066153408683f912024e94489831d1f89015602a8fd500aa029495289e3003a4adc94680c9019a447454b81e52469033601783e5250e0cfc88240c9a2464a1c95f40a580aa4a344f1801d012a03340648eb3257e423405281632469033604a802f08d23ab484580a5231202bc91940c9805e4a3423485c3023a150c1a584e9141e032494683e5005e0cfc91b40c9805e01ae9469093232202bc91d40558132007447e806b00aa1b4c80c8089a042470c49288c51d2d01567c18fe9204a015480e406ba00623f42f8801d123a025c035902b0da6406481080b308d20f942e1854323862fec5cf8447124a248c0738e41127a2314496888f1ec6465486b8d5b0d4636a427c82a70b3e06846ab85110bed01ae2f880a5029a04c46c340558b86150c17d402980224d6c00e802900aa122c2f888bd07ae155c0a78c9480ab00a498292e30be2122c3db8ac5003a01ac9588fcf25564a7c23a805480d74b8c80785f109161edc562932f268a15740f8806b083a182c71b80890c0a00fc48b954509d2161c29f84551bea0e3c9eb408988ea0f52035c7b70916163407a80e0805317c402c802900d602241eb87b910a6213c3b780c9252a3fbc98191a3226204ec0a98125131e076c92740c980b2033406492ac819b23f48058f910cea3de2064c05907d200740a98125026e55fc38e85210a1a14dc20e937d06c6076c931408980b24b8c04492951fde4c0c8d1913103e22d248e64089a5c6053409280c901124ab2064c8fd20163e440748f7881134b8c0f8939680d700a42f8801d00d60f5c3dc8149109e1dbc3b99483070a0e1c10782ca80d74d4401492e3003a01ac9848fef25f24c0489883e700560cfc927406b8be216ac098803f23fa054c044950f255a112c971900f08aa01ac0f882cf01c213a430280d128fa20ec1e0853901a60422053c571218d00a62f880a7005236947198edf1e0a3a9c9a29601176a044c3dc84e9083a4b8c0f882ce805357740538431005101560669230805317c47f5814d02aa41241e68b2526ce015420e8029149231bc0a3819b27ae112422b9305201e4b8c71782cf01c213a430280cf2db61a3a014c2f301b23cb40e394f3018a13ec0c194e30051029e78980a59fd6029c2f881ab2bba4124a6f4011814a004496280c9034a2eb406d92af257205941b3929b0352409c95341a980f2170c2a1841f00ce3af42f881d9231e06a4890814d00e64124aee815501c60f340e141d980ce3af403990492bba038c946855b05f64482064c1a500224b1406480db86be036a064c0a500224b1406481a4831325a403940c9abba4ab40648189031b2eb495b4189a04e278c26a806100f2170c2a19027254a4a6475c83e70cae062488f818d258503268138bad13c622cc95b85430b861224946879f253243a40648b19223e0454824855b2319036e21180670be24b5c21794bd0cb6010c8ae80da8387156ca6f8023009106de4369692834b004496281a5036d06fe3af8418836f06fc0e18fcb1b2e06da0e1c05d1b024a620dfd2951d4e06de0b285f1036752f4021804123a1069600881a500224ab20d2c07f02cf01747ea40f383e6077491e401180222eb40d2816701e6097a0d2c16701e64c120cfc0af249d059e0b38bad0021059e0cf816700fe14520cfc09702cd06466258c470b2e316a0b3c01100fe432c5d680bc802303cc008931702ce01fc0088179812e43720b3c01126ad038e2f89049029a05541e68b2526ce05e406c8c6e802303cc0c8930d02ce004474f80e3012e02940c880f31af6067cb47953f02d3150c2e186d9092e543c8e189251426069422183e702d2)))) (q (q (ReplayFast.packedGroup 6 0x20604080391b02432a040c0390102506c0124081812600940409641201d0206012803900f20204114801d0012037497183b9297a4b5c02194f7038e32c466b4081803a4d041254039804a0074004804729e200e40e98bad01161b6c04c80970a4604dc7b383b91e9e091c7a98225063a0202045c02500722eb4004804703a653c400e92e30d9a092c09b808b20a63d74088847503e200bc038887510be13d483b408b80120094023803903a604dc00e94f1175a092c36892e30772024c1148f9113f2091c040cccd22c2335a01cc0252b8a00e202ac41f2c9d00e601c809701320024012842d008d00e60128009008e53c401c93e90b5500e601c95c5004900e680780250012011ca7886cd00b200740499069219e431c0f680392082286c43a885f236641da01cd4f1003a433c06890c707ca02cc064854904b1009601293410072047c0124039804a01541af802516f200946c0803902ce4ab401cc0251b02147407e80090dae015401287f91b0210bc81380cb25ae02043ca942701ae024405585d90072022c7ae900d1f760f9c2508543020102060588025297a0104021842f272601545d292d7285e360400486d701ae02440408799014e32f409e8d5f0302037c2038d3301b614c405d82da8163002436b87f90f964b8c0f9879b235d00e601c81a681571fe429f85050f8a1e04412964b04c5029e06b8055004a3604065842f00121b5c3fc80910102029c05581331a6602d4a37919919020b8416f8257048633ba055c5c1176a0ae429e8d6d0a3e207c69983c709a5029e3fc842500722a8a02ac02526820152046c46d02522c7422285e70991015604680551fa902360128d81011a015402e408d80aa4ab202bc49b092e3d8202ac057004a01546c081b080d7126c7ad40578132015201cc4770dae00e450d84e910ea101c2de86052731015605880090dae009421780550432329202ac02516f2360407280090dae02c43cc80570166009496b80090ff22de402a8d81016e0864444826680af002436b80b1004a0fc42108915111e039c10c8bf280ab087c053402580aa4b0402a92990012015404680571d3e4a343cd8bad0ff21f2c01286d5204e301c4f1818d0daa35042e48d5f0a6a14bc2948d6d1a9a354c27880d480af009400486d500aa02345d6902700e6075402b91f1254248cc01a93f480af01cc0ea902700121e6436a89e325ee122202ac055262e01540128fab02f101560128009011a2eb436d80551d3e015c04b81770ff21f2c6bd902710525a3c01f94f11c6a02ac0ab8d33077205a496640579f5602345d68025012e43540128009011a2eb402a8e9f204e025c3fc87cb0db617243cc8d5f0bb2063c0554055801200940468055012e1b6c5d68d7b00d6266cb47803f29e2014c20e80ab1cae249449e8a1300ae15140cd823d261a1e6420994051b56442202bc08d0012009402a8bad0db61fe402b81770f9602f2035d0270db62eb46bd90ad215217243cc849500d613244928a13280a41ca035d02706da42a202acfab012e22cc81386db025e43a45d687f921aa1e649cc805512ca4bdc3e5806b120a0daa046c08d1faa03d401240a588da125420f8991104d0236052808d1fe9029e3e58cbc814b0264012408d804a3eac28e403982321e6450d833d10e611141b44025a55a4d5c9828025204e002436b8bad0ff23eac01c80c51d3e01cc8748625011a02e405280a71a91036e699825d19dd02e60ea86d70ff243a4312808d18a630043ca80a506fa19a46a4814b1a5e258405c812504ba21e40419138818b3eac8658025175a002436b92e303e6031481380751f564d240be93510bb22b9406d8102818b002497186d7004a2eb43fc87cb0f3607cc05ec217197900e60128bad001200e474f806b011b1b5c02a8799269101ae039837f06fa033c06281550a5e4e4a01cc02500e64fb42268feb08e60f9481380090dae2eb43fc92e300ea1f2c0c483b90f3634cc62c8039134201541928121269214bc0708d5f22f215a40804055a1d218946b34025817a009410590cc804b02f40128c9303ea023402a806b2196179403f94f12ad644c48d19303190a53aa035cecf1ee5015605e8025011a07d400486d719261244035902700a901ae004806b027601fca7885b5260244c48d18799028904ee85590c72082414c87180a70f3215241fa8a1a80d70024865807f260244c409d8d7e80ab07d400486d700be01ac02a814900fe53c498091a325f24c0c3cc811302f624ea0a4c7f92156431c829802f0f32044c70d8a3318b228842e2863f0f8a432417c90ce80ab2b6c3ec8a0f276e42ac86390c909d201548344025804a3d72046c00925c61e6c0f986d7011a052400487f92361023600492e30f3607cc1dc86d7192602f43fc814f02c602342ae8183215644c48d1802b033d060e7d5802f298228ca046c5e50ab2597cab5813725c64324820811718b230f404683810a4206420b1d2e300121fe48fb950529e2414c0888ec6829f0024971814f29e2432a0a7c7f907d905262f2842900121fe420d8b9300b504ee3cc80b6826f17645724101a9f62584a0240b782020df4a528bf3183602dc6484101980e32f462c80b706f23452052c9510e920cc202ac60d190d0026080934100aa4b140528009012e53c487040d9921a04c202ac1012b8a) (q (ReplayFast.packedGroup 6 0xb41d740059eb6426402f879f00c607f408e80050056472c11f903f12c242f456d912f20a1013e25f800924c2108c25f8009009242fc7b1848907ce013c21793931bc60e7c82b4049a682025425f80090092498404740b9883a05c2047cfc10912023c7f24049809212fc0049261012a0f9c244863f093211ac7e0815903c606d4117919d0f32150c2a4902d204203347cb4049a6820254211900280471794a038503138e031c0a68a0f00460e9c02440b7a3d24e144b040b583f24bda058c5c91ab1007e37383df1f9206741488773003e1962057d101049902ae2e981352b6605444ec40a783c607e492140a389123dfc7e08f9705ba3f9204bc761037d006e36384bf2042006c8164093890e193ca2383ea802312fc36386d50021013e0168113009d003e089854900be003a048c09b1bca3122007c64703ca0c7400791fa811f1e7c0da400b8c7e08bc0f18159233a002c9d040659fca12240328f96811b401ca4c934281171e7c08d81f9011902268228adb20ad01fe10095b880eb430c00e90c080cb152432380651b96077c42f800f11bd019e0f3819680c71b2c8eb405d8f3e11c43068bc500ba24242228e7e80bb11c4af08bc4809f07ec89781b6807f17142a18799056100e6a7d886d2d29009601580a28013002400a802504f610bc2f88bb50365005600a929900ba57140338039009e023c02e4039802a3f5400480250be2005403a804f251a11a402e801d007e09ec017806309161edc562807f1c6a014c0dd80391c4a02bc739407f802a013ca7892bd002a4a3400480250be201743db848b158a4cbc88f802f009e01fc8af80af23b501fe56281f70b1a463422a83912399018e0048025002a4a3402e801d009e00fc13d80631c6a014c0dd807f1d5a00e203fc02f0be20f9494694f101563acc75f833f1ce5018e004801500ea278c02794f10d8e122495b81f7005e11a408e8071257a21bc0af405d809e3eac00a9298809f0054027805d1f96571400a804f00ba018c7e5404f809e5714044404f80ce017400a804f175a3f52027c0090dee022402780910049013e03f801500121b1c0274089802a01747ea407f802a409c4f1404fa51a1224960804f256d017603a801500b901d69568015802a2eb403f8ff50132022403a803f00a606ec00480251c6a01fc13d8edf04da00e203ac07500ff00540498089007e022c02981bb00fe0024012801d007e38d45d6827b1b5e00e2049c08b002a2eb40d8808b002a2eb4807408b802a0224045807f0916007401f8009004a014c2f587b703760bac22a858c811f007411a408980ce00545d680891fea022404c93048113005400480250bd62eb4044808f00fe122c3db8ac51fca12240498f731efd024e7e081931f2d023e0d8900e8113005400480250bd6022c03f87b7013214942458088811702641f44089a65e11d456294f10b1a11541c8939680eb00545d688c280cf025c004401581124c34044801500ce5a3c01f800904f61b1c04593e92a7e3a7c71a931700ea03cc04794ef0ded023e73d8e2b032e3b0a045c0152b8a0054004808b0049022600a809300cf0054ae2801500c74fb4227844900121bdc2568066802b00540538ff4802b005403180992031018e81380a711fa0024012808f29e201fc00e801500b21b1c04485f129e202cc8ca87d92bba435c03140aba32a06ec01f8e3528e9018e2b5902b20421b1c8e189230b86150c22387f907ca36a47cb84f900c6083443b81950c8613ac277897f110e2634073876517f22ff4351882d17fd029e04c8014812f5774012408f8a3a00569828015011e024eae2807e811f023cae2801480cf002401295dd00ce09ec0694021a6760082047c08f00121bdc0128015012309ec03393ed0892113c03984ad01c5023e0048025002a022eaee821700e5005600480150ff2009203dd3a91435009637d801d0df1005602c800904f6005400e802526163b7c98088c3007e409c03d801d26124be41f394f12606150c48e8187240500968138025201d01ee71a8053037600e2012c26b007e005400e80090df2009402981bb00f607c4aee92e281031c2438b850d2c0101ee4cd841d007e38d400e80090df209ec03d8081152e3c1401c4081807e38d400e80090df209ec704803880f7266c20e803f1c6a17c400e800904f637843ec8431059e13a4b008039942e17448b84025802a007400486f900f609ac32a80590d8e1494a7893592692009401c8b57152e43fa01cc02f00be0f949a893231e22450c08c84f1119e2a5c50d860f0c12551443a886d10e221cc55b81ad1152065443f93c909b212ac4ce856e804b4d649a485f129e22474017805f07ca02cc4cd91950fb2577420e81ad21ae03fc971843100e221b446e84890c8a190c017807110da4e9443a88a911920b3c275808f0e723c448de897d110a262c0738765004a09d41db8153024a2d14aef402584ba1a943538bf7180620c4602401584d601fc98240098012108c00a4009802a0094004953d008d005604580812682005401c408b9b02020601295c5004a0024023803929e2005600a816680734ab400ac0391b02009401c941b004a195404082a5003a00243fc8039090e10bc1f182370dca186ca1794bd25ae010ca3794f7038e0b9416f9447121e099c34482c7002a0a0415785af0a79) (ReplayFast.packedGroup 6 0x2404486824f0f3e0ba402680b50d8e1b5416a927f24ba04c4940405faa7a017a018c06b27e600c202fc24f00bd00c6035802101221764018802d805a4fb2018d6630102176457280872a7a02a4127816502e210740028031226a01f496740818bb2093c0b28171000a1b1c36586d526324c6c04787e307be10fa03ec46d000a1324045892522c624f414b40318bb22b94043953d0152598c0028031224a43ac03391088063176457280872a7a02a4b3180050062122484b92cb23260f9c01e896b247900c62e485d915ca093c0b28171083a54f4b318087000a00c4274807d2d520b14166874b0a720f642878153024a28fc42692ff216e46ac8b4952315a501f600285d90102093c0b2931b07be4ccc09f8139240e2c944d9941280631e7c002846d023612248d48031055a152404f807c8153001424a849b215102460028021261901ae2ec966d2a7a02440538021000a021c054806b24524bcc0569279016e2b6c7e080671f2d02de2ec824f02ca00140408bb6815b17641278165000a0874afb8625003e1f2c65b8d590b9212c2035c49500d502a601090188123021c49080a7049e0594010800502e2176420e922920323f046d7809100ce49e47cb8b4d2ac1004e12781650025029e0028ff4812704d49994021aa7a0082048c489205604b40dc40218042174c2a984b71556001425f8015049e059404881c1176e014a010c005097e005404881c10ba62eb4a788f632056014c26080171efe3b5cb368f970d9636b46d484bf000a4e6c801846d245204347e0822f03ce02dc0104091800a12fc00a824f0ace017e00284bf002a53c402f86c70d961b5426384c50122024c0539663261a122419392e4814f3fc47af8fff1f52407c9e285df014d024e2e98bad0aa6001425f801526c61894046808f1a79024600284bf002a024480e9663060502465d6902a80bf017c04884892032001425f80152cc64c3404992e517624bdc3cd879509524db2053c0d91201024eb3180a681232eb42448005097e11b49b18ff527364f1448485bd0cd63f02047c3df03ad017e0b2805f2032001425f80152cc61224002930d26d64b945d8804c80bf001425f801502e2122420e8bad000a12fc00a8ff5205606e4303812c805b2abc1994005897e0014004401387a6052c09f8091240d00160438013097e001400e808f21b9004e93080a9010e004c047866f20f6190401690e10daa0cf41519044805b57742118087005a023c85f402d8152004c0438005092a0254049907b214219040cb905724c20254850879f023a11bc02f8489017600b44368a330f4a1b5426690da8153021c1f8808f05ad024e0fe8b2c811f0254009c423097e001400e8087011e38fc0498f6500c236cc5bc901b085e000c80283e7007a55e40b8839b27263eb481188f51502150c7cc8fc31f0206bc04f812701f2056401880128127108c217808f1c7e2de4043957927262a0480c8daf1ec6400c2448fc11efe0e6c58088f51f2d024600b83a0811f409c9a090032682498400284bf003a40a400284bf0006007410e842f297a0104047817116f2090424a83e7010e023480c8fe51ec63f04810854300c20412047c17100b6021c37385f1266602b45da8ecb028d023636a902c811312fc004400596f20012027d4fd07ce025401e902d0f6e17ac56280a2804307a4317822f013e18fc1f38499021a079cb21831d270a153c2a881cf12c222dc45c88b523b2472c488889712de1ccc8b480f700422c3a013c0272059001625f80050093021c0044005800a43549a080952031001602490df000a108c0248089097e0024a4c949f009e02547d78fe91b6e00f41f38655054a121c25f8fc5085e541c1f18237012605c47c184bd0b3a13dc7cd404f8caa013a044c049000a195415284bf001202346f38088811b0014b208049012a40aa044c42f2a0e018a027c095011901262118005097e0024024808f0152527c24c846b009e229402f83e72142122483d80bb023a00b4323816d02b20cfc43a886d10e2237482b90db1152217c43f8541011204d42d98175055a0c6c3028091021102ee850910f0911013e00284bf0012023c02740a9a93e526423590991eb6419c08e8d7510ea22a4217950707c640fc302815b20e9023e25f8009000a0124211808f012a00f41f384bf0012527ca4c849908d63f942448fc103be0724032815902fe02a445b8541024a229c9208f7f02b618141f1408f812a023a024c4bf0012001432a82a5090e012405d938b1b7e018a05dc005009212fc00480b30caa0a946f1806384120f4c21783e300de016c031839a809312fc004800504120f4ca4c8655054a02ec04a80490d8e1b3c9488b6d073240b46d781c5037a45f47228161050e052a024c095097e0024a4c848700924e2c7bf4049812a00f403084bf0012526405e822f0092506c24440498c8e0f9c25f800929321264235803102b203144b786af0fa201247cb8549013e0d52024c4bf001252646d78655054a0122062c46b0682576c15a809b2042536c7cb40bd812a3f0205dc0050846025425f8009011f52648014063ad5e0c62027d4fd1ec50126037832f0f620aca002c00521be02549a0902a800b001486e8095268240a2002d3410092108c25f8009009e00147b1926100be0f9c001842f02e24284031811d047e))) (q (ReplayFast.packedGroup 6 0x4512068c00525610336002934a819700149a440c9800a4d3a063c005268d0316002900c8187001498340c1800a4c0205ec005260502ee002930a816f001498240b5800a44c2058c005221502be0029140815b00148a340ab800a44fa054c0051ef1029e0029148814b001470440a3800a4c22050c00526a9027e002934c813b00148de409b800a3a0a04cc005234502560029178812700148df4091800a4702047c00522c9023600291ba811700148dc4089800a46b2040c00526a101f6002935a80ef00147894075800a498a035c005249d0196002926480bf00149334057800a49b202ac00524d5014e002932680a30014990404f800a44e2026c0052645012e0028ffc8093001498f403d800a480a01dc005241900c60029214804f00148f04023800a482a010c0052425006e0028e58802b00147f74011800a403a006d0cb000b003404c84bf009200340088005211e38c420e8011001a01b400284b3172d003625f8031097e003400a94fd001100563748f630023025425f8009002200349f481c1040a014c01d8efe80271bb4aaf4011812a0044009800d000a12fc00a94fd2b92006a009c00d000a12fc00a94fd09360074010902b000a12fc00a800d29fa4064053953d11fa11a43678daf1f8240b49998125026a0194009804a804312fc0028015001a53f4a9e801d03a640ac00284bf002a3dcc006848b29fa1b3c02790028023008481384bf000a003400a94fd003a40ac25f8005001a0054a7e8011014e23f42449003006a0f9425f8005001a0054a7e80590936018401e9021203239042e185432386013449289231efe2314486892d07ee104427486a3141e072a008c00d000a12fc00a94fd003a40ac24484bf00220034002801529fa23f41f280790c0e3dcc801803d204248ac7e080a3042215647f18026804354f400284bf002a1764b36800d000a12fc00a94fd2006003400284bf002a53f400e902b00462b6c010801108d2003400284bf002a53f424d901900ca3f02011c021002211a40068655054a001425f801502e21074a7e849b003a008c80e8f831fd2013407485c91f36024c8194023801a001425f801529fa3dfc234800d0caa0a9400284bf002a05c420e94fd20323f9402a80e9205a024c7cb4021801a001425f801529fa400c0068005097e0054a7e801d205600f4006848b00f2073400883e5000a12fc00a94fd0156028a008c00d000a12fc00a94fd1fe9003601084bf1f560034008809521b90036044800d27e6015a00bc5d92bb10036044800d2cc6015a006c08900224bc402b902700ea017c244800d22ae1b1c00882a527da062403980170892572413b805109ce05ac011400d804200d4008962d097e3eac23482ad294613c408d80e90186242448089071152243444080c10136003400380a1013a01ac18380ed110a502426382fb0876150c2898077081e471409a933680eb004497884bf00423eac23490272c5a017c244807d0116020449284c90932125424d80748103008401a902700be0044b1692f108d210cc46283f722ae3cdc27480810a2e283c063814b0bb2474c04d812526de0454a88408b802217048ab8081831201cc7a2801680fb008401a8011204e58b425f8fab08d20ab4278811b294603a406189091202241c48288a9121a22049e489270182048c8e1809b001a028404e806b060e03b444294090a2601dc8e295c9026a4dd203bd1b522d24162035c035116605ba02fc011175a4da202bc011205101362349372804738e4b3193ed00a6113c28b814b29be06f42299556804300440029316802300440108005097e05cc00a4021897e012400290b1012a004200fcecb22a9004600f80210022022401193f3092e598c5d6846d21d2122402692e50a86015c895818900e6107400b81d5035a1184922405787ca13b448094fb24890136244966300ae4fb40c480730892113c20e801705d201340e2828304ee0a1493f94df0296162435f40578912017c36a902700ae0174ae4915a80af2eb402b405f89122eb481380570b860174052913a80bb07e4278811b00b9015e5d88326802f2bf4029852f002e575ca6f4023a7e6598c9768bad26c21e7c23690e9091249dc174818b083a06248a94011897e00c425f8165001201ac0089579083a409c25f80211f560f94002805f00463d8c97780611c8219047e04023802249e42f28daf176d004625f800900d6008425f8011204e23f2008c01f004212fc7d595f70022408402b846d00464f1448489050b7a249c33591c31f79008e7d48f510a86018433386411f3d004600f8023002201aeae4808c804712fc004805f004257dc0028625097e3eac00f85e50c0e008c20e84c300b604b448c40238c0e0014914802308da01ac3cd8e57016a24947b688c51e4901aeae4902c80bf007c8104031849e0022010c01f014e2eb400284bf002a008436a95c92635008600284bf002a021c813966300424b3c97d90b1261a0f9c03092530c82392c2654021800a4c4a00fc4bf001201ac9f9803100d6008402f953d000a1894874824f02ca598c0b885d9083a2b94244807d010201dc224844d155e007c89487cb01624bd200fc5d9049e059404383df2666007c83e8139240e26cc02180af05150206b31824f25120f9404381d525b642848cd9245007a0184075407da78a) (q (ReplayFast.packedGroup 6 0x76480890711ba4f2431f857d0f3a571406a40198006004c0b281990bb259b402d80ec802f000c00981650332176400280d12a7a014c2508017015a02e400a812f0121005609a801505564fb4a979386802f2b6cae29663012203e401b80ec8007043c23e8003021d00561ef95608027093c042400f9f6e2da40354007800a066407b819900be003c0f080210332535442f887d1172225c0ac8647045e007c813808500ee129c0958517029604949d08083000e0124aef8088801f12240cc801501c6005404281990042003c00981c12af201fc076811d013a04ac50787130eb61d74ae4852f284214b407040138156022c079812a801f02140cc84a70042004c117801f038201b4025807f00b203b4628800f005e0302009c0f1010a07040108199049e059400a80b1013601d423c804b00fe49e4086806b01da00640208043169a0814009802f1d120bdc1458057002e088400e804c8043007c04282a91ee5007e0cc801501c5007614c85c5023d00560cc801f003a00540598009049e059401180df0146121c02583e316f210bc03184030042181404f80ed09d211e401240238012093c0b2801f003a02cc03c802b01da045c0168423090e012c0018b79085e52f408384bd285e008c0378b4d065e09240968140805b005405b402b803e005405b80090c0e093c0b280b30096018c011c0f3003601ec04d401f803e066400a80b716f2032c00180810232108c0158543007d007e0cc801f002a030c0258b7901b6033403d80d8803f066400f800501f1007e0cc80150056001423d800901d2028c667842316f20284029802d013e150c1f381190072015200ac08500f2080c022801f033205cc011801503c2017a00ac199002a007c0d68173008a008c0198339021611d4015807110ea217ca6a80cb021600ac23a807110e64f24438887f10da4e9427880bf013900ce23a80b300da03b408881f710ea21c406588a910fe00ca011c1c10332093c0b283f1011e036c011805107be0f4c144803101da011c02dc0b9064101460cc8023011e093c0b29247083a05c401d95551285011602283d302960664127816500ee3b2c028805a808b007c0cc80b300da0424076824f02ca11d4015806708520114a9e858b00b6025c0d68ecb26660404038887510e222a443f80690066032a034c0230076391c0184067803e06640768e990332093c0b2841d1df6016cabc81711d962d5c999807d019601a4040401f803e014620e8e98803f066430380ed0bca093c0b2847500b655e40b89393176a007c02881f7010245bc04e40518076023c080916e803f093c0b2801e802b0fc400a819901ed013e07c80d90126036c2a4831d01f6372a026c06518a2023201bc06700a9001600a940b002a000c00a82a3003a001406b803701260054069804d01d6536444b8b79009621cc06680db0262286a026d341002900fe02680bb00bd001600a8005000700240018cce800b00fc06280050152041404c80150846014405780ab009e02c42a681130175014607f847b22de031c01d805100c9031601b809c81530054025d2610011001600480150856333c00a8423000a00fe1518014800b00b404c8037000a598c07680370241001601680050152039c062804b0206049c1f380e525b100de0048015006e12dc2ec81350abe03242df839a806f0054217801501ba0074abc803f01ae036c24280cd01ea093c01b92d707364e4c76588f5266603b403480d4807f005401f85f107be1b9cab4824f006e03ba01fc0150846037400a917b2af2041401680fd007e01341f381230a860202091c47b0072046407140fd890a032a01fc0ff00ca02c401f805681df4b5c765815281bb00549a080108193157c0a140bb88f60f9c250803881332de400ac133002a02160cc8008802b00540cc80fc805b01e42508084802b066400480ef002a17640168010802b002400e80ef0132030c00a80bd27e601cc9f6803d175a598cae481d508ce113403580c101da02ec064864102b2150c09485c5141e544c274831b0aee483c0e84099803a03bc0088137175a598cae487cb01da4fcc0c48625083a037406490e90246315408a8099012904deb3193ed089a4fcc12781650ab63594b2f82e5026e575a072c64101c904ae28b812b25ba283a090c1210195009e0478067004d04deb348a0e81df03bc099cabb003904be190924707a603b202ec05d007503be077810f833202da077c1990012043c03c80ef204e05ccb17410f8332002409781330022598c076810f019504ce9f980108263078406c412f975a0042096d4170346086a028cb0100a103263cd879f0191026604c82e9011d04a605e806b013212940334123818201d4174802280170494005412180be019c04e410f81c6122402e80dc817f043c05f4033823600ca005c4a70015003e23c800e806700cc255411faa661fb2088c1091aea03b203dc1e100f65352086c0d902e601aa07ec0b702e60372002c00501f90426002844a820b00142b64103800a0572080c005128903fe00296ce81f300149ae40f7800a4d6207ac0051e2d03ce0028f0481db001497140eb800a4042074c0051e35039e0028f9081cb00147dd40e3800a450a070c0051e41037e0028f1c81bb00149ab40db800a484206cc00524d1035e002935281ab00149af40d3800a) (ReplayFast.packedGroup 4 0x1990012021c006819900062eb40658199000e0044007847107ca002c0008009000a5714b31801501da036401480d6801f0024a7e80012682030a005c00927e6002400094fd01b50006004801900021e7c007801b0016001431f84770012129c030807303aa572400b85430786004c4b08ca70061005e0328c8d0075003e00d800b08ee00240028007002e5544b31803d01da003c000817f0a8602f200bc0090032006c0058477000a4d0401e806b000205fc2a1801680374fcc004400b80124fcc0049663000a4d041f2803d0002110423b80ed00364fb4226806b0252002c920401ba6820f9401e80ed0f3e02d4156811b145637045014017817a0174057401387ca552c0094005800a03da00ac0010007066400380108003021400b819900061764002801500024fccae29663011e57240499129191a0252000c19900020066b3180ec800317640008154802707e4a474001822a0ce400c80050bb2005400b84a70006004c0b281990ace01841ec83df000213a400d93f300e657140a680cf2c9604940c28c41009e1834013401b87be0f241ec83390032005c0098165033200142b380a5014e1e74a7e8b4d26ce1f2c06986f3240e09f43648c6680030f7c08a854908e20f9400e80b907ca0fdc0008035064602c49f9801b0a2d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40494 : (runProg 6 (evenMask 217) (s40494,get4 s40494 0) p40494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h66 h68 h78 h80 h85 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u76 := (R u108 (R u80 (R u68 Z609 68) 80) 108)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40494 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3268,Z7004,(R u1 Z5 1)⟩,⟨Z1132,(R Z4138 u78 78),Z7520,Z1132⟩,⟨Z1759,(R Z5043 u76 76),Z1759,Z1759⟩,⟨(R u121 Z2532 121),Z6197,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u8 Z310 8),Z3417,(R Z7106 u85 85),(R u8 Z310 8)⟩,⟨Z1236,Z4314,(R (R (R Z7629 u52 52) u85 85) u116 116),Z1236⟩,⟨(R u101 Z1934 101),Z5413,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2792,(R Z6418 u85 85),Z2792,Z2792⟩⟩,⟨⟨(R Z665 u78 78),Z3632,(R (R Z7211 u52 52) u116 116),(R Z665 u78 78)⟩,⟨(R u27 Z1399 27),Z4466,Z7742,(R u27 Z1399 27)⟩,⟨(R u108 Z2155 108),Z5599,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2918 57),Z6605,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z922,Z3837,(R Z7331 u85 85),Z922⟩,⟨(R Z1547 u78 78),Z4624,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2358,(R (R Z5938 u52 52) u116 116),Z2358,Z2358⟩,⟨(R u121 Z3132 121),Z6914,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3284,(R (R Z7027 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z1148,(R Z4174 u78 78),(R (R Z7561 u52 52) u116 116),Z1148⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z5102 u78 78),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨(R Z2588 u116 116),Z6245,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3465,(R (R Z7124 u52 52) u116 116),(R u1 Z415 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4356,Z7654,(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1971 37),Z5460,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2815,Z6460,Z2815,Z2815⟩⟩,⟨⟨(R Z694 u16 16),Z3670,Z7235,(R Z694 u16 16)⟩,⟨Z1461,Z4506,Z7771,Z1461⟩,⟨Z2222,Z5703,Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z6628,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z973 91),Z3875,Z7352,(R u91 Z973 91)⟩,⟨(R u27 Z1572 27),Z4658,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2404,Z6068,Z2404,Z2404⟩,⟨Z3179,Z6947,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3307,Z7045,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1194,Z4208,(R Z7580 u85 85),Z1194⟩,⟨(R u37 Z1882 37),(R Z5159 u78 78),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2710 37),Z6284,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z484,Z3536,Z7142,Z484⟩,⟨Z1351,Z4394,(R (R Z7682 u52 52) u116 116),Z1351⟩,⟨(R u8 Z2020 8),Z5507,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2856,Z6494,Z2856,Z2856⟩⟩,⟨⟨Z765,Z3747,Z7267,Z765⟩,⟨Z1504,Z4538,(R (R Z7793 u52 52) u116 116),Z1504⟩,⟨Z2276,Z5784,Z2276,Z2276⟩,⟨(R u121 Z2974 121),(R (R Z6698 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z1027 68),(R Z4064 u76 76),Z7375,(R u68 Z1027 68)⟩,⟨(R Z1629 u16 16),Z4686,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2435,Z6106,Z2435,Z2435⟩,⟨Z3203,(R (R (R Z6967 u52 52) u85 85) u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3327,Z7083,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u8 Z1211 8),Z4250,(R Z7603 u85 85),(R u8 Z1211 8)⟩,⟨(R u101 Z1902 101),(R Z5192 u78 78),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2766,(R (R Z6385 u52 52) u116 116),Z2766,Z2766⟩⟩,⟨⟨(R u91 Z558 91),Z3579,(R (R Z7169 u52 52) u116 116),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z4428,Z7707,(R u91 Z1380 91)⟩,⟨(R u121 Z2102 121),Z5568,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2888,Z6546,Z2888,Z2888⟩⟩,⟨⟨(R Z878 u85 85),Z3810,Z7309,(R Z878 u85 85)⟩,⟨Z1520,Z4580,(R (R Z7833 u52 52) u116 116),Z1520⟩,⟨(R u101 Z2320 101),Z5849,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6896,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z1101,(R Z4104 u76 76),(R Z7493 u85 85),Z1101⟩,⟨Z1654,Z4720,Z1654,Z1654⟩,⟨(R u108 Z2472 108),(R (R Z6154 u52 52) u116 116),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3241,Z6984,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3272,Z7008,(R u1 Z10 1)⟩,⟨Z1136,(R Z4144 u78 78),(R (R Z7535 u52 52) u116 116),Z1136⟩,⟨(R Z1763 u66 66),(R Z5053 u76 76),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2551,Z6204,Z2551,Z2551⟩⟩,⟨⟨(R Z347 u72 72),Z3434,Z7110,(R Z347 u72 72)⟩,⟨Z1245,Z4322,Z7634,Z1245⟩,⟨(R u101 Z1938 101),Z5427,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2797,(R (R (R Z6433 u52 52) u85 85) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z670,Z3639,(R Z7217 u85 85),Z670⟩,⟨(R u27 Z1403 27),Z4476,Z7746,(R u27 Z1403 27)⟩,⟨(R u108 Z2159 108),Z5613,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2930 121),Z6610,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z932 u66 66),Z3854,Z7337,(R Z932 u66 66)⟩,⟨(R Z1551 u78 78),Z4636,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2377 u78 78),Z6033,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3142 121),Z6920,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3293,(R (R Z7031 u52 52) u116 116),(R (R u65 Z34 65) u66 66)⟩,⟨Z1158,(R Z4182 u78 78),Z7566,Z1158⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5115 u78 78),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2592,Z6254,Z2592,Z2592⟩⟩,⟨⟨(R u65 Z441 65),Z3495,Z7128,(R u65 Z441 65)⟩,⟨Z1307,Z4364,Z7661,Z1307⟩,⟨(R u101 Z1985 101),Z5490,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2824,Z6469,Z2824,Z2824⟩⟩,⟨⟨(R Z745 u16 16),Z3692,Z7243,(R Z745 u16 16)⟩,⟨Z1476,Z4514,Z7775,Z1476⟩,⟨(R u108 Z2254 108),Z5735,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2946,(R (R Z6660 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z982 91),Z3881,(R (R Z7358 u52 52) u116 116),(R u91 Z982 91)⟩,⟨(R u91 Z1586 91),Z4666,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2414,(R (R Z6085 u52 52) u116 116),Z2414,Z2414⟩,⟨Z3186,Z6953,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3311,Z7052,(R u65 Z126 65)⟩,⟨(R Z1198 u85 85),Z4222,(R Z7586 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1889 101),(R Z5172 u78 78),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2720 37),(R Z6350 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3550,Z7147,(R (R Z508 u76 76) u78 78)⟩,⟨Z1356,Z4404,Z7687,Z1356⟩,⟨Z2032,Z5519,Z2032,Z2032⟩,⟨Z2861,Z6509,Z2861,Z2861⟩⟩,⟨⟨(R u80 Z813 80),Z3754,Z7271,(R u80 Z813 80)⟩,⟨Z1508,Z4546,(R (R Z7804 u52 52) u116 116),Z1508⟩,⟨(R u37 Z2285 37),Z5803,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),Z6710,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z1044,(R Z4072 u76 76),Z7385,Z1044⟩,⟨(R u80 Z1640 80),Z4696,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2449,Z6124,Z2449,Z2449⟩,⟨Z3207,Z6971,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3339,Z7087,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1216,Z4264,(R Z7609 u85 85),Z1216⟩,⟨(R u37 Z1906 37),Z5309,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2775,Z6390,Z2775,Z2775⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3595,Z7177,(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1384 91),Z4440,Z7721,(R u91 Z1384 91)⟩,⟨Z2117,Z5576,Z2117,Z2117⟩,⟨Z2895,Z6558,Z2895,Z2895⟩⟩,⟨⟨Z896,Z3816,(R (R Z7316 u52 52) u116 116),Z896⟩,⟨Z1525,Z4594,(R (R Z7837 u52 52) u116 116),Z1525⟩,⟨Z2333,Z5859,Z2333,Z2333⟩,⟨(R Z3075 u44 44),Z6900,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z1105,(R Z4112 u76 76),(R Z7499 u85 85),Z1105⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4728,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u80 Z2476 80),Z6170,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3251,Z6990,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3276,Z7013,(R u1 Z17 1)⟩,⟨Z1140,(R Z4156 u78 78),Z7543,Z1140⟩,⟨Z1788,(R Z5089 u78 78),Z1788,Z1788⟩,⟨(R Z2562 u52 52),Z6222,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z352,Z3441,Z7115,Z352⟩,⟨(R Z1251 u72 72),Z4336,Z7641,(R Z1251 u72 72)⟩,⟨Z1957,Z5439,Z1957,Z1957⟩,⟨Z2801,(R Z6440 u85 85),Z2801,Z2801⟩⟩,⟨⟨Z679,Z3645,(R Z7224 u85 85),Z679⟩,⟨(R u91 Z1424 91),Z4488,Z7757,(R u91 Z1424 91)⟩,⟨Z2181,Z5636,Z2181,Z2181⟩,⟨(R u121 Z2934 121),(R (R Z6615 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z936,Z3861,Z7341,Z936⟩,⟨(R u27 Z1558 27),Z4644,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2381 u78 78),Z6048,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3150 121),Z6924,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3297,Z7035,(R u1 Z43 1)⟩,⟨Z1170,(R Z4188 u78 78),(R Z7570 u85 85),Z1170⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5124 u78 78),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R Z2616 u52 52),Z6262,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z455,Z3512,(R (R Z7133 u52 52) u116 116),Z455⟩,⟨Z1327,Z4372,Z7665,Z1327⟩,⟨(R u101 Z1995 101),Z5494,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2831,Z6474,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z752 80),Z3715,Z7249,(R u80 Z752 80)⟩,⟨(R Z1495 u85 85),Z4522,Z7785,(R Z1495 u85 85)⟩,⟨(R u108 Z2261 108),Z5747,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2950 57),(R (R Z6674 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z3888,Z7365,(R (R Z1012 u4 4) u52 52)⟩,⟨(R u91 Z1596 91),Z4674,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2427,Z6090,Z2427,Z2427⟩,⟨Z3193,Z6958,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3315,Z7059,(R u68 Z177 68)⟩,⟨Z1202,Z4230,(R Z7591 u85 85),Z1202⟩,⟨(R u101 Z1893 101),(R Z5177 u78 78),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2738 101),Z6362,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z512,Z3568,Z7151,Z512⟩,⟨(R u27 Z1365 27),Z4412,Z7694,(R u27 Z1365 27)⟩,⟨(R Z2061 u72 72),Z5530,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2868,(R (R Z6517 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z3776,Z7282,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1512,Z4556,(R (R Z7808 u52 52) u116 116),Z1512⟩,⟨(R u37 Z2296 37),Z5819,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2982 121),Z6887,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z1067,(R Z4080 u76 76),Z7391,Z1067⟩,⟨(R u80 Z1644 80),Z4708,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2464,Z6132,Z2464,Z2464⟩,⟨Z3211,Z6976,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z272,Z3375,(R Z7096 u85 85),Z272⟩,⟨(R u8 Z1220 8),Z4288,(R (R (R Z7619 u52 52) u85 85) u116 116),(R u8 Z1220 8)⟩,⟨(R u37 Z1910 37),Z5336,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2779,(R Z6402 u85 85),Z2779,Z2779⟩⟩,⟨⟨Z618,Z3603,(R (R Z7184 u52 52) u116 116),Z618⟩,⟨(R u91 Z1389 91),Z4448,(R (R Z7727 u52 52) u116 116),(R u91 Z1389 91)⟩,⟨Z2135,Z5583,Z2135,Z2135⟩,⟨Z2905,Z6572,Z2905,Z2905⟩⟩,⟨⟨Z905,Z3822,(R Z7320 u85 85),Z905⟩,⟨Z1530,Z4606,(R (R Z7844 u52 52) u116 116),Z1530⟩,⟨Z2342,Z5871,Z2342,Z2342⟩,⟨(R u108 Z3094 108),Z6905,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z1109,(R Z4120 u76 76),Z7506,Z1109⟩,⟨Z1712,(R (R Z4918 u76 76) u78 78),Z1712,Z1712⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6182 u85 85),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3259,Z6995,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3280,(R (R Z7023 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R Z1144 u85 85),(R Z4164 u78 78),(R (R Z7553 u52 52) u116 116),(R Z1144 u85 85)⟩,⟨Z1815,(R Z5096 u78 78),Z1815,Z1815⟩,⟨Z2574,Z6240,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z369 8),Z3447,Z7119,(R u8 Z369 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4348,(R (R Z7648 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1961 37),Z5450,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2805,Z6450,Z2805,Z2805⟩⟩,⟨⟨Z689,Z3663,Z7230,Z689⟩,⟨(R Z1446 u76 76),Z4498,(R (R Z7764 u52 52) u116 116),(R Z1446 u76 76)⟩,⟨(R u108 Z2197 108),Z5659,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2938 121),Z6621,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z964 91),Z3866,Z7348,(R u91 Z964 91)⟩,⟨(R u27 Z1565 27),Z4652,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2389,Z6058,Z2389,Z2389⟩,⟨Z3172,Z6929,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3301,Z7041,(R u1 Z99 1)⟩,⟨Z1182,Z4200,(R Z7575 u85 85),Z1182⟩,⟨(R u37 Z1878 37),(R Z5134 u78 78),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2645 u116 116),Z6276,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z472,Z3522,Z7137,Z472⟩,⟨Z1344,Z4380,Z7675,Z1344⟩,⟨(R u101 Z1999 101),Z5498,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2850,(R (R Z6480 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z757 80),Z3724,Z7257,(R u80 Z757 80)⟩,⟨Z1500,Z4530,Z7789,Z1500⟩,⟨(R u108 (R Z2272 u76 76) 108),Z5751,(R u108 (R Z2272 u76 76) 108),(R u108 (R Z2272 u76 76) 108)⟩,⟨(R u57 Z2954 57),(R (R Z6693 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z1016,(R Z4054 u76 76),Z7371,Z1016⟩,⟨Z1621,Z4679,Z1621,Z1621⟩,⟨Z2431,Z6098,Z2431,Z2431⟩,⟨Z3199,(R Z6962 u85 85),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u76 76),Z3321,Z7065,(R (R u68 (R Z191 u66 66) 68) u76 76)⟩,⟨(R u8 Z1207 8),Z4242,(R Z7597 u85 85),(R u8 Z1207 8)⟩,⟨(R u101 Z1897 101),(R Z5188 u78 78),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2758,Z6372,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z550 91),Z3574,Z7162,(R u91 Z550 91)⟩,⟨(R u27 Z1374 27),Z4420,Z7700,(R u27 Z1374 27)⟩,⟨Z2086,Z5540,Z2086,Z2086⟩,⟨Z2875,Z6525,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z836 1),Z3786,(R (R Z7288 u52 52) u116 116),(R u1 Z836 1)⟩,⟨Z1516,Z4568,(R (R Z7813 u52 52) u116 116),Z1516⟩,⟨(R u101 Z2311 101),Z5841,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6891,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z1097,(R Z4094 u76 76),Z7397,Z1097⟩,⟨(R u80 Z1649 80),Z4716,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6146,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3233,Z6980,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z300,Z3382,(R Z7101 u85 85),Z300⟩,⟨Z1229,Z4300,(R Z7624 u85 85),Z1229⟩,⟨(R u37 Z1914 37),Z5366,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2786,(R Z6410 u85 85),Z2786,Z2786⟩⟩,⟨⟨Z640,Z3616,Z7203,Z640⟩,⟨Z1394,Z4458,Z7733,Z1394⟩,⟨(R u108 Z2145 108),Z5593,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z2910 u116 116),(R (R Z6586 u52 52) u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z910,Z3828,(R Z7324 u85 85),Z910⟩,⟨Z1537,Z4614,(R (R Z7850 u52 52) u116 116),Z1537⟩,⟨Z2351,Z5906,Z2351,Z2351⟩,⟨(R u57 Z3106 57),Z6909,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z1113,(R Z4130 u78 78),Z7512,Z1113⟩,⟨Z1735,(R Z5037 u76 76),Z1735,Z1735⟩,⟨(R u57 Z2499 57),Z6188,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3264,Z6999,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3269,(R (R Z7005 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z1133,(R Z4139 u78 78),Z7523,Z1133⟩,⟨(R Z1760 u66 66),(R Z5048 u76 76),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2537,Z6198,Z2537,Z2537⟩⟩,⟨⟨Z326,Z3420,Z7107,Z326⟩,⟨Z1238,Z4316,(R Z7630 u85 85),Z1238⟩,⟨(R u101 Z1935 101),Z5420,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2793,(R Z6420 u85 85),Z2793,Z2793⟩⟩,⟨⟨(R Z666 u78 78),Z3633,Z7212,(R Z666 u78 78)⟩,⟨(R u27 Z1400 27),Z4468,Z7743,(R u27 Z1400 27)⟩,⟨(R u108 Z2156 108),Z5601,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2924 57),Z6606,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z924,Z3839,Z7333,Z924⟩,⟨Z1548,Z4626,Z1548,Z1548⟩,⟨Z2367,Z5946,Z2367,Z2367⟩,⟨(R u121 Z3136 121),Z6915,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3288,Z7028,(R u65 Z31 65)⟩,⟨Z1151,(R Z4176 u78 78),(R (R Z7562 u52 52) u116 116),Z1151⟩,⟨(R u68 Z1848 68),(R Z5104 u78 78),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2589 u116 116),Z6246,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3488,Z7125,(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4358,Z7655,(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1972 37),Z5462,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2817,Z6461,Z2817,Z2817⟩⟩,⟨⟨(R Z695 u16 16),Z3689,Z7236,(R Z695 u16 16)⟩,⟨Z1467,Z4508,(R (R Z7772 u52 52) u116 116),Z1467⟩,⟨(R u108 Z2250 108),Z5704,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2943 121),Z6653,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z977 91),Z3876,Z7354,(R u91 Z977 91)⟩,⟨(R u91 Z1580 91),Z4660,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2406,Z6070,Z2406,Z2406⟩,⟨Z3180,Z6948,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3308,Z7047,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1195 u85 85),Z4210,(R Z7582 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1883 37),(R Z5161 u78 78),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2712 37),Z6285,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z485,Z3538,Z7143,Z485⟩,⟨Z1352,Z4396,(R (R Z7683 u52 52) u116 116),Z1352⟩,⟨(R u8 Z2029 8),Z5509,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2857,Z6496,Z2857,Z2857⟩⟩,⟨⟨Z766,Z3749,(R (R Z7268 u52 52) u116 116),Z766⟩,⟨Z1505,Z4540,Z7794,Z1505⟩,⟨(R u37 Z2278 37),Z5785,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2975 121),(R (R Z6699 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u68 Z1029 68),(R Z4066 u76 76),Z7376,(R u68 Z1029 68)⟩,⟨(R Z1630 u16 16),Z4688,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2437,Z6116,Z2437,Z2437⟩,⟨Z3204,(R Z6968 u85 85),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3331,Z7084,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1212,Z4252,(R Z7606 u85 85),Z1212⟩,⟨(R u101 Z1903 101),Z5218,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2768,(R (R Z6386 u52 52) u116 116),Z2768,Z2768⟩⟩,⟨⟨(R Z560 u76 76),Z3589,Z7172,(R Z560 u76 76)⟩,⟨(R u91 Z1381 91),Z4432,(R (R Z7708 u52 52) u116 116),(R u91 Z1381 91)⟩,⟨(R u121 Z2106 121),Z5569,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2889,Z6550,Z2889,Z2889⟩⟩,⟨⟨Z883,Z3811,Z7310,Z883⟩,⟨Z1521,Z4584,Z7834,Z1521⟩,⟨(R u101 Z2322 101),Z5850,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,(R (R Z6897 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z1102,(R Z4106 u76 76),(R Z7496 u85 85),Z1102⟩,⟨Z1659,Z4722,Z1659,Z1659⟩,⟨(R u108 Z2473 108),(R (R Z6156 u52 52) u116 116),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3245,Z6986,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3273,Z7010,(R u1 Z11 1)⟩,⟨Z1137,(R Z4146 u78 78),Z7540,Z1137⟩,⟨Z1765,(R Z5058 u78 78),Z1765,Z1765⟩,⟨Z2558,Z6210,Z2558,Z2558⟩⟩,⟨⟨(R Z348 u72 72),Z3436,Z7112,(R Z348 u72 72)⟩,⟨(R Z1248 u72 72),Z4324,Z7635,(R Z1248 u72 72)⟩,⟨(R u101 Z1939 101),Z5431,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2798,(R (R (R Z6434 u52 52) u85 85) u116 116),Z2798,Z2798⟩⟩,⟨⟨Z676,Z3641,(R Z7219 u85 85),Z676⟩,⟨(R u27 Z1404 27),Z4478,Z7747,(R u27 Z1404 27)⟩,⟨Z2162,Z5619,Z2162,Z2162⟩,⟨(R u121 Z2931 121),Z6612,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z933 u66 66),Z3858,Z7338,(R Z933 u66 66)⟩,⟨(R Z1552 u78 78),Z4638,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2378 u78 78),Z6034,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3143 121),Z6921,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3294,(R (R Z7032 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z1160,(R Z4183 u78 78),(R Z7567 u85 85),Z1160⟩,⟨(R u108 Z1855 108),(R Z5116 u78 78),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2593 u116 116),Z6256,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3496,Z7129,(R u65 Z443 65)⟩,⟨Z1319,Z4366,Z7662,Z1319⟩,⟨(R u101 Z1986 101),Z5491,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2827,Z6470,Z2827,Z2827⟩⟩,⟨⟨(R Z747 u16 16),Z3694,(R (R Z7244 u52 52) u116 116),(R Z747 u16 16)⟩,⟨Z1477,Z4516,Z7782,Z1477⟩,⟨(R u108 Z2255 108),Z5736,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2947 57),Z6662,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z985,Z3882,Z7361,Z985⟩,⟨(R u91 Z1590 91),Z4668,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2416,(R (R Z6086 u52 52) u116 116),Z2416,Z2416⟩,⟨Z3187,(R (R Z6955 u52 52) u116 116),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3312,Z7056,(R u65 Z127 65)⟩,⟨Z1199,Z4224,(R Z7587 u85 85),Z1199⟩,⟨(R u101 Z1890 101),(R Z5174 u78 78),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2729 101),Z6353,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z3563,(R (R Z7148 u52 52) u116 116),(R (R Z509 u66 66) u76 76)⟩,⟨Z1357,Z4406,Z7688,Z1357⟩,⟨Z2054,Z5521,Z2054,Z2054⟩,⟨Z2862,Z6510,Z2862,Z2862⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z3756,Z7278,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1509,Z4548,Z7805,Z1509⟩,⟨(R u37 Z2290 37),Z5805,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2979 121),Z6712,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z1063,(R Z4074 u76 76),(R (R Z7388 u52 52) u116 116),Z1063⟩,⟨Z1641,Z4698,Z1641,Z1641⟩,⟨(R (R Z2458 u16 16) u44 44),Z6126,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3208,Z6972,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3341,Z7090,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u8 Z1217 8),Z4272,(R Z7610 u85 85),(R u8 Z1217 8)⟩,⟨(R u37 Z1907 37),Z5327,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2776,Z6392,Z2776,Z2776⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3598,Z7178,(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1385 91),Z4442,Z7722,(R u91 Z1385 91)⟩,⟨Z2122,Z5578,Z2122,Z2122⟩,⟨Z2899,Z6560,Z2899,Z2899⟩⟩,⟨⟨Z898,Z3817,Z7317,Z898⟩,⟨Z1526,Z4596,(R (R Z7838 u52 52) u116 116),Z1526⟩,⟨Z2336,Z5865,Z2336,Z2336⟩,⟨(R (R Z3076 u44 44) u52 52),Z6901,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z1106,(R Z4114 u76 76),(R Z7500 u85 85),Z1106⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4730,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u80 Z2477 80),Z6178,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3252,Z6991,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3277,Z7014,(R u1 Z18 1)⟩,⟨Z1141,(R Z4158 u78 78),Z7544,Z1141⟩,⟨Z1799,(R Z5090 u78 78),Z1799,Z1799⟩,⟨(R Z2563 u52 52),Z6224,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u8 Z356 8),Z3443,Z7116,(R u8 Z356 8)⟩,⟨(R Z1252 u72 72),Z4342,Z7643,(R Z1252 u72 72)⟩,⟨Z1958,Z5441,Z1958,Z1958⟩,⟨Z2802,(R Z6442 u85 85),Z2802,Z2802⟩⟩,⟨⟨Z680,Z3649,(R Z7226 u85 85),Z680⟩,⟨(R u91 Z1425 91),Z4490,(R (R Z7759 u52 52) u116 116),(R u91 Z1425 91)⟩,⟨(R Z2193 u44 44),Z5647,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2935 121),(R (R Z6616 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z941 27),Z3862,Z7343,(R u27 Z941 27)⟩,⟨(R u27 Z1559 27),Z4646,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2382,(R Z6050 u85 85),Z2382,Z2382⟩,⟨Z3155,Z6926,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3298,Z7036,(R u1 Z44 1)⟩,⟨Z1173,Z4194,(R Z7572 u85 85),Z1173⟩,⟨(R u37 Z1873 37),(R Z5125 u78 78),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2641 u116 116),Z6264,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z459,Z3517,Z7134,Z459⟩,⟨Z1329,Z4374,Z7666,Z1329⟩,⟨(R u101 Z1996 101),Z5495,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2837,Z6476,Z2837,Z2837⟩⟩,⟨⟨(R u80 Z753 80),Z3716,Z7251,(R u80 Z753 80)⟩,⟨Z1496,Z4524,Z7786,Z1496⟩,⟨(R u108 Z2263 108),Z5748,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2951 57),(R (R Z6676 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z3891,(R (R Z7366 u52 52) u116 116),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u91 Z1597 91),Z4676,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2428,Z6092,Z2428,Z2428⟩,⟨Z3194,(R Z6959 u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u76 76),Z3316,Z7060,(R (R (R u68 (R Z188 u66 66) 68) u72 72) u76 76)⟩,⟨Z1203,Z4236,(R (R (R Z7593 u52 52) u85 85) u116 116),Z1203⟩,⟨(R u101 Z1894 101),(R Z5179 u78 78),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),Z6366,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3569,Z7158,(R u27 Z518 27)⟩,⟨(R u27 Z1368 27),Z4414,Z7696,(R u27 Z1368 27)⟩,⟨(R Z2062 u72 72),Z5535,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2869,(R (R Z6518 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3780,(R (R Z7283 u52 52) u116 116),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1513,Z4560,Z7809,Z1513⟩,⟨(R u101 Z2304 101),Z5833,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6888 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z1068,(R Z4084 u76 76),(R (R Z7392 u52 52) u116 116),Z1068⟩,⟨(R u80 Z1646 80),Z4710,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2465 80),Z6136,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3214,Z6977,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z3376,(R Z7097 u85 85),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u8 Z1221 8),Z4290,(R Z7620 u85 85),(R u8 Z1221 8)⟩,⟨(R u37 Z1911 37),Z5337,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2780,(R Z6404 u85 85),Z2780,Z2780⟩⟩,⟨⟨Z621,Z3613,Z7186,Z621⟩,⟨(R u91 Z1390 91),Z4452,(R (R Z7728 u52 52) u116 116),(R u91 Z1390 91)⟩,⟨(R Z2140 u44 44),Z5584,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2906 u116 116),Z6578,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z906,Z3823,(R Z7321 u85 85),Z906⟩,⟨Z1531,Z4608,(R (R Z7845 u52 52) u116 116),Z1531⟩,⟨Z2345,Z5872,Z2345,Z2345⟩,⟨(R u108 Z3097 108),Z6906,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z1110,(R Z4122 u78 78),Z7507,Z1110⟩,⟨Z1726,(R Z4962 u76 76),Z1726,Z1726⟩,⟨(R u80 Z2481 80),(R Z6184 u85 85),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3260,Z6996,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3281,Z7024,(R u65 Z27 65)⟩,⟨(R Z1145 u85 85),(R Z4166 u78 78),Z7554,(R Z1145 u85 85)⟩,⟨Z1817,(R Z5098 u78 78),Z1817,Z1817⟩,⟨Z2584,(R Z6241 u85 85),Z2584,Z2584⟩⟩,⟨⟨Z406,Z3449,Z7120,Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4352,Z7649,(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1962 37),Z5452,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,Z6454,Z2806,Z2806⟩⟩,⟨⟨Z690,Z3665,Z7232,Z690⟩,⟨Z1447,Z4500,(R (R Z7765 u52 52) u116 116),Z1447⟩,⟨(R u108 Z2198 108),Z5661,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2939 121),Z6622,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z967 91),Z3868,(R (R Z7349 u52 52) u116 116),(R u91 Z967 91)⟩,⟨(R u27 Z1566 27),Z4654,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2392,Z6062,Z2392,Z2392⟩,⟨Z3173,Z6930,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3303,Z7042,(R u1 Z100 1)⟩,⟨Z1183,Z4202,(R Z7576 u85 85),Z1183⟩,⟨(R u37 Z1879 37),(R Z5136 u78 78),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2646,(R (R Z6277 u52 52) u116 116),Z2646,Z2646⟩⟩,⟨⟨Z475,Z3524,Z7139,Z475⟩,⟨Z1345,Z4386,Z7677,Z1345⟩,⟨(R u101 Z2000 101),Z5503,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2853,Z6482,Z2853,Z2853⟩⟩,⟨⟨(R u80 Z758 80),Z3742,(R (R Z7261 u52 52) u116 116),(R u80 Z758 80)⟩,⟨Z1501,Z4532,Z7790,Z1501⟩,⟨(R u108 (R Z2273 u76 76) 108),Z5752,(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨(R u57 Z2955 57),(R (R Z6694 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z1018 68),(R Z4056 u76 76),Z7372,(R u68 Z1018 68)⟩,⟨Z1624,Z4680,Z1624,Z1624⟩,⟨Z2432,Z6100,Z2432,Z2432⟩,⟨Z3200,(R Z6963 u85 85),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u76 76),Z3323,Z7066,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u76 76)⟩,⟨Z1208,Z4244,(R Z7600 u85 85),Z1208⟩,⟨(R u101 Z1898 101),(R Z5189 u78 78),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2760,Z6378,Z2760,Z2760⟩⟩,⟨⟨(R u91 Z554 91),Z3575,(R (R Z7163 u52 52) u116 116),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z4422,(R (R Z7701 u52 52) u116 116),(R u27 Z1377 27)⟩,⟨(R u121 Z2093 121),Z5541,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2879,Z6534,Z2879,Z2879⟩⟩,⟨⟨(R u1 Z842 1),Z3787,(R (R Z7289 u52 52) u116 116),(R u1 Z842 1)⟩,⟨Z1517,Z4572,(R (R Z7814 u52 52) u116 116),Z1517⟩,⟨(R u101 Z2313 101),Z5843,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6892,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z1098,(R Z4096 u76 76),(R Z7489 u85 85),Z1098⟩,⟨Z1650,Z4717,Z1650,Z1650⟩,⟨Z2469,Z6148,Z2469,Z2469⟩,⟨Z3234,Z6981,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3384,(R (R (R Z7103 u52 52) u85 85) u116 116),(R u8 Z306 8)⟩,⟨Z1231,Z4304,(R Z7625 u85 85),Z1231⟩,⟨(R u37 Z1915 37),Z5369,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2788,(R Z6412 u85 85),Z2788,Z2788⟩⟩,⟨⟨Z642,Z3618,Z7204,Z642⟩,⟨(R u27 Z1395 27),Z4460,(R (R Z7737 u52 52) u116 116),(R u27 Z1395 27)⟩,⟨(R u108 Z2147 108),Z5594,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z2911 u116 116),(R (R Z6588 u52 52) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z911,Z3830,(R (R (R Z7328 u52 52) u85 85) u116 116),Z911⟩,⟨Z1539,Z4616,(R (R Z7851 u52 52) u116 116),Z1539⟩,⟨Z2353,Z5910,Z2353,Z2353⟩,⟨(R u57 Z3110 57),Z6911,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z1114,(R Z4132 u78 78),Z7516,Z1114⟩,⟨Z1736,(R Z5038 u76 76),Z1736,Z1736⟩,⟨(R u121 Z2516 121),Z6190,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7000,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3270,Z7006,(R u1 Z7 1)⟩,⟨Z1134,(R Z4140 u78 78),Z7525,Z1134⟩,⟨(R Z1761 u66 66),(R Z5050 u76 76),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2541,Z6201,Z2541,Z2541⟩⟩,⟨⟨Z343,Z3432,Z7108,Z343⟩,⟨Z1240,Z4318,(R Z7631 u85 85),Z1240⟩,⟨(R u101 Z1936 101),Z5421,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2794,(R Z6425 u85 85),Z2794,Z2794⟩⟩,⟨⟨(R Z668 u78 78),Z3635,(R Z7215 u85 85),(R Z668 u78 78)⟩,⟨(R u27 Z1401 27),Z4470,(R (R Z7744 u52 52) u116 116),(R u27 Z1401 27)⟩,⟨(R u108 Z2157 108),Z5604,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2928 57),Z6608,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z927,Z3840,Z7334,Z927⟩,⟨(R Z1549 u78 78),Z4628,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2369,Z6030,Z2369,Z2369⟩,⟨(R u121 Z3137 121),Z6916,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3291,Z7029,(R u65 Z32 65)⟩,⟨Z1152,(R Z4178 u78 78),(R (R Z7563 u52 52) u116 116),Z1152⟩,⟨(R u108 Z1849 108),(R Z5111 u78 78),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2590 u116 116),Z6248,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3489,Z7126,(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4360,(R (R Z7656 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1973 37),Z5469,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2819,Z6462,Z2819,Z2819⟩⟩,⟨⟨Z724,Z3690,Z7238,Z724⟩,⟨Z1469,Z4510,Z7773,Z1469⟩,⟨(R u108 Z2251 108),Z5713,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2944 121),(R (R Z6657 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z979 91),Z3879,Z7356,(R u91 Z979 91)⟩,⟨(R u91 Z1584 91),Z4662,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2407,Z6072,Z2407,Z2407⟩,⟨Z3181,Z6949,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3309,(R (R Z7049 u52 52) u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1196 u85 85),Z4212,(R (R (R Z7584 u52 52) u85 85) u116 116),(R Z1196 u85 85)⟩,⟨(R u37 Z1885 37),(R Z5162 u78 78),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2714 37),Z6291,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z3539,Z7144,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨Z1354,Z4398,(R (R Z7684 u52 52) u116 116),Z1354⟩,⟨(R u8 Z2030 8),Z5510,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2858,Z6498,Z2858,Z2858⟩⟩,⟨⟨Z768,Z3750,Z7269,Z768⟩,⟨Z1506,Z4542,Z7795,Z1506⟩,⟨(R u37 Z2281 37),Z5796,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2976 121),(R (R Z6700 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z1032 68),(R Z4068 u76 76),Z7383,(R u68 Z1032 68)⟩,⟨(R Z1631 u16 16),Z4690,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2438,(R Z6120 u85 85),Z2438,Z2438⟩,⟨Z3205,(R Z6969 u85 85),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3333,Z7085,(R u37 (R u1 Z213 1) 37)⟩,⟨(R u8 Z1213 8),Z4256,(R Z7607 u85 85),(R u8 Z1213 8)⟩,⟨(R u101 Z1904 101),Z5294,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2771,(R (R Z6387 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z3591,(R Z7175 u85 85),(R (R Z586 u4 4) u16 16)⟩,⟨(R u91 Z1382 91),Z4434,(R (R Z7719 u52 52) u116 116),(R u91 Z1382 91)⟩,⟨(R u121 Z2109 121),Z5570,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2893,(R (R Z6554 u52 52) u116 116),Z2893,Z2893⟩⟩,⟨⟨Z892,Z3813,Z7312,Z892⟩,⟨Z1522,Z4588,Z7835,Z1522⟩,⟨Z2325,Z5851,Z2325,Z2325⟩,⟨(R (R Z3073 u44 44) u52 52),Z6898,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z1103,(R Z4108 u76 76),(R (R (R Z7497 u52 52) u85 85) u116 116),Z1103⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4724,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6158,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3246,(R (R Z6988 u52 52) u116 116),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3274,Z7011,(R u1 Z15 1)⟩,⟨Z1138,(R Z4148 u78 78),Z7541,Z1138⟩,⟨Z1773,(R Z5069 u78 78),Z1773,Z1773⟩,⟨Z2560,(R (R Z6218 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R Z349 u72 72),Z3437,Z7113,(R Z349 u72 72)⟩,⟨Z1249,Z4326,(R (R Z7639 u52 52) u116 116),Z1249⟩,⟨(R u101 Z1940 101),Z5432,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2799,(R (R (R Z6436 u52 52) u85 85) u116 116),Z2799,Z2799⟩⟩,⟨⟨Z677,Z3642,(R Z7221 u85 85),Z677⟩,⟨(R u91 Z1421 91),Z4480,(R (R Z7755 u52 52) u116 116),(R u91 Z1421 91)⟩,⟨Z2168,Z5623,Z2168,Z2168⟩,⟨(R u121 Z2932 121),(R (R Z6613 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z934 u66 66),Z3859,(R (R Z7339 u52 52) u116 116),(R Z934 u66 66)⟩,⟨Z1553,Z4640,Z1553,Z1553⟩,⟨(R Z2379 u78 78),Z6036,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3144 121),Z6922,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3295,(R (R Z7033 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z1161,(R Z4184 u78 78),(R Z7568 u85 85),Z1161⟩,⟨(R u68 Z1857 68),(R Z5120 u78 78),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2594,Z6258,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z447 65),Z3508,Z7131,(R u65 Z447 65)⟩,⟨Z1324,Z4368,(R (R Z7663 u52 52) u116 116),Z1324⟩,⟨(R u101 Z1987 101),Z5492,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2829,Z6472,Z2829,Z2829⟩⟩,⟨⟨(R Z749 u16 16),Z3706,Z7245,(R Z749 u16 16)⟩,⟨Z1483,Z4518,(R (R Z7783 u52 52) u116 116),Z1483⟩,⟨(R u108 Z2257 108),Z5737,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2948 57),Z6665,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z989,Z3883,Z7362,Z989⟩,⟨(R u91 Z1591 91),Z4670,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2418,(R (R Z6087 u52 52) u116 116),Z2418,Z2418⟩,⟨Z3188,Z6956,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3313,Z7057,(R u65 Z129 65)⟩,⟨(R Z1200 u85 85),Z4226,(R Z7588 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1891 101),(R Z5175 u78 78),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2732 101),Z6354,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z3564,Z7149,(R (R Z510 u66 66) u78 78)⟩,⟨Z1358,Z4408,Z7691,Z1358⟩,⟨(R Z2059 u72 72),Z5528,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2863,Z6512,Z2863,Z2863⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z3762,(R (R Z7279 u52 52) u116 116),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨Z1510,Z4550,Z7806,Z1510⟩,⟨(R u37 Z2291 37),Z5812,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2980 121),Z6884,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z1065,(R Z4076 u76 76),Z7389,Z1065⟩,⟨(R u80 Z1642 80),Z4700,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u108 Z2462 108),Z6128,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3209,Z6973,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z247,Z3372,(R (R Z7091 u52 52) u116 116),Z247⟩,⟨(R u8 Z1218 8),Z4276,(R Z7611 u85 85),(R u8 Z1218 8)⟩,⟨(R u37 Z1908 37),Z5329,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2777,Z6400,Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z3601,Z7180,(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1387 91),Z4444,(R (R Z7723 u52 52) u116 116),(R u91 Z1387 91)⟩,⟨Z2124,Z5579,Z2124,Z2124⟩,⟨Z2900,Z6569,Z2900,Z2900⟩⟩,⟨⟨Z901,Z3818,Z7318,Z901⟩,⟨Z1527,Z4598,(R (R Z7839 u52 52) u116 116),Z1527⟩,⟨Z2339,Z5869,Z2339,Z2339⟩,⟨(R (R Z3077 u44 44) u52 52),Z6903,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z1107,(R Z4116 u76 76),Z7502,Z1107⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4732,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2478 108),Z6180,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3257,Z6992,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3278,Z7015,(R u65 Z24 65)⟩,⟨(R Z1142 u85 85),(R Z4160 u78 78),Z7545,(R Z1142 u85 85)⟩,⟨Z1813,(R Z5091 u78 78),Z1813,Z1813⟩,⟨(R Z2565 u52 52),Z6225,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u8 Z357 8),Z3445,Z7117,(R u8 Z357 8)⟩,⟨(R Z1253 u72 72),Z4344,Z7644,(R Z1253 u72 72)⟩,⟨(R u37 Z1959 37),Z5442,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2803,(R Z6444 u85 85),Z2803,Z2803⟩⟩,⟨⟨Z681,Z3660,Z7228,Z681⟩,⟨(R u91 Z1427 91),Z4492,Z7760,(R u91 Z1427 91)⟩,⟨(R Z2194 u44 44),Z5648,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2936 121),Z6618,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z945 27),Z3863,Z7344,(R u27 Z945 27)⟩,⟨(R u27 Z1560 27),Z4648,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2385,Z6054,Z2385,Z2385⟩,⟨Z3158,Z6927,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3299,Z7037,(R u1 Z45 1)⟩,⟨Z1180,Z4196,(R Z7573 u85 85),Z1180⟩,⟨(R u37 Z1875 37),(R Z5126 u78 78),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2642 u116 116),Z6269,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z465,Z3519,Z7135,Z465⟩,⟨Z1330,Z4376,Z7673,Z1330⟩,⟨(R u101 Z1997 101),Z5496,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2839,(R (R Z6477 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u80 Z754 80),Z3719,(R (R Z7253 u52 52) u116 116),(R u80 Z754 80)⟩,⟨(R Z1498 u85 85),Z4526,(R (R Z7787 u52 52) u116 116),(R Z1498 u85 85)⟩,⟨(R u108 Z2266 108),Z5749,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2952 57),(R (R Z6690 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z3951,Z7367,(R (R Z1014 u4 4) u52 52)⟩,⟨(R u91 Z1598 91),Z4677,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2429,Z6094,Z2429,Z2429⟩,⟨Z3195,(R Z6960 u85 85),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u72 72) u76 76),Z3317,Z7062,(R (R (R u68 (R Z189 u66 66) 68) u72 72) u76 76)⟩,⟨(R u8 Z1204 8),Z4238,(R Z7594 u85 85),(R u8 Z1204 8)⟩,⟨(R u101 Z1895 101),(R Z5181 u78 78),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,Z6369,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z522 27),Z3570,(R (R Z7159 u52 52) u116 116),(R u27 Z522 27)⟩,⟨(R u27 Z1371 27),Z4416,Z7697,(R u27 Z1371 27)⟩,⟨(R Z2063 u72 72),Z5536,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2873,(R (R Z6520 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3783,Z7285,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1514,Z4564,Z7810,Z1514⟩,⟨(R u101 Z2307 101),Z5834,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6889,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z1095,(R Z4088 u76 76),(R (R Z7394 u52 52) u116 116),Z1095⟩,⟨Z1647,Z4712,Z1647,Z1647⟩,⟨(R u108 Z2466 108),Z6138,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3219,(R (R Z6978 u52 52) u116 116),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z3378,(R Z7098 u85 85),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z1223,Z4292,(R Z7621 u85 85),Z1223⟩,⟨(R u37 Z1912 37),Z5338,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2781,(R Z6405 u85 85),Z2781,Z2781⟩⟩,⟨⟨Z637,Z3614,Z7187,Z637⟩,⟨(R u91 Z1391 91),Z4454,(R (R Z7729 u52 52) u116 116),(R u91 Z1391 91)⟩,⟨(R Z2141 u44 44),Z5587,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z2907 u116 116),Z6580,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z908,Z3824,(R Z7322 u85 85),Z908⟩,⟨Z1533,Z4610,Z7847,Z1533⟩,⟨Z2348,Z5890,Z2348,Z2348⟩,⟨(R Z3100 u116 116),Z6907,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z1111,(R Z4124 u78 78),(R (R Z7508 u52 52) u116 116),Z1111⟩,⟨Z1733,(R Z4988 u76 76),Z1733,Z1733⟩,⟨(R u57 Z2490 57),Z6185,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,(R (R Z6997 u52 52) u116 116),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3282,Z7025,(R u65 Z28 65)⟩,⟨(R Z1146 u85 85),(R Z4168 u78 78),Z7555,(R Z1146 u85 85)⟩,⟨Z1818,(R Z5100 u78 78),Z1818,Z1818⟩,⟨Z2585,(R Z6242 u85 85),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z408 1),Z3456,Z7122,(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4354,Z7650,(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z1969 37),Z5457,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2811,Z6456,Z2811,Z2811⟩⟩,⟨⟨Z691,Z3666,Z7233,Z691⟩,⟨Z1455,Z4502,Z7766,Z1455⟩,⟨(R u108 Z2201 108),Z5689,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2940 121),Z6624,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z970 91),Z3873,Z7350,(R u91 Z970 91)⟩,⟨(R u27 Z1570 27),Z4656,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2401,Z6064,Z2401,Z2401⟩,⟨Z3174,Z6931,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3305,Z7043,(R u1 Z101 1)⟩,⟨Z1184,Z4204,(R Z7578 u85 85),Z1184⟩,⟨(R u37 Z1880 37),(R Z5144 u78 78),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,(R (R Z6278 u52 52) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z478,Z3525,Z7140,Z478⟩,⟨Z1347,Z4388,(R (R Z7678 u52 52) u116 116),Z1347⟩,⟨Z2009,Z5504,Z2009,Z2009⟩,⟨Z2854,Z6484,Z2854,Z2854⟩⟩,⟨⟨(R u80 Z759 80),Z3743,Z7263,(R u80 Z759 80)⟩,⟨Z1502,Z4534,(R (R Z7791 u52 52) u116 116),Z1502⟩,⟨(R u108 (R Z2274 u76 76) 108),Z5768,(R u108 (R Z2274 u76 76) 108),(R u108 (R Z2274 u76 76) 108)⟩,⟨(R u57 Z2956 57),(R (R Z6696 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z1021 68),(R Z4060 u76 76),(R (R Z7373 u52 52) u116 116),(R u68 Z1021 68)⟩,⟨(R Z1627 u16 16),Z4682,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2433,Z6102,Z2433,Z2433⟩,⟨Z3201,(R Z6965 u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z194,Z3325,Z7067,Z194⟩,⟨(R u8 Z1209 8),Z4246,(R (R (R Z7601 u52 52) u85 85) u116 116),(R u8 Z1209 8)⟩,⟨(R u101 Z1899 101),(R Z5190 u78 78),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2762,Z6382,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z555 91),Z3577,(R (R Z7167 u52 52) u116 116),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z4424,Z7702,(R u91 Z1378 91)⟩,⟨(R u121 Z2096 121),Z5552,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2884 u52 52),Z6538,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u65 Z859 65),Z3789,(R Z7307 u85 85),(R u65 Z859 65)⟩,⟨Z1518,Z4576,Z7815,Z1518⟩,⟨(R u101 Z2316 101),Z5847,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6893,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z1099,(R Z4098 u76 76),(R Z7490 u85 85),Z1099⟩,⟨(R u80 Z1651 80),Z4718,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2470 80),Z6152,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3239,Z6982,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3388,(R Z7104 u85 85),(R u8 Z308 8)⟩,⟨Z1232,Z4308,(R (R (R Z7627 u52 52) u85 85) u116 116),Z1232⟩,⟨(R u101 Z1932 101),Z5401,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2790,(R Z6413 u85 85),Z2790,Z2790⟩⟩,⟨⟨Z643,Z3619,Z7205,Z643⟩,⟨(R u27 Z1397 27),Z4462,Z7738,(R u27 Z1397 27)⟩,⟨Z2150,Z5596,Z2150,Z2150⟩,⟨(R u57 Z2915 57),Z6590,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z913,Z3833,(R Z7329 u85 85),Z913⟩,⟨Z1541,Z4618,Z1541,Z1541⟩,⟨Z2354,Z5922,Z2354,Z2354⟩,⟨(R u57 Z3112 57),Z6912,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z1115,(R Z4134 u78 78),(R (R Z7518 u52 52) u116 116),Z1115⟩,⟨Z1737,(R Z5039 u76 76),Z1737,Z1737⟩,⟨(R u121 Z2523 121),Z6194,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3266,Z7001,Z3266,Z3266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3271,Z7007,(R u1 Z9 1)⟩,⟨Z1135,(R Z4142 u78 78),(R (R Z7527 u52 52) u116 116),Z1135⟩,⟨(R Z1762 u66 66),(R Z5052 u76 76),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2547,Z6202,Z2547,Z2547⟩⟩,⟨⟨Z346,Z3433,Z7109,Z346⟩,⟨Z1242,Z4320,(R Z7632 u85 85),Z1242⟩,⟨(R u101 Z1937 101),Z5425,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2796,(R Z6426 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R Z669 u78 78),Z3637,(R Z7216 u85 85),(R Z669 u78 78)⟩,⟨(R u27 Z1402 27),Z4472,Z7745,(R u27 Z1402 27)⟩,⟨(R u108 Z2158 108),Z5606,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2929 57),Z6609,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z930 u66 66),Z3841,Z7335,(R Z930 u66 66)⟩,⟨(R Z1550 u78 78),Z4632,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2376,Z6032,Z2376,Z2376⟩,⟨(R u121 Z3138 121),Z6918,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3292,Z7030,(R u65 Z33 65)⟩,⟨Z1155,(R Z4180 u78 78),Z7565,Z1155⟩,⟨(R u68 Z1851 68),(R Z5113 u78 78),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2591 u116 116),Z6250,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3491,Z7127,(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4362,Z7657,(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z1974 37),Z5488,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2821,Z6464,Z2821,Z2821⟩⟩,⟨⟨Z739,Z3691,Z7242,Z739⟩,⟨Z1470,Z4512,Z7774,Z1470⟩,⟨(R u108 Z2252 108),Z5734,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2945 121),(R (R Z6658 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z980 91),Z3880,Z7357,(R u91 Z980 91)⟩,⟨(R u91 Z1585 91),Z4664,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2411,Z6084,Z2411,Z2411⟩,⟨Z3183,Z6951,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3310,Z7051,(R u65 Z125 65)⟩,⟨(R Z1197 u85 85),Z4220,(R Z7585 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1888 37),(R Z5168 u78 78),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u37 Z2716 37),(R Z6349 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z3545,Z7146,(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨Z1355,Z4400,Z7685,Z1355⟩,⟨(R u8 Z2031 8),Z5518,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2859,Z6500,Z2859,Z2859⟩⟩,⟨⟨Z776,Z3752,Z7270,Z776⟩,⟨Z1507,Z4544,Z7803,Z1507⟩,⟨(R u37 Z2284 37),Z5798,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2977 121),Z6706,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z1037 u116 116),(R Z4070 u76 76),(R (R Z7384 u52 52) u116 116),(R Z1037 u116 116)⟩,⟨(R u80 Z1635 80),Z4692,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2443,Z6122,Z2443,Z2443⟩,⟨Z3206,(R Z6970 u85 85),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3337,Z7086,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u8 Z1215 8),Z4260,(R (R (R Z7608 u52 52) u85 85) u116 116),(R u8 Z1215 8)⟩,⟨Z1905,Z5308,Z1905,Z1905⟩,⟨Z2774,(R (R Z6388 u52 52) u116 116),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z3593,Z7176,(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1383 91),Z4436,Z7720,(R u91 Z1383 91)⟩,⟨Z2112,Z5574,Z2112,Z2112⟩,⟨Z2894,(R (R Z6556 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨Z894,Z3814,Z7314,Z894⟩,⟨Z1524,Z4592,Z7836,Z1524⟩,⟨Z2329,Z5858,Z2329,Z2329⟩,⟨(R Z3074 u52 52),Z6899,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z1104,(R Z4110 u76 76),(R Z7498 u85 85),Z1104⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4726,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2475,Z6164,Z2475,Z2475⟩,⟨Z3247,Z6989,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3275,(R (R Z7012 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z1139,(R Z4154 u78 78),(R (R Z7542 u52 52) u116 116),Z1139⟩,⟨Z1787,(R Z5086 u78 78),Z1787,Z1787⟩,⟨Z2561,(R (R Z6220 u52 52) u116 116),Z2561,Z2561⟩⟩,⟨⟨(R Z350 u72 72),Z3439,(R (R Z7114 u52 52) u116 116),(R Z350 u72 72)⟩,⟨(R Z1250 u72 72),Z4328,Z7640,(R Z1250 u72 72)⟩,⟨(R u101 Z1941 101),Z5436,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2800,(R Z6438 u85 85),Z2800,Z2800⟩⟩,⟨⟨Z678,Z3644,(R (R (R Z7223 u52 52) u85 85) u116 116),Z678⟩,⟨(R u91 Z1422 91),Z4486,Z7756,(R u91 Z1422 91)⟩,⟨Z2170,Z5634,Z2170,Z2170⟩,⟨(R u121 Z2933 121),(R (R Z6614 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z935 u66 66),Z3860,Z7340,(R Z935 u66 66)⟩,⟨(R u27 Z1554 27),Z4642,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2380 u78 78),Z6046,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3149 121),Z6923,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3296,Z7034,(R u1 Z42 1)⟩,⟨Z1164,(R Z4186 u78 78),(R Z7569 u85 85),Z1164⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5123 u78 78),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2606,Z6261,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z450 65),Z3510,Z7132,(R u65 Z450 65)⟩,⟨Z1326,Z4370,Z7664,Z1326⟩,⟨(R u101 Z1988 101),Z5493,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2830,Z6473,Z2830,Z2830⟩⟩,⟨⟨(R u80 Z751 80),Z3708,Z7247,(R u80 Z751 80)⟩,⟨(R Z1494 u85 85),Z4520,Z7784,(R Z1494 u85 85)⟩,⟨(R u108 Z2260 108),Z5739,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2949 57),(R (R Z6673 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z1010 u4 4),Z3885,Z7364,(R Z1010 u4 4)⟩,⟨(R u91 Z1592 91),Z4672,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2425,(R (R Z6088 u52 52) u116 116),Z2425,Z2425⟩,⟨Z3192,Z6957,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3314,Z7058,(R u65 Z130 65)⟩,⟨Z1201,Z4228,(R Z7589 u85 85),Z1201⟩,⟨(R u101 Z1892 101),(R Z5176 u78 78),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2734 101),Z6358,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z3566,Z7150,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u27 Z1364 27),Z4410,(R (R Z7693 u52 52) u116 116),(R u27 Z1364 27)⟩,⟨(R Z2060 u72 72),Z5529,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2867,Z6513,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z3763,Z7280,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1511,Z4552,Z7807,Z1511⟩,⟨(R u37 Z2294 37),Z5813,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2981 121),Z6885,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z1066,(R Z4078 u76 76),Z7390,Z1066⟩,⟨Z1643,Z4704,Z1643,Z1643⟩,⟨Z2463,Z6130,Z2463,Z2463⟩,⟨Z3210,Z6974,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3373,(R Z7095 u85 85),(R u8 Z261 8)⟩,⟨Z1219,Z4280,(R Z7618 u85 85),Z1219⟩,⟨(R u37 Z1909 37),Z5333,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2778,(R Z6401 u85 85),Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z3602,Z7182,(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1388 91),Z4446,Z7724,(R u91 Z1388 91)⟩,⟨Z2134,Z5582,Z2134,Z2134⟩,⟨Z2901,Z6570,Z2901,Z2901⟩⟩,⟨⟨Z904,Z3820,Z7319,Z904⟩,⟨Z1528,Z4604,(R (R Z7843 u52 52) u116 116),Z1528⟩,⟨Z2341,Z5870,Z2341,Z2341⟩,⟨(R u108 Z3090 108),(R Z6904 u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z1108,(R Z4118 u76 76),Z7504,Z1108⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4917 u76 76) u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6181 u85 85),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3258,Z6993,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3279,Z7022,(R u65 Z25 65)⟩,⟨(R Z1143 u85 85),(R Z4162 u78 78),Z7552,(R Z1143 u85 85)⟩,⟨Z1814,(R Z5094 u78 78),Z1814,Z1814⟩,⟨Z2573,Z6238,Z2573,Z2573⟩⟩,⟨⟨(R u8 Z363 8),Z3446,Z7118,(R u8 Z363 8)⟩,⟨Z1254,Z4346,Z7647,Z1254⟩,⟨(R u37 Z1960 37),Z5443,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2804,Z6449,Z2804,Z2804⟩⟩,⟨⟨Z688,Z3661,Z7229,Z688⟩,⟨(R u91 Z1429 91),Z4496,(R (R Z7763 u52 52) u116 116),(R u91 Z1429 91)⟩,⟨(R Z2195 u44 44),Z5649,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2937 121),Z6620,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z954 27),Z3864,Z7347,(R u27 Z954 27)⟩,⟨(R u27 Z1564 27),Z4650,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2388,Z6056,Z2388,Z2388⟩,⟨Z3160,(R (R Z6928 u52 52) u116 116),Z3160,Z3160⟩⟩⟩,⟨⟨⟨Z88,Z3300,Z7039,Z88⟩,⟨Z1181,Z4198,(R (R (R Z7574 u52 52) u85 85) u116 116),Z1181⟩,⟨(R u37 Z1876 37),(R Z5127 u78 78),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2644 u116 116),Z6274,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z471,Z3521,Z7136,Z471⟩,⟨Z1331,Z4378,(R (R Z7674 u52 52) u116 116),Z1331⟩,⟨(R u101 Z1998 101),Z5497,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2841,(R (R Z6478 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z755 80),Z3722,Z7254,(R u80 Z755 80)⟩,⟨(R Z1499 u85 85),Z4528,Z7788,(R Z1499 u85 85)⟩,⟨(R u108 (R Z2271 u76 76) 108),Z5750,(R u108 (R Z2271 u76 76) 108),(R u108 (R Z2271 u76 76) 108)⟩,⟨(R u57 Z2953 57),(R (R Z6692 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z1015 u4 4) u52 52),(R (R Z4052 u76 76) u78 78),Z7368,(R (R Z1015 u4 4) u52 52)⟩,⟨Z1606,Z4678,Z1606,Z1606⟩,⟨Z2430,Z6096,Z2430,Z2430⟩,⟨Z3198,(R Z6961 u85 85),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3319,(R (R Z7064 u52 52) u116 116),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1206,Z4240,(R Z7595 u85 85),Z1206⟩,⟨(R u101 Z1896 101),(R Z5187 u78 78),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2755,Z6370,Z2755,Z2755⟩⟩,⟨⟨(R u27 Z531 27),Z3572,Z7161,(R u27 Z531 27)⟩,⟨(R u27 Z1372 27),Z4418,Z7699,(R u27 Z1372 27)⟩,⟨(R u57 Z2067 57),Z5538,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2874,Z6522,Z2874,Z2874⟩⟩,⟨⟨Z830,Z3784,(R (R Z7287 u52 52) u116 116),Z830⟩,⟨Z1515,Z4566,(R (R Z7812 u52 52) u116 116),Z1515⟩,⟨(R u101 Z2310 101),Z5839,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6890,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z1096,(R Z4092 u76 76),Z7396,Z1096⟩,⟨(R u80 Z1648 80),Z4714,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u108 Z2467 108),Z6140,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3232,Z6979,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3380,(R Z7099 u85 85),(R (R Z296 u66 66) u72 72)⟩,⟨Z1228,Z4296,(R (R (R Z7623 u52 52) u85 85) u116 116),Z1228⟩,⟨(R u37 Z1913 37),Z5341,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2784,(R Z6406 u85 85),Z2784,Z2784⟩⟩,⟨⟨Z639,Z3615,(R Z7202 u85 85),Z639⟩,⟨(R u91 Z1393 91),Z4456,Z7732,(R u91 Z1393 91)⟩,⟨(R u108 Z2144 108),Z5589,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2908 u116 116),(R (R Z6585 u52 52) u116 116),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z909,Z3825,(R Z7323 u85 85),Z909⟩,⟨Z1535,Z4612,(R (R Z7849 u52 52) u116 116),Z1535⟩,⟨Z2350,(R Z5902 u85 85),Z2350,Z2350⟩,⟨Z3105,Z6908,Z3105,Z3105⟩⟩,⟨⟨Z1112,(R Z4128 u78 78),Z7509,Z1112⟩,⟨Z1734,(R Z5007 u76 76),Z1734,Z1734⟩,⟨(R u57 Z2493 57),Z6186,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3263,Z6998,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3283,Z7026,(R u65 Z29 65)⟩,⟨Z1147,(R Z4172 u78 78),(R (R Z7557 u52 52) u116 116),Z1147⟩,⟨Z1819,(R Z5101 u78 78),Z1819,Z1819⟩,⟨Z2586,(R Z6244 u85 85),Z2586,Z2586⟩⟩,⟨⟨(R u1 Z411 1),Z3460,Z7123,(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4355,Z7652,(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1970 37),Z5458,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2813,Z6457,Z2813,Z2813⟩⟩,⟨⟨(R Z692 u16 16),Z3668,(R (R Z7234 u52 52) u116 116),(R Z692 u16 16)⟩,⟨Z1456,Z4504,Z7770,Z1456⟩,⟨(R u108 Z2203 108),Z5702,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2941 121),Z6625,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z971 91),Z3874,Z7351,(R u91 Z971 91)⟩,⟨(R u27 Z1571 27),Z4657,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2403,Z6065,Z2403,Z2403⟩,⟨Z3178,(R Z6946 u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3306,Z7044,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1193,Z4206,(R Z7579 u85 85),Z1193⟩,⟨(R u37 Z1881 37),(R Z5146 u78 78),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2703 37),(R (R Z6280 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z481,Z3528,(R (R Z7141 u52 52) u116 116),Z481⟩,⟨Z1350,Z4392,Z7680,Z1350⟩,⟨Z2011,Z5505,Z2011,Z2011⟩,⟨Z2855,Z6488,Z2855,Z2855⟩⟩,⟨⟨(R u80 Z760 80),Z3746,Z7266,(R u80 Z760 80)⟩,⟨Z1503,Z4536,(R (R Z7792 u52 52) u116 116),Z1503⟩,⟨(R u108 (R Z2275 u76 76) 108),Z5783,(R u108 (R Z2275 u76 76) 108),(R u108 (R Z2275 u76 76) 108)⟩,⟨(R u121 Z2973 121),(R (R Z6697 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z1026,(R Z4062 u76 76),Z7374,Z1026⟩,⟨Z1628,Z4684,Z1628,Z1628⟩,⟨Z2434,Z6104,Z2434,Z2434⟩,⟨Z3202,(R Z6966 u85 85),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3326,(R Z7082 u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1210,Z4248,(R Z7602 u85 85),Z1210⟩,⟨(R u101 Z1901 101),(R Z5191 u78 78),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2764,Z6384,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z557 91),Z3578,(R (R Z7168 u52 52) u116 116),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z4426,Z7703,(R u91 Z1379 91)⟩,⟨(R u121 Z2100 121),Z5557,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2887,Z6540,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z866 65),Z3792,Z7308,(R u65 Z866 65)⟩,⟨Z1519,Z4578,Z7816,Z1519⟩,⟨(R u101 Z2317 101),Z5848,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6895,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z1100,(R Z4100 u76 76),(R Z7491 u85 85),Z1100⟩,⟨(R u80 Z1652 80),Z4719,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2471 80),(R (R Z6153 u52 52) u116 116),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3240,Z6983,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3415,(R Z7105 u85 85),(R u8 Z309 8)⟩,⟨Z1234,Z4312,(R (R (R Z7628 u52 52) u85 85) u116 116),Z1234⟩,⟨(R u101 Z1933 101),Z5402,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2791,(R Z6417 u85 85),Z2791,Z2791⟩⟩,⟨⟨Z644,Z3620,Z7207,Z644⟩,⟨(R u27 Z1398 27),Z4464,Z7740,(R u27 Z1398 27)⟩,⟨(R u108 Z2154 108),Z5597,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2917 57),Z6592,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z920,Z3835,(R Z7330 u85 85),Z920⟩,⟨Z1544,Z4620,Z1544,Z1544⟩,⟨Z2355,Z5934,Z2355,Z2355⟩,⟨(R u57 Z3118 57),(R (R Z6913 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z1121,(R Z4136 u78 78),Z7519,Z1121⟩,⟨Z1752,(R Z5041 u76 76),Z1752,Z1752⟩,⟨(R u121 Z2529 121),Z6196,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,Z7003,Z3267,Z3267⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40494 ok40494)
