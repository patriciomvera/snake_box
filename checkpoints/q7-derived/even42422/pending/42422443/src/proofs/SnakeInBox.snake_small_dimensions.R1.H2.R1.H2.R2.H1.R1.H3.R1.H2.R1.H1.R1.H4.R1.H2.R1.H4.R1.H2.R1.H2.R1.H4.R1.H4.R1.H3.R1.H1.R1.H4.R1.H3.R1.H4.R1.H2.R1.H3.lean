import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s18224 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 120952453726220) (lf 90119) (lf 90119)) (lf 12953575583) (lf 1957999) (lf 8855211858086892765208)) (node (node (lf 119857371906203) (lf 1152999578522910734) (lf 119857371906203) (lf 119857371906203)) (lf 7315497029) (lf 16980549845) (lf 8486511185782886891584)) (node (node (lf 10773348927599370633253) (lf 8117360113933724549152) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 14832853147) (lf 70926621089889) (lf 1112485874513608718)) (node (node (lf 434227) (lf 1071978764487606340) (lf 434227) (lf 434227)) (lf 59930162274341) (lf 3342661) (lf 78070694395916))) (node (node (node (lf 9887797121271134789642) (lf 78067741655054) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 106115691323553) (lf 62129856946225) (lf 8855401011470265925660)) (node (node (lf 14832345243) (lf 9445732842930482954254) (lf 14832345243) (lf 14832345243)) (lf 14966972615) (lf 8389615675) (lf 8855464093750886432854)) (node (node (lf 15704998062) (lf 9445723845626832846880) (lf 15704998062) (lf 15704998062)) (lf 9298167940976811344028) (lf 3195149) (lf 96760446189588)) (node (node (lf 1564851) (lf 9445804944504986124382) (lf 1564851) (lf 1564851)) (lf 6913040457) (lf 3293521) (lf 140746078453772))) (node (node (node (lf 5436219405) (lf 6493974567954688507918) (lf 5436219405) (lf 5436219405)) (lf 98530627489893313900199942) (lf 70926083956785) (lf 9150611973642008690728)) (node (node (lf 105014166282383) (lf 120952453627924) (lf 105014166282383) (lf 105014166282383)) (lf 64327135043605) (lf 17249050845) (lf 9298276037806919712880)) (node (node (lf 11879702671) (lf 140746078945316) (lf 11879702671) (lf 11879702671)) (lf 9371954918371161194654) (lf 3522841) (lf 12013142052)) (node (lf 16711622837) (lf 13282160192310947151912) (lf 3514795) (lf 999887084514967564))) (node (node (node (lf 117658348617879) (lf 1071934784022020110) (lf 117658348617879) (lf 117658348617879)) (lf 876623) (lf 2056439) (lf 9371972904725949218860)) (node (node (lf 123705863954589) (lf 9445525683944693301274) (lf 123705863954589) (lf 123705863954589)) (lf 15101239497) (lf 70927023841401) (lf 12013043724)) (node (node (lf 3288703017) (lf 1071953475720052784) (lf 3288703017) (lf 3288703017)) (lf 141302345490653) (lf 3522871) (lf 108857020432435)) (node (lf 16980074653) (lf 68727060930667) (lf 3391859) (lf 990888681219162124)))) (node (node (node (node (lf 548899) (lf 140746078945292) (lf 548899) (lf 548899)) (lf 17114325179) (lf 110621361578709332299202606) (lf 8855473066865280729112)) (node (node (lf 18143888236565) (lf 8781541969884674048014) (lf 18143888236565) (lf 18143888236565)) (lf 7315496973) (lf 991351) (lf 9371954901322555981888)) (node (node (lf 15503581351) (lf 9445525687243228184608) (lf 15503581351) (lf 15503581351)) (lf 16846119067) (lf 141304359002305) (lf 135799216046094)) (node (node (lf 1482931) (lf 1071965570347958342) (lf 1482931) (lf 1482931)) (lf 16376496357) (lf 3293511) (lf 1071934784021839884))) (node (node (node (lf 11678236815) (lf 1062927584632930318) (lf 11678236815) (lf 11678236815)) (lf 17248559281) (lf 70926084202577) (lf 8855464061865049227292)) (node (node (lf 18144022454287) (lf 792721498568917012) (lf 18144022454287) (lf 18144022454287)) (lf 14966972559) (lf 17114816731) (lf 9150666047623862812768)) (node (node (lf 59926672416781) (lf 990888681219162148) (lf 59926672416781) (lf 59926672416781)) (lf 1826911) (lf 3326221) (lf 792718200235491354)) (node (lf 1564823) (lf 8121016393) (lf 3178845) (lf 891797393312530444))) (node (node (node (lf 5570207763) (lf 8117288046444081840142) (lf 5570207763) (lf 5570207763)) (lf 117661570236615) (lf 141303419347121) (lf 9150666016837537234984)) (node (node (lf 8191075032088930599054) (lf 129749620490260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1761367) (lf 9445872513900345131228) (lf 16576544819)) (node (node (lf 131404458762415) (lf 990888681219326000) (lf 131404458762415) (lf 131404458762415)) (lf 53332690051153) (lf 3277083) (lf 891809487940640816)) (node (lf 1531963) (lf 7449976939) (lf 3539307) (lf 96760244764684))) (node (node (node (lf 1261038684137005076) (lf 792711605111881742) (lf 1261038684137005076) (lf 1261038684137005076)) (lf 1695949) (lf 2056419) (lf 9372026947921477763116)) (node (node (lf 864779649745649816) (lf 999883785980477466) (lf 864779649745649816) (lf 864779649745649816)) (lf 1117015867253227672) (lf 70927023808625) (lf 16576544780)) (node (node (lf 91882494649641645491191848) (lf 9445723854422925869104) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 17248821469) (lf 3522875) (lf 120958292295760)) (node (lf 16980025517) (lf 110016824881924623630630956) (lf 3424633) (lf 1153018270220419084)))) (node (node (node (node (lf 4765048839) (lf 1153042459476590604) (lf 4765048839) (lf 4765048839)) (lf 1581121) (lf 131407411994799) (lf 7822194192156302082076)) (node (node (lf 51129237069845) (lf 1062927584633421838) (lf 51129237069845) (lf 51129237069845)) (lf 7449747535) (lf 2023655) (lf 9298239982621621616704)) (node (node (lf 11879653543) (lf 8781541979780278698016) (lf 11879653543) (lf 11879653543)) (lf 68725987057693) (lf 9482770506747171700928) (lf 990869989521514510)) (node (node (lf 134152768102578) (lf 1071977664975962192) (lf 134152768102578) (lf 134152768102578)) (lf 131407143526599) (lf 3244363) (lf 96760244633612))) (node (node (node (lf 2214715405) (lf 693632410356760590) (lf 2214715405) (lf 2214715405)) (lf 565315) (lf 7584194641) (lf 9298275991627431346204)) (node (node (lf 52228882915343) (lf 96761587040276) (lf 52228882915343) (lf 52228882915343)) (lf 101553901350691461298487368) (lf 14020102025499227619436) (lf 9372063005305799114848)) (node (node (lf 15906250925) (lf 5369266212) (lf 15906250925) (lf 15906250925)) (lf 105785658228184424664186958) (lf 3375377) (lf 792721498770374688)) (node (lf 8120639541) (lf 7584129065) (lf 3293533) (lf 1062934181702746124))) (node (node (node (lf 10182836931263069331474) (lf 9445453619753585475598) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1646665) (lf 140753663541424) (lf 8412580083304722071596)) (node (node (lf 1318945) (lf 6493974574551758274586) (lf 1318945) (lf 1318945)) (lf 14430134471) (lf 141304358887647) (lf 98416625664012)) (node (node (lf 12819226767) (lf 1153018270220582960) (lf 12819226767) (lf 12819226767)) (lf 53332689952801) (lf 3309861) (lf 990888681219186736)) (node (lf 1564859) (lf 16040960235) (lf 3309933) (lf 120952453365772))) (node (node (node (lf 1319065) (lf 8781442890692871716878) (lf 1319065) (lf 1319065)) (lf 1925327) (lf 9224480056518695862450) (lf 9371972905825460846638)) (node (node (lf 1008911880453079192) (lf 9445732849527552720922) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1794139) (lf 70927023743041) (lf 130849266098188)) (node (node (lf 132503030833321) (lf 8781713125362212110384) (lf 132503030833321) (lf 132503030833321)) (lf 1153045214564941984) (lf 3440961) (lf 130853897093200)) (node (lf 1135012671697354908) (lf 139104396091627) (lf 3219847) (lf 122052099473420)))) (node (node (node (node (lf 106507) (lf 1071986461069115404) (lf 106507) (lf 106507)) (lf 11806492703664705503264) (lf 9372022478413690945710) (lf 7822284264148849655836)) (node (node (lf 51129505521677) (lf 8707854072781503954958) (lf 51129505521677) (lf 51129505521677)) (lf 5302181903) (lf 13872528070710259515448) (lf 9372081002112122585152)) (node (node (lf 12483674284) (lf 1071944679627030560) (lf 12483674284) (lf 12483674284)) (lf 105181121517887267174711324) (lf 9482761497348356702400) (lf 1062947927880466446)) (node (node (lf 1515699) (lf 1153043558988234832) (lf 1515699) (lf 1515699)) (lf 1108012517094375590) (lf 3178833) (lf 120952453234700))) (node (node (node (lf 5436088335) (lf 8117261024846317568014) (lf 5436088335) (lf 5436088335)) (lf 11953940565910847266882) (lf 62129722499121) (lf 9371981904228622581790)) (node (node (lf 105014166282395) (lf 999895880608120852) (lf 105014166282395) (lf 105014166282395)) (lf 51132995624981) (lf 141304224719085) (lf 9298240002412830916708)) (node (node (lf 61027123601455) (lf 120952453726244) (lf 61027123601455) (lf 61027123601455)) (lf 105785658223678075989245982) (lf 3375385) (lf 87968916832288)) (node (lf 8120639513) (lf 8121098281) (lf 3277151) (lf 87965493886988))) (node (node (node (lf 2080579607) (lf 78070694576142) (lf 2080579607) (lf 2080579607)) (lf 5436416069) (lf 2023669) (lf 8855446056262632734764)) (node (node (lf 6509830175) (lf 7305703371390492999706) (lf 6509830175) (lf 6509830175)) (lf 9076798001593970114710) (lf 9445881521099733975230) (lf 16576184332)) (node (node (lf 8781505959783715618958) (lf 8707755012281399296048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 70925010313249) (lf 3440941) (lf 12013142084)) (node (lf 12953542829) (lf 1958123) (lf 3260783) (lf 140746078584844))) (node (node (node (lf 85232590831888008332066826) (lf 990869989521653774) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 6241787981) (lf 8389566517) (lf 8855446063959214129210)) (node (node (lf 55528894341157) (lf 1071944679626670112) (lf 55528894341157) (lf 55528894341157)) (lf 6376087579) (lf 70926889590849) (lf 806232303759261710)) (node (node (lf 1080969475564880044) (lf 122052099571780) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1876069) (lf 3195205) (lf 78067741605900)) (node (lf 4362592303) (lf 8855504637150434525356) (lf 1080989262411497483) (lf 108857020432396))))) (node (node (node (node (node (lf 155655) (lf 122052099571724) (lf 155655) (lf 155655)) (lf 17114341567) (lf 110621361578709332567834702) (lf 9371810764144247308312)) (node (node (lf 981886983952629915) (lf 891790796914212878) (lf 981886983952629915) (lf 981886983952629915)) (lf 5167947789) (lf 16980549813) (lf 8855446067257749012544)) (node (node (lf 1368103) (lf 8191147090228696973344) (lf 1368103) (lf 1368103)) (lf 16846151899) (lf 70926621089857) (lf 78069889392654)) (node (node (lf 483379) (lf 990900775847329862) (lf 483379) (lf 483379)) (lf 134156258156770) (lf 3162439) (lf 990869989521211404))) (node (node (node (lf 1171471) (lf 792711602964168718) (lf 1171471) (lf 1171471)) (lf 141300197744801) (lf 8657969263) (lf 8855446047466539712540)) (node (node (lf 14832378013) (lf 9445804900524521013262) (lf 14832378013) (lf 14832378013)) (lf 16040714439) (lf 17114833147) (lf 8855473100950141190230)) (node (node (lf 1417261) (lf 9445732852826087604256) (lf 1417261) (lf 1417261)) (lf 9298167940976811278492) (lf 3244301) (lf 5369126932)) (node (lf 1466535) (lf 6913040425) (lf 3342673) (lf 720660604922314764))) (node (node (node (lf 5436219425) (lf 720654010268516366) (lf 5436219425) (lf 5436219425)) (lf 98531217785703672605851654) (lf 141303419363565) (lf 9371972902526925963304)) (node (node (lf 122606352326799) (lf 108857020432404) (lf 122606352326799) (lf 122606352326799)) (lf 14832804051) (lf 139104664527069) (lf 9372063014101892137072)) (node (node (lf 16040468655) (lf 1071977664975962148) (lf 16040468655) (lf 16040468655)) (lf 9371954918371161129118) (lf 3162395) (lf 16576544804)) (node (lf 12953526441) (lf 13282196226605658472488) (lf 3211625) (lf 1062937480237678604))) (node (node (node (lf 1253401) (lf 1152999578522648590) (lf 1253401) (lf 1253401)) (lf 876611) (lf 2023651) (lf 9298194935630231552044)) (node (node (lf 123708011454623) (lf 84667764604954) (lf 123708011454623) (lf 123708011454623)) (lf 16711852233) (lf 70927023841393) (lf 7986511884)) (node (node (lf 4362477613) (lf 1153018270220681264) (lf 4362477613) (lf 4362477613)) (lf 123710025212065) (lf 3359035) (lf 108863664291910)) (node (lf 12953493677) (lf 59930565189677) (lf 3424627) (lf 999895880608120844)))) (node (node (node (node (lf 9518817198302440800262) (lf 999920069864292364) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12819226783) (lf 140203907735783) (lf 9298239960631389061144)) (node (node (lf 18143888236557) (lf 9445624756539425865742) (lf 18143888236557) (lf 18143888236557)) (lf 15906611405) (lf 974935) (lf 8855464081656258527296)) (node (node (lf 1384489) (lf 87966299488288) (lf 1384489) (lf 1384489)) (lf 1810525) (lf 141304224751857) (lf 78070694699022)) (node (node (lf 1532083) (lf 1153030364848586822) (lf 1532083) (lf 1532083)) (lf 1892455) (lf 3342663) (lf 1152999578522468364))) (node (node (node (lf 13825720463) (lf 1071934784021889038) (lf 13825720463) (lf 13825720463)) (lf 17248559265) (lf 70926084202545) (lf 9150666010240467468316)) (node (node (lf 52229017165851) (lf 87966299193364) (lf 52229017165851) (lf 52229017165851)) (lf 16040714383) (lf 17114816699) (lf 9298240000213807661152)) (node (node (lf 59926403915789) (lf 999895880608120868) (lf 59926403915789) (lf 59926403915789)) (lf 69825498701915) (lf 3162383) (lf 84667764465690)) (node (lf 9076653869361316282518) (lf 8121016361) (lf 3195229) (lf 84667764260876))) (node (node (node (lf 29139004497941) (lf 8191075022739054264334) (lf 29139004497941) (lf 29139004497941)) (lf 126457663258823) (lf 140753663541484) (lf 9372026945722454507560)) (node (node (lf 8191210140627843104918) (lf 130849266335764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 52232641470535) (lf 2089087) (lf 98415820259340)) (node (node (lf 131403519221903) (lf 999895880608284720) (lf 131403519221903) (lf 131403519221903)) (lf 70925010329693) (lf 3293467) (lf 96762392371248)) (node (lf 1414164371814629402) (lf 7449960547) (lf 3178861) (lf 4563697676))) (node (node (node (lf 10805780631) (lf 8117360104038119899150) (lf 10805780631) (lf 10805780631)) (lf 1794253) (lf 2056403) (lf 9372062976718496792620)) (node (node (lf 1008894837821505688) (lf 1062934181703188506) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1117010369560772760) (lf 70927023808609) (lf 120958292295692)) (node (node (lf 97318524526761) (lf 8707863098672456384560) (lf 97318524526761) (lf 97318524526761)) (lf 15101304993) (lf 3350935) (lf 122052099571763)) (node (lf 16979959965) (lf 110016382146554406048989228) (lf 3449251) (lf 108856349327372)))) (node (node (node (node (lf 1646761) (lf 1062971565098647564) (lf 1646761) (lf 1646761)) (lf 70922862469153) (lf 9372026984762366017742) (lf 8412490002516081475612)) (node (node (lf 51129237069837) (lf 1071934784022380558) (lf 51129237069837) (lf 51129237069837)) (lf 5436465167) (lf 2023639) (lf 9372026958916594040896)) (node (node (lf 12416589993) (lf 990879885126402080) (lf 12416589993) (lf 12416589993)) (lf 105181121531399715726983244) (lf 9482770506747171569856) (lf 990890333842407438)) (node (node (lf 516153) (lf 1153042459476590672) (lf 516153) (lf 516153)) (lf 131407143297191) (lf 3260747) (lf 4563566604))) (node (node (node (lf 3288457229) (lf 6493947546356924235790) (lf 3288457229) (lf 3288457229)) (lf 581699) (lf 7584194609) (lf 9372080982320913285148)) (node (node (lf 52231030431771) (lf 891809487940616212) (lf 52231030431771) (lf 52231030431771)) (lf 102157552558725185994768402) (lf 141304224768237) (lf 8855473108646722584676)) (node (node (lf 1941677) (lf 120952453627940) (lf 1941677) (lf 1941677)) (lf 105784551419033653416149022) (lf 3408145) (lf 806241101060374560)) (node (lf 4362543129) (lf 8121000009) (lf 3342685) (lf 1071941381091704844))) (node (node (node (lf 10182981046451145187346) (lf 792711602964299790) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 44535120453701) (lf 140753663525040) (lf 8412616112101741101100)) (node (node (lf 2214846489) (lf 720660608143589402) (lf 2214846489) (lf 2214846489)) (lf 14967038151) (lf 141304358887615) (lf 135800021008396)) (node (node (lf 16040583343) (lf 891809488611885104) (lf 16040583343) (lf 16040583343)) (lf 70925010329633) (lf 3326245) (lf 999895880608145456)) (node (lf 1532059) (lf 15906726115) (lf 3342701) (lf 122052099211276))) (node (node (node (lf 1515673) (lf 9445525677347623534606) (lf 1515673) (lf 1515673)) (lf 1925339) (lf 8389599349) (lf 8855464075059188760628)) (node (node (lf 1008911880453062808) (lf 9445804907121590779930) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 6376104027) (lf 70927023611969) (lf 130853897093132)) (node (node (lf 864788446912544936) (lf 9445804919216218685488) (lf 864788446912544936) (lf 864788446912544936)) (lf 15504023779) (lf 3506497) (lf 78066667864076)) (node (lf 1135012671697289372) (lf 139104396091621) (lf 3416479) (lf 129749620391948)))) (node (node (node (node (lf 122891) (lf 1153051255569743884) (lf 122891) (lf 122891)) (lf 96718788228421268019740704) (lf 1974385) (lf 8855301932278463594524)) (node (node (lf 51129237020685) (lf 8781641049076476379150) (lf 51129237020685) (lf 51129237020685)) (lf 7449862223) (lf 17249018101) (lf 8855464086054305038408)) (node (node (lf 15704899756) (lf 1153009474127659040) (lf 15704899756) (lf 15704899756)) (lf 121510733455517) (lf 3318163) (lf 1071934784022142990)) (node (node (lf 1564857) (lf 1071986461069115472) (lf 1564857) (lf 1564857)) (lf 1108016365720617126) (lf 3211601) (lf 122052099080204))) (node (node (node (lf 5436219407) (lf 8707556835206096961550) (lf 5436219407) (lf 5436219407)) (lf 11953940565911115702338) (lf 8657969233) (lf 9372026940224896368670)) (node (node (lf 122606352326811) (lf 1071953475719790612) (lf 122606352326811) (lf 122606352326811)) (lf 46734814781461) (lf 17249050869) (lf 9372026978707803340900)) (node (node (lf 61026184060943) (lf 122052099571748) (lf 61026184060943) (lf 61026184060943)) (lf 140202699579551) (lf 3408153) (lf 135800424103968)) (node (lf 12953526453) (lf 8120770601) (lf 3318163) (lf 891800691847462924))) (node (node (node (lf 5838675991) (lf 990869989521391630) (lf 5838675991) (lf 5838675991)) (lf 1646791) (lf 2056437) (lf 9150593961442522431532)) (node (node (lf 2214830105) (lf 792718202181648410) (lf 2214830105) (lf 2214830105)) (lf 15101255893) (lf 9445881518900173848766) (lf 98418102239244)) (node (node (lf 1450033) (lf 990888681219424304) (lf 1450033) (lf 1450033)) (lf 70925010214945) (lf 3309873) (lf 7986610244)) (node (lf 16980074677) (lf 1925347) (lf 3285391) (lf 96761587040268))) (node (node (node (lf 85232590957988797898440714) (lf 999877188910612494) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 7315529805) (lf 16980582645) (lf 8855464078357723643962)) (node (node (lf 10773132750418941878306) (lf 792721499911225376) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 14967087323) (lf 70926889525345) (lf 78068748419086)) (node (node (lf 1080969475564880040) (lf 129749620490308) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 7315693637) (lf 3227973) (lf 792711602964119564)) (node (lf 4362592287) (lf 9298240007368015970476) (lf 1080989262411497539) (lf 990900775847247884))))) (node (node (node (node (node (lf 286727) (lf 129749620490252) (lf 286727) (lf 286727)) (lf 12819325103) (lf 110620845065368920025317422) (lf 8855446045267516456984)) (node (node (lf 119859250954395) (lf 8117459183229922230286) (lf 119859250954395) (lf 119859250954395)) (lf 7315628109) (lf 16443547829) (lf 9150593972437638709312)) (node (node (lf 11745435815) (lf 8707655924293503942688) (lf 11745435815) (lf 11745435815)) (lf 14967070875) (lf 70926620958785) (lf 98415820701710)) (node (node (lf 417827) (lf 999907975236288582) (lf 417827) (lf 417827)) (lf 15839568098) (lf 3211591) (lf 999877188910170124))) (node (node (node (lf 3154370575) (lf 78069889138702) (lf 3154370575) (lf 3154370575)) (lf 12953526433) (lf 7584211025) (lf 9150593952646429409308)) (node (node (lf 120957017759898) (lf 84666958954516) (lf 120957017759898) (lf 120957017759898)) (lf 13893165199) (lf 16980599019) (lf 8855464099248444571744)) (node (node (lf 26941055082509) (lf 96761587040292) (lf 26941055082509) (lf 26941055082509)) (lf 9298154428528259072156) (lf 3260685) (lf 12013142036)) (node (lf 1466519) (lf 8121098343) (lf 3342675) (lf 792718200033984524))) (node (node (node (lf 1225023082331373580) (lf 7305631307199385174030) (lf 1225023082331373580) (lf 1225023082331373580)) (lf 127008023060679) (lf 132507192107185) (lf 8855473075661373751336)) (node (node (lf 122608365609119) (lf 120952453726228) (lf 122608365609119) (lf 122608365609119)) (lf 16443482325) (lf 16980549853) (lf 9372081028500401651824)) (node (node (lf 131403519221927) (lf 891809487940780080) (lf 131403519221927) (lf 131403519221927)) (lf 9371954918370892693662) (lf 3195163) (lf 135805658841124)) (node (lf 16711688377) (lf 13282196226605524254760) (lf 3228009) (lf 1071944679626637324))) (node (node (node (lf 1261025489527685140) (lf 792711604306575374) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 876635) (lf 2023635) (lf 9150666019036560490540)) (node (node (lf 123705863938201) (lf 891797393983979546) (lf 123705863938201) (lf 123705863938201)) (lf 16711852185) (lf 70927023841377) (lf 16576446476)) (node (node (lf 7583703085) (lf 8191345257408394657840) (lf 7583703085) (lf 7583703085)) (lf 15101321377) (lf 3391803) (lf 135802974240838)) (node (lf 16980123829) (lf 68726792478765) (lf 3539315) (lf 1062946276330831884)))) (node (node (node (node (lf 4764852231) (lf 1062970465587003404) (lf 4764852231) (lf 4764852231)) (lf 17114325167) (lf 132507192058031) (lf 9372026936926361485336)) (node (node (lf 51129505521691) (lf 990869989521752078) (lf 51129505521691) (lf 51129505521691)) (lf 5436465223) (lf 2040055) (lf 8855473088855513284672)) (node (node (lf 3288670245) (lf 1062937480237973536) (lf 3288670245) (lf 3288670245)) (lf 68725987057755) (lf 141303419248833) (lf 98415820800014)) (node (node (lf 31339638464533) (lf 999920069864292432) (lf 31339638464533) (lf 31339638464533)) (lf 6913024071) (lf 3162443) (lf 87963077869580))) (node (node (node (lf 13825851535) (lf 1152999578522517518) (lf 13825851535) (lf 13825851535)) (lf 141300197695649) (lf 62129856716849) (lf 9298239962830412316700)) (node (node (lf 52229017165839) (lf 96760244764692) (lf 52229017165839) (lf 52229017165839)) (lf 1071978770998018190) (lf 2072701) (lf 9372026976508780085344)) (node (node (lf 1351139265060642828) (lf 1062946276330831908) (lf 1351139265060642828) (lf 1351139265060642828)) (lf 69825498701911) (lf 3211535) (lf 98416626106394)) (node (lf 1515577) (lf 6912811049) (lf 3244381) (lf 990876586591076364))) (node (node (node (lf 46731190542357) (lf 8707583856803861233678) (lf 46731190542357) (lf 46731190542357)) (lf 126458200129735) (lf 132507124990128) (lf 8412499018511429255212)) (node (node (lf 8191210140627843104910) (lf 140746078945300) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 52232641372183) (lf 70927023726687) (lf 135799215603724)) (node (node (lf 11745419407) (lf 1062946276330995760) (lf 11745419407) (lf 11745419407)) (lf 53332690051105) (lf 3326235) (lf 98418102501424)) (node (lf 1414197357364863026) (lf 8255299691) (lf 3195245) (lf 108856349065228))) (node (node (node (lf 1253527) (lf 8191147080333092323342) (lf 1253527) (lf 1253527)) (lf 1925325) (lf 2056371) (lf 8855446057362144362542)) (node (node (lf 8265006124671624773784) (lf 1071941381092147226) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1117015867253129368) (lf 70927023808577) (lf 129754385448972)) (node (node (lf 132503030849705) (lf 8781650074967428808752) (lf 132503030849705) (lf 132503030849705)) (lf 141302345474209) (lf 3375425) (lf 129754385449040)) (node (lf 864793395117523100) (lf 110016824881924623630434348) (lf 3539321) (lf 5369266188)))) (node (node (node (node (lf 13490266265) (lf 1071978764487606284) (lf 13490266265) (lf 13490266265)) (lf 11806208975238511067168) (lf 8855513644349823500462) (lf 8855211860285916020764)) (node (node (lf 18143888187405) (lf 1152999578523009038) (lf 18143888187405) (lf 18143888187405)) (lf 6375989319) (lf 2039929) (lf 9298276011418640646208)) (node (node (lf 101166882300070) (lf 999887084515360800) (lf 101166882300070) (lf 101166882300070)) (lf 105180088500219139439820828) (lf 9482770506746634698944) (lf 1112510063769780238)) (node (node (lf 466967) (lf 1062971565098647632) (lf 466967) (lf 466967)) (lf 1108016365720846534) (lf 3293515) (lf 108856348934156))) (node (node (node (lf 5435940877) (lf 693632412504244238) (lf 5435940877) (lf 5435940877)) (lf 11953868503918762827842) (lf 70926084186193) (lf 8855446048566051340318)) (node (node (lf 88521357615255) (lf 96762392346644) (lf 88521357615255) (lf 88521357615255)) (lf 119861130461395) (lf 17249050875) (lf 9150621013826612281444)) (node (node (lf 15906250925) (lf 108857020432420) (lf 15906250925) (lf 15906250925)) (lf 105785658228184424664121374) (lf 3227925) (lf 87966299349024)) (node (lf 8120705081) (lf 8120999977) (lf 3162463) (lf 87963346403340))) (node (node (node (lf 10182981059645553156114) (lf 78069889269774) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4899528773) (lf 958547) (lf 8412724198492798189612)) (node (node (lf 53328528793625) (lf 84667764342810) (lf 53328528793625) (lf 53328528793625)) (lf 14967038103) (lf 9445881521099734106334) (lf 98417028366348)) (node (node (lf 16040452239) (lf 8117459201921619902512) (lf 16040452239) (lf 16040452239)) (lf 70925010313297) (lf 3457321) (lf 1062947930162167856)) (node (lf 2056379) (lf 16846266603) (lf 3162479) (lf 129749620129804))) (node (node (node (lf 1269787) (lf 891790796243107854) (lf 1269787) (lf 1269787)) (lf 128657491869900) (lf 8121131109) (lf 9371972909123995729972)) (node (node (lf 29140078370853) (lf 792721498568949792) (lf 29140078370853) (lf 29140078370853)) (lf 6241869851) (lf 70926889590897) (lf 135805658841100)) (node (node (lf 8855301943827497320616) (lf 108857020432452) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 15772459235) (lf 3547567) (lf 693632409685573644)) (node (lf 1135012671294636188) (lf 9298240007368016167116) (lf 3441021) (lf 130849266237452)))) (node (node (node (node (lf 221195) (lf 1153052355081388044) (lf 221195) (lf 221195)) (lf 11806492703664302850080) (lf 7584211053) (lf 8412616103305648078876)) (node (node (lf 10805813403) (lf 9445723835731228196878) (lf 10805813403) (lf 10805813403)) (lf 6375989263) (lf 17249018041) (lf 8855464092651374805076)) (node (node (lf 128655344124076) (lf 8191345248612301635616) (lf 128655344124076) (lf 128655344124076)) (lf 9298167940976811344076) (lf 3326211) (lf 1112519959374577678)) (node (node (lf 1515687) (lf 1153052355081388112) (lf 1515687) (lf 1515687)) (lf 7584145509) (lf 3244369) (lf 129749619998732))) (node (node (node (lf 3288604685) (lf 9445426598155821203470) (lf 3288604685) (lf 3288604685)) (lf 1630279) (lf 8657969201) (lf 8486529186987256873000)) (node (node (lf 88521357582479) (lf 1153018270220419092) (lf 88521357582479) (lf 88521357582479)) (lf 51132995510293) (lf 141304224653533) (lf 9150666050922397696102)) (node (node (lf 11879702695) (lf 129749620490276) (lf 11879702695) (lf 11879702695)) (lf 9371954918371161194702) (lf 3424537) (lf 135802974158884)) (node (lf 12416622761) (lf 13282196226605658701896) (lf 3342687) (lf 87966299193356))) (node (node (node (lf 10671562903) (lf 999877188910350350) (lf 10671562903) (lf 10671562903)) (lf 745549) (lf 2007267) (lf 9371954890327439704108)) (node (node (lf 6509830173) (lf 8117360110635189665818) (lf 6509830173) (lf 6509830173)) (lf 16711868629) (lf 9408965512754617893054) (lf 135801497583628)) (node (node (lf 4362477615) (lf 999895880608383024) (lf 4362477615) (lf 4362477615)) (lf 12987084341976316379168) (lf 3391797) (lf 16576544836)) (node (lf 12550774941) (lf 2056427) (lf 3309935) (lf 891809487940616204))) (node (node (node (lf 85232590957989897410068490) (lf 1062927584633323534) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5436448781) (lf 16712114405) (lf 9371972912422530613306)) (node (node (lf 10773348923201055662114) (lf 7305703374689027883040) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 14832853203) (lf 70926889525313) (lf 792711603165724686)) (node (node (lf 1080969475564863656) (lf 130849266335812) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 7315693605) (lf 3260741) (lf 78069889089548)) (node (lf 8523358271) (lf 9298226494919463764140) (lf 7822122132363240767512) (lf 999907975236206604))))) (node (node (node (node (node (lf 286739) (lf 130849266335756) (lf 286739) (lf 286739)) (lf 12819325087) (lf 110621361578709332567638062) (lf 8855464059666025971736)) (node (node (lf 1286173) (lf 8707754993589701623822) (lf 1286173) (lf 1286173)) (lf 6241755149) (lf 16443416757) (lf 9298167925027583557696)) (node (node (lf 15503532199) (lf 8781442900588476366880) (lf 15503532199) (lf 15503532199)) (lf 14698569883) (lf 70926084087873) (lf 78073312083982)) (node (node (lf 417811) (lf 1062958370958999622) (lf 417811) (lf 417811)) (lf 16376439010) (lf 3227975) (lf 1062927584632881164))) (node (node (node (lf 81605370723245044522893318) (lf 78070694445070) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 12953460897) (lf 7584210993) (lf 9298167905236374257692)) (node (node (lf 1302559) (lf 84667764260884) (lf 1302559) (lf 1302559)) (lf 16040845519) (lf 17114816747) (lf 8855473106447699329120)) (node (node (lf 59926672416805) (lf 96762392346660) (lf 59926672416805) (lf 59926672416805)) (lf 9298167940976408625308) (lf 3293453) (lf 16576544788)) (node (lf 1564839) (lf 7584145449) (lf 3359063) (lf 84666958954508))) (node (node (node (lf 1812111379) (lf 720654011073822734) (lf 1812111379) (lf 1812111379)) (lf 1035945575865450695) (lf 141303419363505) (lf 9150620980841263448104)) (node (node (lf 122606218076303) (lf 122052099571732) (lf 122606218076303) (lf 122606218076303)) (lf 134155184283858) (lf 16980484317) (lf 9372081032898448162936)) (node (node (lf 105015240155279) (lf 96762392510512) (lf 105015240155279) (lf 105015240155279)) (lf 1843297) (lf 3244315) (lf 98418102403120)) (node (lf 16711622825) (lf 1925227) (lf 3309929) (lf 1153009474127265804))) (node (node (node (lf 1261038684137005078) (lf 7305703364793423233038) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 99740291233317385855844362) (lf 2023603) (lf 9298239971626505338924)) (node (node (lf 123708011454621) (lf 990876586591518746) (lf 123708011454621) (lf 123708011454621)) (lf 1008923978503880856) (lf 70927023841345) (lf 12013142028)) (node (node (lf 4362477609) (lf 8781641067768174051376) (lf 4362477609) (lf 4362477609)) (lf 141302345490593) (lf 3440955) (lf 120952453726259)) (node (lf 16980123821) (lf 110016824881924623630630988) (lf 3252619) (lf 1071953475719790604)))) (node (node (node (node (lf 4764917767) (lf 1071977664975962124) (lf 4764917767) (lf 4764917767)) (lf 17114325151) (lf 140203907735727) (lf 7822176177757792567324)) (node (node (lf 15944730714125) (lf 999877188910710798) (lf 15944730714125) (lf 15944730714125)) (lf 6376005711) (lf 2089207) (lf 9150666030031676768320)) (node (node (lf 10920724719606218145828) (lf 891800692518862880) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 68725987057749) (lf 9482770506747171700960) (lf 135799216144398)) (node (node (lf 11363716797751741530132) (lf 1062970465587003472) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 7449927751) (lf 3195211) (lf 2416082956))) (node (node (node (lf 113261375897743) (lf 5903651735997144842254) (lf 113261375897743) (lf 113261375897743)) (lf 141300197630113) (lf 8657969261) (lf 9372026939125384740892)) (node (node (lf 52228882915351) (lf 5369004052) (lf 52228882915351) (lf 52228882915351)) (lf 6510223433) (lf 70926889492573) (lf 9298276029010826690656)) (node (node (lf 1450157) (lf 1071953475719790628) (lf 1450157) (lf 1450157)) (lf 69825364418591) (lf 3326223) (lf 135800021450778)) (node (lf 3825639449) (lf 8121098341) (lf 3277149) (lf 999883785980035084))) (node (node (node (lf 46732801155093) (lf 8781370833098833657870) (lf 46732801155093) (lf 46732801155093)) (lf 126458200178887) (lf 1153054011731837104) (lf 8855247897879028072492)) (node (node (lf 8191210140077751713934) (lf 1153052355081388052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12618104422856248672278) (lf 69826438225983) (lf 12012650508)) (node (node (lf 16040452263) (lf 1071953475719954480) (lf 16040452263) (lf 16040452263)) (lf 70925010329681) (lf 3195173) (lf 135801497845808)) (node (lf 1414197357163462682) (lf 13355992209000642732130) (lf 3244397) (lf 5369004044))) (node (node (node (lf 12416458905) (lf 8707655914397899292686) (lf 12416458905) (lf 12416458905)) (lf 1794255) (lf 1859763) (lf 8855464071760653877294)) (node (node (lf 1008911880453079196) (lf 1153006175592775706) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1117015867118911640) (lf 70927023743073) (lf 135805524606988)) (node (node (lf 132504104607919) (lf 9445732861622180626480) (lf 132504104607919) (lf 132504104607919)) (lf 17248821409) (lf 3408193) (lf 130849266335795)) (node (lf 1135012671697354924) (lf 110016824881924623227781164) (lf 3187075) (lf 120952453627916)))) (node (node (node (node (lf 13423149208) (lf 1153043558988234764) (lf 13423149208) (lf 13423149208)) (lf 11806492703664705568800) (lf 9372026984762365821102) (lf 7822230220953321111580)) (node (node (lf 51129505521685) (lf 8191345238716696985614) (lf 51129505521685) (lf 51129505521685)) (lf 7449731143) (lf 8658034745) (lf 9372062987713613070400)) (node (node (lf 12550791341) (lf 1062937480238071840) (lf 12550791341) (lf 12550791341)) (lf 105181121531399715726917660) (lf 9482770504547611443392) (lf 999877188910473230)) (node (node (lf 93696104730989123072213014) (lf 1071978764487606352) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1108016365720846502) (lf 3342667) (lf 5368872972))) (node (node (node (lf 3288604687) (lf 693632413309550606) (lf 3288604687) (lf 3288604687)) (lf 11953940561512800755778) (lf 70926084186161) (lf 8855464062964560855070)) (node (node (lf 88521357615247) (lf 990888681219162132) (lf 88521357615247) (lf 88521357615247)) (lf 1744981) (lf 16980599005) (lf 9150666049822886068324)) (node (node (lf 1433647) (lf 990900775847247908) (lf 1433647) (lf 1433647)) (lf 105785658228184424395685918) (lf 3277077) (lf 98417028759584)) (node (lf 3825541145) (lf 6778593321) (lf 3211615) (lf 792721498568917004))) (node (node (node (lf 1237015) (lf 891790796242845710) (lf 1237015) (lf 1237015)) (lf 5436416071) (lf 111830139851395718072385586) (lf 8486511174787770613804)) (node (node (lf 4362346527) (lf 792718201376342042) (lf 4362346527) (lf 4362346527)) (lf 14430036119) (lf 9445881521099734106302) (lf 12012781580)) (node (node (lf 131403384938639) (lf 8191246178216592326704) (lf 131403384938639) (lf 131403384938639)) (lf 53332555735073) (lf 3391789) (lf 5369266227)) (node (lf 16845856923) (lf 1941739) (lf 3211631) (lf 130849265975308))) (node (node (node (lf 85231410240267290920763402) (lf 78070694838286) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 5436448837) (lf 8121131061) (lf 9298239976024551850036)) (node (node (lf 55528357437477) (lf 87966299226144) (lf 55528357437477) (lf 55528357437477)) (lf 8255168603) (lf 70926889590881) (lf 720654009127665678)) (node (node (lf 1080961229026328744) (lf 120952453726276) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15772475619) (lf 3178821) (lf 720654007852449804)) (node (lf 4362592315) (lf 9298240007368016167084) (lf 3383707) (lf 140746078846988)))) (node (node (node (node (lf 3020136461) (lf 720654007852498958) (lf 3020136461) (lf 3020136461)) (lf 12953575585) (lf 62129856946257) (lf 8412670146501176623132)) (node (node (lf 121506840682651) (lf 8781650056275731136526) (lf 121506840682651) (lf 121506840682651)) (lf 7449731087) (lf 1153058410315284664) (lf 8855473099850629562452)) (node (node (lf 15704998060) (lf 8781641058972081029152) (lf 15704998060) (lf 15704998060)) (lf 8265136760400524181660) (lf 3178765) (lf 1152999578522771470)) (node (node (lf 1515671) (lf 9445732885811436437596) (lf 1515671) (lf 1515671)) (lf 8121016421) (lf 3260753) (lf 130849265844236))) (node (node (node (lf 5436088333) (lf 720654008121032718) (lf 5436088333) (lf 5436088333)) (lf 98531217821735768226848834) (lf 7583965233) (lf 8855464068462118993960)) (node (node (lf 122606352326807) (lf 5369266196) (lf 122606352326807) (lf 122606352326807)) (lf 64327672045589) (lf 17249050861) (lf 9298240003512342544486)) (node (node (lf 12819243183) (lf 130849266335780) (lf 12819243183) (lf 12819243183)) (lf 8265145767599913156766) (lf 3473689) (lf 5369126948)) (node (lf 12416622745) (lf 13282196226605658701864) (lf 3490145) (lf 990879885126008844))) (node (node (node (lf 14429708439) (lf 1062927584633061390) (lf 14429708439) (lf 14429708439)) (lf 876621) (lf 2007219) (lf 8855464070661142249516)) (node (node (lf 6509830169) (lf 8191147086930162090010) (lf 6509830169) (lf 6509830169)) (lf 15101255881) (lf 2105473) (lf 4563820556)) (node (node (lf 35737416605737) (lf 1062946276331094064) (lf 35737416605737) (lf 35737416605737)) (lf 15101321437) (lf 3359031) (lf 130853897093188)) (node (lf 16980074669) (lf 1941613) (lf 3482023) (lf 96762392346636))) (node (node (node (lf 102265185861787) (lf 1071934784022282254) (lf 102265185861787) (lf 102265185861787)) (lf 6241755205) (lf 16712114357) (lf 8855473085556978401338)) (node (node (lf 10773348927599102173218) (lf 792721500716531744) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 16846135515) (lf 70926889394241) (lf 806241099852414990)) (node (node (lf 1466419) (lf 140746078945348) (lf 1466419) (lf 1466419)) (lf 6778560549) (lf 3293509) (lf 891790796242665484)) (node (lf 4228341791) (lf 9298240007367613317292) (lf 8412490000317058220056) (lf 1153030364848504844))))))
set_option maxRecDepth 524288 in
private def p18224 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1206191831f0902129423844ab808e29aa104c4ab0412135a063c2a9018e00aa53bc9af04cd29d61c089a694e70d7c18e4a718a5200824d3c3c9134d01b6039806d035529be17a8a6b069a287635e8a1c94db0a6c28e4a5b94b60082502c14d140928de1a68a3694d702ac534c2f900f117c614b85f0840b046c08f8105040a0562533c0b113a529960e1811494c704f408d40c381862986154802a82af0aac0ab89df0055297e1b580ea94bb0a5c1c7823e94b7273c11b4a5987aa0f4c2384a5781ea183a52ac047011e1262517c15502410c2614b8a2e83af0c240eb808494a70b940794a5187ae04c408d4a4f811e28aa523c27f148d2936152802c9497095452444b9897211c2524c37f046d291e15e8234948b146428b84a389461372521c20909561372520c373072d28fe134827107f128f62a4826694770be42cb854d00f128e617a807a946f0bcc18a49a580de269251ac13f035528be1bf8255145d28ce2c1857694630b5c0304a2f846e0e3c2bb8583048501ae117836702f205f409f85c900d602fc2b740f7878603dc1de4a25944a28b219ec4d1067927b615589ec945b011c04880789457011c03c4a2980e20dbc07543e3857a0a141f283e3144f0c6426c82b2944b150c1594a238aee0bd428e4a218c92009a50fc071002d28762d483148b9b0fac2e682b2943709cc209456f845e03c22b2c2170aca15ba50cc09b00410d0e1328316860b0c141a142b3857a08ea024c2b9059601241594a0b89a214524eac13d035526e617a85f3808e01ea2f8c38f048517be2dd85888ad3115c0e6c569039917ae16483408bcf01bc07945e585f2274a2f1c2a304911786138811a8bab0a9401745d1879204ec20345c98222044c0d545c7854a00aa2d7c2310b8d164e00c85d086870a9c1a14499803a2752150c2a1137108d61188234847308c411c423b846208ea11bc231046d072e0c181ca859f122c1674489891212620e7c183039d01f600e807c80ef007403b407b803a01ea11fc233047d090e119824280f3007403c40278036009a120c2330481008600c80208aeb0aac2d745698aea15a22a0c5750a8115ae2f58592801715ac00545538ad6154a2a6c56b0a9914be2b5852e8b1f17c42c7454f8be2153a2e2c5f30bc115962f985648aaf17cc2ab45b58bce17122c3c5e70b0d14762f7851c8b4b17bc2ea45958bde16d222bc5e508ad164e2f18456879f17241e742b38b4a0aca133c59304cd16462c882668b1f163c133458d8b2a099a28ec58d04cd002e28e800a93cf0a0450549bd891e26f24e3c491138d26de24889b689ab123c26a44dd891e137226bc48f09ad136e24784da873312441cc439589220e524d1c49113450e5e2488396873712441cd42d989260b620abc2ab02ad119e23389e68bb7050401645b98bb616e24e9c019011e011c4e980208ac30bfc2b04a178226044405c8a15816a06aa2eec0b70abd16ee2dd85dc94271334203414b8556052a508c07101e5283e1e48406941b0e3c1de4a0b846e28262e683ea940f0f640a1811a82af055c016456185fa11c20cbc1970aea15822a2c5f10a8916be0aa89fe87b70f6c09045218be2148226cc5af0bb615f2254c4a909b128160a881aa874705541d14a0387ba11c2500c07101e117862f0845693ff0f6420b49fd807a201a4fdc781007a211a4fcc31513ef16ac2cd45358bce14d22a1c5430bde15da4fac3dd07b611c21b1c2fb06c527ce3fc80331105020e182808286870d9c1a149f189a2105a4f7c34b062d14a62b5852893db055401645ab8be216aa4f5c3d9024127a6249848f0679279e0d1846f072d171e2e3823693cb028c079414b829600b22a4c5db0a9112ee2238416868713441a144b5896a12ec23845b1868a16c2111c223045a06aa4f1c5c107d9103e28c840f0a25156e2dd855a93c30a2c1eb827493bf02f406081aa8ba30a2401085c107d50d162dd85d086830d141378340938b123c10489c489b3123c26c49dd86d60c8a4edc19f0336033a1b1c3630645165e2cb826693b315e42cd49d78ef600fc434449f891a071c24f49d585f202c403c45798be215e24e9c07913a31af428f49cf8a5215ac2c045f7806a258a2b1c5f70ac5273641188b5006a1e424e5c843006a242a452c09311492726246849e938701c407645e9858611c223dc48d038e11ea0c7c181031d177e24784a309a915c63dd87b904a61ef22aac5df0aa903362b885eb0bd1032606481a90199085610a89c300cd14f62f5853c8abb157429d49c786e60e622aec5f30ab9271625584d8938714f42f5857088f711ec24f49c188da06aa0c8c189032126fe25081cc8b4f17dc2d349bd8946135a4ddc0530adb15f429bc5db0a6d157e18080808713065c2af856c870b0e1422e83888d831a2435685030d61139e34786c109ce1b0a4dcc2d30491171e2bf83c10a37146c2e345cd8b9e15ee2f3857a8b8717342f885c2936f041c1cd49b585020dec1f549b3862e26c629289af8bb616ba4d6c23105020e0411b49ab8afe15462dd855093530af418c45838bde160a4d3c42107d5157e2fb855e8a5717bc29549a580d606aa35ec5ef0a8519262a285f10a5917062e885bb0a4d16fe1be83ea876317042df41cd830607321d1c2ab005d0e761ce86bd0762191a1cec39d074619224d1c107072d) (ReplayFast.packedGroup 6 0x1bec388c09d016e2cb22b6c7510ada1ca451c85470a6a2b04390456d8e9602dc2e3874904a615b439046fb8df6010401e87348df7018c398803f0e951bde22d8469070d0606161832481ff124c02f81aa80c7002c549870b00162a4c01f86f705062cc40318259030208dc2bd859d0522096421282b101fe112438f8a75069e1c4438b81858516131c051836283030dfc37d40ff830a060459b86fb02160dfc4d580fe9663002c549803f0dee11140a18abe9643023c03b4a138536284a578c25916512b3e12a823695270f5c0a0811a8b9b0a142e643ed85120fb2533c2f914cd01ee047807a94f709ec5674a7585222a4a537c08d14dd0f8e13283e2809308cc02445d1884217420a9c36d02a528661408a74941304cc590432785320c9a1f7c28307dd26e61b68af08ec30a0453d471b850e2862182c0bb06091bc604889b8890f0a045048236837f06fc243449f88fa127a031c6f10e35002e5988135006200d459a8b3f05061d9c5a08379098e061c0c183d707f6111459e87350de21cac051800b06c61d843b5806305f202c4128807d0a8608da5a0c4c707ae0ff259fc28b0ecd2cf605081d315f205bc0f9400b8462006c0c3818500152c3e1458b0e966f089c0be4b31806a00cc3a54b2584aa17c2364c9d9046d05fe180809f0645018e59b8b3502fe1d9c36480330e9600c439a8063011e2c94395406380621cd4019874b166a1d9c598872b00c629544f3876a80c7061c0c281810a96151c2a8853500a2018c00b873f02160dfc07f4b318d9205fc592c301013e02041b5807116622c9259dc4c716552ce61eb83fa966b2cd42be853715822cde01a872286670bcc1994b35850600d439182b306fe1cfa596c1d300fd002e006825500152b0615e8b2c8edf0d2c560456d8136291c2b6876e9473024c51c4b3382862be251cc187030628e2598c0b9044203ba597c37313452cb60c38181013601523b7c18703020af402a46f18de200d43b74a75824e29d2539c2fb14e52cae18080a106492ca613b8291084a292c593c9d90561135e04b84d6964b172400b4b23825e074409f811896430f5c0e8811c963f0e3c2d74b1d84a626b2255c08909552c6e1ec811c8017002c2f8429584660bcc14a851c96330f5c08d4a6d85e629b2252c23109492c5e12b85f0962b0f2420e83ea953b023c048880c819f017c06740cd88ee03320d8c20d09b5033606681b088e711cc54e4b1389820c8a588c53d00c912160de848503212c3e26383fa961b0a240104b0b822a005a324c0b10932192456c4b0992f62c1e02087f2960b0c040424471898a11c2581c2d7072606aa580c2a50b8e092405382c9066505a609b8168805f168401785bb04ca100a562c27915892bfe00685f095fb01c405a4a85950a0ac24f2c063068e03c205ac22713c9020605a8080805f0a942d085990b76165419a8331014e0b24017824f026e0e2c2044afb8456089c228498185220a3c4c041b7852209dc52389d91525043e0db810e95f3074c08e4af785ea023403c4af5850608d219fc2c9067d2bce0e9811e95df08d426c831295cf15fc1a283e6950712fc1fb419585f60a2c541406985f62782032c069032a01920d8c1b109110ba603182e895770a9412449d185322aea42fc9d110aa0dec42f49d186fe0df443e43ef850209dc402407b808e01ec4e8802087d3062c0c48aee84bf0fa412f83ee8d9b2b9c366803b0dd12b9e01980410e1d054e0388ae6829f053c0a981aa95e3028c260832095df028c11584c103e12bb6086863e8dff2b9437f4aeb85020dec12c823695d3110c54c4ae781462aca37fc74d0dfe00d436d4ae595ca00cc020870c95cb1b9c01d86ca95c71fb401d877c95c3124c24682e8890f121c0c84adf8ee600ec3cb486f90de1f943c3803b100921be56f895f006a21ba56fc0410066224256ec20b040e27aa56dc2c50ac12b660068299004d2b5e019887695ab0a4c4334ad384e609bc568c491091e104a122c2d9048a0bba567c3c90522147225dc4d109752b3604e8aa6866f029c164833687db04a421083ec867f029c19f4acb81260bd403c4ac9814e03c2563c579148d2b16179828f0b1d2b0e1178a10864f00341214321864209ac1934ac1899a0cd24f1c28913c6008255fc22702f12af604f855e957700341204a2d85ea28b255cc3d7023d2ade26c8318956b0dbc559c22b01e516ce2a685b2956303140784aaf8a3e0082556c23509b20c52555c0b700552aa613b8234954f09ac0424a2b85f228aa552c2ab005902160e9808487ff08bc1b78a1087ef0fdc13683fe9547103408483969543041408a4a9f80b203540334a9d89f206d454dc489019a085a54cc3d107f527be17989ee8b2308cc2c8458b86920ac2005c00b0b152a5e26686ac952b083c26e4a9386aa10a41584a8386d22a0a548c2b1061b0c341f34a8f8a3a172c1f64a8d813e1772545c2c3058a296219ec2a706792a2605b80ea950f08bc07945a3845e05f2297c52f0b452a1628e85988aa7154c2e945918be20f242c84a83897a0c722c3c2b10b0e1672540c2f50b1d28ee0238a3a935726ac11b4a2f87b228ba53fc1270792163453a4a7d946608da2c6c3450b1929ee1c0823a8b23161c2c84a7985ae0922535c4d10825279e12d82a089af09fc15e8a4709b228da252c37b13cd)) (q (ReplayFast.packedGroup 6 0x19cc27681fd08ee2a6a032c995119224f447581250bc901361b1873113da10cc22680730252108403880d105060e141bd860700ca175c4d385cf0ba615ec294823b0042013412a88c280cb0dec2198129050608dc243857f0b020f241a285510a5224fc12f8021021a040423c81af0096063c2ae80648ea30a0c46588ed06f6023c52d473186c627b44c3442180e60d8c3a88917025210844f3891504b60a94125838b05060dec21989ed12320f2414d8731134d20660e989ea88430d8c03984210ea2243c094837b0866095424383c913da24623a8c03d00e5175e12a898888430d8c039803d122d0bde1e682f70a390b56084839a80c30b54030436384b20d8a1f7c0a306410ce61648338837706ec0d5436386c601c421083ef054a096c125801713da2cbc226837b08621a6a1f7c42107de0d8c03880c300e6248c4f6828304620e141bd844d086208dc2bb857b0b3a0ac42eb812b003e24bc4958629013a028c1e4832f1549175e1a38283046e1604294848700420f24043896d01e60d3c115897288430fbc210825b125a27b4226838512e20dfc212869a88430d8c06183ef00e60a0c4f684208b9b028c075442192e224b44ac896b051e11341c2837f14922ca41c784250d6615dc1cd83950b06069c234823f09ba0cb435d436380e60d8c152825b04960e2c1f78421007e27b45268907026e107c14883c9080a175c47a857913590d8e039828307de10844f6803f11fa0d8c48383c9083e11341bd8aeb071e15fc2bd83450b76146c2ce83e708060ef40c384ad099613ac24a83470ea1129621884a4884300fc48243ef808201ca0b3c2f5144901ce0b3807307de20144f687df100e20643d58421079202dc3cb87cf157a0e0409385cd100120661e482310f9e28642e588130186200a409c29b03051f962c785b3145916c62d8825e8e97107c51b46ef86921a8652384d90b1d18de05385c68aeb029c2ba83348b1f0bd415e80910629162e249848f0681059e12c816688e7163c2eb416782ce1f9403984730fc210c406187e304ee0cbc2cd8579148e1e42284c38f078111ce039827702ce1f9406187e3051e27b43f383c90f921f9411889ad0aee060c54687a4889f048408d81dd83b20774079432f851e162a195c50913790b7e5938a4682cf113c21c807301860e141bd89ed089a1bbc34d847302ce08ac10f84db06561aec16f80e30d420cbc31b41678d1628e40b38aa10c7d11ce0398225089e0dec1c2843900e603444f6844d0d1628e40b181670cbe18fc08b81c70cf61adc0fb847304be173c2bd8aea8bf31234176432b89b60a3c21c82770d4a17e435d834f06561f643a5881c8ddf1f4c5498814889f01cc227879d0186204c40682f306920a3c13b82bd148e15f42bd89af0b3a0c541588087153a11043d8881b016e28a2227c07306d601c406188130dda1bbc05180eb01e6030411582251036055c220834f1032113c26d8a9695b70f2414b851c9583080c26d4aa592ca060c46e47518a1e2422395c01d154901ce39587df0e561f3c5608073135a15fc1a28a190ea12b063958804930f266c49e8987070a1134086837f084e0e3c35989b70c7d2a9617a8a7a95270f244d54a8f8afe0d1412f4a3b803a28ea53fcb27135928e6337815d0d1528de1c0899e93570e04093848692470a341478956922327b4226476786ae2592395c767122210c439587dd051a1edc03989ab026e05543f383c9071e101449185d6935710c413b802d05521f8c3b5859b124715e457549118e5609dc039843906f6244402187bb0f6a248c0aa838f0f892446039837b087209dc02187bb0f6a248c1c78aa50f891cae3b380730e561edc3e489ad0af6167413b843112211cae039804308721ed41c08127090e0f2439587c4933f0f242434923821a16ba488c76b13ce1f8a3b5c28f06a20ac22b0c2a50e2d01ce26282590fbe201412882a5049201cc2bf834513ce0b5c3e78a19100e05542ea856113d51d9e3e180430fc91d8e12a87628ea70f242108a8e8aeb132c2ba475193da201a3a5c23114fd1d2600e82f9147a12aa39fc097057a28da0c1c01d03051cd60e981f28e63172c2d28405026e2932039c073054a1312039c4c504b2094412588050fbe0dec21987cf0ec204341c2872b089a18fc083811500e606f43038673009e1e5a395c1551499158656e81d30195131612c82550ff10c7e394831f098a1582394c32315b60c82391c2f501260c5a390c22703e91c7e135827307f51c5e2488493049d1c2e01089cf0469051e0a386fd818200a237dca470a8628b22b6ca47139e1c6a1b1c291051a2442157c34906aa248a155c135161d061e14884250561060e17c851c80fb0bd417988e880c70d441ad899e801704cc005807d0e16018c005807d00821bf203ec56d0df6131c14580a300fa00ac13789dc80fb1bec2b684c70516028c1b182ab00821dac38b872b05f2061c0c18283014e01f42a48525055e0084092873e855f023c39142ab80c61bec2b684c70516028c1b18753030e060c14180190e961c5c39482f9055e01f4053802b04de09c41558323161e0db422842af851e08c42a385490a8a15ec13385b7078e0ff41bc823704a2094c1578b010e911c5e05184c705160c044ee456d80c61bec2b680410e2e1d9c3958a390a8e14d456087228e2f) (ReplayFast.packedGroup 6 0x29c0a580c302d60a0c1bd8651046e2684479857705f21af452788ce83fb001c2b98029017a00b41388a4d028e052c1ef8123025619540fe83ef02e608bc22541fd821617243a281fd0e791c4e04e80e88cab062c090465187920dec20e84868c9b021c4f145738282001a0b5c573000e052c26f83df070a0dec0b5457389be001c1ef81230296112c28ec141157d14464ec83da87df048c1f3c14102ed0f6e1a782b087630a0c38d89cf05650d7614e851c800f081c0034077825e046a003c12f06ba01dc00383df08960e1412c837b0cbe1074217899c86bb048c503807704b2089c12a837b0256048c00383df08960e1449f8941126a10744f38179127604fc26684db0d7506fe0df80f2861b099c177c9af06310b9600c82f9147a2952130c13715b1097e1b58afc8437288c52341f9879210741f34077800e01dc01a821b06f6081c14182370afe0d140fc421b844e086c0918a0684370a0c1ef8385006a048c095837b046e15fc1a2851b07be2504225893f085e05f434583c902160f9c27c83c4840f04bc50341f983f215744ce41f987be0e140b5c42f089604bc32f407787be001c141885f046e15fc2c083450a5201dc0b5802103f210bc44a41f9810e089c12f84ad025e07cc0e9817b906e023c413416b92b201de003843105060f7c42f82370af616742c085290afe0d141c2822700ee00841f5825f0172021c13284ad025e19440f984ff0392074c416807b107901de003843105060f7c42f82370afa26bc2bb86bd070a048c09588631042007c03b80a3013a216c41884af06aa1c8a03bc2270c3a18a4225814307b22ccc08e81731062072400a804701d2029c03b410187b22cca05cc3eb04c20ac205ac36b07dd01761c08a8f1359013e21a82b0800f0a0c117805d000e04ac1bd825906de01c4079856f016a027405388af1272059c46a400780ba094411784df01a2056c1ef828302d6001c20d837b04b20dbc038801701e605c40b68087070a193432885ff0caa00840fc81b30436149c2918573068a15ec1d8825f04760c3c1ae400784a208bc1ef8283070a0dec12c825506de01c4037801701e615bc08581110226021c01085270a3e148c2a886bd0af608ec15b82ef05ce126c02789350ec603f407f8007018a02e44c2849911c9013e038828304760adc17380170226044408589e705a205ec0808207009e04bc2ff42078e4a03fc09f820707b505ee3a0893b115e03fc53380b911a905ae02e822f07be217c0b5841b088e096444983c906de01c407980870b2505ae1ef805d04a2217c1c2817b04b20954386888306de01c400b856f0222044c0b5820b0cbe03fc20e82490546224a0bdc22f0e2901be246848f0a2d017614180190462017420d844700de0b94091812b006a0dec49f823707920a7c2bf85770a3a0d141f384ad02f624e453682f51276020c46a417b86da02d4051817b13710b961178283006a0dec11b84870afe16041e483450a52097c01084ad010e04bc0f981d30ea101be02e844708360f7c14180190462217c11b857f0aee15ec1a2859d00de048c095886110b20f24186818707ce216c1a384ad016a028c190817b837e1c82037c28307be217c11b857b0b3a1604294805d088e106c1178487004209841e4808711260ac41a38a1080bb08bc141805d00de048c095817d02f2042c09b803506f608dc0a1857f127e0d142dd851b07920a7c20e8a0f07ce0f1426584ad092a1442037c36f05060dec11b85810a5200840438ac280bb08bc1ef828310be08dc2bf857b068a146c2ce805d024604ac0be817910b2042c0a18861030e0d1c491405d85060f7c42f82370b0214a4117802100ba01bc1b6888d0ada209a037c08701e6209c2b6888d09820b9202ec28307be217c11b85810a520084043857b0b3a15fc1a28385045e10c4252825f0d36098425682b1068e0c4407980ef00ba145400a806f05ca083c389817a810702ec04e81d30105134e15185190a2a127426982491606092a02ec05d01e50b96172832092b304ac42c492d82861c5202ec05d01dd248e1e4841d078a0f9c24a84ad0a310b961728518861b0f240c3830d14f520662b688ca90270f2420f83ea8e632a540764715825e05e2389c7130e2a2752385c31d0bd30b142f44479863a0c8c15b80870e15108618080a106450f6e09083db14050d8e4ec8186854300fc47a4155883e267a039c08f10262aba026c07306c601344af847706c6013445a815508420d8c026895f00e60a94141847904a20a84015895d014e02dc2f288da88f30dec1418479046d05561b1804d12be01cc23b8363009a22d4026836311fe01cc14180950042147c35e84210a4615ec4af8927135a0944150895d0956236c29383450e62055440c473192c215761e4841d13691086026836300e6257c23b8421009a0d8c0398927116a254c1418255149611e62c08529004215b4047895b151a236a210c363009a254c4af807311fe108423bc12b124d07f61bd81fc884311dc141842088ef025445a44218042148c2bd828306f62b3a0fec283083a095458f418f86de1452083c22b013a03b2032c09b095e278a026c07305060d8c21080c3009a096c2e380a7016e01940608071002e0a94125810701a20e1408a81ad038e070c0de89ed089a268c23484dd06f610cc35d86b70d16))) (q (q (ReplayFast.packedGroup 6 0x12f4190406180e2287c089811100c2031405f80ff0bf21722030ca1f00e2162c078822100c217221d3c3d702390e961d38640873f0e941d5863f073e19121d5c3b507561aca1d2c3b9074a0ebc31e426784ce22f2251ca3315e9099e1338950866728b42de833284cf204c418896904ce238404f84a30bba21ca2e6c07114bd128e2fb87e884cf1fa44b184a312c60964061896f05f2258c147883112d2013402387e9011e006413b82310b9a029c53485e50a8e1524091857b04ce08dc1e385e08b9b0dac03885cc90631fa44098831018617dc439483192de0bcc3f4809b057a0a0c418825912c520c6556834912c5204e4b18909007e1fa2362c2c514e5128e01a8872843b06240de81aa841b0834251421983fe26fa0c9c21d03260862273c4e309ce1b1434947e584fe1f92116c36f0459138e26584e28e430a0c390465184aa1942350c27b1025174613f86a0865f09e419742af86ae0aba0b3c27f02cd01261798048860f0a7c2e842b5860e0ad23b6c27d10610bae22482ea856709fc15947378daa1cda2c8c6ed0ed900be14d802e852f0a5c2c8448184e612022f3c255037d0cf61c582c909a20cf41538a1a845b08b42f349bd84662b6a25dc2a70975063e117818e9367151451649a7879216344d343ed87920fb22f7c09b13661c6a19fcaff0bde26d2135c26b04d22b6419f89d0936b10741c783c9052e10124d1c1250ad926861be87ca8d8f225c4b2803310151a5636284e70d231b1436344e389c6139c362869089c713a427884e30d291b1e27e86c68d8b140c27686c48d2313a427086908d8b13e4362499f8fd600343be47218e4200824cac12b025224924c3c2550df525ce1bd837f0fa91cfe0b68aa0882309fc39f4377882204241bb497186e6092a20ac2a708321054268845292b31bdc1fa46b1814e1a260238aca8a0f0d9c50542dd85ba141c34284f10d61141e27785070d2d0b76281850109d21a22124c2dd05c60922016c02d041600aa3aac28b097a2ba238cc6ed0daa001c38246ed8dda00d43aa89590e311d563768041045222643aa496b854a092a376c8990dd9256639986fe92471b84382c0350e09247e15389f091f308a4026438980b60e22479c1230db5233e0c58a2e913304cc36dc18b15711b5636d804300821b5237cc1a30342062c08c811f07b2056236dc6db0df200d401c86d48db708a436d46f98df200fc365483b84a606fa0b5c18b02d51cce0c5813115711b6e399803f0db520c6143828312ed0dde1bb83969053264c1a689988ea30a043a842b585a20ad23d9c25300291c4e14187128f3f09e4562859b065d1c86390852286c709dc1ab8363148d15ce14585728ec709e453a4335815612ac17c83348ba729c42e945538a360f0a1f5c55307d501a615480688ea30a2413d87ec8e8b029c2f245bd8a9a16f239ec2570a1112de1be84b68e6b096412a89348ddf09dc37746d38f3e1ecc37d880e88c7118c1c346d18da61b440d543358a8a16dc19a472586fe2c7a391c59b0af22922390c57b04751c561ab83490f811c4e13b827f1001195621d881c8ca710ec1ed461f816e1c4a288c43b0a2115be038836f0add18761b586ac8897131c1458b2b05c215ca1b0c2fb05160a0c1b0844a8b2704d42c945ff86d212f428a4029826a112401445e186f205122edc047164108a60a082288b2711242ed4573898e1082225c4bd08f108a62b9802c82ef05dc0b98229089512de09583c9083a164a238c4b708e115ce138807680c70d5c031435986b2263204cc0991189118623089c086230ec439241bf802a15cc1888573037e005401a825f131e15b44644573837e0054448803f109a20a42b6825f113107ce53e8afe837f00540df8311002a07cc0dfc01f0ae600d412f85e1044e00541c28123050624f44c7837f057a0fbc0df88ea8bc30054464458f801a0c222b9c0151052089c00f812305060e1442f825f11320af41f7883b037f02740e9861d0c3e07b417081be856b0b0c15a4487845e05e20f9c1f310990ff604e873487df291c2be89af0a6e0af437d80470b1e029c4f2805287cf00d401888aa862300d4018891684c3029c13042eb826a2a0a0f9c03f112105560e98ab8829704fc5044145898e0a2c1fe4101839207ca06dc035109d02e60a283ee802b0a0c00382eb020202e40aa837b046e16042948021012a036c097837b07be0e140a586530bfe00541f341558296194448c40b9807e04040a582eb000e0a0c1bd823702aa15fc2c0857b11f20d14294859d08620504010805d017200b42568347062209a41378479123d0f9e46583c9090e106c1f3410185d60a0c080837b006200fc2f08236820304bc175800705060dec11b85810a5200842b988ab0ca2023c48c810111a515ce09782eb000e00d42b9881f07b2023c599882e8bc3209c2c0809514e1176e114817c8ae700d441f874b109d0bae17581230bb605042f043ef829206aa175c12b05d600c401f885885d704ac00388f703fb00d441f41bb81422c120b8c189037505ae0a189ea828f050c4ff4029845205e2003c00702d609442b98a4d028e00a405e817100e2287c2e4849308b2119424682eb05da0dac163417184b21d8a0b5c57302d608bc38a816b000e15cc016827103fa05c408d41fd845e04bc0b9416b83fa001c2b98029016e) (ReplayFast.packedGroup 6 0x94c2e840098012098c1f580fc839b07341e74737857a0c5218bc2f306920c5a397c7150f7d1cb6425834f10a1140613c827d0f7d12e617584d10a0112ce25984b88e4b252c38cc04d10d90e0e38c8383008200cc485804d108d0e0e38c88ff070623ea38cc031007e00f443488f9128d1c163de87b90f6e00ec47c87768e03023c01046ff85122c52205c40b0a311bce3c887a5075e1f82375c03510cd1b3611585188d2b08a44a245ed8dda1d020f5c1eb03c1169e02687ec8acb1b3438086dd006a1d3a2a0c641129914e602687da8913107c3f3445583ee159434a42cf809a25ea01bc03700661ef20dcc7df006223fa02dc05b0a7215042d385ed059e11540dc84888d232194129886889e300e442941578146055a1c9c4f10d210e46151839086570a8c1c9420384060caa269c06f09a5086e13f821a83030bf40c046e184fe2ab2240c26d09011a4620d86908bdf0a1c2f746db884a1cf21b1c25906c50bde14d82f68baf09642eb46d781620fba359c53d00cd07860f0811e8bbb1774359415982b2046a36ac0410f711b4637687588d9f1b3c35a822904ce010c02087c68d9f00d401c87c68d9700ec3c5469980662252336c9b1063111e614184788a1f20043df850f008608a43f0466b8f561e5c04888008ccb1a0c0ae866c8cbb003459243db851e0f6a32dc713100620043cb82f306960af45774653851e194a32cc43b04cd17762ee88a51181140608489c7082507ce12a81f289df09fc51344e98cb213bc32e84e90cb513be27785010cd51966332866909d61962323c5dd0c8e1f8234ac1f7137d193624f83f68c630bec191462586960d2447741098826042420b45f9892617e2289c6a90d5613e4341415786da2c4a047c08f0a26189447186310a26023c043809507de1774312836b00e2236c397872d0c9a00cc079817b044a055a1c8c25b0722092a326c4c706d60a2c191807101e62bec099871e8c63236c0268033106d18962ee8095011e097c1f745138bba025404783ef04be1442205c40b0a251446288808f006a010441988f911ad144613e85dd012a023c1f78087006a010441984c711ae030c46f828f04b201c41b580b501e60adc1158aa90a22099a2eec09b011e239c02088dd045200d441c4471821a1c9218fc729063e0b0c23845b187ae165e0998b0e848f124c24882468b23111454c450b897e04cc574414d829a2c62254c09d16590fa61e483e885c70bcc17144a5850a12bc2d885dc80c30d94030447f93ae2102236c03b1099119e37885430565032e092804111ed00b601680ca87df0fbc46943938726092a20ec27913f20ac21f7c7a307de010446843ef845220bc46980350f4509ae09b826a87d30a4420f8a9114f50f861e8844505550e7e141830887070134247435d81260bd455642e380360d720e2c1c51391070610184a8834711fc0e0819083330a4c148878882d70f2414f8596802705ac0a087330b22068c114811908de117c20e837b070e0b8c0cc86e70daa129412c81230d36004c59b41998b22001c0cc42e38e1a1c6436542e18506163a0d1c1a30dc105ae170814102d61d7a170c14105c21ccc2c842e1828205ac0a087710daa001c37941a584a60f820d1c14104521c143ac419980621cda0c5c2e305c214620c4c4cd066905063a686ed07be05020b7c4e30d2a1a620a0c7470dfd04660b781230db604640b781230c62113208cc7330b2205bc091818b0c4a062436b811902821c620c4c16f0b22189436a818b0246062411381ed013a021c23681ef0a16111c23383e904f6117c2378383034606840cc81a502561bac36786d1023205b41cf83ef0dc118963a0812b0dcd11b6113846c82df20c4114816e88db11b422f818b031207bc0f680a3099105be43986e70c4a20c439985910792106c0c58189025e04640b781ef03da12b432648738c4a20c449184a58dda0f2436a80070949204e0068b168c4b18943b886ed07be20c40ad88130e321bca418c6251132113237cc2c7048918c646786f88c4b1894318881302d61bfa252c6e104b21292409c2290e8d18c657286310082204a312c4450c49207e12a83ae902723e43ac474791f21d1a3f4c253135518c647c86e08c4b233c37f43bb92060eec48043b380721dea1d0c3b30c4a0e8431143b3876618c427d862a876714041d9478d8fd21e341f3881e8fd31fa43b980390f2d1fa61f3803f104d1ad644a878b007e2142359c7a70fde02443c9464781221e92322c2bd0c211906026886e8c7b00fc421463380721de2313c0b10fc90b9614e82e48a1f1efc40080390f05026604c88aa89ef1e644628041116d123601e848c891f00fc02080351081123601f895a87770d341a488fe876f18fc40043a5874a13d4270862e876713dc31643a189ea0e821d6c78900721f121d4c48d091e143a1d2c62d0c6213a431943a18c621404313439f873e0e841db83b30c8d0e7e1cf83a9075a19021cfc63d07761ad21cec39f073a1adc1d286b48c7f1f8401d87828bc317842fbcae300822b5a2f0c7db128e00d443245bd85e60d242de449984f20bd424c834914390f86179834904fe0af452385770afa15ec14a89af0b3a0c4c1f0832e8bbb12bc4f745bd813609f412982bd1559162e1418236894f09fc1d743b982862c6a1dac4a709a90ebe04883ee8757)) (q (ReplayFast.packedGroup 6 0xf7c3b486e70bda23cc1bf831089df0af427744d789ae21620a4c1490b91135e0198926817307041ef86ed01720a2c11e44b38ef21df43c2878b063f0dfc13b82590d92194a11ec0a305460dac12d8391048e0c7a05cc3df0dda070405c84b3047a279c12d83910bc60b5c16884430bc20104435886d04ce208c12c84638136118a11ec1c105460f442228135166e2b4411e44b3806a02e21dcc43f0cb102e61ef86ed03820a8c41e80b904b60e4412585e307160b5c16884430bc20ee4259877b04b21602259c25909ad110e15182470656110c1b782230966134a2c0c37f021a142e21f85ae87730ee43bc44d78526292401d857b0fc2099c2ce81d0894300ec3c243b980761f220a3c44502620ee44e28146817302e40e0423d8292172412d82d70bc502e615183d1088a2b441ef86ed04b6287c2f1811305ae02e452841c183821ecc110c22113e6254a110c2210efe00ec3ee422180821baa0e0c9ed038208f411081c1047a07f401c87b3117908863d9822088cf135c3c64221806e22f20a4c149044205e2231c34b05e60bb220cc09d080301c455a438d93b2194a176c2bd0dc107064f687b30381098626287ec8473116423141ff8506296a0e0c1c10bc107461aa843b056107060e0825304ee07440ff863f04721de43bd8773149610fc2bd859d0106230211cc25304ee00ec3e489cd11520ba43d2857b013a167404187e30ca601c455a826683ff094c13b828b030a07fc3bc8785149615ec2ce850b0ca61e2a0ffc0a304a609dc01d87c90fc60ba42bd859d0ca6099c038836b156507461298277006a01044118853149616042bd85290b3a074443588c50ee507460c2886d0ca6099c3aa81ff02461c020e6c13303a107060e0823d07a2178438981cd0f020edc3e784c506fe29242bb852b02661e5c08d813715b2029c25487ab08ce086e0e4811e839b10040e083d1039a21a442c888d104e09544d141cd8e2608cc1ef829910fa00cc493895b06fe095452485770a561af42c18327071a073446d84a904c220e20e6c09b057a006417a8467008e086c56584ef094207320e0c5970836061405184c70bc2110c14583d100e20dac05a82c50b9a15cc19180f3056e029c13782f1043e07140e080cf05da09442f987df0f021f3c086837f047215fc2bb851b0a560f0456c838b026e10622f9c0a707a22bd42bb852b0d7a04cc2df811f16320de40e4813711c22b6400f88370be6209a470c28304aa296c469c08f10fa05ea2cbc3d10b2d2346276862e919f09e412983ae918b16f4041886c91830cbc3c248bd88fe27ec3d1c04303f91dce3b98041106621ac45489cc8ee7094c13b83b70ee61dd41d780fd04561e8a45bc8c511ce17944c648a984ee094c1d780fd04560d5413341b980661f3a01bc037037122960a789ea913300cc4ae8a6711b521f63cb8033116921ce15e88268daf02b436b486782462c3a042c09d0109216e1a5880890ab0af412a827f156e291a428c19505f6130c15482c314b209d2422c28b167520f613b82790fdd133e563858486070f5418141398272133c204483b87ae20e60998af890631df406187f0905f08a43c441ff86da15ca0e6c1ff039920861b78a8687570da41d547bb8452226a3d9c131140d1e8e1aa878a8a3b04c428e4771845221723a3c22910b51d0609a8abe8a23020c288473d869e252a1abc35703f91b1609b8120897708a4410414387b2050c25d45d1907a030c47845c3844e0eba181c30304e916fe1eb81330289164617d82a904e915d6545831c8987130c3624489887212222b8c855097308a4492447990fa08a44a6441d854e2b4c4f443cf803a2a02174c259149107f60fe87bb05d208a401a8844874715d41d142e983fa1eec02088fc83ab04ac1e741d183aa047a0a8c127079210e412b838f079e0df408685c3078104760e88151023907f60fe82e9083a1ecc2df441d87be0e0a174c1fd05d21ee420e82070f8910761ef88f90eee1ed4006827b06110ba61ef870483fb15c417481fd0e7a24320fec1fd05d216fc2b841fd85d215c41468253006a08a40fe883f006a09f4524857b0b3a107421d874d0d9d107622283d105562124158832f06aa212c36782a7097107f62b882e9006a08a4427841d109207f4263828b084a0e3c01a825304fa0dfc524830915e216bc2be8003068e042c29b85930e5a0bec3188479063a021c07a82b700aa1e3220ec0350452213c13e81fd084a0e3c129837f15e216bc1aa810b0b261b3a1dec2af12410ba62b8838307d627b42b8841d0b22131c1458253008209f4483838f084a23d41bf8a4906122bc42d7857f0aee15f42c08003068e146c2c185370a5210841de8a5d092a0b2445487010a2203d402a8051056e0ba22c8c3eb008224044548253148e16f42bb89030d7a031c53086b107dd15c63e187b90e8215c409a828b098e16443e282290eee003413b83090f6915c63a087b90ae21ed43df85d10f8a1d1c21d875f8f8e1d360a180288e8f17443e283d1088a08a43bb8277051a29242bb857b0b061674193832f05620e2c3e08355054e29ac3e347418ae21ed43a089ed07d51d063dc87b704ee1f1421684708e7b08a441d45d184521ddc0068277061116fe11489ca883b1ee402088fa87d7123c3db803b0eed0f3e13d84310b7d098e179841c81fb) (q (ReplayFast.packedGroup 6 0x2bc31741d9813622c2057c0d1013a038407388d70c761a4c0fd80af0429069e26d81b10df9038e03f8429069e133426f80b9034e0a2c1b580e30d59069e0d3807f00ae147449488ad04b206da00fc01f0c5d069e25c805680ff069c05c85b109ea069c05c880700fe24fc092897d13220bcc46581b981361c6c4d88278834f01fc05c81a700820c7c3fa41a7817201fc02087d680ff015c05c807f0a3a25820cdc22900ad01fe05c819b00fe253c13b81e1125d066e02b80b907c2069c0f0819a834f015c05c8229125d066e114894e80af069c0cd8803034e066c02b895d0066223a0cdc5b1037207641ba842b099a069c26f80b903361e0409281330cd20e3626d81b11411066e0cd8375034e137c019880108860e3409687aa871b02c43f2879683730dd40d381b910b10dd62d88057034e251c434846712b604b446d80b10fca21f20ecc1a700ae02e42718960834f015c0d381d90942015c0d3804103b30b7443641a789be069c0ec43118d5a2b0434141d983b2015c188831f0fb50c460ec805704fa00d40f0886485bb00d43f142398266081210ac1b30429076602b81d910a601043bc41d980ae00ec01a87c88337015c2f0412d8266055202bc07f00ad038e1da84d50bbe256203fc28b098e028c09a871f13b9015e03f80d102b6015c05c8803100e133421180450a66155c26f83df026a1d040d8812d0cd101fe02b80b900fe265c21184df127626344bc82270e82038c0d882dd068e231c04d83d109ce027403e407f83361334211807e8337066c02b80b9132213d449f82f306fe232c04d83be8337015c05c897d099a015c05c84ed00fd015e05c819b00ae20543f887d303b2202a0daca4303620e9a02bc1b50172137c1f0819b06221334214874100ae06c436c823906fe1aea0dac19b0dca015e05c84df02b6004c1f0819b0622133421480d107be04d41138741166e038c0d886c30cd21a4c03881b50296183409685c90ab2015c35943118fea07843eb419b817200d40cd887b0ee2227c0ec8896833700d405c819b0852133403f41e184b20e3417441d984b20ba44ec876280ff137c05c81350e8206c403f8669003e0f5c0f0862e833721fc43087bb087605f612c816f85d22764197415985ea17ba071c13500fe11ec59b4085826a2ce203fc0b902fa0ee40ac816f1582066c07380e3074a01fc59688d30cd501fe05c817d077205640b78ac10336039c1d281a700fe1c7c0428647139901fe07180e703b2273403f8646834f01040cec03b0965066e05c83b9088a119c09984e90336110c092831083370d3c1aa86c682df05f405c816f09b613540d3819b08d21bdc1cb8115073905660be80b902660fdc23e838713920dd40ce819b02b105f605c8135044e0fdc37b84d502de11f40be42dd85ba0e4c21e850509e61b0a21ec39305ba1a4c275868e87730ee421e44f593220d2c4cb44ed884625f2273c62b11a2186a1f0c76d0e260f843f643a5874a18aa271c807098700cc449443d884610f44b0445b89b613540cd845b139100b612c802c84f309fc39b41d184f2074209cc29b02710f7621c87e885d309dc17441cd87ba073224fc28b0985105605c841482d7006c0b5435d850e0d721d2c49507490d660fe890e838b0104133417d838a05f2157c6991011018e03182af093e0d6448a44d98e2e096c22f44458d5211143554247848e117a031c0631052246a24fc3530696244a157c35b055e0d3c48e417d893e05f226bc977069625e223fc349102d119e233834b06aa2572233c965069e256a1ddc3bb06a21d9a22fca790355111627086ac882f144c20b86af0a061a1a20bc4fd09f613d434243eb84ce00ec020878a87671cf41334037806e0cee1f5848f00860eca07fc0ff019e0cec084420b841e082c20b44439002216c40143e184fa20f21dec4d106ce145a1c9c2dd0d821aa4276868282df138c0b784e7072613d434b406380c60ef21e8c37f077d0cc604b83be862f09e418b431385920cc20e0c03f03f900b613b837f0a1500ae016802a828f096c4b540b993da0c4c0e080b913ce0a8c01b874d028d00de01b89fb08fd0efe13f83be862702e41e88313088600fc02083e11081110e18981c107a202e44f3877709661d54021813108fd0c4e01a81c113ce0c4c1e880b9007209dc3da87c104b200ec17487b70af6167432987c702621d52189c03906250f460e089e708860f4405c8445007e02e41e88443088a1e0c3c2825908cd111613b883f0eee212442582e904b20a3c2bd859d0082074423f874d0d69110e1e880b90c7a1df21e8c03907a10fd652487d287a307044f380b907a20c4c05c8501006a0fac12c82e90f8215ec2ce86530ebd0f4601a87b4862702e401a87b8847b00e401f877e81730f440e0839101720a2c263823d08be04641c383f4862300cc42c41498066209a05cc1c104b6178c16882d705920a8c125838b048e0e444f380b9088a1c4c0a4831108860c4c26b84d9024a0dfc2cb44d984ce256c4ae88b506960dfc179809b077f0acc26c873686271c4c3c087cf0fbe200440488030f2e0dfc086843d06960a7417982bd056615fc2bb857d0a3616544d783bf06621384189414982b6004c0a444458382096c2f182d70546091c05c87590bc20526222813502922cda2cbc0330b0322341d888268623) (ReplayFast.packedGroup 6 0x83e110803303e303c44468837104e029c4c341bd86de01c405c822b013a12fc10785150936127452181b9832207c20d2c4c5100e1fe43c088010f2e054e5238a3315fd03f6439888c81af12fc1d440cd819a035c2a040e784ae09644a240d7819a06f406b80e70a720cea073c38301af035c0de80cd04ce054c0dc80130fb601343bd801b0dba08ac1b7825b01fa12243f383c9034a26e407381ad049106963ed82310fc209643cf415381ae033413381bd037206940a987e0834b06f406b80cd04ce06e43ee87db009a1dec00d81a5139906e60ba827b042e06e402685c7016e22c40538214837300d400c827b051e178443589cd04620bcc1a4809b057a06e418a83e314ed085e01a822b04f60dbc038840101e2027405381c7009a22c410ac8d7132a17920e3c5e1044221ac34889cd0df620ca0dec0cd037a0e0c3ef41bd819a1f7c13380d7128e01344348175128e256c20082310512021c04e88b511b622641f182e4835b09a4137815681c7124412640cd81c62c240d680e3019a010c020870502ea1fda0d6c0e301ae03344bf81ad10ee06f41c187ec837b1d443f681290fda0db4051822b01de22fc05380b70bca238a0d6c0230bc2038e071804d0676038c066804d02a60faa0d0c9c3019e0684240820a8317188c310832d0c5d038e071815d809a00da071c04d055e05d4066c0cd01c62c2208bc04308d9038e026886f019b038c066811700821fac2f087cb13da05443fa411781c610e406b80cd009a010401d8221076e094c197859b0af22c743bc40e3819a038c08b88010f9e036c026803710120e14130843306de0e0434d86a500ba12b4187822b03161a7208bc0e3020b0134094824e81c703343a880d70fda25dc4ba801902521784071851f0e3622fa071c2f3137a27b44be40cd81ae033421c801d04b6038a00ec04100861c1421c828f0ea217843f782a515560d2417987a7003a1f2c093810504a20cbc1c2837d0b3217ec4d3859507461fd2082c2a515561e9c2e380a705e62c042db89b30f25038e1c2837b04b21a6a066c0d701b60854026803701a2093c40487cf07020e1421980e30cbe08ac345815d0cde041408b81150cf606b40de81c703ee085c33980cd0d6d093e0198210842b1d443f685e107060a942e38aab014e238c2f288be84230dec2c0420f8a2e291410780ec81fb178c1c882d101f906c61a8872e83370cbc4fb831682eb0db4051822b01ce294c4dc40fd896a134a073c36d09821b32072c289050a2002071c37d15d9036e09381290f9d035e06b80db05ba1c9206dc0d7008200ec3f8804d0f09035e4ae8979009a223c019880280af015c01f80350452213a02bc7c5007220ba017c057005e007c06b8915100600f44ae40d780ae00bc06b803f00861f8a06bc01f00ae00bc3e08041120502be14584c7026a0aac38f857480af00bc0578057100600c4114888e80af00bc0578057007e02be00f802f0f82245401a82291095015e01c82290f0900be2d8802f00ae007c26f8371015e02e406d84cd06a6035c26f80b90771036e05c89fd12c102be00f84df06e2015c1a9802f017204d406d80e3099a201c26680ae81c7137c18886ad0422177c0d884170c9a05d206dc057005e108c05c8807015f00c4114889280af007c01785b109be0dc403180b91232133402b838d0d59015e05c8423123100be02b801f0172010c22081fd015e1b5413b8041005e1f12057c15b0675015e2d8805681271df401c87b880b3048c1fd405780ae0d3c00f84df01720dc4057805901c208a404980db0fcd024e13b80b90126241a070c2290fb5036e26680d78d5a0c4426d820f01ae18d202cc34f09be0eb42668058815f007c02b80b9085202bc11487e6815f10a41d6409383fa00be017825907b500be15284cd051e0d3c017407f807e23ea017c59901c200bc2ca81370716175419b824e80af16c41a7801f09be02e41b88057099a10a402cc6ad1582177c22d841680af007c05c80590452015a02cc01f017200fc06d4057807e241a00fc5b100ae1c4400f805700b225e44c688e900fa263413f80b9132e137c40180930a3a257421583d70266047426d807f1276049401086690a4a13944d789a9118d01fe401851d12ba24ec09281b9118d016600f805700b2202c3d787f106aa1e6c07e87e50c6e1ff202cc04100ae007c28e89651296119c46f82f5012624ac02c8279117101662d6857b05d1007e2d8801f00b202bc03f8057025a137c221842b099a02e41eb8133023a136c33486ad01c619ac317401f80fe016405780570856133426f80b9003e0f5c099811d09b619a40928938803f10ac26684df01720d2c1eb8133023a136c3568669003e038e07381630d2501662d880af03361f7c057819b12b6119c071807f099a015c26f80b907ae04cc096811d11b6136c04986ad0c5e039402c860c83f701f417c88e6834f11cc50940e380ae137c05c851d077103861528429069e0a6c26685a10b3200bc2dd85950716284c1278265062502be02b84df0172069c057807f0852015c266815b02660534334816302c21a4c3258225022902be071831f015d016606880e101ce18ec34981fb00b20852057c07f08520d3c266805709be02e405781a70c3902be03f8429069e133402b84df017214744a481a70d5a1f6c038860d03b2))))) (q (q (q (ReplayFast.packedGroup 6 0x64c40380ed0546178c1ec89db041603fa037c8030fda1e5c21b84df01a2110c40086270f560274037404b804621bc06d80330f2e033c3fc8299005a006c3a887ed0316028c21b836500e2137c0ca84ad016a0adc16282c301d603cc05382251392012c1d0419581461e5c21b819180e2064c079418b84621e5c21b8801095e0af40c580830f5619ac17a83e30619062e400879706ca01c40c587ab0cd60bd442a418b817602740c980ec821f12bc0c940cf804621bc087802300e200b421b819510fa00cc3d587ed1002200c3fc804706d6028c05885cd01e6276c10080cf01b6064c25680b5056e0b14161818b00971ba437389f50356180402581910c9d06ae0ee87cf0ec215dc29586c515b1062e03880f3100610dc26f86490c2a062c09b81dd13d62b020cac10f013a00cc58288008327064c0f381e50c021854025864e8327182c333862d0096078c33b410f804621bc01684af0616008c2f0803304c2196a083c37b09dd01be257838501b601bc32f86b90c52181c0f381df03d21a2c33d867303ee072c0258b110acd01be18580db06f6135c4bc87ed117e0bcc2f74059928a255446c88b304560eba016c06f005a030c1f5802d018617840c9806f020e02e44f3822100b2016e3bd800d0fce09dc18487c880b300b406185e100de279c11082530aca041c1ef86ed00b60a2c0ca84bd093e0d841618a5900b1016e01680c300de00d40c9886b020e02e443885e113ce0884129832901a210941c789cd057a291c2b6809b0afe15dc2be851b0b0614dc2f88a5d0006003c008805300aa06bc033853f00b6155407b810f078505d612989e70441041e01680c310de041c0d5802d018601bc13389e704421f6c061877b001a0a4c1b3825315d615dc2c18b170486090419e87e6820f00b406181ab13ce088403889cd04ce0d9c2f0810700de00d401680c304ce20cc454817510d506ce17a8047145a1bc418c805300aa08640d785670a7a2a7a0d5c06f005a030c1f58193805a01bc0c980c3008205d431f419380de00b406183eb005a279c03780c3008200ec2f08adf0442020c11588cf0ee9041e05d810682d7089410f81aa80df00b4037816b030a251c3ef895b01722584061886913ce254c45a825515fe0af425140d78172258443480d703e505ae016806f030a00b40b5806f13ce1fb405c80c3034905ae037802d030a00b40618699005a0d9c11580c300e2279c11080330bc203bc0f8414f813622d2077c0bb013a03ba0a4c37b03fd01be037814904ce05d44ad4149829e00b44f380c3029220143c087f9100e04ec130833e8293053c01689e70186130c43781290066220c328887680df00b4061806f029e00b41b289e700e2030c0a4895f12c2254c43482850466020c11588b511b60bd40b5854d159228b20a4c14f005a0d944f380710186020c1158149100a1e043fc88070f560a141e4800d053204ec11983cf0a5a2b2401341498292130c0c9871b025221ba0c9c86f0a4e16ec1a2851f050e00641f684ad0a2a132c1838883106e0bd44de414f805a030c1ec806f0456053c0f58506829f0f641b2841d054e279c268891f0456104c08489c3077a0e6405f849d08de053a066c8b9116222cc456834915e103061a482f304a60bb205bc349030d01be1578266805b0304133806f04b601c40c980b70fee2024066896b002e1f641c5810b005903363658808816f096c0668267008225fc4cc88cd05061a6452685c712d602dc1bb80a711de219c2f241938182099c0c987f7102e2024408843f04b20cbc2cd8579148e1e820c9c0c104ce01bc020897f1326233434c85c7016e029c4a088ef06fe059a0b2c721011e27320b0c27d006a2734435883304b20eba060c0c10199040e1eb825b00e222d406b83b10246081400b40d786fe249a060c36f017208ac25f8515148604cc55c406f80de099c06680c1017210fc0e287f7098a20743ff827708e21f62037c36f0182033405c807101a208ac25f80d70a2a290c03781031296253c4a484250692181435586830cf206cc22a410380e2035c115836f00821fac3fa87f10fde10fc1c783490d4e0b54332406f819a030425f836f0456146424e849b01721454521807101ae0f84037816101ce06e404e816502061bca0b2c9571166255437788d88207033400580b914860f7c37680d1006a03c40538a95038e11ac23480bd13be0e5416c810302ae0e3c212868d0c1219fc35181b3032607dc245838882af055c4b34161897e0dbc1158519093a126c05c8515148601c406b83e10372027402084c502c21e543fd87fd0dde1ea20b0c0f1014e2a542358469058e0e5421f86d308e20e3c34f86a70d7e0c3c3e84157917616f44b640c1819a0304133897f10120a0c4bf898b0172267412a842708e22502060c0710172030406bc28b06de055c11580a305fe1cc42ff40c186de01c41ef83e1037a035c11584bf0a32145424a849b093a030436887ed12f2238c45f81fb0bc203c405389df02ca274a060c3e102c203044a9895b11b6207c45a4161898a20043d583af0f2d030603883e1041e01c405c80f1014e030405e8a9508d611a423082d9058e0e541738251042a058446186fb11c9085645b8165824605320b0c2150df6291c2b688ed0afe05840b2838f0aa508564658427071e1a7c353830f0d7d) (ReplayFast.packedGroup 6 0x278455d896b093a08b417e831b048900b602e80b9002200b400280da805b00044a9805d0172007400f8afb08020954002809d116a00b44ad405d8022244400e403b851a2b52013c293004e14bc1584011800200443ed80050076004400e801f000208ac3f082590f22129c20c87a4807700043ef801180221782016c4a711b500460028011003a007c000841b045600d412c885310d60ba42bd859d065e21b4041816080230004141801d003e0464016803b01ae00444a9403b803a007c4dc82b70146249c1bf895f160a04ac0b2402d8002249c00e801f12b600ec4a9802d003a040c226402d805a007201dc00112b60a0c12a80d712be04ac0a78148802301c41b6825b0bf20a2c25e80a30b7e06b44b8872880030004002c01d0146100400f40018022019400080410fdd000601d801d0002293400280b901b50016226840d028d0006032803b0186008c1f08011003a106c00f89ed1302113402e88310fea1fac1a482f30466095c1c781870b3616842cc836f0a9e16ec28d858302722c5c0008a8505ee0f2c3c987eb0fea2974165838f0dbe1b8c3e5810d000a048c0b1814d04560e6c34040658076013405c80db003a00ec02680b9002201941f0841b00821fec407805b0fa1019601d804d0172036c02e84c5003a00ec061804d017200441f0841b00ca02d4523857b0b3a0cbc3e9805b0ff902d63ca805b0f1d019640a816f0fad01760208010807717dc008806507c200440208adf0076010400e841b04b2291c2bd859d065e1e1402e80b90f12279c3bf805b0ef1017600f844d060a1dd411584a680930d5423f4011803a004426f801f88a602e4228401187c2007400f80b900ba25dc3f685f701b625fc05c897d12ea0e3c11980c312f200641b7875b0eae01c420d8931024a043445f871b0136149c28f85230a4a14a42a885bb0a361af42c1829505ee14d44d7804902720f2c0028251002e26dc25f84010266027432b866311c60c3c0d94005871e0f0c1e08a5d0be211d416680050022115c07d818d032d017600f80b907c2007420d805d01b602d440387f900b61f3a06dc0c300e2007412d8a4d157625ac00b873f15460b4416b8451093a11741b786f8819f116423282c715c102d600f80b9003a017403883e1083602d409289390e6a2bec30f88af094e235205ac0cf016a036c39a856d115d036e1bf805b0762230a067c9910bae206205ac98300b624e202ec01f00ba033c05c825b00e202d2067c0b9034901760198859024a0dfc2c0405b84aa11c200fc01d089a27b400f801d08a600b608c825b0bc6124c16b832b04460dbc16882a304960e4403884b508161274585401f855e01c400e841b06de007c40282610fda1f3c06d837b135601744d6810d078e12b42bf851b04560f1424a840f089d007e43781050bed007602d801d005a279c00f405b803a00b400f805b030a007202dc01d005a007c07580c3019e02e42f0822101da00d402d40ed90a621c4435835515e103ae0678927019e254c4a3801d01722584016801f018621a4006839f0fbd033e00e802d003e0614067803b008200b4220801d003e030c05c83e10bc208843bc878902ea11c2067c01d005a007c06180b907c2178411080cf0f9e1e042c78806819f0074016801f0186178403880b9006621644468125104e15b412880b5802e0f5c11c406f816228b42d9831680970a4c1478784803b00742a0801d00de1f6c025802d086a137c01a886501861c941d98995124a0e141be86a506d625240ec84a480df007403787c90702012c47c877b052600b421a827b070a096457581e10d3615dc2bd87e304b614ac2c1859d06ca1f740e8832715fe1f841c587e705f60a9c1ec827504d61052040c27b051a094c5938b1c80df007447c804b005a00d4429812b04f609640f081490e321444411401d803a012c5838641003b00b4025808100de00ec418834f0efa1f2c220838513421a941b589ed003a1fd40a887ea810301bc47c804b005a02044f384df03390206038806f11f2012c01684c50882137c1bd8385007608843bc84b307ba2c741b283c70afe156c09386a5021a197c02e81dd024213fc0b4406f8082012a032c0410c7d012e025895f005a10bc025895f0fbe11dc025895f128e23e401687df116a01944ad836b014601c4140874f0282137c1bd85cd01e608940c984ad016a0adc0b2823b0602020405d817f0afe05ac134826d068a15744b08109138a2292032c42f01360af4257828100ca0f8c1bd828115ce0aca032c09b095e1c6c032852504ca0bba025c04b00de0b3c448406f809601bc01687510252033c05180eb06d601c402680c3151222fc47189790e8a1732075c437025221dc07584ad016a0adc076817b06f61c82076c0a3160903ae41380a306d60642067c04b00de04a401684370ea200b406780eb009a030c26b8977117e238c257815881d721dc4468827106e05ec07e84af05ea19b438d40cf80e200b404e80cf009a25dc45f810f0c3d033e108887680df169c3c0404b804621bc02589e70036008c038802d0ea210dc01986e70dd21fb44018231053a01bc1b580a303761eac17c80cf095a02d416180eb100e04ec1e481a681d7028c1b5825b13ce0a8c2f183910656068416b816a819f279c016843704b601c406d88030f560be43cb86e70ea6)) (q (ReplayFast.packedGroup 6 0x2405c805d017a0196000836f045e002405c813102f204fc52281a3014612fc06b405d8012106c05c84250dea1954013c009000204c41ef86ed00d5005602e8015004e008c19d405d802a009c3da87b90f8201740be87be80bb1f04004828b0f7209dc0f080850d9d009e0008027009f096c026c04d143d00ee3e8878f04b20d2401d404d8222044c12d80cd00120f7c37680b907ae04c4528816d027e117c2e48a3f05ae040c1264027801204e41f080b9004e1fd43eb880f102a175c391832e804f04e41f0804d098a009c02787fb1492276405b404f87c2163a013c3e105261f343e880270fa501361f082930fd61fbc3f88027869201ba00ac9e703fa0024000802307be1bb405c807100c20d941288135044e097c077805d01e20f8406780a7017e17242c98173026e009c3698127002a1e540db87fe802b0f840068309002a1e3a013c3e10046267c3f780270fed005613b8023001202e457f84cf024d0026004801511f201340ad8001022d0136026803f009a005447c800900721e1a026c01511f2013c0268259037d01761b28ab0809f013400a88f904ee00243e187870faa097c149880d04b229242bd859d03a2206c2b783ff014e02743ce86fb0f6101360048001120900ee13b82de802b00243f9804100121fcc01a8478801300ec004804b070600ec00482590029012e003800080130024020803a801300ec004822900020e0a004c05d009e15c4009803b10ca18f402789e710f6013412d80cd007604ac13d8a1f10be209408584310012012c103887e8097006413d83c901f601cc1798835009621e202ec03b009e15c402c803f00ae0004114885f00ba053c43f405d8002095c2188229051a04ac13d83c90dfe0e3c03285cb0b9e0d1404385a50b6a16841ff8403141a0234275888080b31a5443a405791f608a4421404f806a00ea025c09f142e157a01dc04f11f200ec024c15b018900ee02788f9018a10c402b804f12e623e401d804b009201640d8812104b209ec53f4059809e096401d804f11f225cc02b804904f601644d685770af61af42ce83db065e20441ff856f010e029c087879914561eb202cc27b0fa21b241974049809608c413d87850fa6202c00d8259135a00e42bf85770af61f041a2859d05620fa40248815045e111c49640578862013c47c80c500b2013c4b9838511f200ec025825f04b208c413d8121135a07842bf85770af61b3c1a2859d06d21dac0fe825b0d36111c02b83c903f2060c25683ef01422a9c2104059809e23e401d87850fc600e412f87c080a3056c00087a2809f013c0ad8080809f1f6c027803b0fe208a43be8431012601743d380b100e21fbc1a4828f0f26177451680590666011c2a484af059212642cf87f7056e0cbc1b7825105cd013e114825f01250136147829310f500ee028804f018601344f380dd04b200040fe8043007600041ab81fd04f610c4158859b0af226b427840dd800207f4021803910d50316000803681870144040c00101b9004615e8010804f0d5401340518452013c02880c30a1e279c0fe8357007208f43bc84310101030e0ad801300e2013c1b28227019e280406280bf0b92018412880ef00a2029c4f380d10652030c1038227046208a436981290e9626b4091857f0aee05cc2dd872b026e26d408440518452024c103804f0fde1fd44f3822704521df400d815b002609ec3f5899f00c20d9412880ef052e0bd43d3404f82ae014409c89e702a208a40fe863303fa08a411e828d04a62c742bd859d028209ec027414182861b3a028c13900a205020abc13902ba04e406e414182ba03763dc833b008614e2028c13900ae04e44f38229012609644b9841f04f607f4319823d0282292c3a5838f061216bc06e80df0afa000c07a853700a21e320a8c2290125030e0fe80c3029f081c0004127829e1f42061c1fd0186000413d8149024e053e3f7880f0f06163c3fd41279266250c3a38127126d052609c81fc8283066413d80810efa01bc3fa413984be0002094c7cb0fae1de43e6812795d628cc409412593ce1c52090c77900721ed2087c00100bb106402e41098f52020c3fe4105844e04bc1fe410394c62902073c72d01ce0d6c45040ff86920d5445040fd93c20076180801c809f0d6c02740fb8792163435040ed942a03c2075c28b0109039e1a8872c810b112425e808481c717442e1882c816f02dc3fe40db843a07d2057c44906d202ba06bca4303dd00ae01f802a81ab00fc41f40cd8926038a060c4250f1102f62128654814712fc05140b58362202a051c449031d023612b818680df109440982570b0d019609585d303a9017604e8227025e074c1fe81ed0906075c2644059812201ba016c8890172221a015c84d0172213a00ec2a505ae0b4c0154011808e0bd404683bf0566059c06a89ba800b0d241314001800200b44a380110186252c002894906920194038805d0fb609f405c894f003a007c57d80e706de061c30f88b101e2166c46b80a70a8a1a22016c06500220014038802d04ee017405c80c30002007400f80e715f610041b7861f010e016407880a701461f8c3c880c10fc1028e0ab80a3016a259446788de816b16f446e8929008e29a42a182e88147033427b40658022171c05e801d0232007c1528a4d0ac2017405c80c300e2036c12d836f140a) (ReplayFast.packedGroup 6 0x212066c15b0026096c50f80cd142d030651881a2816f0d94500405980ce054c05b404b8066004c000825f01ca012c060834706ca043c08b809b05e60f4402c40c181ca030408783b106fe0162060c0e5021e0304224810b00e22bec50080f3014e027407087e5094e0d2c1288061022d030604d8123050603941eb80c104d20f5c5318b37044e2b340a5811301c213642eb84a681830af407283fb07f212b41bc823b09de15dc17982f50b06045c070806113ce02ec12880c11402274410185ea828704ac1be8143004106ae01e8050820f026c08340e5840e066a056c0ad01c9066e00081aa820f0bcc141823106f6041c1d882b307ca0b8c2bb404b8096066a0d6c30104e906ae0118036800b0c2c1438005032902b605480ac8287170437f408d80ae02341708142812302440d941a38e66068a02dc42700b5069e0198120834b145c106851883470f5c0988b1914c628d20d0c02f02ad039636b8162815b02b406a4005800a039203ec00500f90676002866a8133001404c419b800a266a0ccc0050dcd065e0028806832b00144024193800a24620c8c0050e71063e00287bc831b00143d5418b800a20220c3c0050e750616002870e808b00140224183800a24f20bfc005122d05f600288c882f700144a34179800a25820bac00512b505ce002874e82df0014400416b800a263a0b4c00513250596002880282c7001448a4161800a25ea0aec00512e90566002897682af00144bf4151800a242a0a7c00510ed052600288be828700143ae4141800a232a094c0050f2d049e0028726824b00144554121800a22d208fc00512f9045e0028996821f00144c8410b800a2672084c00512b903fe00288fe81fb001448d40fb800a244a078c00511c503be00288a681cf001441b40e3800a23aa070c00511d9037600288d481ab001447440cf800a2392061c00511b503060028988817f00144c240bd800a230a05bc005126902d600287f8813f00144c14093800a254a046c0050ec90216002898a810700144984081800a24ea03fc005124d01be002894080d7001447b4067800a24e2032c005115d017600287ce80b3001449f4057800a1d0a028c0050fd9013e00287de809b00143744049800a209a021c005112501060028846807f0014447403b800a216201ac005111900b6002870c805700144414027800a1e0200ec005112100560028894801f001400087bc8013001400088fe800b00140078015045200fc0008009017201044834015801e001400a800907be00ac0028015001202e400e889b001e009c4308015001202e443f89e7113e20ac179834901360f42013c005002a00241ef802d051a000405c801d113621fc12c871d10c20ba42bd859d03a2228c224802700c9007600a80050012003c1ef81390055003e0078005003a010c1148001001202e43e2401d801e08a4002800901721f9a007c005002a002405c8788800b0074020803513ce003c12c801d000a08a4000842504fa0a4401d83bb0562166c2bc82e9054100ee01a800504b62aec1528229000203f40044035803a001411480010381003e0028229000201fc00e4005803a010401d8425003a00144f3800f009a00fc01a400f800a007400a8865009e0122002c03b000a007401f81fd000209f4007805104b20ba42bd859d030e000400a80090262015c07f844900c9015e174857f0a360dfc00080150012221444b86db03c2042c01c889c80a300543a38857097616f442e400f803a00fc0fe807106ca033c000825905220054013800f05d215ec2ce8051110a07444454051803a09f412c82e90af616740c385770b0615fc28d85bb06fe01c41b280cf0002009c004813107ae0ca42128291002a02e41c78a0d047e0b2458c811f026e0824204834109d602ec071889c801f00543a384bb036e218a002c03b003a005443c88650ae2016401f8057104a01c401f8257071e08cc00a87030e0e109413e80190522002405c83df0136014443d832f0f3e00140cd859b0b4216641e683cb057e0ae4290851b0b0615ac2e28021162e17d429d80f7001e12c4113814b092e138427c84df09b6019c301405180e2095c1488365002a1c24013888103a2166c2a28227010603c43588834804f002422480268077109400e829100760144026848f13ce0964004828b04fa005404280e70562166c2bc8a4901a9013612d804d0001014600e803f0291012601f805680770054432801d007e097c02b4035802a212441f817d1095007602e82590092056c000842d003a09dc148805113ce00d4158859b0af2292401d83f48093007402e8049045200043f087b706c61e42024c0150ef6017400a8259001202e4060801d0f0609dc148877902fa0dfc52487850afe15ec4f3851b0b3a1dfc36d81d10216164c3c5401d80d6010c02482290002002414581fd07ae096c1528275003a2aea035c0490452017413b825900d6166c2bc8a490f9101ae212822900021edc36e800905160f7c37681870ed60d6c3f1885104cd0126024805d002a002405c877b018201ac12c8009051609dc1488015010a1e2c1ad82b10b3615e4524877880d700543bb801504be1dea02ec06b0452017402180e100d700543be405d80021ee201cc4490b45005601c8014806b049405a4015806a005402e8009017210943e2405d8836))) (q (q (ReplayFast.packedGroup 6 0x3606280050076053c007801d001a0dfc00a8035026a0124008815501cd0056002800d004e003c00e803b00360a2c05c8043030a00b409a80af098e005402481bb01ce008c539803f099a0a6c1a98334804700140a7837f0376039c0238283056e08ec2bb857d0d7a14dc55c80530392034c2ed401b800a009c00d800c801f001401d800f000a009c0a7838102560ec4024400f800a009c006800f00370254024400f800a009c095814f0702006c0978613161a148c2bd851f0d7a00d4144800d01420124073800f095600fa00dc3df07090036002803b000a010409c800c801f001452589e7005500360028027044e053c0248005001a003c05b803e801f00140538035001a0dfc01f81670176039a006c005006a026c179800d0082003c1a580150ade0ffc053803b06fe059c04e80e6801f00141e8803a801b001401a82f3069a0cc41bf803a800f001c0ba8005045200d2003c15b000203ec246816e800b001c00d806300a2003c1408007016a00140b2800d0095006e00280070051001600d8007000a04e40b7401b801e039400381970792015c14e818f00360634028875104621d2200dc005000e06ec0b7401784e60f4c1ea83f10e15003e0078007032a005c0118037002e0002006c007001a00ca00bc007000a05bc00b825f031d005e0728007032e008c068801b016a00940c680a9005e062c09883d714c6005c0b280c9036a13341cd838f0c71005e002800702de0d7c1eb8131004a0634054801b016a00340728197053e0a2c26386310252021c0238051002e0974184402f800e0014075816e804b006c002800702de0a2c026819901ca008c2638573014221141af8181058a0ab452c81ac80370014003816f009a0664057818b0036063409480e5000e065c14f80250053279c0b2401b800e01340cc800502de04d415a8573108a112c16282db14b205141c383730499003e003805c800b001c031805f02ca003c0588129053e006c0ca83c9000a01d4185819d00de28ea00dc00700c6017c0b2800f016204a4516819b02620a7c2a285b70052062c17980e5005e063c1a6801a805f08bc01c82eb014612fc24280d6801f001c007818f00be05941a682f3003704a402e8051012e0f42007c00700ba001c0c68063001e04dc09d8007009e001c02f816500c6006c41d8195000a0f24033400f800e0634068805f02ca018c072800f07920f340ca800102b604c402c81b503161334017805106fe04141f986710cc205b432180f50cea01140ed85310cfa158c0e7400f800e034402f806500e2003c02cc3d7000e0dbc026819901ca04c4117844914c601640988449090d01c60318007032a0004002805f02ca006c033c0670b9629b4037c23100a1019e1be81f9095a0412032c0070316018c211800700be05940c58063099a0a7c20385d90b7200a405384a880c70394003819680bf001c028805f0b0a001c072819713ce197405a405f800e015c15e827f0af208d44f384c480af001c094404b86120172019c9e70169005e08d8079026e2882003c01701ca050400b83e7002e05240cd804b0226044400b812701ca056c0098033000e02f412d8057034604c452881a900be05b4123824d148228fa02bc017033600cc05e8071000e012c08981270181012e00b8a1f0292096c05e8033802e0b84032403182f20c2403f4007802e05f400381a680530bcc3b7402586a6062200bc03301ca00940258013004a008c018818702a203fc00b800d06b2279c0b1806b06fe015c07d809b020e0bcc1df817f00c600a4037859280af009400b8187001a0d64035812f13ce058c12d8151050608c414f80e50376023c1f780ad096e0b9452a82f902fe0f1c2a280af0b7e16dc07e8103099a0ce41264017804a008c0c3805706b2096c033813f027a01b400b806f827a04fc036812f13ce044c2e484d9146209c457980c880cf009402b835900ce04440898b2300ee09c426c4067825e0394528817680af00940a88023164a179c12a80570b0a03ec2bc858b00c30de42df404b8062064a012c0670172012c08f804b0106012c000825f00ce056404d83e1053e0184128825b02ba0e3c57f85850b1214842d585450b76146c38d807d02ae108c07b8081026e009441d806e8103102420284eb09c20d0a03ec00104be05642b7812d014e01be51680f080c300040a5815b002602e40308a1f039a294426e816d01460682033c06700de0004025828904be056404d8143010501be025816080cf012c072811e80b304fc0d289a5093a03b202bcb2504aa133a025c0010096097c02b8a1f04a2096c02c825104b6097c1418a490aee089c2c1808115fe027a02bc04b00ae023c12f815b0026001c14180e500ce089c037808100c201f415e837f07a20acc2bb857d0d7a14dc4d7809101c60354312814b039a1374051408180ae0a0c128825b1492129c2bb80cf0b062bfa037c0e502d601bc12d858f013d01be0a5815b0026018452881cd02da137401780a302d1019e0c1822700ce03740ad8013094e094403080810c4e02c41a5816700de0de4175405780e2056c0098227013a03a4042808d00ae285a046c08500e2089c04e80e9019a097c50f825100b102160388227013a03a406680f306ca208412f815b00260a0c0468a17143e094452485770b062bfc04f80bf08c6) (ReplayFast.packedGroup 5 0x8a4006400381a2001400680290032003411480d10006001c0028011001e002c027805d002a04a2005c0d1000a002c15b800d04520a0c01e80c300fe0484084804705f202ac25589d30a8e14d42bd805501f208ea007c003000e0034068800511f20a2c00582a906be164417d830307a627a42f4800f0025000e00c800d045203440018197009e017400d816513ce02d400e805b0009007618583e08037000c0c6830b07c2002c15b8a6f008e04a2001c03d001a08a406180d1000a0034114801b0212279c049807f050e006400582b70062292c12a80030aee0d7435e80d915ed006e0068229050e002c15b8a6f008e048200cc00d01a202e447c8004801f00f40cc4005800a08a4028801d02f50016002814e80170034114800b017223e4012817a8017008c007801b005600b404380a1007a003411480010042147c35e88f900160a0c11880190322064c065812507de01a42df804702c60de417c807314d20bdc390807b079602cc15d82c10ad100861418027004100b6006822900020072015c01b004600341148001003a00341148001001e02940068029825a23e2013c03d0195006e007802300a204a400688f907ae04cc114800100ba005457980a4802b003447c8133029a065c1148001031e01a40dd85b10b7e05940c6841b06f212ac2a5851b148204340a380b5098a1422007c0150036009c007805c804f003402888f9025208a4000818f012e0044422816e8037003400a805111f204a411482bd02de16c41d5801e801f003400a805111f20f5c099811d029a08a40118611001e006c30c8a65021a183a00dc00d0452057c08a860e801f1844006805111f201341148001031e067c00d8619001e057c25f80db0c1d006e0cf81710386295c30b4015804600341148001003a008c0068229000223e400d8007002a009c015401b801a23e4014802304520004422801a8053008c0068229000201d4008802911f20a0c01680070516131c192832105e200f4263800d045200040658125026616c403d801f0a1a0402016c03d0057032c09281330c8900a60068229000200740114027807a008a012c00103560542011c00d0452013c0bd828311f20024099814d0242008c0848025108a16fc06183790956151c2bd82371482094412a896b0125009600688f907ae04cc1148009000e10442d486bd09562bcc0614023801a08a4004804f024202540bd88f907ae04cc08e814d02e6004c0008069018e001c06180a500da0af42fe80df01a61f9200ec03d02a1006e01e83ee802b026c04c40118022063c0478124802300440c6808902510046047808b01dd003e02782130315)) (q (ReplayFast.packedGroup 2 0x44141807b0266086a009c28b002a004c26383228027004400980010006001c15b808700c21c8200ac28b098e0c72008c001002100360068012801309b400b40078012001a009c0010009001e00180068023000c0c740098196063a003c0070011003647c800c801f001c00f400b86fe01aa000c001000f) (q (ReplayFast.packedGroup 1 0x14004812501f6063c003800b07610026006800906d2003c2d840098012000400181868013004c18082f10b620464004800100060fbc0028125000e) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18224 : (runProg 6 (evenMask 217) (s18224,get4 s18224 0) p18224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h66 h68 h85 h94 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18224 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7010 u70 70) u104 104),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u91 Z1585 91),Z2806,Z4962⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7136 u98 98),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u37 Z1911 37),(R u121 Z2978 121),Z5733⟩,⟨⟨(R Z909 u2 2),Z7428,(R Z909 u2 2),(R Z909 u2 2)⟩,(R u101 Z2311 101),Z3281,Z6124⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7761 u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2560,Z3641,(R (R Z6893 u70 70) u104 104)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z7039 u74 74) u82 82),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1640,Z2863,Z5168⟩,⟨⟨(R u94 Z707 94),Z7166,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u101 Z1995 101),(R u57 Z3112 57),Z5824⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z7478,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2378,Z3373,(R Z6185 u74 74)⟩,⟨⟨(R u91 Z1383 91),Z7848,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u52 Z2650 52),Z3694,(R (R Z6916 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u8 Z369 8),Z7070,(R u8 Z369 8),(R u8 Z369 8)⟩,Z1787,Z2879,Z5405⟩,⟨⟨Z758,(R (R Z7251 u74 74) u98 98),Z758,Z758⟩,Z2137,(R u94 Z3200 94),Z5869⟩,⟨⟨(R u85 Z1177 85),(R (R Z7545 u82 82) u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2431,Z3439,(R (R Z6370 u82 82) u104 104)⟩,⟨(R u91 Z1424 91),(R u52 Z2670 52),Z3763,(R Z6941 u70 70)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R Z7093 u82 82),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u37 Z1880 37),(R u121 Z2935 121),Z5498⟩,⟨⟨Z807,Z7342,Z807,Z807⟩,(R u108 Z2260 108),Z3265,(R (R Z6062 u70 70) u98 98)⟩,⟨⟨(R u8 Z1213 8),(R Z7665 u104 104),(R u8 Z1213 8),(R u8 Z1213 8)⟩,Z2464,Z3579,(R Z6569 u104 104)⟩,⟨(R u94 Z1536 94),Z2755,Z3835,(R Z6976 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7015 u70 70) u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z1592 91),Z2831,Z5047⟩,⟨⟨Z672,Z7143,Z672,Z672⟩,(R u37 Z1915 37),(R u57 (R u27 Z3003 27) 57),Z5737⟩,⟨⟨(R u91 Z980 91),Z7433,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z2322 101),Z3294,(R Z6132 u98 98)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7774 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R (R Z2593 u82 82) u98 98) u116 116),Z3649,(R Z6899 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R Z7050 u74 74),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,(R u94 Z1647 94),Z2867,Z5179⟩,⟨⟨Z726,(R Z7190 u74 74),Z726,Z726⟩,(R u101 Z1999 101),(R u121 Z3143 121),Z5847⟩,⟨⟨Z1111,(R Z7506 u82 82),Z1111,Z1111⟩,Z2382,Z3380,Z6245⟩,⟨(R u91 Z1388 91),(R u52 Z2655 52),Z3742,(R Z6923 u70 70)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z7076,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1813 u67 67) u97 97),Z2900,Z5412⟩,⟨⟨Z772,(R (R Z7269 u74 74) u104 104),Z772,Z772⟩,Z2170,Z3205,(R Z5922 u104 104)⟩,⟨⟨Z1183,(R Z7646 u98 98),Z1183,Z1183⟩,Z2437,Z3446,Z6457⟩,⟨Z1447,(R u37 Z2703 37),Z3809,(R (R Z6947 u70 70) u82 82)⟩⟩,⟨⟨⟨(R (R Z591 u4 4) u44 44),(R Z7110 u104 104),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,(R u101 Z1889 101),(R u121 Z2939 121),Z5505⟩,⟨⟨(R Z824 u72 72),(R Z7372 u104 104),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u108 Z2272 108),Z3269,(R (R Z6072 u70 70) u104 104)⟩,⟨⟨Z1223,Z7677,Z1223,Z1223⟩,(R u108 Z2473 108),Z3596,(R Z6606 u104 104)⟩,⟨(R u94 Z1544 94),Z2775,Z3860,(R Z6981 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z7026 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1606,Z2845,Z5093⟩,⟨⟨Z678,(R Z7149 u104 104),Z678,Z678⟩,(R u37 Z1961 37),(R u121 (R u91 Z3040 91) 121),Z5748⟩,⟨⟨(R u68 Z1021 68),Z7459,(R u68 Z1021 68),(R u68 Z1021 68)⟩,Z2345,Z3312,Z6145⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R Z7806 u104 104),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,Z2632,Z3665,(R (R Z6905 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z7054 u82 82),(R u8 Z355 8),(R u8 Z355 8)⟩,(R u37 (R u1 Z1666 1) 37),(R u52 Z2871 52),Z5190⟩,⟨⟨Z739,(R (R Z7228 u74 74) u98 98),Z739,Z739⟩,Z2032,(R Z3180 u30 30),Z5851⟩,⟨⟨(R u85 Z1125 85),(R (R (R Z7523 u82 82) u98 98) u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2403,Z3392,Z6301⟩,⟨(R u27 Z1398 27),(R u52 Z2660 52),Z3747,(R Z6929 u70 70)⟩⟩,⟨⟨⟨(R Z480 u2 2),Z7081,(R Z480 u2 2),(R Z480 u2 2)⟩,Z1818,(R (R Z2910 u104 104) u116 116),Z5458⟩,⟨⟨Z777,Z7295,Z777,Z777⟩,(R u108 Z2198 108),Z3245,(R Z6038 u70 70)⟩,⟨⟨(R u85 Z1188 85),(R Z7651 u98 98),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2444,Z3495,Z6469⟩,⟨(R u94 (R u85 Z1475 85) 94),(R u101 Z2729 101),Z3816,(R (R Z6953 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u108 (R u68 Z609 68) 108),Z7116,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,(R u101 Z1896 101),(R u121 Z2945 121),Z5576⟩,⟨⟨(R Z828 u72 72),Z7391,(R Z828 u72 72),(R Z828 u72 72)⟩,Z2276,Z3273,(R Z6093 u70 70)⟩,⟨⟨Z1240,Z7685,Z1240,Z1240⟩,(R Z2485 u104 104),Z3616,(R Z6622 u104 104)⟩,⟨(R u94 Z1549 94),Z2781,Z3868,(R (R Z6996 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7034 u70 70),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R Z1630 u30 30),Z2858,Z5139⟩,⟨⟨Z686,Z7160,Z686,Z686⟩,(R u37 Z1971 37),(R Z3075 u44 44),Z5752⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7466 u104 104),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2354,Z3316,Z6158⟩,⟨⟨(R u91 Z1378 91),(R Z7811 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2644 u116 116),Z3689,(R (R Z6911 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u8 Z362 8),Z7062,(R u8 Z362 8),(R u8 Z362 8)⟩,(R Z1736 u2 2),Z2875,Z5306⟩,⟨⟨Z753,(R Z7233 u74 74),Z753,Z753⟩,Z2124,Z3195,Z5858⟩,⟨⟨Z1157,(R (R Z7540 u82 82) u104 104),Z1157,Z1157⟩,Z2408,Z3432,(R Z6319 u104 104)⟩,⟨(R u27 Z1404 27),(R u52 Z2665 52),Z3754,(R (R Z6936 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z7087 u82 82) u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u52 Z1830 52),(R u121 Z2930 121),Z5490⟩,⟨⟨(R u8 Z786 8),Z7334,(R u8 Z786 8),(R u8 Z786 8)⟩,Z2222,Z3260,(R (R Z6048 u70 70) u82 82)⟩,⟨⟨Z1199,Z7657,Z1199,Z1199⟩,Z2451,Z3530,(R (R Z6538 u98 98) u104 104)⟩,⟨(R u94 Z1528 94),(R u101 (R u85 Z2742 85) 101),Z3822,(R (R Z6958 u70 70) u82 82)⟩⟩,⟨⟨⟨Z640,(R Z7131 u98 98),Z640,Z640⟩,(R u37 Z1907 37),(R u57 Z2953 57),Z5689⟩,⟨⟨Z901,(R Z7409 u82 82),Z901,Z901⟩,(R u37 Z2291 37),Z3277,Z6110⟩,⟨⟨(R Z1251 u72 72),(R (R Z7743 u98 98) u104 104),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2541,Z3633,(R (R Z6887 u70 70) u82 82)⟩,⟨(R u27 Z1558 27),Z2802,Z4677,(R (R Z7001 u70 70) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7011 u70 70) u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1586 91),Z2827,Z5011⟩,⟨⟨(R Z668 u69 69),(R Z7137 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 Z1912 37),(R u121 Z2979 121),Z5734⟩,⟨⟨Z936,Z7429,Z936,Z936⟩,(R u101 Z2316 101),Z3282,(R Z6129 u98 98)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7770 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2589 u82 82) u116 116),Z3642,(R Z6895 u70 70)⟩⟩,⟨⟨⟨Z300,(R Z7041 u74 74),Z300,Z300⟩,Z1642,(R u52 Z2864 52),Z5174⟩,⟨⟨(R u94 Z713 94),Z7172,(R u94 Z713 94),(R u94 Z713 94)⟩,(R u101 Z1996 101),(R u121 Z3132 121),Z5828⟩,⟨⟨Z1095,Z7482,Z1095,Z1095⟩,Z2379,Z3375,(R (R Z6201 u74 74) u104 104)⟩,⟨(R u91 Z1384 91),(R u52 Z2651 52),Z3696,(R Z6917 u70 70)⟩⟩,⟨⟨⟨(R u8 Z373 8),(R Z7072 u98 98),(R u8 Z373 8),(R u8 Z373 8)⟩,Z1788,Z2887,Z5407⟩,⟨⟨Z759,(R (R Z7257 u74 74) u104 104),Z759,Z759⟩,(R u108 Z2144 108),Z3201,Z5870⟩,⟨⟨(R u85 Z1178 85),(R Z7555 u82 82),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2432,Z3441,(R (R Z6372 u82 82) u104 104)⟩,⟨(R u91 Z1425 91),(R u52 Z2672 52),Z3794,(R Z6943 u70 70)⟩⟩,⟨⟨⟨Z565,(R Z7094 u82 82),Z565,Z565⟩,(R u37 Z1883 37),(R u121 Z2936 121),Z5501⟩,⟨⟨Z813,(R (R Z7354 u98 98) u104 104),Z813,Z813⟩,(R u108 Z2263 108),Z3266,(R (R Z6063 u70 70) u98 98)⟩,⟨⟨(R u8 Z1215 8),(R Z7666 u104 104),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2465,Z3589,(R Z6570 u104 104)⟩,⟨(R u94 Z1537 94),Z2760,Z3837,(R Z6977 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z7022 u70 70),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u91 Z1596 91),Z2837,Z5052⟩,⟨⟨Z673,Z7144,Z673,Z673⟩,(R u101 Z1939 101),(R u57 (R u27 Z3015 27) 57),Z5739⟩,⟨⟨Z989,(R (R Z7445 u98 98) u104 104),Z989,Z989⟩,Z2329,Z3301,(R Z6137 u104 104)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7775 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2594,Z3651,(R Z6900 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R Z7051 u74 74),(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,(R u94 Z1648 94),Z2868,Z5187⟩,⟨⟨Z728,(R (R Z7194 u74 74) u104 104),Z728,Z728⟩,(R u101 Z2000 101),(R u121 Z3144 121),Z5848⟩,⟨⟨Z1114,(R Z7507 u82 82),Z1114,Z1114⟩,Z2385,Z3382,(R Z6261 u104 104)⟩,⟨(R u91 Z1393 91),(R u52 Z2656 52),Z3743,(R (R Z6924 u70 70) u104 104)⟩⟩,⟨⟨⟨Z471,Z7077,Z471,Z471⟩,(R (R Z1814 u67 67) u97 97),(R (R Z2906 u104 104) u116 116),Z5414⟩,⟨⟨Z773,(R (R Z7270 u74 74) u104 104),Z773,Z773⟩,Z2181,Z3211,(R Z6030 u70 70)⟩,⟨⟨Z1184,(R Z7647 u98 98),Z1184,Z1184⟩,Z2438,Z3447,(R Z6461 u104 104)⟩,⟨(R (R Z1468 u21 21) u30 30),(R u37 Z2712 37),Z3810,(R (R (R Z6949 u70 70) u82 82) u98 98)⟩⟩,⟨⟨⟨(R u68 Z596 68),Z7112,(R u68 Z596 68),(R u68 Z596 68)⟩,(R u101 Z1891 101),(R u121 Z2940 121),Z5507⟩,⟨⟨(R Z825 u72 72),(R Z7374 u104 104),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u108 Z2273 108),Z3270,(R Z6078 u70 70)⟩,⟨⟨Z1228,Z7679,Z1228,Z1228⟩,(R u108 Z2474 108),Z3613,(R Z6609 u104 104)⟩,⟨(R u94 Z1546 94),Z2776,Z3861,(R (R Z6992 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R Z7028 u70 70),(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,Z1626,Z2853,Z5096⟩,⟨⟨Z680,(R Z7150 u104 104),Z680,Z680⟩,(R u37 Z1962 37),(R u121 (R u91 Z3041 91) 121),Z5749⟩,⟨⟨(R u68 Z1032 68),(R Z7462 u104 104),(R u68 Z1032 68),(R u68 Z1032 68)⟩,Z2350,Z3313,Z6146⟩,⟨⟨(R u27 Z1363 27),(R Z7807 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2639,Z3666,(R (R (R Z6907 u70 70) u74 74) u98 98)⟩⟩,⟨⟨⟨(R u8 Z356 8),Z7056,(R u8 Z356 8),(R u8 Z356 8)⟩,(R u37 (R u1 Z1672 1) 37),(R u52 Z2872 52),Z5192⟩,⟨⟨Z740,(R Z7229 u74 74),Z740,Z740⟩,Z2086,Z3186,Z5853⟩,⟨⟨(R u94 (R u85 Z1130 85) 94),(R (R Z7525 u82 82) u98 98),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,Z2404,Z3393,Z6302⟩,⟨(R u27 Z1400 27),(R u52 Z2661 52),Z3749,(R Z6930 u70 70)⟩⟩,⟨⟨⟨(R Z481 u2 2),(R Z7083 u82 82),(R Z481 u2 2),(R Z481 u2 2)⟩,Z1819,(R (R Z2911 u104 104) u116 116),Z5467⟩,⟨⟨(R u8 Z782 8),(R Z7299 u104 104),(R u8 Z782 8),(R u8 Z782 8)⟩,(R u108 Z2201 108),Z3246,(R Z6040 u70 70)⟩,⟨⟨(R u85 Z1189 85),(R Z7652 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2445,Z3496,Z6473⟩,⟨(R u94 (R u85 Z1481 85) 94),(R u101 Z2732 101),Z3817,(R (R Z6954 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u108 (R u68 Z611 68) 108),Z7117,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,(R u101 Z1901 101),(R u57 Z2947 57),Z5639⟩,⟨⟨(R Z829 u72 72),Z7397,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u37 Z2278 37),Z3274,(R Z6094 u70 70)⟩,⟨⟨(R Z1248 u72 72),Z7687,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u121 Z2516 121),Z3618,(R (R Z6884 u70 70) u74 74)⟩,⟨(R u94 Z1550 94),Z2790,Z3875,(R (R Z6998 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7035 u70 70),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1631,Z2859,Z5144⟩,⟨⟨Z689,Z7161,Z689,Z689⟩,(R u37 Z1972 37),(R u108 Z3090 108),Z5775⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z7467 u104 104),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,Z2362,Z3326,Z6161⟩,⟨⟨(R u91 Z1379 91),(R Z7815 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2645 u116 116),Z3690,(R (R Z6912 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u8 Z363 8),Z7065,(R u8 Z363 8),(R u8 Z363 8)⟩,(R Z1737 u2 2),(R u52 Z2876 52),Z5309⟩,⟨⟨Z754,(R Z7236 u74 74),Z754,Z754⟩,Z2126,(R u94 Z3197 94),Z5859⟩,⟨⟨Z1158,(R (R Z7541 u82 82) u104 104),Z1158,Z1158⟩,Z2427,Z3433,(R Z6320 u104 104)⟩,⟨(R u91 Z1421 91),(R u52 Z2667 52),Z3756,(R Z6937 u70 70)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R Z7089 u82 82),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u108 (R u68 Z1853 68) 108),(R u121 Z2931 121),Z5491⟩,⟨⟨(R u8 Z788 8),(R Z7335 u104 104),(R u8 Z788 8),(R u8 Z788 8)⟩,(R u108 Z2250 108),Z3262,(R Z6054 u70 70)⟩,⟨⟨Z1201,(R Z7661 u104 104),Z1201,Z1201⟩,Z2455,Z3550,(R (R Z6539 u98 98) u104 104)⟩,⟨(R u94 Z1533 94),(R u101 (R u85 Z2745 85) 101),Z3823,(R (R Z6972 u70 70) u98 98)⟩⟩,⟨⟨⟨Z643,(R Z7132 u98 98),Z643,Z643⟩,(R u37 Z1908 37),(R u121 Z2973 121),Z5694⟩,⟨⟨(R Z904 u2 2),(R Z7424 u98 98),(R Z904 u2 2),(R Z904 u2 2)⟩,(R u101 Z2304 101),Z3278,(R Z6113 u82 82)⟩,⟨⟨(R Z1252 u72 72),(R (R Z7745 u98 98) u104 104),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u52 Z2553 52),Z3635,(R Z6889 u70 70)⟩,⟨(R u27 Z1559 27),Z2803,Z4679,(R Z7003 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7013 u70 70) u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1590 91),Z2829,Z5038⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z7139,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u37 Z1913 37),(R u121 Z2981 121),Z5735⟩,⟨⟨(R u91 Z967 91),Z7431,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z2317 101),Z3283,(R Z6130 u98 98)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z7771 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R (R (R Z2590 u82 82) u98 98) u116 116),Z3644,(R Z6896 u70 70)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z7043 u74 74) u98 98),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u94 Z1644 94),(R u52 Z2865 52),Z5175⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z7178 u74 74) u98 98),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R u101 Z1997 101),(R u121 Z3136 121),Z5839⟩,⟨⟨Z1107,(R (R Z7502 u82 82) u98 98),Z1107,Z1107⟩,Z2380,Z3376,(R (R Z6202 u74 74) u104 104)⟩,⟨(R u91 Z1385 91),(R u52 Z2652 52),Z3706,(R Z6920 u70 70)⟩⟩,⟨⟨⟨(R u8 (R Z379 u4 4) 8),Z7073,(R u8 (R Z379 u4 4) 8),(R u8 (R Z379 u4 4) 8)⟩,Z1799,Z2889,Z5408⟩,⟨⟨Z760,(R (R Z7266 u74 74) u104 104),Z760,Z760⟩,(R u108 Z2155 108),(R u94 Z3203 94),Z5871⟩,⟨⟨Z1181,(R Z7643 u98 98),Z1181,Z1181⟩,Z2433,Z3443,(R Z6396 u82 82)⟩,⟨(R u91 Z1427 91),(R u52 Z2673 52),Z3795,(R Z6944 u70 70)⟩⟩,⟨⟨⟨(R (R Z587 u4 4) u44 44),(R Z7108 u98 98),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,(R u37 Z1885 37),(R u121 Z2937 121),Z5503⟩,⟨⟨Z816,(R Z7362 u104 104),Z816,Z816⟩,(R u108 Z2265 108),Z3267,(R (R Z6064 u70 70) u98 98)⟩,⟨⟨(R u8 Z1217 8),Z7673,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u108 Z2468 108),Z3591,(R Z6572 u104 104)⟩,⟨(R u94 Z1539 94),Z2762,Z3841,(R Z6979 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z7024 u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1597 91),Z2839,Z5053⟩,⟨⟨Z675,(R Z7146 u104 104),Z675,Z675⟩,(R u37 Z1959 37),(R u121 (R u91 Z3029 91) 121),Z5743⟩,⟨⟨(R u52 Z1002 52),(R Z7450 u98 98),(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2332,Z3310,(R Z6138 u104 104)⟩,⟨⟨Z1321,(R Z7803 u104 104),Z1321,Z1321⟩,(R u52 Z2597 52),Z3661,(R (R Z6902 u70 70) u74 74)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R Z7052 u74 74),(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,Z1651,Z2869,Z5188⟩,⟨⟨Z733,(R (R Z7203 u74 74) u82 82),Z733,Z733⟩,(R Z2009 u104 104),Z3158,Z5849⟩,⟨⟨(R (R Z1119 u21 21) u30 30),(R Z7509 u82 82),(R (R Z1119 u21 21) u30 30),(R (R Z1119 u21 21) u30 30)⟩,Z2388,Z3384,(R Z6262 u104 104)⟩,⟨Z1394,(R u52 Z2657 52),Z3745,(R Z6926 u70 70)⟩⟩,⟨⟨⟨Z472,Z7079,Z472,Z472⟩,(R (R Z1815 u67 67) u97 97),(R (R Z2908 u104 104) u116 116),Z5425⟩,⟨⟨Z774,(R (R Z7271 u74 74) u104 104),Z774,Z774⟩,Z2188,Z3219,(R Z6032 u70 70)⟩,⟨⟨(R u85 Z1186 85),(R Z7649 u98 98),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2439,Z3449,(R Z6462 u104 104)⟩,⟨(R (R Z1469 u21 21) u30 30),(R u37 Z2714 37),Z3811,(R (R Z6950 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u108 (R u68 Z600 68) 108),Z7113,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,(R u101 Z1892 101),(R u121 Z2941 121),Z5568⟩,⟨⟨Z826,(R Z7375 u104 104),Z826,Z826⟩,(R u108 Z2274 108),Z3271,(R Z6090 u70 70)⟩,⟨⟨Z1234,Z7680,Z1234,Z1234⟩,Z2477,Z3614,(R Z6618 u104 104)⟩,⟨(R u94 Z1547 94),Z2777,Z3864,(R (R (R Z6993 u70 70) u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R Z7029 u70 70),(R u68 Z187 68),(R u68 Z187 68)⟩,(R Z1627 u30 30),Z2855,Z5098⟩,⟨⟨Z682,(R Z7151 u104 104),Z682,Z682⟩,(R u37 Z1969 37),Z3052,Z5750⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z7463 u104 104),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,Z2351,Z3314,Z6148⟩,⟨⟨(R u27 Z1365 27),(R Z7809 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2641 u116 116),Z3668,(R (R Z6908 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u8 Z357 8),(R Z7058 u98 98),(R u8 Z357 8),(R u8 Z357 8)⟩,(R Z1734 u2 2),Z2873,Z5294⟩,⟨⟨Z751,(R (R Z7230 u74 74) u104 104),Z751,Z751⟩,(R (R Z2112 u73 73) u97 97),(R u94 Z3188 94),Z5854⟩,⟨⟨(R u94 Z1136 94),(R (R Z7531 u82 82) u104 104),(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z2406,Z3415,(R Z6317 u104 104)⟩,⟨(R u27 Z1401 27),(R u52 Z2662 52),Z3750,(R (R Z6932 u70 70) u82 82)⟩⟩,⟨⟨⟨(R Z484 u2 2),(R (R Z7085 u82 82) u98 98),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u52 Z1821 52),(R u57 Z2917 57),Z5488⟩,⟨⟨Z784,(R (R Z7312 u82 82) u104 104),Z784,Z784⟩,(R u108 Z2203 108),Z3258,(R Z6042 u70 70)⟩,⟨⟨(R u85 Z1190 85),Z7654,(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2449,Z3512,Z6482⟩,⟨(R u94 (R u85 Z1482 85) 94),(R u101 Z2734 101),Z3818,(R (R Z6956 u70 70) u82 82)⟩⟩,⟨⟨⟨Z618,(R Z7128 u98 98),Z618,Z618⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2948 57),Z5642⟩,⟨⟨Z894,(R Z7399 u82 82),Z894,Z894⟩,(R u37 Z2285 37),Z3275,(R Z6096 u70 70)⟩,⟨⟨Z1249,(R (R Z7733 u98 98) u104 104),Z1249,Z1249⟩,(R u121 Z2519 121),Z3620,(R Z6885 u70 70)⟩,⟨(R u94 Z1552 94),Z2800,Z3876,(R (R Z6999 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7036 u70 70),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R Z1632 u30 30),(R u52 Z2860 52),Z5151⟩,⟨⟨(R u94 Z700 94),Z7162,(R u94 Z700 94),(R u94 Z700 94)⟩,(R u37 Z1973 37),(R u108 Z3097 108),Z5803⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z7474,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2376,Z3327,Z6164⟩,⟨⟨(R u91 Z1380 91),(R Z7817 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u52 Z2648 52),Z3691,(R (R Z6914 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u8 Z367 8),Z7067,(R u8 Z367 8),(R u8 Z367 8)⟩,Z1765,(R u52 Z2877 52),Z5403⟩,⟨⟨Z755,(R Z7237 u74 74),Z755,Z755⟩,Z2135,Z3198,Z5863⟩,⟨⟨(R u85 Z1175 85),(R (R Z7543 u82 82) u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2429,Z3434,(R Z6368 u82 82)⟩,⟨(R u91 Z1422 91),(R u52 Z2668 52),Z3757,(R (R Z6938 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R Z7090 u82 82),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u37 Z1875 37),(R u121 Z2932 121),Z5493⟩,⟨⟨(R u8 Z792 8),Z7337,(R u8 Z792 8),(R u8 Z792 8)⟩,(R u108 Z2252 108),Z3263,(R Z6056 u70 70)⟩,⟨⟨(R u8 Z1209 8),(R Z7662 u104 104),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R Z2461 u44 44),Z3564,(R (R Z6540 u98 98) u104 104)⟩,⟨(R u94 Z1534 94),(R u101 (R u85 Z2746 85) 101),Z3824,(R Z6973 u70 70)⟩⟩,⟨⟨⟨Z644,(R Z7134 u98 98),Z644,Z644⟩,(R u37 Z1909 37),(R u121 Z2974 121),Z5697⟩,⟨⟨(R Z906 u2 2),Z7425,(R Z906 u2 2),(R Z906 u2 2)⟩,(R u101 Z2307 101),Z3279,Z6121⟩,⟨⟨(R Z1253 u72 72),(R (R Z7746 u98 98) u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u52 Z2554 52),Z3637,(R (R Z6891 u70 70) u98 98)⟩,⟨(R u27 Z1560 27),Z2804,Z4912,(R Z7004 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7014 u70 70) u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1591 91),Z2830,Z5043⟩,⟨⟨Z671,Z7142,Z671,Z671⟩,(R u37 Z1914 37),(R u121 Z2982 121),Z5736⟩,⟨⟨(R u91 Z971 91),Z7432,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z2320 101),Z3284,(R Z6131 u98 98)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z7773 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R (R Z2591 u82 82) u98 98) u116 116),Z3645,(R Z6898 u70 70)⟩⟩,⟨⟨⟨Z326,(R (R Z7045 u74 74) u104 104),Z326,Z326⟩,(R u94 Z1646 94),(R u52 Z2866 52),Z5176⟩,⟨⟨Z724,(R (R Z7180 u74 74) u104 104),Z724,Z724⟩,(R u101 Z1998 101),(R u121 Z3142 121),Z5843⟩,⟨⟨Z1108,(R (R Z7504 u82 82) u104 104),Z1108,Z1108⟩,Z2381,Z3378,(R (R Z6204 u74 74) u104 104)⟩,⟨(R u91 Z1387 91),(R u52 Z2654 52),Z3716,(R (R Z6922 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z7074 u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1812 u97 97),Z2894,Z5409⟩,⟨⟨Z765,(R (R Z7267 u74 74) u104 104),Z765,Z765⟩,(R (R Z2168 u74 74) u98 98),(R u94 Z3204 94),Z5872⟩,⟨⟨Z1182,(R (R Z7644 u98 98) u104 104),Z1182,Z1182⟩,Z2435,Z3445,(R Z6454 u98 98)⟩,⟨(R u91 Z1429 91),Z2700,Z3799,(R Z6945 u70 70)⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u44 44),Z7109,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,(R u37 Z1888 37),(R u121 Z2938 121),Z5504⟩,⟨⟨Z819,(R Z7371 u104 104),Z819,Z819⟩,(R u108 Z2271 108),Z3268,(R (R Z6070 u70 70) u104 104)⟩,⟨⟨(R u8 Z1218 8),Z7676,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2471,Z3593,(R Z6605 u104 104)⟩,⟨(R u94 Z1541 94),Z2774,Z3854,(R Z6980 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z7025 u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1598 91),Z2841,Z5079⟩,⟨⟨Z676,(R Z7147 u104 104),Z676,Z676⟩,(R u37 Z1960 37),(R u121 (R u91 Z3038 91) 121),Z5747⟩,⟨⟨(R Z1010 u4 4),(R Z7453 u104 104),(R Z1010 u4 4),(R Z1010 u4 4)⟩,Z2341,Z3311,(R Z6140 u104 104)⟩,⟨⟨(R Z1330 u30 30),(R Z7805 u104 104),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u52 Z2600 52),Z3663,(R (R (R Z6903 u70 70) u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z7053,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1652,(R u52 Z2870 52),Z5189⟩,⟨⟨Z737,(R (R (R Z7207 u74 74) u82 82) u104 104),Z737,Z737⟩,(R u8 Z2029 8),Z3172,Z5850⟩,⟨⟨(R u94 (R u85 Z1123 85) 94),(R Z7510 u82 82),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,Z2401,Z3390,(R Z6264 u104 104)⟩,⟨(R u27 Z1397 27),(R u52 Z2658 52),Z3746,(R Z6927 u70 70)⟩⟩,⟨⟨⟨Z475,Z7080,Z475,Z475⟩,(R (R Z1817 u67 67) u97 97),(R Z2909 u104 104),Z5439⟩,⟨⟨Z776,(R Z7292 u74 74),Z776,Z776⟩,(R Z2193 u44 44),Z3231,(R (R Z6034 u70 70) u74 74)⟩,⟨⟨(R u85 Z1187 85),(R Z7650 u98 98),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2443,Z3489,(R Z6464 u104 104)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z2722 u21 21),Z3813,(R (R (R Z6951 u70 70) u82 82) u104 104)⟩⟩,⟨⟨⟨(R u68 Z608 68),Z7115,(R u68 Z608 68),(R u68 Z608 68)⟩,(R u101 Z1895 101),(R u121 Z2943 121),Z5573⟩,⟨⟨(R Z827 u72 72),(R Z7376 u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u108 Z2275 108),Z3272,(R Z6092 u70 70)⟩,⟨⟨Z1236,Z7681,Z1236,Z1236⟩,(R u108 Z2480 108),Z3615,(R Z6621 u104 104)⟩,⟨(R u94 Z1548 94),Z2779,Z3866,(R (R Z6995 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),(R Z7030 u70 70),(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,(R Z1629 u30 30),Z2856,Z5118⟩,⟨⟨Z684,Z7158,Z684,Z684⟩,(R u37 Z1970 37),(R u52 Z3070 52),Z5751⟩,⟨⟨(R u85 Z1070 85),(R Z7465 u104 104),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2353,Z3315,Z6149⟩,⟨⟨(R u27 Z1377 27),(R Z7810 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2642 u116 116),Z3670,(R (R (R Z6909 u70 70) u74 74) u104 104)⟩⟩,⟨⟨⟨(R u8 Z361 8),(R Z7060 u104 104),(R u8 Z361 8),(R u8 Z361 8)⟩,(R Z1735 u2 2),Z2874,Z5299⟩,⟨⟨Z752,(R Z7232 u74 74),Z752,Z752⟩,Z2117,(R u94 Z3194 94),Z5857⟩,⟨⟨Z1148,(R Z7533 u82 82),Z1148,Z1148⟩,Z2407,Z3417,(R Z6318 u104 104)⟩,⟨(R u27 Z1402 27),(R u52 Z2663 52),Z3752,(R Z6934 u70 70)⟩⟩,⟨⟨⟨Z512,(R Z7086 u82 82),Z512,Z512⟩,(R u52 Z1824 52),(R u57 Z2929 57),Z5489⟩,⟨⟨(R u8 Z785 8),(R Z7333 u98 98),(R u8 Z785 8),(R u8 Z785 8)⟩,(R u108 Z2205 108),Z3259,(R (R Z6046 u70 70) u82 82)⟩,⟨⟨Z1193,Z7655,Z1193,Z1193⟩,Z2450,Z3528,(R (R Z6537 u98 98) u104 104)⟩,⟨(R u85 Z1493 85),(R u101 (R u85 Z2736 85) 101),Z3820,(R (R Z6957 u70 70) u82 82)⟩⟩,⟨⟨⟨Z639,(R (R Z7129 u98 98) u104 104),Z639,Z639⟩,(R u37 Z1906 37),(R u57 Z2950 57),Z5648⟩,⟨⟨Z896,(R (R Z7403 u82 82) u104 104),Z896,Z896⟩,(R u37 Z2290 37),Z3276,Z6109⟩,⟨⟨(R Z1250 u72 72),(R (R Z7742 u98 98) u104 104),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u121 Z2525 121),Z3632,(R Z6886 u70 70)⟩,⟨(R u27 Z1554 27),Z2801,Z3881,(R (R Z7000 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z261 8),(R Z7038 u74 74),(R u8 Z261 8),(R u8 Z261 8)⟩,(R u94 Z1635 94),Z2862,Z5159⟩,⟨⟨Z701,Z7165,Z701,Z701⟩,(R u37 Z1974 37),(R Z3100 u116 116),Z5807⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z7477,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,Z2377,Z3372,Z6165⟩,⟨⟨(R u91 Z1381 91),Z7836,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u52 Z2649 52),Z3692,(R (R Z6915 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u8 Z368 8),(R Z7068 u82 82),(R u8 Z368 8),(R u8 Z368 8)⟩,Z1786,(R u52 Z2878 52),Z5404⟩,⟨⟨Z757,(R (R (R Z7249 u74 74) u98 98) u104 104),Z757,Z757⟩,Z2136,(R u94 Z3199 94),Z5864⟩,⟨⟨(R u85 Z1176 85),(R (R Z7544 u82 82) u104 104),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2430,Z3436,(R (R Z6369 u82 82) u104 104)⟩,⟨(R u91 Z1423 91),(R u52 Z2669 52),Z3762,(R Z6940 u70 70)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R Z7092 u82 82),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u37 Z1876 37),(R u121 Z2934 121),Z5495⟩,⟨⟨(R u8 Z795 8),Z7338,(R u8 Z795 8),(R u8 Z795 8)⟩,(R u108 Z2254 108),Z3264,(R (R Z6061 u70 70) u98 98)⟩,⟨⟨Z1212,(R Z7664 u104 104),Z1212,Z1212⟩,(R u108 Z2462 108),Z3572,(R Z6562 u98 98)⟩,⟨(R u94 Z1535 94),Z2753,Z3830,(R (R Z6974 u70 70) u104 104)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R Z7135 u98 98),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u37 Z1910 37),(R u121 Z2976 121),Z5698⟩,⟨⟨(R Z907 u2 2),(R Z7426 u104 104),(R Z907 u2 2),(R Z907 u2 2)⟩,(R u101 Z2310 101),Z3280,Z6122⟩,⟨⟨Z1254,(R (R Z7747 u98 98) u104 104),Z1254,Z1254⟩,(R u52 Z2557 52),Z3639,(R Z6892 u70 70)⟩,⟨(R u27 Z1565 27),Z2805,Z4960,(R Z7008 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18224 ok18224)
