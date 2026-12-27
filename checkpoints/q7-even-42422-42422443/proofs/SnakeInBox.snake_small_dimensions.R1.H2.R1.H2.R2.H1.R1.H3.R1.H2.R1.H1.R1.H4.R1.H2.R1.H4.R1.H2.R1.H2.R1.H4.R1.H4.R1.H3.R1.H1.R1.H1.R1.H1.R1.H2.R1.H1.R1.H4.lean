import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 6862963506918730334248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 96766553096206) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 120959567364166) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 13490266249) (lf 864776899690758172) (lf 13490266249) (lf 13490266249)) (node (lf 8560118009301034123400) (lf 9298167925027583557696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925339) (lf 8707745989688981749780) (lf 1925339) (lf 1925339)) (lf 61030076833839)) (node (node (lf 117110136348821) (lf 1135002772938129454) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363716799950966136852) (lf 96766150443016) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1098999269653364932) (lf 114360215797796) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846250171)) (node (node (lf 121508719730843) (lf 1144052856904466556) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311925) (lf 127552744914956) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664186958) (lf 129757271130206) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3326221))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 8412616109902717845544) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 108861181181966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032805) (lf 122060555403356) (lf 8121032805) (lf 8121032805))) (node (node (lf 95118293049477) (lf 1144021518205829148) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 5460866824533992112136) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465167) (lf 8560289130689348747284) (lf 5436465167) (lf 5436465167)) (lf 893009)) (node (node (lf 14429708439) (lf 900827140743299136) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 7674737322161552801800) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 8191246171619522560036) (lf 1794139) (lf 1794139)) (lf 1139548161054572732)) (node (node (lf 52228882882575) (lf 6641602571436743295004) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021037) (lf 8560172032700990390284) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 8560226095687728234544) (lf 1843297) (lf 1843297)) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 11342766243) (lf 9297996777246626889772) (lf 11342766243) (lf 11342766243)) (node (lf 57729259986953) (lf 7231817312605183361044) (lf 57729259986953) (lf 57729259986953)) (lf 1049465172316979368)) (node (node (lf 1450125) (lf 837761898996252712) (lf 1450125) (lf 1450125)) (node (lf 131404458762415) (lf 7305577260705321746440) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125265038) (lf 7231916395095520575514) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8121131109)) (node (node (lf 1269787) (lf 1117002671837872200) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 8560289124092278980616) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 130853695766576) (lf 1810525) (lf 1810525)) (lf 1040505)) (node (node (lf 12953313437) (lf 9150395794262824747036) (lf 12953313437) (lf 12953313437)) (node (lf 4362592315) (lf 5682263785514463297550) (lf 4362592315) (lf 4362592315)) (node (lf 15772442787) (lf 108864268189756) (lf 15772442787) (lf 15772442787)) (lf 3440943))) (node (node (node (lf 13355786375) (lf 1008889888743620632) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 9150593962542034059310) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044949476249747592) (lf 7674638249566820237332) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104127639781)) (node (node (lf 945840594210685075) (lf 1008900883859898412) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3288703017) (lf 90169080578056) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 8707745992987516633114) (lf 14430134419) (lf 14430134419)) (lf 2039929)) (node (node (lf 51129237069845) (lf 1135030260728823904) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004373065261210) (lf 6493947545257412608012) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139103322218709) (lf 122059079008326) (lf 139103322218709) (lf 139103322218709)) (lf 3162371)) (node (node (lf 1335331) (lf 9150485866255372320796) (lf 1335331) (lf 1335331)) (node (lf 9371810785588751483038) (lf 90169483231246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134706081112293) (lf 8191291225207982391364) (lf 134706081112293) (lf 134706081112293)) (lf 3440961)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 6862999535715749363752) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926681115941660810297348) (lf 7231970431693979353102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 130855172161606) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 122891) (lf 954848892238331932) (lf 122891) (lf 122891)) (node (lf 26941055082509) (lf 9372081002112122585152) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432133) (lf 8117504222524730900500) (lf 14027432133) (lf 14027432133)) (lf 1144045712696787118)) (node (node (lf 7822230218758660702340) (lf 954870335466537012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 7231970428395444469768) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 129753378816036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389501021)) (node (node (lf 12684861581) (lf 7379508360984463310872) (lf 12684861581) (lf 12684861581)) (node (lf 33538661785629) (lf 8191147079233580695564) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025162911) (lf 7305793455477668479024) (lf 123710025162911) (lf 123710025162911)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855906) (lf 9371846801737359360040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 8560226076996030562318) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032777) (lf 127558247841886) (lf 8121032777) (lf 8121032777))) (node (node (lf 9961448981879698046982) (lf 864777999202385950) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 846773498580074636) (lf 76974940848136) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989263) (lf 6493992588950267789338) (lf 6375989263) (lf 6375989263)) (lf 860209)) (node (node (lf 31337759285257) (lf 1026926277485690944) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 8781541966586139164680) (lf 1515577) (lf 1515577)) (node (lf 6241869851) (lf 122056797306916) (lf 6241869851) (lf 6241869851)) (lf 2089087)) (node (node (lf 10671579279) (lf 7822194192156302082076) (lf 10671579279) (lf 10671579279)) (node (lf 106115557073053) (lf 114358605185036) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510321745) (lf 129754184122416) (lf 6510321745) (lf 6510321745)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 9371810775139363586092) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874249) (lf 8559982885914686996500) (lf 57729796874249) (lf 57729796874249)) (lf 7449960547)) (node (node (lf 1712305) (lf 1026927928699289640) (lf 1712305) (lf 1712305)) (node (lf 855780697969049742) (lf 8559955857719852957704) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448521) (lf 8560081968405024210970) (lf 14027448521) (lf 14027448521)) (lf 7852564533)) (node (node (lf 85232590831888008332066826) (lf 1026937272601968724) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622825) (lf 78074720927756) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 120958896275516) (lf 68725987057693) (lf 68725987057693)) (lf 1040449)) (node (node (lf 1843359) (lf 7822257242551085383708) (lf 1843359) (lf 1843359)) (node (lf 4228341791) (lf 81373390077966) (lf 4228341791) (lf 4228341791)) (node (lf 55531981545509) (lf 127555966140476) (lf 55531981545509) (lf 55531981545509)) (lf 3473717))) (node (node (node (lf 13355901063) (lf 1134990678310223896) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824421) (lf 8265006135112823734324) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063621130) (lf 8707655917696434176020) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 139104127393965)) (node (node (lf 46731190509587) (lf 1116987274916986924) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702701) (lf 103363220307976) (lf 11879702701) (lf 11879702701)) (node (lf 51132995625029) (lf 8560226083593100328986) (lf 51132995625029) (lf 51132995625029)) (lf 136905574121656)) (node (node (lf 33537050976269) (lf 1117018061242564708) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 84671790792716) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 122059750096976) (lf 139103053717661) (lf 139103053717661)) (lf 3326211)) (node (node (lf 15235063971) (lf 8265105201110486532124) (lf 15235063971) (lf 15235063971)) (node (lf 12953575613) (lf 103363622961166) (lf 12953575613) (lf 12953575613)) (node (lf 134705812644005) (lf 127556503011396) (lf 134705812644005) (lf 134705812644005)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 7084387486198430908456) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 8560136005003482988558) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071984270166769830) (lf 120960238452816) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1269899) (lf 1008913529384468508) (lf 1269899) (lf 1269899)) (node (lf 59926672416781) (lf 9298167929425630068808) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480325) (lf 8781587009179482718228) (lf 15906480325) (lf 15906480325)) (lf 7449976913)) (node (node (lf 1677910023) (lf 1144021519816441908) (lf 1677910023) (lf 1677910023)) (node (lf 1098981675520925860) (lf 8707709954294892953608) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631495) (lf 8117360116132747804708) (lf 122609976631495) (lf 122609976631495)) (lf 139105067180221)) (node (node (lf 121506572181645) (lf 6346436651858344083484) (lf 121506572181645) (lf 121506572181645)) (node (lf 95509714816837451367415836) (lf 103363488743436) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699612319) (lf 8560172052492199690288) (lf 140202699612319) (lf 140202699612319)) (lf 3391763))) (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855876) (lf 9150611973642008690728) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466154191170060422) (lf 8560280120191559106574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 130857453863016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745353871) (lf 1134993976845107230) (lf 11745353871) (lf 11745353871)) (node (lf 1062952877763625100) (lf 7231763262812585050120) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040730831) (lf 103364428267546) (lf 16040730831) (lf 16040730831)) (lf 1666398940121808978)) (node (node (lf 1261038683667218440) (lf 1135012668542779456) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362543145) (lf 8560226073697495678984) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 103365904662576) (lf 16846135515) (lf 16846135515)) (lf 140203773386943)) (node (node (lf 14966579351) (lf 7084333436405832597532) (lf 14966579351) (lf 14966579351)) (node (lf 139100905971885) (lf 120955675049996) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305041) (lf 8707854091473201627184) (lf 15101305041) (lf 15101305041)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 702645114081869848) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 9150593961442522431532) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 7674584206371291693076) (lf 128107132035271) (lf 128107132035271)) (lf 16846266603)) (node (node (lf 5570256915) (lf 783720902490964012) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 7231817306008113594376) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 103364428267546) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16712114389)) (node (node (lf 6862900449933387776138) (lf 1144030866671910996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 67624059232283) (lf 6936642381429482881036) (lf 67624059232283) (lf 67624059232283)) (node (lf 12839492374438441861148) (lf 108864805060676) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8389599297)) (node (node (lf 15100780697) (lf 7379562406379015110684) (lf 15100780697) (lf 15100780697)) (node (lf 12953575583) (lf 84671925010446) (lf 12953575583) (lf 12953575583)) (node (lf 64328208785445) (lf 8707863105269526151228) (lf 64328208785445) (lf 64328208785445)) (lf 3424567))) (node (node (node (lf 40134926082057) (lf 756690508633669660) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 9298167918430513791028) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925325) (lf 8117414150532183326740) (lf 1925325) (lf 1925325)) (lf 1135037413930401964)) (node (node (lf 46732801187861) (lf 878300895061114926) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 120955406614536) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308438262509879316) (lf 129752707727386) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389615675)) (node (node (lf 10478164998020038606868) (lf 1144039659006836836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33539064504365) (lf 90169349013516) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811278492) (lf 1802332) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3211529)) (node (node (lf 24741763391523) (lf 9371954881531346681884) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953526449) (lf 1163278) (lf 12953526449) (lf 12953526449)) (node (lf 130307497435301) (lf 8560280149878373056580) (lf 130307497435301) (lf 130307497435301)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 8265006128515753967656) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 107761669537806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 8191345275000580702288) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1206988891270258698) (lf 1116978478823964700) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915728511141) (lf 9298276029010826690656) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480269) (lf 129752305074196) (lf 15906480269) (lf 15906480269)) (lf 909393)) (node (node (lf 10671562903) (lf 1026922978950807610) (lf 10671562903) (lf 10671562903)) (node (lf 1396149973103722518) (lf 8117450172732132589576) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122060220809366) (lf 7305793448880598712356) (lf 122060220809366) (lf 122060220809366)) (lf 139104664395965)) (node (node (lf 1302559) (lf 7379454319987958022172) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 7674728317161321299980) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161194654) (lf 8191246178216592326704) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3375385))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 2751782919) (lf 8264952087519248678956) (lf 2751782919) (lf 2751782919)) (node (lf 57729259987013) (lf 8781695092272004923406) (lf 57729259987013) (lf 57729259987013)) (lf 128108474212521)) (node (node (lf 1450127) (lf 878296496611885096) (lf 1450127) (lf 1450127)) (node (lf 61026184060943) (lf 81372987424776) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 1261594) (lf 13893165199) (lf 13893165199)) (lf 2056419)) (node (node (lf 10268876937) (lf 1008916277022687304) (lf 10268876937) (lf 10268876937)) (node (lf 12953526453) (lf 129751499767816) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 1441840) (lf 14967070875) (lf 14967070875)) (lf 1148555359906676926)) (node (node (lf 105014032031887) (lf 7084360458003596869660) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697964) (lf 8191345237617185357836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7181492323) (lf 8781695110963702595632) (lf 7181492323) (lf 7181492323)) (lf 3424553))) (node (node (node (lf 1543626759) (lf 878300893584719896) (lf 1543626759) (lf 1543626759)) (node (lf 57727649128485) (lf 6862999539014284247086) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044949476249747652) (lf 114359142055956) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315742765)) (node (node (lf 14161191059) (lf 878304193461829676) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 90169080578056) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150867) (lf 7674728324857902694426) (lf 14430150867) (lf 14430150867)) (lf 16980549813)) (node (node (lf 8043618172539877081226) (lf 1026943869671735392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001394393243) (lf 81373255860236) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218715) (lf 127556503011396) (lf 139103322218715) (lf 139103322218715)) (lf 991329)) (node (node (lf 1843353) (lf 9150449837458353291292) (lf 1843353) (lf 1843353)) (node (lf 17114325179) (lf 8707556835206096961550) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425509) (lf 8560181070686570725444) (lf 128108474425509) (lf 128108474425509)) (lf 3440955))) (node (node (node (lf 9740205152083657170950) (lf 783712106397941788) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128105521160357) (lf 9298167921729048674362) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925327) (lf 7674728321559367811092) (lf 1925327) (lf 1925327)) (lf 7449960551)) (node (node (lf 99516339626131) (lf 878307492130979886) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912544936) (lf 130851011411976) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206597) (lf 96768029491236) (lf 134705007206597) (lf 134705007206597)) (lf 16980598971)) (node (node (lf 14832345243) (lf 1135043454868357240) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860077) (lf 107761535320076) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 1949806) (lf 69825498701911) (lf 69825498701911)) (lf 3195149)) (node (node (lf 55528357437477) (lf 8264916051025648255006) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 129751902421006) (lf 1614019) (lf 1614019)) (node (lf 9003074083391570215076) (lf 8781713136357328388164) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 7084324435803647606824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 8117360104038119899150) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 122059079008326) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7379454317793297612932) (lf 878307490923020316) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118009301034107016) (lf 9371954901322555981888) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1794187) (lf 108861583835156) (lf 1794187) (lf 1794187)) (lf 140203773452463)) (node (node (lf 6641530511650192507012) (lf 878304193998700596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363716797751741415444) (lf 8117360100739585015816) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 990909030104334484) (lf 1343524) (lf 990909030104334484) (lf 990909030104334484)) (lf 16846119099)) (node (node (lf 10537312397) (lf 7379400274593406222360) (lf 10537312397) (lf 10537312397)) (node (lf 35738221912093) (lf 7231916387398939181068) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664121374) (lf 129757942218856) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162383))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 8486403086197690269736) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 8117459183229922230286) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258185) (lf 127558113624156) (lf 7047258185) (lf 7047258185))) (node (node (lf 7527046286980775231620) (lf 756691608145297438) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 6936606350433440595976) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989319) (lf 8707908119275567382548) (lf 6375989319) (lf 6375989319)) (lf 892977)) (node (node (lf 14429642887) (lf 954870336271843392) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 108860778528776) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 8117504231320823922724) (lf 6376104027) (lf 6376104027)) (lf 1139548160517701820)) (node (node (lf 52231030431759) (lf 6862963500321660567580) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557138605) (lf 8781532961585907662860) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051153) (lf 120958090969136) (lf 53332690051153) (lf 53332690051153)) (lf 3162395))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 11745435815) (lf 8265006130714777223212) (lf 11745435815) (lf 11745435815)) (node (lf 57729796874309) (lf 7674539170375017906196) (lf 57729796874309) (lf 57729796874309)) (lf 1117020815994978472)) (node (node (lf 1712269) (lf 864783496760524840) (lf 1712269) (lf 1712269)) (node (lf 131403519221903) (lf 7674512142180183867400) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 7305703371390492999706) (lf 1712209) (lf 1712209)) (lf 8121131093)) (node (node (lf 17044376608787) (lf 1135017070347386952) (lf 17044376608787) (lf 17044376608787)) (node (lf 12953526425) (lf 8707908112678497615880) (lf 12953526425) (lf 12953526425)) (node (lf 53332555816989) (lf 107764756545596) (lf 53332555816989) (lf 53332555816989)) (lf 8523817057)) (node (node (lf 15100797085) (lf 9297969746852769595420) (lf 15100797085) (lf 15100797085)) (node (lf 4362592303) (lf 81373390077966) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 114361826410556) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457327))) (node (node (node (lf 10134610055) (lf 1008913529116033048) (lf 10134610055) (lf 10134610055)) (node (lf 89464347826477860678582308) (lf 7084387492795500675124) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1044949476249731208) (lf 96766955749396) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104127590605)) (node (node (lf 1220629) (lf 1008913530458210348) (lf 1220629) (lf 1220629)) (node (lf 4362477613) (lf 8117306057544056471560) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 108861986488346) (lf 14698569875) (lf 14698569875)) (lf 1693419988130267192)) (node (node (lf 33537051025421) (lf 1135030264486920288) (lf 33537051025421) (lf 33537051025421)) (node (lf 137451571470490) (lf 6936669403027247153164) (lf 137451571470490) (lf 137451571470490)) (node (lf 123709890928797) (lf 127556637229126) (lf 123709890928797) (lf 123709890928797)) (lf 3195139)) (node (node (lf 2617548835) (lf 9298059818845317169180) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 8117306060842591354894) (lf 1581121) (lf 1581121)) (node (lf 130307766132933) (lf 8560226106682844512324) (lf 130307766132933) (lf 130307766132933)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 7084360464600666636328) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 7305757407988951777294) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1071984270166999238) (lf 8191345269503022563398) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 221195) (lf 954870333855924252) (lf 221195) (lf 221195)) (node (lf 59926672416805) (lf 8265096218100487585864) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832771277) (lf 8191291198819703324692) (lf 14832771277) (lf 14832771277)) (lf 9372022478413690945710)) (node (node (lf 7822230220957683957892) (lf 1026919680415924276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 103363220307976) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 130852890460196) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8389369917)) (node (node (lf 14832345229) (lf 7895918118056491204636) (lf 14832345229) (lf 14832345229)) (node (lf 68723570810925) (lf 8560081960708442816524) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862863) (lf 107763951239216) (lf 140202833862863) (lf 140202833862863)) (lf 3293455))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 9298167911833444024360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093634) (lf 120955809267726) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121032745) (lf 129757271130206) (lf 8121032745) (lf 8121032745))) (node (node (lf 9961593097067773902854) (lf 1008913529518686238) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1062952877965025444) (lf 8559919828922833928200) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449731087) (lf 6936714446720102334490) (lf 7449731087) (lf 7449731087)) (lf 7047094321)) (node (node (lf 10330428896601853558792) (lf 1026927930309902400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 114358336749576) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 127554355527716) (lf 6376087579) (lf 6376087579)) (lf 8523735135)) (node (node (lf 12819095707) (lf 9150359765465805717532) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472877) (lf 8117504218126684389388) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025212113) (lf 130853695766576) (lf 123710025212113) (lf 123710025212113)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 8265042159511796252716) (lf 11745419399) (lf 11745419399)) (node (lf 114912455614661) (lf 8781343814799604269076) (lf 114912455614661) (lf 114912455614661)) (lf 8255299691)) (node (node (lf 936845489046913160) (lf 1134999474403246120) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1071953480082833550) (lf 84671522357256) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101206735) (lf 8707655920994969059354) (lf 15101206735) (lf 15101206735)) (lf 7852433461)) (node (node (lf 85232590957988797898440714) (lf 1117009268907638868) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 8559928838321111941132) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556701) (lf 127555966140476) (lf 68725718556701) (lf 68725718556701)) (lf 8523620417)) (node (node (lf 15101075615) (lf 8264979100320919928860) (lf 15101075615) (lf 15101075615)) (node (lf 4228243487) (lf 8559955861018387841038) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971973) (lf 129754989428796) (lf 59930430971973) (lf 59930430971973)) (lf 3506485))) (node (node (node (lf 13356032135) (lf 1135014318682636312) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 8412580087702768582708) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695949) (lf 8781442893991406600212) (lf 1695949) (lf 1695949)) (lf 1135037413930598604)) (node (node (lf 29139004497941) (lf 1116999921515298860) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 107761266884616) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327672045637) (lf 120956614574106) (lf 64327672045637) (lf 64327672045637)) (lf 16712106168)) (node (node (lf 51129237020685) (lf 1117018065000661092) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026797) (lf 8117261023746805940236) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344076) (lf 127557308317776) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3514795)) (node (node (lf 15235080355) (lf 9371909845535072895004) (lf 15235080355) (lf 15235080355)) (node (lf 12953575601) (lf 107761669537806) (lf 12953575601) (lf 12953575601)) (node (lf 128108474179749) (lf 129755526299716) (lf 128108474179749) (lf 128108474179749)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 7379535391378320605224) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167502018) (lf 8781496933888400261134) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071983720075411622) (lf 122059750096976) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 1026906486276390940) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 9371954905720602493000) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758931085) (lf 120956211920916) (lf 13758931085) (lf 13758931085)) (lf 7449976881)) (node (node (lf 5838675991) (lf 864793392365174842) (lf 5838675991) (lf 5838675991)) (node (lf 1098981675520925844) (lf 7305793433487435923464) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 118211661586583) (lf 8707655926492527198244) (lf 118211661586583) (lf 118211661586583)) (lf 139105067049149)) (node (node (lf 121508719730837) (lf 6420223628153316507676) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714830349899516968988) (lf 8117414146134136815628) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579551) (lf 7674737344151785357360) (lf 140202699579551) (lf 140202699579551)) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 9150620980841263448104) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 8707854072781503954958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608430249) (lf 130857722298476) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600842271574514024582) (lf 1144001176099864606) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1433647) (lf 78074452492296) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 107762474844186) (lf 14027448463) (lf 14027448463)) (lf 2056437)) (node (node (lf 10268893333) (lf 1135014321366990912) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 120955406614536) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 107763951239216) (lf 14832853147) (lf 14832853147)) (lf 140204511707358)) (node (node (lf 12819095695) (lf 9150368772665060474908) (lf 12819095695) (lf 12819095695)) (node (lf 139100905971869) (lf 122055186694156) (lf 139100905971869) (lf 139100905971869)) (node (lf 123709958095056) (lf 8781641067768174051376) (lf 123709958095056) (lf 123709958095056)) (lf 3309861))) (node (node (node (lf 1105927) (lf 878287699444989976) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 9298167914032467279916) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 90169885884436) (lf 128106595147913) (lf 128106595147913)) (lf 16040943843)) (node (node (lf 10109185061857406386195) (lf 810742500255236140) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 26941189365801) (lf 7305604282303086018568) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 8117414153830718210074) (lf 5839167571) (lf 5839167571)) (lf 16712114357)) (node (node (lf 8043492070650799079562) (lf 1026938372113596502) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414197357364871227) (lf 7231790286609372577804) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 12839492372788973043740) (lf 114362363281476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1024097)) (node (node (lf 1581213) (lf 7822284264148849655836) (lf 1581213) (lf 1581213)) (node (lf 17114341567) (lf 6936669404126758780942) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280612) (lf 7674737355146901635140) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473719))) (node (node (node (lf 9740061028098481635332) (lf 878294296783290396) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121808009) (lf 8265006138411358617658) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679499) (lf 8560136008302017871892) (lf 1679499) (lf 1679499)) (lf 9298226494919463764140)) (node (node (lf 83417800140907063963435012) (lf 837765197531136046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686313) (lf 122054918258696) (lf 11879686313) (lf 11879686313)) (node (lf 121510330785989) (lf 130852219371546) (lf 121510330785989) (lf 121510330785989)) (lf 17114833147)) (node (node (lf 10537361557) (lf 1144039662764933220) (lf 10537361557) (lf 10537361557)) (node (lf 33539064504349) (lf 8707601870102859120652) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298154428528259072156) (lf 1818718) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3227913)) (node (node (lf 55528088969251) (lf 9150611967044938924060) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194305118384) (lf 120955809267726) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134705543946405) (lf 8560289157077627813956) (lf 134705543946405) (lf 134705543946405)) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 9298023796645367906344) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 8117450176030667472910) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 8560280156475442823248) (lf 8121032807) (lf 8121032807))) (node (node (lf 9887652997285959254020) (lf 1116999920441557020) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304007577765) (lf 9372063005305799114848) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 130851816718356) (lf 1695823) (lf 1695823)) (lf 909361)) (node (node (lf 14429659287) (lf 1135014320964337722) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 8191237149027105013768) (lf 1564857) (lf 1564857)) (node (lf 118211594469526) (lf 7674728330355460833316) (lf 118211594469526) (lf 118211594469526)) (lf 139104127525053)) (node (node (lf 17044242358287) (lf 8264898035527627112476) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 107761535320076) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161129118) (lf 8560181059691454447664) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408153))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 6912548903) (lf 9297969755648862617644) (lf 6912548903) (lf 6912548903)) (node (lf 40136939708425) (lf 84672327663636) (lf 40136939708425) (lf 40136939708425)) (lf 136904835670185)) (node (node (lf 1712271) (lf 783718703467708456) (lf 1712271) (lf 1712271)) (node (lf 61026049777679) (lf 6493920521460625080328) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845519) (lf 120956614574106) (lf 16040845519) (lf 16040845519)) (lf 2056403)) (node (node (lf 12416393365) (lf 1008916280780783688) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 130851011411976) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 120958090969136) (lf 14698569883) (lf 14698569883)) (lf 8523849849)) (node (node (lf 122608365592719) (lf 7379508363183486566428) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401632412) (lf 8560280119092047478796) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 7305793462074738245692) (lf 15504023779) (lf 15504023779)) (lf 3457321))) (node (node (node (lf 2617368583) (lf 864774700667502616) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 9297969756748374245422) (lf 31338833158153) (lf 31338833158153)) (node (lf 936859236700815496) (lf 1212436) (lf 936859236700815496) (lf 936859236700815496)) (lf 68726792478821)) (node (node (lf 10403111059) (lf 864785695783780396) (lf 10403111059) (lf 10403111059)) (node (lf 3288719401) (lf 6936714436824497684488) (lf 3288719401) (lf 3288719401)) (node (lf 14698586323) (lf 107762474844186) (lf 14698586323) (lf 14698586323)) (lf 16443547861)) (node (node (lf 1286173) (lf 1026943873429831776) (lf 1286173) (lf 1286173)) (node (lf 138001528610971) (lf 8117234002149041668108) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103053766869) (lf 130855037943876) (lf 139103053766869) (lf 139103053766869)) (lf 991297)) (node (node (lf 15101075609) (lf 9298023790048298139676) (lf 15101075609) (lf 15101075609)) (node (lf 12819226783) (lf 6493992582353198022670) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 8781541999571487998020) (lf 130307497681093) (lf 130307497681093)) (lf 3506491))) (node (node (node (lf 9740205152083657170948) (lf 878300893853155356) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128104447385737) (lf 8265042170506912530496) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695883) (lf 107762072190996) (lf 1695883) (lf 1695883)) (lf 8523735143)) (node (node (lf 117110136283283) (lf 1026916381881040942) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 7231916385199915925512) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 103365099356196) (lf 121510330671253) (lf 121510330671253)) (lf 17114816747)) (node (node (lf 86322065875085) (lf 1135043458626453624) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 108861046964236) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 129757136912476) (lf 53332690001951) (lf 53332690001951)) (lf 3244301)) (node (node (lf 55528894308389) (lf 9297933719155262193694) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 130851414065166) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 114362497499206) (lf 1892455) (lf 1892455)) (lf 3195211))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 88255274414894044026257412) (lf 8264916056523206393896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953868501719538221060) (lf 8560081961807954444302) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777063) (lf 127556637229126) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1138699) (lf 900805696709787676) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 9298276011418640646208) (lf 1417261) (lf 1417261)) (node (lf 1925259) (lf 8560181044298291658772) (lf 1925259) (lf 1925259)) (lf 1144045712696983758)) (node (node (lf 7822122132367603810436) (lf 864790093830291508) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 8191147077034557440008) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364884) (lf 120957285662756) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372081034554964132026)) (node (node (lf 12684861589) (lf 8264916047727113371672) (lf 12684861589) (lf 12684861589)) (node (lf 68723839311917) (lf 96766418878476) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862875) (lf 103365904662576) (lf 140202833862875) (lf 140202833862875)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 9150485872852442087464) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520135) (lf 114358739402766) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258153) (lf 129757136912476) (lf 7047258153) (lf 7047258153))) (node (node (lf 1171471) (lf 774706006654812190) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 7231754255613330292744) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 8781713109969049321492) (lf 7449731143) (lf 7449731143)) (lf 7315529777)) (node (node (lf 7895918115861830975622) (lf 1008911878976176192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1368215) (lf 8117459179931387346952) (lf 1368215) (lf 1368215)) (node (lf 6241869907) (lf 8707800041680603316260) (lf 6241869907) (lf 6241869907)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777399830) (lf 7084324429206577840156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557138589) (lf 108861046964236) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338141) (lf 122057602613296) (lf 6510338141) (lf 6510338141)) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 9150449846254446313516) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 84672327663636) (lf 44535120437257) (lf 44535120437257)) (lf 1925227)) (node (node (lf 1450121) (lf 878307491728326696) (lf 1450121) (lf 1450121)) (node (lf 131403384938639) (lf 81372987424776) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 96767358402586) (lf 6510223433) (lf 6510223433)) (lf 8389566517)) (node (node (lf 32437673631771) (lf 1144024269602144328) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 6936615359831718608908) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 108864268189756) (lf 68725987057749) (lf 68725987057749)) (lf 8523817025)) (node (node (lf 1302681) (lf 7084387479601361141788) (lf 1302681) (lf 1302681)) (node (lf 4362592287) (lf 6936642382528994508814) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 120958896275516) (lf 1876069) (lf 1876069)) (lf 3506479))) (node (node (node (lf 11208351879) (lf 1026904287253135384) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826474012186542088) (lf 8264979113515059462196) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 745551) (lf 8117360107336654782484) (lf 745551) (lf 745551)) (lf 139104127590573)) (node (node (lf 15944596496403) (lf 1026915282369413164) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362477609) (lf 8707601867903835865096) (lf 4362477609) (lf 4362477609)) (node (lf 8043744303020015894674) (lf 114359544709146) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 136905641238713)) (node (node (lf 51129237069837) (lf 1144037459983581280) (lf 51129237069837) (lf 51129237069837)) (node (lf 137451705688218) (lf 7231817308207136849932) (lf 137451705688218) (lf 137451705688218)) (node (lf 139103322218701) (lf 1704016) (lf 139103322218701) (lf 139103322218701)) (lf 3227907)) (node (node (lf 1306097770557636643) (lf 9371846795140289593372) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 4362575921) (lf 8781388847497343172622) (lf 4362575921) (lf 4362575921)) (node (lf 130307766132901) (lf 120959433146436) (lf 130307766132901) (lf 130307766132901)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 125905424130211) (lf 8264952085320225423400) (lf 125905424130211) (lf 125905424130211)) (node (lf 117111747322053) (lf 103363622961166) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999206) (lf 8560280150977884684358) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1155211) (lf 963877533110681628) (lf 1155211) (lf 1155211)) (node (lf 33538393350157) (lf 9150539933640156676168) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906513101) (lf 8560226080294565445652) (lf 15906513101) (lf 15906513101)) (lf 7449976937)) (node (node (lf 7822230220957885309060) (lf 1026927929504596020) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460773) (lf 8117414143935113560072) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 7674638258362913259556) (lf 1761367) (lf 1761367)) (lf 68726792364093)) (node (node (lf 14832607389) (lf 8264852999531353325596) (lf 14832607389) (lf 14832607389)) (node (lf 68723570810909) (lf 8707655913298387664908) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862815) (lf 8117450194722365145136) (lf 140202833862815) (lf 140202833862815)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 9371954888128416448552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 127552879132686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047028777) (lf 130856782774366) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961593105863866925062) (lf 1026907585788018718) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1062946280693858444) (lf 6051171642093026263048) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 90170288537626) (lf 14027448519) (lf 14027448519)) (lf 663601)) (node (node (lf 1261038683667218452) (lf 1116998270033264704) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825639465) (lf 8117504215927661133832) (lf 3825639465) (lf 3825639465)) (node (lf 14967087323) (lf 129753378816036) (lf 14967087323) (lf 14967087323)) (lf 140204578824415)) (node (node (lf 14966579355) (lf 9297933718055750565916) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472861) (lf 8191291194421656813580) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321437) (lf 8191345257408394657840) (lf 15101321437) (lf 15101321437)) (lf 3457315))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 8265096202707324796972) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 6493992585651732906004) (lf 128106595147973) (lf 128106595147973)) (lf 16040960235)) (node (node (lf 1812111379) (lf 1135014319756378152) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176731410574) (lf 6493947543058389352456) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15101206733) (lf 8781442897289941483546) (lf 15101206733) (lf 15101206733)) (lf 16980582645)) (node (node (lf 102814874558611) (lf 1135023663659057236) (lf 102814874558611) (lf 102814874558611)) (node (lf 9150449853405299277976) (lf 5682263784414951669772) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861204) (lf 129754989428796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1024121)) (node (node (lf 1286297) (lf 8412553052910864777244) (lf 1286297) (lf 1286297)) (node (lf 12953575611) (lf 8707529813608332689422) (lf 12953575611) (lf 12953575611)) (node (lf 57731139018789) (lf 130854501072956) (lf 57731139018789) (lf 57731139018789)) (lf 3359031))) (node (node (node (lf 1122313) (lf 711654512359882780) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 9298023803242437673012) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679555) (lf 7231970434992514236436) (lf 1679555) (lf 1679555)) (lf 1135037413930598572)) (node (node (lf 46731190542357) (lf 1135001673426501676) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702697) (lf 114358336749576) (lf 11879702697) (lf 11879702697)) (node (lf 51132995510293) (lf 122056126218266) (lf 51132995510293) (lf 51132995510293)) (lf 136905574121656)) (node (node (lf 51131384569877) (lf 1135032459752079460) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026781) (lf 8559982881516640485388) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265136760400524181660) (lf 129756331606096) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3383707)) (node (node (lf 124255955353763) (lf 9150593952646429409308) (lf 124255955353763) (lf 124255955353763)) (node (lf 12953559225) (lf 108861181181966) (lf 12953559225) (lf 12953559225)) (node (lf 134706081079493) (lf 130855037943876) (lf 134706081079493) (lf 134706081079493)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 8264979106917989695528) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 7305793436785970806798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 127557308317776) (lf 1908841) (lf 1908841))) (node (node (lf 1206980094170578948) (lf 1026927927893983260) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926403915789) (lf 9150611991234194735176) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611405) (lf 122055723565076) (lf 15906611405) (lf 15906611405)) (lf 909417)) (node (node (lf 2080563219) (lf 878307492936286266) (lf 2080563219) (lf 2080563219)) (node (lf 1098979476296204436) (lf 7674728314962298044424) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976533143) (lf 8117414159328276348964) (lf 122609976533143) (lf 122609976533143)) (lf 139104664527069)) (node (node (lf 121508719730829) (lf 6641584557038233780252) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187765) (lf 8560136003903971360780) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 108863462883376) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (node (lf 2751782947) (lf 6862999537914772619308) (lf 2751782947) (lf 2751782947)) (node (lf 1646665) (lf 8560289127390813863950) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 8560289170271767347292) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171597) (lf 1144021518340046878) (lf 1171597) (lf 1171597)) (node (lf 26941189316623) (lf 8559928836122088685576) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972615) (lf 108861986488346) (lf 14966972615) (lf 14966972615)) (lf 2007267)) (node (node (lf 84122774184073) (lf 1144019867797536832) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 122054918258696) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 108863462883376) (lf 14967070931) (lf 14967070931)) (lf 140204511707326)) (node (node (lf 14966579343) (lf 9297942725255005323292) (lf 14966579343) (lf 14966579343)) (node (lf 139100905906333) (lf 127552744914956) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040483) (lf 8560289146082511536176) (lf 6913040483) (lf 6913040483)) (lf 3375401))) (node (node (node (lf 1006706695) (lf 756688309610414104) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 9371954890327439704108) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 96766955749396) (lf 128107132035269) (lf 128107132035269)) (lf 16846282987)) (node (node (lf 10134659219) (lf 878300894926897196) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 84671522357256) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 8560136011600552755226) (lf 6107603027) (lf 6107603027)) (lf 16980549861)) (node (node (lf 8043618172539944263818) (lf 1135024766928781398) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11585104751533025091610) (lf 7305577262904345001996) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12839492374438441811996) (lf 1605700) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1024065)) (node (node (lf 1843357) (lf 8265006121918684200988) (lf 1843357) (lf 1843357)) (node (lf 12819325103) (lf 7674539167076483022862) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 108864805060676) (lf 130307766132963) (lf 130307766132963)) (lf 3522871))) (node (node (node (lf 9740205143286557491204) (lf 774704907143184412) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128104984289445) (lf 8412580091001303466042) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695939) (lf 8781496937186935144468) (lf 1695939) (lf 1695939)) (lf 1135037413527748780)) (node (node (lf 83418980840616371454885892) (lf 878304193596047406) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953460909) (lf 127552476479496) (lf 12953460909) (lf 12953460909)) (node (lf 121510330785941) (lf 8560280126788628873242) (lf 121510330785941) (lf 121510330785941)) (lf 16980599019)) (node (node (lf 10537361549) (lf 1135033563021803622) (lf 10537361549) (lf 10537361549)) (node (lf 68723570860085) (lf 96766418878476) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976408625308) (lf 1900648) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326217)) (node (node (lf 55528357404707) (lf 9298185919634883772444) (lf 55528357404707) (lf 55528357404707)) (node (lf 565315) (lf 122055320911886) (lf 565315) (lf 565315)) (node (lf 9003074085041039229124) (lf 8707863109667572662340) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3342685) (lf 1597575) (lf 1597575)) (node (lf 125905424130181) (lf 7822320299542938452008) (lf 125905424130181) (lf 125905424130181)) (node (lf 98530627489893313900199942) (lf 8191237152325639897102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 8560289163674697580624) (lf 7047274569) (lf 7047274569))) (node (node (lf 11610988677) (lf 1134992877333479452) (lf 11610988677) (lf 11610988677)) (node (lf 130304812916909) (lf 9150621013826612281444) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465223) (lf 8560280123490093989908) (lf 5436465223) (lf 5436465223)) (lf 7449747505)) (node (node (lf 10671546515) (lf 1144021520219095098) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 8560172030501967134728) (lf 1515687) (lf 1515687)) (node (lf 122060220711062) (lf 108862657576996) (lf 122060220711062) (lf 122060220711062)) (lf 1139548161054703836)) (node (node (lf 34636696870927) (lf 8412471988117571960860) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399665309) (lf 8117450174931155845132) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918370892693662) (lf 114361021104176) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424537))) (node (node (node (lf 2483200005) (lf 3473779) (lf 2483200005) (lf 2483200005)) (node (lf 3154436131) (lf 9371756731943835041836) (lf 3154436131) (lf 3154436131)) (node (lf 57729796874311) (lf 6493947549655459119124) (lf 57729796874311) (lf 57729796874311)) (lf 1117020816129425608)) (node (node (lf 14027202703) (lf 878297596123529256) (lf 14027202703) (lf 14027202703)) (node (lf 11142328850567662002214) (lf 6936642379230459625480) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972559) (lf 127553684439066) (lf 14966972559) (lf 14966972559)) (lf 1859795)) (node (node (lf 101715094446217) (lf 1026930675532202056) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 8191345235418162102280) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 127555160834096) (lf 16846119067) (lf 16846119067)) (lf 1040509)) (node (node (lf 8191210140077751713934) (lf 8264952078723155656732) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298010295745849426076) (lf 8560289126291302236172) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789603) (lf 107764756545596) (lf 15369789603) (lf 15369789603)) (lf 3506473))) (node (node (node (lf 4764852231) (lf 878307490654584856) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 9297996778346138517550) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 127553281785876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389501029)) (node (node (lf 14161207443) (lf 878307491996762156) (lf 14161207443) (lf 14161207443)) (node (lf 4362477615) (lf 7305649318299359805448) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 8117450182627737239578) (lf 14295916691) (lf 14295916691)) (lf 16443547829)) (node (node (lf 15944730714125) (lf 1117015862219309152) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222637210) (lf 8559955859918876213260) (lf 104466222637210) (lf 104466222637210)) (node (lf 121510733455517) (lf 1622086) (lf 121510733455517) (lf 121510733455517)) (lf 8120967233)) (node (node (lf 1843393) (lf 7822320292945868685340) (lf 1843393) (lf 1843393)) (node (lf 17114325167) (lf 7305649321597894688782) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 114362363281476) (lf 130307497681061) (lf 130307497681061)) (lf 3309885))) (node (node (node (lf 11342651529) (lf 837755301926486044) (lf 11342651529) (lf 11342651529)) (node (lf 128105521225897) (lf 8412724209487914467392) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794243) (lf 8117450179329202356244) (lf 1794243) (lf 1794243)) (lf 7449927727)) (node (node (lf 99516339658901) (lf 1026927929101942830) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661720085) (lf 7305703361494888349704) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 107763145932836) (lf 134705007206549) (lf 134705007206549)) (lf 17114816731)) (node (node (lf 103914386186389) (lf 1144050654123114616) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977645) (lf 1146892) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 130856648556636) (lf 69825498701855) (lf 69825498701855)) (lf 3260685)) (node (node (lf 55528894341157) (lf 9150593953745941037086) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 7231916388498450808846) (lf 1728707) (lf 1728707)) (node (lf 61029942616135) (lf 8117504250012521594950) (lf 61029942616135) (lf 61029942616135)) (lf 3260747))))) (node (node (node (node (node (lf 286727) (lf 3260753) (lf 286727) (lf 286727)) (node (lf 88255274414894044227608580) (lf 9297933724652820332584) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940559313576148996) (lf 8707655914397899292686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 129755660517446) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 106507) (lf 900827138327379996) (lf 106507) (lf 106507)) (node (lf 33538393350181) (lf 9372062987713613070400) (lf 33538393350181) (lf 33538393350181)) (node (lf 8634058124478226382986) (lf 114359142055956) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1076488969238724782)) (node (node (lf 7822230220957885309074) (lf 878307492533633076) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 8560081958509419560968) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 127554355527716) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2072701)) (node (node (lf 14832345237) (lf 9297933715856727310360) (lf 14832345237) (lf 14832345237)) (node (lf 68723839311901) (lf 8117360102938608271372) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862871) (lf 8707709976285125509168) (lf 140202833862871) (lf 140202833862871)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 9298059825442386935848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 8117504219226196017166) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 130856648556636) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 25840603750407) (lf 837756401438113822) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304812884109) (lf 7674476113383164837896) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 90170288537626) (lf 5302181903) (lf 5302181903)) (lf 860241)) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 104465954029718) (lf 8560181037701221892104) (lf 104465954029718) (lf 104465954029718)) (node (lf 8255152219) (lf 120957285662756) (lf 8255152219) (lf 8255152219)) (lf 1139544861982818492)) (node (node (lf 10671579287) (lf 7379472334386467536924) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472885) (lf 8560181039900245147660) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338129) (lf 127555160834096) (lf 6510338129) (lf 6510338129)) (lf 3375389))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 9298023798844391161900) (lf 11745419427) (lf 11745419427)) (node (lf 57729259970569) (lf 8117261028144852451348) (lf 57729259970569) (lf 57729259970569)) (lf 7449976939)) (node (node (lf 1712265) (lf 1026913083346157608) (lf 1712265) (lf 1712265)) (node (lf 131404458745999) (lf 8117233999950018412552) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513262256791076936) (lf 8117360110635189665818) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 7852564565)) (node (node (lf 32437673615379) (lf 1008922877850550356) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416524441) (lf 7231763265011608305676) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767837) (lf 1540156) (lf 53332555767837) (lf 53332555767837)) (lf 1040481)) (node (node (lf 1581215) (lf 7379535384781250838556) (lf 1581215) (lf 1581215)) (node (lf 8523358271) (lf 7674512145478718750734) (lf 8523358271) (lf 8523358271)) (node (lf 59930162520133) (lf 122058407919676) (lf 59930162520133) (lf 59930162520133)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 1116976279800709144) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 9297996781644673400884) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 647179) (lf 8560081965106489327636) (lf 647179) (lf 647179)) (lf 130307497500845)) (node (node (lf 46730922074131) (lf 1026927928967725100) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783085) (lf 96766150443016) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 8117504225823265783834) (lf 1744981) (lf 1744981)) (lf 16712106216)) (node (node (lf 51131384569883) (lf 1144037463741677664) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548349) (lf 7674539165976971395084) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 120960238452816) (lf 139103322218653) (lf 139103322218653)) (lf 3252619)) (node (node (lf 11208532131) (lf 9298113862040845713436) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238779568176) (lf 96766553096206) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 134705812644037) (lf 122058944790596) (lf 134705812644037) (lf 134705812644037)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 9297969753449839362088) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377215173) (lf 8117414147233648443406) (lf 125908377215173) (lf 125908377215173)) (node (lf 1044962122311188646) (lf 8560289158177139441734) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1171595) (lf 1008892087766876188) (lf 1171595) (lf 1171595)) (node (lf 59927477755949) (lf 9150593976835685220424) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832738501) (lf 8707800032884510294036) (lf 14832738501) (lf 14832738501)) (lf 909421)) (node (node (lf 2080579607) (lf 1135014320561684532) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 8560136001704948105224) (lf 134702322458773) (lf 134702322458773)) (node (lf 1540282755446358038) (lf 96768029491236) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 139105067180253)) (node (node (lf 103914386137229) (lf 9371657643955939688476) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570745373) (lf 7231970430594467725324) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612375) (lf 8191237171017337569328) (lf 140202699612375) (lf 140202699612375)) (lf 3358995))) (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8486529186987256873000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 129751902421006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 129757942218856) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9961593105864873598986) (lf 1116979578335592478) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1062952877965025420) (lf 78074452492296) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966989007) (lf 96767358402586) (lf 14966989007) (lf 14966989007)) (lf 811091)) (node (node (lf 10330428896601853558792) (lf 1116999922857476160) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 8191291192222633558024) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 130852890460196) (lf 14832853203) (lf 14832853203)) (lf 140204578824383)) (node (node (lf 10671546511) (lf 9371720694350722990108) (lf 10671546511) (lf 10671546511)) (node (lf 103915996946589) (lf 8560226075896518934540) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101321425) (lf 8560280138883256778800) (lf 15101321425) (lf 15101321425)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 94567328669740) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 9298113870836938735660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 110514274869385) (lf 7305649324896429572116) (lf 110514274869385) (lf 110514274869385)) (lf 15906726115)) (node (node (lf 1812127763) (lf 1144021519011135528) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176664227982) (lf 6936669400828223897608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206729) (lf 7231970438291049119770) (lf 15101206729) (lf 15101206729)) (lf 16712114405)) (node (node (lf 120407060603027) (lf 1135023667417153620) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638710399003) (lf 6493920523659648335884) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839366271999406669852) (lf 130854501072956) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8389599329)) (node (node (lf 12953297049) (lf 9297996768450533867548) (lf 12953297049) (lf 12953297049)) (node (lf 12953575599) (lf 6051225688587089690638) (lf 12953575599) (lf 12953575599)) (node (lf 59930162274341) (lf 8560280145480326545468) (lf 59930162274341) (lf 59930162274341)) (lf 3408183))) (node (node (node (lf 22541666164743) (lf 878288799225069596) (lf 22541666164743) (lf 22541666164743)) (node (lf 128104984289447) (lf 8265042163909842763828) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794253) (lf 103364025614356) (lf 1794253) (lf 1794253)) (lf 1067481769849749676)) (node (node (lf 46732801155093) (lf 1144021519279570988) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460911) (lf 1114120) (lf 12953460911) (lf 12953460911)) (node (lf 64327135043605) (lf 127553684439066) (lf 64327135043605) (lf 64327135043605)) (lf 16712007864)) (node (node (lf 51131384569869) (lf 1135032463510175844) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 6936714439023520940044) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 130855843250256) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3178761)) (node (node (lf 1351717) (lf 9298167905236374257692) (lf 1351717) (lf 1351717)) (node (lf 12953559217) (lf 114358739402766) (lf 12953559217) (lf 12953559217)) (node (lf 134706081079461) (lf 8191345268403510935620) (lf 134706081079461) (lf 134706081079461)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3195229) (lf 1138823) (lf 1138823)) (node (lf 95119098552453) (lf 9297996775047603634216) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 7674728318260832927758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274597) (lf 129756331606096) (lf 7047274597) (lf 7047274597))) (node (node (lf 1206988890263601156) (lf 1035913685531148316) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59927477723149) (lf 9150620998433449492552) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832738445) (lf 127553281785876) (lf 14832738445) (lf 14832738445)) (lf 7449944145)) (node (node (lf 5838725143) (lf 1008913531397734458) (lf 5838725143) (lf 5838725143)) (node (lf 1098981675319459988) (lf 107761266884616) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122060220809414) (lf 8707709969688055742500) (lf 122060220809414) (lf 122060220809414)) (lf 139104664527037)) (node (node (lf 8117414155484147122316) (lf 7084306414808068325404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187757) (lf 8707709956493916209164) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 8117459201921619902512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 3154452519) (lf 7084360466799689891884) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453701) (lf 8707908115977032499214) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899561) (lf 8781713156148537688168) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171593) (lf 774711504212951080) (lf 1171593) (lf 1171593)) (node (lf 34637904994319) (lf 5682263782215928414216) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714439) (lf 114359544709146) (lf 16040714439) (lf 16040714439)) (lf 2007251)) (node (node (lf 10268893321) (lf 1144021520621748288) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 127552476479496) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 114361021104176) (lf 16846151899) (lf 16846151899)) (lf 140204511576254)) (node (node (lf 14966841503) (lf 6862999529118679597084) (lf 14966841503) (lf 14966841503)) (node (lf 7084401006900703232156) (lf 129751768203276) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806307) (lf 8707908134668730171440) (lf 6778806307) (lf 6778806307)) (lf 3408169))) (node (node (node (lf 4764803079) (lf 774702708119928856) (lf 4764803079) (lf 4764803079)) (node (lf 26940786647049) (lf 9372062976718496792620) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 107762072190996) (lf 128106595131529) (lf 128106595131529)) (lf 1941613)) (node (node (lf 10403094675) (lf 837764098019508268) (lf 10403094675) (lf 10403094675)) (node (lf 3288719405) (lf 8559982879317617229832) (lf 3288719405) (lf 3288719405)) (node (lf 5704933395) (lf 8707709964190497603610) (lf 5704933395) (lf 5704933395)) (lf 16980549845)) (node (node (lf 8043618171440365453450) (lf 1144031966183538774) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105016045559963) (lf 7674512144379207122956) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890978005) (lf 120959433146436) (lf 123709890978005) (lf 123709890978005)) (lf 8389402689)) (node (node (lf 1581209) (lf 8412580074508629049372) (lf 1581209) (lf 1581209)) (node (lf 12819325087) (lf 8559982882616152113166) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425541) (lf 8117459212916736180292) (lf 128108474425541) (lf 128108474425541)) (lf 3359035))) (node (node (node (lf 9740205152082650513412) (lf 878296495806578716) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716168319113) (lf 9298023806540972556346) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794255) (lf 7305793440084505690132) (lf 1794255) (lf 1794255)) (lf 1957999)) (node (node (lf 99516071190675) (lf 864786795295408174) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460905) (lf 129751499767816) (lf 12953460905) (lf 12953460905)) (node (lf 117112149942421) (lf 8781695098869074690074) (lf 117112149942421) (lf 117112149942421)) (lf 16980599003)) (node (node (lf 12684861595) (lf 1144040762276560998) (lf 12684861595) (lf 12684861595)) (node (lf 33539064438813) (lf 103363488743436) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 1933420) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 29140078370853) (lf 9298275991627431346204) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 127552879132686) (lf 581699) (lf 581699)) (node (lf 9003056068993060733092) (lf 8781695121958818873412) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 8265042157312772997160) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 8560172033800502018062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274537) (lf 8707908152260916215888) (lf 7047274537) (lf 7047274537))) (node (node (lf 11611119757) (lf 1135014318951071772) (lf 11611119757) (lf 11611119757)) (node (lf 130304007577741) (lf 9372081032898448162936) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 8781641052375011262484) (lf 6376005711) (lf 6376005711)) (lf 7315726417)) (node (node (lf 14429642899) (lf 900825487919087680) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 8781532959386884407304) (lf 1515671) (lf 1515671)) (node (lf 999917328870719638) (lf 8117459195324550135844) (lf 999917328870719638) (lf 999917328870719638)) (lf 1139548161054703804)) (node (node (lf 52228882915343) (lf 9150341751067296202780) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 8191237151226128269324) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 8191291214212866113584) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3473689))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 6912598055) (lf 7084387488397454164012) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453641) (lf 6936669407425293664276) (lf 44535120453641) (lf 44535120453641)) (lf 1117020816129425576)) (node (node (lf 1155209) (lf 878300894658461736) (lf 1155209) (lf 1155209)) (node (lf 131403519221927) (lf 7231790284410349322248) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 129752707727386) (lf 16040714383) (lf 16040714383)) (lf 137455329886418)) (node (node (lf 12416393353) (lf 1117002668079775816) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 8560280116893024223240) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 129754184122416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523849825)) (node (node (lf 1302685) (lf 8412526031313100505116) (lf 1302685) (lf 1302685)) (node (lf 9298023808193998979228) (lf 8781695091172493295628) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007331) (lf 8560172059089269456956) (lf 15504007331) (lf 15504007331)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 9298023799943902789678) (lf 31339370061833) (lf 31339370061833)) (node (lf 1044945627757707400) (lf 130851816718356) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7315693613)) (node (node (lf 14161240211) (lf 954857688331354156) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 7674584199774221926408) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698602707) (lf 8560172040397571784730) (lf 14698602707) (lf 14698602707)) (lf 16443416757)) (node (node (lf 33537051025429) (lf 1117015865977405536) (lf 33537051025429) (lf 33537051025429)) (node (lf 137451705696443) (lf 8781316788803793485836) (lf 137451705696443) (lf 137451705696443)) (node (lf 123709890928845) (lf 120959567364166) (lf 123709890928845) (lf 123709890928845)) (lf 794689)) (node (node (lf 1008911880251736216) (lf 8265042150715703230492) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17114325151) (lf 7674584203072756809742) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 8117504248913009967172) (lf 125909316706469) (lf 125909316706469)) (lf 3350935))) (node (node (node (lf 13490135177) (lf 878304192388087836) (lf 13490135177) (lf 13490135177)) (node (lf 8560081976655523119240) (lf 9150593972437638709312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925315) (lf 8560172037099036901396) (lf 1925315) (lf 1925315)) (lf 8523735087)) (node (node (lf 117110136316053) (lf 1035935128356700206) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716799950966136868) (lf 7674638242969750470664) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704470204565) (lf 108862657576996) (lf 134704470204565) (lf 134704470204565)) (lf 17114816699)) (node (node (lf 121506572230805) (lf 1144050657881211000) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977629) (lf 122055186694156) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 127558247841886) (lf 69825364418591) (lf 69825364418591)) (lf 3293453)) (node (node (lf 88253503491431971867082756) (lf 6641602578033813061672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1859779) (lf 7305703364793423233038) (lf 1859779) (lf 1859779)) (node (lf 13208364209916567371814) (lf 8560226107782356140102) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p25878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x234051441587f21052218c3fb086110b61fd842c8b870ffc2e1441387f2104a20cc3f90831105e1fc8416878f0fe47a141b387f206ca1e2c3c5078d16fe31b85be9c830fe4720483789ce15b2410c8371041093e304824e9e8f0c9c09d830702053d163f487709e87014424784f90be610627a0c4b7090d1f9629887e48bcf11ac23b856c8baf175c2f386be9e7f123c79ec3f908c2105a056c05d01120fdc3b887850fe601d403b80ab015a107408983cb046e24d279dc03b052a173c3b349359dfe01d419a89348eeb1f7c3ba483b80ae3bfa13cc3190d6220ec3e7423184f20c9a114c231002608a21a1c3390686040a79cc4db0a7d1f9629786be8fab0c643f287d48f4b21243d24a1785b6285a79bc7710ef321243bc4f3587fa121a799c2911a993cc61fc8051082d206e40d88370fd93cbe296856c9e5b1bf439b4f2b89fa1afc78f83ff090d3ca61a286ec9063210c4184f2789b21afa792c2611cbd209e00d822a8f57209c3d54f23902e200a3c9c48f1e4501ee424879280f301ec00080789e37015478d4f2387f215ac27c84f31e411e5641f87949023210c4084ef38a5a3bca790c4871e3f195432986be9e3b061c2b64f1b84c201da78cc027090d3c5e09381049e2b1cc42cd4f1387ae3c4637c835e9e1f0ffc35f4f0d8b4a1542785c2fb040d3c261a083f28f031f7c3c04f0782720412233c46702c60262782c79d0f81205e42488168fa31f4418c4f038122035c74a4f01805e025a372c6e50d7d3bfe01780769dfb180c3424efb8c0611342174ed980763b62120c3fb1c960c9c2178431048211ec25a802b09c214620d9c04f091e13ec20a41af835e06cc1934ef9847638e22cec493014516662ce84770b313bde23c84810b2d3bd608f85188f9b0f643e64ec386920a024bcc33d062524b60488ee891633b0c496875512f11e7e11b879e915f01d43c1c783108e1dba31cc6390cd506f618f831b037922a645488b10ea222ba779c5ad0ae11ffe3ff84689de31fa44014eef80763bb604b8eeb898e1e043ef88089dd30f5c1ae4ee7867e1baa772c0970ef601dc3b9c83f0ee53b36766889892fb0b24126868491671d243ad897c914f0d2c72e43c787820f1c4538ec111653b8e295819f02913b8676b80969dbf07240ea886c8fd321243f44ed99db2025276ec63b1d053b6e26c851a9db3101476bc7810fbe1fba180c0ef06011f5e42687d691e70f041e188f29dab0f6c1644ed384360eda620c165188124961ed89249d8b086c3374e578baa1afa4aec3491d51249612182c8901b0f74343474592ba1d6c3ac89248a171d1428546c38d86134c3718ec5101924d613183191cae1ed23a2c74512693b460b78c7296d705b45b54ecf8042003c75e8315074608aa766c88f0e9e2272760c3d91d811cce37987329d971d6c4404ec9874e0ce4763c6d906253b1642688409d871d343ad8930908b0cdc42247bb90721eea760c0910dfe0d924b2c22d055124d649a875d12c93afe36a87208e8b1d0c3a2892490670244419484584ce1b8c3dd883910893af619c83129d770e9c1d888db0eba238275ccc3f02ca31c275bc6d90e413ad636c86f30e411e76421879c90670f341ae4813902620e44194eb38d9e3abc18e86e89d631b4c19f86e88f8f120c239818d0ad91e6e3e3879a9d5f16ec30747c790961f1a3e6c6ff0e6d1db63b687cd06311ee642187b8905b21344164ead825a3aae18c8e570f313aa636686e88f3f0cd413381310f7620e43cf4ea78de61afa752c6dd062925864b0875f0ea624c24b0c9250eaa25824aec92d0ebe2572751c125064d1e860b08b648ed71dac3d04ea18dfe1afa469c8d303f207dc48548d391ca07ec469486990c221a43ab885a9d3f023467cccf91a7e0a545ba4e9d852e34c274dc84d10190b36379873485970b2c19082cc9d33079c1274797906e1e5a74bc4d90a0d3a5629981528e4f06ac0d383268e471c9c35987229d27265c505837314213a4637c83629d1f046c26c85188b7f1b3c7404249849216fc3064e8d8d661aec2824e8b87a61cda1a3c34705011fae41f87ea9d130d041408e8786420fca742c3450ddd39060258e40885f0fec2174e8386921bba285c97d12ba1d2c49645038a061adc28547c38d661aec280461190721f0a141c11d1c950916122861084ff09fc18e82829d030d243764e7f86961bba73ec34b0dd939ee36786e69cf3146435d87369cbf110472f4e7787ea172c01a84068ecf025c3bd87670fd6101a73ac77d1ce720dc40d4e7189b61afa737c03304ba01da736c48d005200842588e6b8c9a121a3d9c8230f6539a629a86be9ccf19343374e658572396a731c539090d1ec601c87b1012f021c04b4e618082095c21d8e5f80ae01da72ec6cd0dd5396e04480ac901f143c358880f1077212c41d47f1908e1fc272cc7af10921dc272bc84d0f99395602e80ac9c9b0f7c3798e4c9ca71ddc728c8470f0504de09b83268f47211c3d14e4f8f4a21243c247b184021dec41f87b089a7134c2874e4d8b1a1cda725c245064d39261ec83649c8f0f6437f83609c771b1c32f8e3a9c8b12fc0594e43841a08740154e418926105a71fc67d047e0af271ec6170c4a28ca319c2450c66108c3074e3b8c2e16d42e9427d82361462137c27d04de0c9a71cc5b50bfd085e10482170055) (q (ReplayFast.packedGroup 6 0x174a824c4810cdd1fd60bc85330ad91ede3fa87b6a08f13fc7a950458f1e131a821cf610edd11a62348e730a9941060b981ad1e913f2e33a866f0dea3f2a81fc5e31e753f0e29c8fc29a9b0a546a6503d8bc6399a81dc6510c9e13e481cc4f30d7d40de7b0880090131e34404478f8eea20223b1c00b0ec61e3a2dec5bd083d40d624e90349e7f17c479f4fcf9e2205627bbc49d005e3f3c7bb47d38fa620127bbc0570ee21fcc7bb503580ae02543bb877b0fe21dcc7bbc41f0c3e20ea0dac1b51eed40ce01b80968b7b186472f443187f616f42dd802b086210bc25a8eb2a0630064041502f8c9a1a223ffc78d0ffd40b606a83269cb3118472042019cb20802815c02b01f208ba814c77500ed3dc67b88406a04f1fa420350258b761afa811c5370a6a40627eec0410b9e102a407c05d101d3c5e25580aa901f129c0554527806a1014407807489d7149c29280350876107403a811309d5203e2738f1689d71014203841d083e13ac2da880e88af115c7ee502182ae3c4c0a94e658956399280fc5710ada1b5c37a86bea03b0f5c0ab4f8b807e3e2a80dc53d0a7640662ed85ed0d7d405e090851c9257100c4955015858a0b1c193501389ea3f32808c4e10a35403e0bf80d702ad1c0624381570e020d7a806c7710ef23d0a805c2130055018e0318065064d3fee2488ffa90170144237853d0a7617cc20c45fd894a17f23fcc7f91015402600d822c9fd30fec7f45007826a0c9a802c06b064d400e1eb835ea00302ac72980949fff125438a84fd0ae53ff63268e638122398a7fdc5f11f353fe62f88f3a9fef097472f4ff580aa01d27f9cfd3012920e625b88389fe316942a64fef8bc639027f6c6030c813fae24c82a50092028a7f4c64d1e813f9e76b8f4c9fcb02543cb877c9fc70a2404b4fe18da63b9a7efc5331d2a055c2b881ab1e213f7624885e300893f467e88e549fb712a40cf80ae9fb3040c36f81049faf00ec14485cd1fab025c7e9ced7080d3f463c28fcf8ef2025a7e6c6511f97193c35f4fc98206041436f83109f8f19c42438fc58e0e14842a94fc3835a054a7e0c0cd02ba022a7dfc227045617bc1894fbd883e0acc2fd86869e17139c2018f0b020d3eee3f286bf0ca2121a7d8c64d0bca3ec27dcc5c5080d3ede1fc8491090d3ed6254884c821b12440864efb8c9a12dc77d4f9589523e527d9c0d909c93cc6012822a821b17c47984107821a00440834fb18bb23e827d7c28904ae3eb67808f371dfd1ec600387b09f5700bc12e8f6f1e8a3bfa7d4c1a901653e9e24885db0bda103c3f285730cc2121a7d2c53b0d7d3e8e2da823b0bfe1b1c417c82f0fea174a7d0c4950cd63cd638a870f0fca3cd435f4f9f83523d627cec04d045600940824f9b8c9a0a6c3374e618512398479b8f009f3305ac27688229f2f1fa43b98f6d9eda3c027cac19f01553e4e7298e549f231de404d4f8f8922113c2f880449f1b17342034f8b89da10127c4c4df0b1e14627c3c7070cd53e1602885f108313e0e729809a9f0306fc059473987b21bfc39c4e578bc2395a7bfcf7b080d1ac62e987f90d613df623584790cdd3d6e2558f5a9ef717143374f7984c2111c03b8f4508093dde25e859a826f04fc09b4f758a2a04927b9c78101293dc63f887e69edf173422384069edb00ec21d883b03f2101a7b5c5e50cdd3da624885ed0ce61b5c20c4f678dae1c827b2c7f10edd3d8e24885e30cdd3d8672880aa8b8f06ac0ab835f1e221aec35985070ae507962e381e48cb7196c2a94f5f8c0610aa731c4bb1cc5081e01e820701ea171427384189ebb3d142034f5b80aa39922ecc1e90bb13d660b98f489eaf1ddc04c44218a1a10827aac1e700553d4e27b86be9ea305ac01b809a9e9f013c20c45f38bbe17cc35f4f4d89da102a7a3c04d1e8d3d2e29480cd029517f62fe841e9e93035c0a94f43805e025279dc48f009e13ec20c4f1583620c9a77dc6030d0d3b8e02a80aa9db30a447804ecf826604ec1934935896e10b22ecc5d90c02170a426c0551cb5212e25c8067016521260008e5a83cb079418c48478dfe0f641af48438572395241fc19f01160014055483d804a040a41cc603085d20ae02a87771ca2396a414c02f1269208e0438ed88ecf00ec3b3481f86723b3a3fec3f51e751fee25d8f148117022c771440587ea1012204c3f50811102e1fa840a880f0fd4203442187ee10820a5c08b0295107e1fb841e8293022c0a440af811202ba054c089015102ae04480aa883b0fdc20e4095810e025204cc0870131026e043809a8fbf12dc77d47d190861f423b4c7df0ed11e363ef878c8f5b21243d6400b9092002a3d7c8490f5d079641c81e48ff320e4415476390961d8a3fac84b1051034e42680d28f7f21343df47dd90461f723b2c83f0ec91f4e41f87f48f23211c3c84761908e1d823e7c847103d1ac641e86b088d31ff423447ad8ff611a23c8c7f908d10c663e983188f1f1f3c18c41e58f5a0792069c78f01a51d8e3c880d280171d8c00547698ed2002a3b2c76500151d863b0800a9cab129c0448e54808b011420b459d811a1672759c4e11de918be3178eb29d2b024474a4155812205520a8c09102a1055e048815682b302440ac4e77888e39da219c3fb086510ae1fd842a9c8b023c72240b3811e02ca0a9c09102a513961fe84e48147) (ReplayFast.packedGroup 6 0x234158847301361dfc3d982fb040a1714154866b0db20c5c0718311067e0ca438382e905a207fc12887770f4639443ee877b1fca01cc042800f1a8e0e441a8834f0dc6040420c8d5507ea17442e685c91aea190c21a80d1046e08e405481470ec903463b9808501a2219c7fa884481a3034402a80591d5604ba068c765019e034413c46e38f4639444288879113208dc31286c10dc621144208055019e1db2887c3b3076221d21cec3af073a235a886c48508e60a6c3384ecb9d962262885c21b0ce544263e887c10579033e08780cf220f11940555105890a11cc046833b042a0ac418886dd0db219aa4a6c395106503fe0ae8cb880e7253407f80fd00e602345be8d65012232e4241847303b215b46b881650b52223a7f2c08f17e10cf60478bf1033e35ca16fc48308e616c42b64073811e2fc40648d39024e253409c848301fa03fc23981d90ada43fc0eb808d16fa2bbc6b8802f00aa059419e809511021dec16f877300e515161ea835c867b0cf40b2888f11023f942a286d907620c4410a82e510e1440e69c82911aed25360468b7d0122253465c51018e3619c287fc0911971253617d8127129a316a7f2c1cd10e9253601b80cd02ba3f94079454982c22da22a2c5450a8e15244a645459112151444e48499092026a412c78d10493f8e01c8fe28e331c6435f40cf819e043c0a450a9895242a2791cf230aa143f60cc812703bd43ee7ec85010209209e00688269fef00cc7fb50f9894a436287bc061085d3d962dd860a9cbf015c2208e5f1eca17f287ac0db034e054a879c30b044d43c613581e7044d43be2f785dd0d7d43b60e480b2a09311bc82450eb88c612b422f50e987561c8a873c4bf00ce181c21745bd806a200c40088050fd21fc43b985bd080d3c66048853d06b23c62844c4a721111ac622884d10b0e275a325c6470c961ac2872c64d092a41447968486a1c7179424c90e1854a399a7dec05d1ca21fc47de8e5aa1bf00d42228404a1bb00ec20250db8912112c20950898fe2394402e841d015614348444fab888e01547d550d980ae107a86bc291012d20de0ad8836a1ab1014869c81b0a9943462f2866c9ee712242258414903b15447b9881ca19f1b5c2825059865e4162269c11709a5433601790bca00b01a480250cb89261052864c83f0eed431e7ad8e329e130bdc78450c5888a015425087770ef639443b98e5b015601dc7ed90c3821e0f2c11b83351d5943060b1883ea17f012c20c50bd80aa1284822d04500e942ee02b843b00e942e638a8d76a16f00940098108900f201c2634eeb9dd602527a0c3fb1e813d7e03384b90859275e25b8f5e93a727444e9840313ad3c6678c8156a16b11142635009801a4022859c48f0831400e0ab900302a542c60268109215f009411650ad894e1072855c4a1098d42a60cf8ee2a14f05a404a50438526026a689c5610dae1c725c6c38307120ddc5314a35946a28cc4d08369134928ce51a836d06e628da511ca33144a186c5114b758536415a54ac055208601da51fc6030d0e0b240338519086528d64d18a3506fe28fa145ca951a260a2a54aca951d3a2dd254aca95171929068538a4714760da452050a7a14e28fc1ba8a36a14f0dbc1c08a34a147428c6fd90a5888a3752851c43b087e3772850c0351eba3f6a847c18709f6013c0854ff39de2131a7edc445006a01d26e9c03b012d361e2508e5a93eb1284457c055115e396a4e6c9cd13ea2c52689c291152920fe3d18e51095220fa5cbc5d50fc9000e7ed908f0f0a000c7c84b7380763fca5b7c11f00552a5e3038432952b2a546c382931a252a5614682891a2d0a2e1458b97050e2dca510c055015102be25080ae93eb111c2208dd2939b110c21e8449162526fe4fa89bf06ea2732147ca9514410a2e148828b051e2dba519c62b0c3e2a5a30ec61d0c5218b4519509f80763b84202509d8066426e02a8076a13301a42175097809a040a84ac0d502053de601a8f788ecf0fd43b350938c621bb2848ce511ca9423e7ed908d9c9e022a816c04d205a041254ac6290c5a188c5184a21944218943158a94944328943108a20a1171ddc04b4f6180aa3d843bb50898332165a843c16b20e6421673a854ea10714a42a850818a46127c3d6507f8ef61de43f58803080a131c27385a10add15d602e841e8adf15bc2378574a0fb39cc2aa472b8e56160a83dc1791d29107602e841c9e9714e40d685968aa73d2c07a83750aa541e640d8552a0ef206c2a745c78b8e054a83ac02f00aa21340558eff00ea0f2c08782d3046e20a2839c03702d60252838c057083941be0b2906d8076025232dc3f5007613b40b580950eee1dec3be87910fd639cc32d840a8ceb1acc375466d8cda11c433a506b886e10ec5955069864a183a833c6f30b0e3a2a832c1e907a61cd41f982ef05ee1a1c2dd822aa0c714e40aa42478056091c19346f58dea1bdc2435061801a006c117445388a6018441c505f886e131a82ec3f9091e121a82dc6f30e394166077812ca0af193433850558de61cda829c48d09a13c362918f0c8fff02240cf852b0ffe02aa828c52d209f12ec2434f3f80a23cfa826c295012d412e25f8686906313947e548119062204477bc5ff0d5e143a23cc4791dee16541ef873489d7015c29184eaa03b1eec3e447b7a03a3d222e9c2630f6e))) (q (ReplayFast.packedGroup 6 0x32e45778d47005e016c14982971a063b146bb405b80e6215c02d88da86a3074c0ea88b711860d3e4518483012211ec65c8d47067a0dac2cd8ec11181081618b800300e602441428205220a21c442a81d3118632e4577802f00b50816142910f04090c5e042843500e6003c00b806d010602a4142910506ce0e6c1d183af10fa2204428886d07820ccc08781310f321f5c1a740a9818a01b403980a903ba075476f83171102214443a810f0666052c09883670ed61f8c186c2e307cd02a606280d103a602a4242847302960ecc0c2819b0ce6440a0cdc33b0dba086c18a414b9a720a346a340d180e6121423981df10ea34e414682910512351c6bb8d03074e442a042c003037e07240688871111e052c062819b010a21d20cec4431b4d066e1429105221e1d5c44e414b800606fc43881c9086a023423d808f0296085417982ad20a6032a0a5c1bf0392223c001887101a221d404280c9098a3592042c08f1a720b544928878800701cc0cd8251001e005c041800310a20c34442400383aa000c0cd808512721d747f0893e810b0944007801700e6066c04181d500060f8c18688610eba21a404288668007052c046808f04a2003c00b80730336020c065800301a2067442d891f061b01c4577419d83a60bbc428886d110a21e4316810f00e21e7a0cdc30d0296000c7f2819b03390c5e0e481d5078a2202186c0031a720bd411e81d511021d6c7f08898847b3f843a2419d90ea07540e980a991c202a446d419b886a0944241809108f60a1465c8d651a7212840628aef005e01547a187770ef61de4728883f0ee6200c0558e5b1ae601d42638199033606741598237066a168418c82f90b2e422430881d31aba38fc21188968297000c067c0c91a7101662e28b7280070b441288fe500e602340078017011e0b8417282db02960b2c00180cb010610d406780990eee394411e84a11cb6001c0008058847b10d46fd844f08a6377470a82338c4a2dca067c48508f6129c7de8f5680070b9406882db05c23f9406380cf000503460df81c71101033e72a8aef0f0a00bc7c8400381223f9417082db018e000c11982d1011e0b940a582cb0cee120c239847b019e034456a8ce319da09842d7859b0d6233ba001c00309522b540178f83109908ce12b8aee81a3052c7f282d105f602341b3823311b60aa4157822101a21dfc3c58467109108ce1b3833903c70f3c1f9414b91ee074c43c40cf802e031c0678e2d166a380c1308e290223114441c40cf8b5e094406786a91d6237248878745074a3b32067c47308f6134421a845108aa370468e8dd5221e0c2c1868b7312c2171440f405b9fca026c3bb8e510f460164003800900b6066441f8483011e0444067823303c608d411e8d031cb635cc10a84ab10e222ec6bc81d505d21fec16440cf80b23f9404d87771ca21e8c003800900b6033c0ce82fb0222052c19987d10f821f6402c800701361ddc7288fe5069e0f9469c80c91aca128418b8e5a869f351c1a9910f075e1bc444e431787ca0af469c80c90d3235920a5c33301361ddc0678e510f46001c004805b033a20fc3bd87950efe1f742418473029611942948e5b047a1db43cc812d01ea139c6b98d710b5a15ac3e387070722351a088c87503aa2384054c7570eba23b447480858db23b9a02dd1070291016604d877b0eee3f9403980a900b2215c43a8111074a0e7446d83c121fe021402a805b019e0ccc2e74085909e02143b280cd028f340c1858c5a819f1e8c72880ce8223016443a884f00e6215c04d877b0eee3f9404880851972351c41f8d7303a6236c199831711ae0d3c0df88a5021e051c3b2805502210c5e241847b1d8224b418b405981361dfc17d808d00b20d441f182f507460aa411080d11a8d0d4602c80a906a20a8c68145cf9d5604c21a8c351110201640548d471a060a6c1f28d3886a30164054809b1a060ebc3bf82fb04420a6c6a38d3907ca0342088c13100b63aaa068c7dd090a11cc7c3839280b302a404d808d01a20ac4157910504420b4417a82e902221ddc7288fe5012232e46a38d77107e35cc1a885cf1ae21c340df88cb12da24c448083c50c4a01622e7c48308e6173c36f85ad0ad5173e77388b08b930cfc18943518eee3f940488cb9107e35cc36c83510e3e159c241847b0de606fc2cd4351890611ec39286f3037e0c5e0ea859a80b30cc411b82630f6a1efc3b682bd0336016478b411185a2026c3bb87a31ca23f94039809110a22204438889310f20ccc11b83c30c4a098c3dd8cb90632033e08880ce81a302a4046910f07460ebc06882ad042a08844388881113a224c32e82e51b51034614c8d02815302a488780d1040b0e8c1d788810eaa2272068c0a910ea443c47680d1074a236c3a88ee711d103461d288db0da61d4447440a981361dfc3d982fb040a02a443a80d10b8a07bc239800f0ba235e473383171aee04042e784191aa903467f2809b05f61dfc3d981ff040a02a40398857066a07bc13c90ff11d2189c3608875109e17143bb87a31ca21dec2398091001e023c33b8d470ba20c4418b831d06360ce4071810106ba0b3c46d841911be235c46888f31aaa100c1a8823705b2172406845d18b8a1214239800f0dbe1b6420c86731aaa173c6bb4279867e1b4c18840a9812202a465c4239894e3ef2054c1ef090a) (q (ReplayFast.packedGroup 6 0x225e00a8029044d224e182822886231b74188488f877205dc1b248858d661ae42fb487d900a155a43cc121064d2126301884890e31d843b7486d892a1c6c0c68ef290d3101c433cef10aad219618582288237047c08d46b1895a1ac23ffc4a90ffd21865c68a3290b711148504857805e40d21d2c4a70749051e73d814690ab00fc853485185223a7230ec61d1445213e2208f7690930b0c825484580663dba420c0691ee920de14d8f6a90670fd47cc481f807e3d32406c04321e115d62538574900f12dc54b47e38da2424a3f0c6191df106ee25e81bb07ba02ca1a9c3a706a51f6602590ca8927124c85f45d98ca617623ebc49522011f261fd84868f8f14cc7a047bf9de2101a3ddc53302f215c208dc11b0a2643ea3dccfd90a011e7e76781028f3b2034342478b8b5a15b23b2c04d21e51d5e01d8fe720e51c9686e883720d91c361fa88228b3b012c2ce444f82fe3c0a022c44f00891b8e29890188dbf015c7ed46c5893a10fc86c46c382ee0d5c0d581508d8306b429c817702a519763268686884317ec21085968c733b5c7a8434b86961baa313c2a91ccd17f6159884c8ba31f9c3f78e510eea41d22e7c559090d155e24f85a3098d1516788835f0ca219c2284c3fd1e1d131622384c489a712c426844c584c20e7473b44a381e22622242c465098d11ee36886e688cf08e43b7441d87f213cc2ab8f2088230fdc29184a30f2110360278f3c87cf14e482043c588aa414a1e1c49108aa178c20b43b18a9e127c7398806875f12447c243ab8fce1fbc72887751cb60b6c03b43a5887610721d1c4a901550e8602380a2873b40a43f74399888217f21c8c4b50976182a19bc55f081a140a196c49901450bee06b815085eb0fec0358f54859710442fa84950a110abe2bd84d28517121423d808f12fa0b2a07ac2f512d20a2c07a88c705ee0aba07ac0f5090a11cc33782f512d20cdc3ad874d0c561d643a0892912da25644b890671c9a0f4c379905512a622b46898577022e1b0c4a442f581ea12142398fe10cde0bd44b683510d9a24a43a4875f12e2256476086f320b61c7c2b383b685eb0a2c17a88c705ee0e7217ac2f50c2a03d44728fe112161b141c5828b05a20cb446982ff0f921d543dd892904c60bbc11b88fa85eb3a141ce428b81ea1214239866f01ea0084007828b000608ba145c003011a03d4472828b05ea24a417d8399075a2464449890b0122003c00f81d7038e219408188ad01d6051461d42fb85ea24a417d839112d10d3e0e983bc85f70bd449480f511ca0234010800f06a20d147f08d390dd608bc359828b05f60b5c47d42fb81220f3c0e9836507790bd607a88e50042003c3ad89691fc208bc17182fa81eb03d44b482f5055f1d6c49440f585ea24a407a8091011a0084007801f011e3f8448582af069e397445383b5063a0c6c1a488651126040c16488c7045a03ac47d82ad05b21c6c6328c3d02ca2d3a1a7c96d05ea0e72157cfe1090a11cc0468021001e0abc154822d0692397433542f581ea1214239808d05ea0d3c4b48351068a1bac36883a10cd60aba1d0c94912da242c24184730122003c00f839707522464449810b0ae6152c0788c47038e0514456434f869e0eac1c8c1dd12da1d3c4ac434f85ea03d40468021001e0aa4419822d03ba246478483d307210bd607a894d06720e8c48c83f307a607741c840f585ea24a41d0896d01ea24641a782f512520e943ad8968874b0e844b682f512520bcc46382e905a21d244b888fb078608dc198848508f61b3472e88a70dce0c6c4328615059a1a1c1f386310fc224f43dc807104cd0e8617a839d8eaa24a21cdc3d505f10e464b889590906024423d81d3038e224c456859b028a15f4676435386721b641884351868a39721a7c3690006242a19eccfb1a9a2dda199c091011e2f340ae8bd8862f1b34373430d8122151217dc08d1d3e0ab4472423d87aa1a220a3c021001e3f84741822c82633d847a140f581220e847484003811a000c5be40d18076413476b8fdc80e7058c0b48c4480070344039800302b63f8487f815d02c604c407a8d470e36051c102c2951aed04c624184730ae207240ee88a881eb000c87f81631fc201cc6a383b1114a23a40e48eba81a3024465c800302ca35c2039c00321fe05940b1819902b601cc2398d47067a35c477983b108f6120c2428473001e007c2d68ef303be166c2cb856d0db20ce41d38ec90de613647e490650d7d02a62d681de80b721c431588988007000c02d80a901a221c40ea81d3047903462428473011a08541799105055a0ec41d78885010218e413f40a98152016c0018fe500e622dc438885503aa074c0df88c311460f14199810f01a20c343f0879d010a04c2068c367069d02a607a81bf0152016c00180d11fc903d602d80031fca221404080d195de02160178055201a01da02dc05b062e10d417d84730122003c65c8aef005e02140c681851ae2316c83980cd0ef61e5407a84e709da10546aa4085862e2bbc0488cb900b60814042800300e60234047887110da0cf41a880cb0b5e03421a8c091197221b419e80c907de359444081df1e8613142d6877d1ae239cc3aa908280b7081418b848508e6016c43a8aef029603246a38d6505260a5c2248d031aee3dac6ba405b840a0c5c0428003090a11cc04881d306a2) (ReplayFast.packedGroup 6 0x5c67b58bf8823b0fbc0c285c5050a038c7b5803b02e202543bc88030f4e04741cf866d0e0e11940fc80851441119601d80950ef2200c516803b012a1de4401877d1ce61dec3b987771ca202147fa887d04a2049c0cc82f903be0acc2d0884d215611942a88d22873f00ec04a839f15ca4314692411d807602543bc88030efa39cc2e2828517f219b43838bf317de16a408e47a78b8a0a147b588db17f204541cfc1f9010a2bda0b8c3ef030a171414280e31ed600ec6a681710f4e204c3369049155a07d40fc8acb01ae3d240ab8199038a0e7c08384e7080a1f9c3f787eb1ca21dd4402887d14432bb45108af095972b2c01d83f5010e015403b87710ee61fa40058805080a135c56f81650a8e42ac65b4adf9ace12840694aad80763dac40985c5050a19b482483ef030a38e406b8f4902ae06640e2839f020e139c20287e70fde1fac7288775100a21f4516cadf15c628862d490aa90fb015451080770566094417c48139a1207e46bd8d6d15ee059402a8cbf00ee0f9c3b9887d1b011e9e14281850b8a3dac5fc866d20921e9c0fe81f917de2fcc2d4816517a2035c7a490f50d86055c0e4826f10251e9e5f28aad17be2f8c516864d0b520f9c06b8d0b0d862f7482a8efc82e317141428f6b00760fd404388db17f204540fa81f91ada2bdc2508bce822b3dac69640d380aa01dc3b8800b152a21c408a817101a61e9a6a6c285030a17147b5803b1a9a2fc42558d770cda412480781f503f2407c7a48199152a1a64576501f80760fd4043901f15972b2c0b28af0a03f12ac4388699196d403e2558185007638e406b8f4902ae06640e2839f020e139c20287e71ca202ac02a8ad89c7334140b28ca69a9b17141428f6b00760fd404388db17f212ac68481f503f22bdc5e7c871152a353465f4a2d979e05945f1472b895614ac0cf872a90e3015454a8077028621c250cca2d0e922862409c39f14190abe2ba90ad101e395411f8e3910260aba806cfe10dd61b3c116500b87a61a227cec407080a17142738f9c9fcf0afc7f3417d82fa3d227f6c36507713f9e16083269fcb395433e85749fbb1bac321447b88f60d327edce5d0dd61b442b94f13889e24e478989608c0b00ec798830b0eca17140128407212e1fbc09387751fe901960328604964f110c21b8445164d3f660b7816319cd3f5629f84869eaf05cc7ab4555853215527e4cb350876380a7decb33087638027ddd06b0802428c5914fa59f4a3eec21c8b229f772cdc7d2c4470876381273cc60313ae4264342879d1cf13e8e14c82f88dbb1b744bc4f99a00a14542194f978b5238fa7c8c5b1091615c27c3c1691b9d3b467688c9c9f0b370c0b48c8c9f07148c2a64bd597aa05745e34f5586163d527bbc39f02ad3dd6012801302153dbe3b8878520e93dae35080c91ac93d862288fec9eaf035c7a346398c722cca7aac6470ec93d4629690889e9b2f2431c8c2a9e7b3c0479b8ff4914714cc87a88a29e630a6443248a3830e013404885331eb2035c4514f218b8a3f5278bc4471ad50aee25580550eee1dec72887730156396c15d80749e1f015403b825105f20acc72d84a91ad13c0e14c890a9df338442768c869de30acc17c4edf915a056276bc0c515dd17a62f486d9045120a60cc81de8577043c1e582bb10513b363bc87e90e49060629981810ae12566185895892c305fc4b04ec19d8234e273ace750a313b067608d649d8b0a241488d2c9d831a946bb4ebb84863b0a4a9c17912a515be0c3856e9d5710ec41d40e781ce01d274fc2611cbd3a761ff81e900553a6636a85f89197200c4028f971195192e0c6856e8c9319243254e8381b2140273ac4d9020938fe7c5881b0a5213b40b0854e9c6f0c1c0834dff864e08c4372863e9b7306a483d4d4d8332113a13ec4d904fa040a275c3f50fe213ac3c84647804a425a252c647094a1eb2689d07d0fd9342e24e88cb216933ee30484329197015c24e80351006200440288cb0fd21fc43b990df080e43647d18076987707a42e14bd98c0610ca5c6c72d0e092dde0858b4f804a08ba073c0e70ec120be2da882f0bfd28ce394868a827b04f45194b218d3a38ca55bc27704d60c9a54bc17d02ad28ce1839096944704d406a812493131a7c3488db892fb1a743558e3692e30094113496d858e212a118c26d046125a606d815892c314cc2b946058c0a3a620bdc0d702f604124acc0d702fa425a4a9c53302a9253680f84868f8f1f1c21c844716411f1e6ff843b16610bee0bd82fa892f125c3e34949918e111449ec443166d21263268848927314cc8074931844a402a496c0111e6124a61388307045124961498d00923339d404d490b86160614480c3ef077d23ee23784810ce123de0d4815491e713b483b8f8a91db136428048e982c605a455b48e59a160a4c6a748e182d2352246fc29d11b71c6c33646398c723e2a454c4950e3622a446bc29d0fad234e24a8fba91a3125433584810ad5232e24e80570b79231e70a84471655230e59784471c3915561388892823b15442aa84650806131a08cc11d0232425a03cc445009a08a41178251004a425c085812709ce01e47a290de91831b6c28348b781ae05f445b48bb81ae22de026830b021522b629e8fa4915312042b848a588de120433948a383560bd47a3489da02615ca44cc463085d)))) (q (q (ReplayFast.packedGroup 6 0x1ddc1fa8087181a01bc17e8005000e07cc772406f823a0a6c5f0400581ce07fc002806f01e5066e24a815d02d203b45e9885b0dbe02442998fe9181504a624a803b012e1dec3f58829080d016601d80970ef61fac20385c50ef2200c84f811d00f23dac1fa82d1053a236c7a690ab00b2204c072c6c7012e1dec3b98777010e07c202cc5e90b522b1a005c079023a0e6c18a8f6b05a2002c02c8dc302d203945764059801601e408e839b050a066c4198d6680170e6c03c811d062a002c02c40e995d20a4c56c40599066016457888331ed60b4447080e580760fd40944059850a047424a805901ca2dcc2e28e670d322be2072c16915d101667b5803b07ea0b4409484a1007601642e280e5080d016608e8495050a01e43368e670e2a0e7c13a82291d921da4189400b873601e408e831500b220cc1f78b3310660a1401d83f5010e01542fe815b08ca101c20280ed01d23fd44fa87710566002c17c81f504ea341218acbef062a20cc5f98495050a208c5b988298b8a399c414485b8d32304a411c16917d10c5641982851856066e1f784950e36237c0c690d120ae1784480819b062a1da617c831d10b50e6e03c8c5a80b3237c02c839a8bfb12840428f4304a21ddc17c8e510bf9192624a866d11f601642b844eb80f22f2211ac49d216a127401d80871006200440287790fd21dcc7b688cb080e101427586c709d219220f8cf3d00aa426c19a80e703e608d2094cb73104602543bd87730eee1b1c0438055010a3fd407381f90251039602a803b07ea021c3f787e90eea3dbc7fa909b03e203943b44129825208d2232c0550fce1fbc3f58e510eea2014232489d81da10123e4d0eb0f92117a03cc0c500f121f625785ab1ea121c60b78b0a80f3032403c485b86360b3a03cc0791ac9151619a8055109a02ac11b85449063077417c407997e201e407185e915dd1f062d485a716791c9e39381528027009400990b7039a042a3c5c52d030e1e2a321c03b02de24643858f0c8c2712042b945b78076025c3bd87eb080e1de440187770fe2394484f80d3215508d611a85b70ba517a6780803b2189151608783cb1d59135e7b58b3887af1d5453d40799aea031408e828507ae013413a85e521a2412411589290bd2079c0f480791cda1f0203cc28500f204741eb84d717e22bbc01d809501c643146b244d784ea43442f485e512523df40ad816302de01342f2822b03ce412426b8cbb0e4e3d2226bc04d0bca08ac0f481e7005200844969049092a3ec44698fdb09ea18fc32184d70846184a1ebc0c900f20a4c08e8bf100760f5c04a8779124a2b642508f6e87af0a4c1b3828502c605bc6538d051272113c24a83d70a8920a634c8bfa8f833f7472e84510c2618fa02cc15b00b11e9e2d58f2e8c0b035c0b9810280f3032403c44d7a09220c21cdc03b11be171420387eb100a42ac2d088a8823b3dac6bb40d39fca0aba03cc0c500f2352c03c80d3181a2c2c13a82851b86128401d811d0736056c04a87771ca2213415981d305f10e6e14281ef1b8600ec7ce84a10ba1047609381d71de227d2069c0791b862fa41cd8ae90942038c01d805501a6101c42d87e70fde39443ba884d0156430c84d40d3894200ec069815b012a02143bc81f91edd034e14285c520921284071803b010e135c08e81f503f2021454a80d302ca06647a48cb0823b0154250803b1a2a3dbc3bc87e9012a41bc2028cab0a8e04747a444d78b8a0e7e14284951cce1a64472439b89423dac01d82d11a2e2c4402a839b080e216c3f387ef1ca21dd442680ab213608dc1e5810f04b61f443e0869905790e6e25080e300760fd404381f503f2021484d887101a61dcc66b880507ce155c6e841158b42131a03cc11507360c2c1428f6b0076061448583ef076e1be41cf871b09ae01e45988e1b0c0a1e9c1288771010a1fa40b2840519d2139c45d4079830a0c2c01d80790b8a101c3f787eb0eea2014855887d0f4f00ec3028251213501e603c8b3689af013455a8c29186201e487785c501b22dcc84b810b02ca071426d8f4917ad0e7e0f7828500762d0c70f8c3700f212842e290271edd0e6e142830b04ea013411381e7004a06141f783b7212e0e6c7674115822a3dac01d818507de2fdc1cf84070fce1fbc3f58e510eea201426b8d6b0fd620140c283ef2156168445487a689af2d0c70f805508cb3fd425090ab0156049c2d08828873f35ac1cf85c507de0614142803b11be135c04a8779100642ac336870708ca07e4042887d8b522cfa26bc1850b8a0e7c46f8af50942171414280e3007634ac0fa81f915962a540cc90491e910e7e7b58d8282e31c6c24a8672822b045401d84070fde1dd43f38e51050a2dcc1f7817109ae0e7c3d38d6702ca32dc57683e71e1d1e9e3f588050fde1dd4142803b21561e9c15982f904a2426c409c5a915e11e9e25087e71ca2213457744d7850a3dac6b683ef030a1fac40287ef0eea1f9c7288f6b007642ac2d08af71fea43f443e417196e600ec20387eb100a0a140b88bef073e2fcc0b2855717a20f9c5fa439f830a236c46b871b092a1784240889c823b42ac0cc9036822b171414280e31ed604747be87a7073e0a142e28f7d0936038c7b5803b010e04540fa81f910262bdc2a080d387ea015406980770ee21fa400584d708091e9e14285c51efa) (q (ReplayFast.packedGroup 6 0x1f1c58e457d805e3cf22bcc5790afa27a42bf89f08afb15f42bd89ea8af326344c58579131d3c7649883109e1f05ac42b4e3982ca38e2785c655090d3bf621f88e683e314b40f846798cf24362778c79d20a93bae0028b949dcb00d47e98f009d731b9c73d86cd0cd53ab625087e70fd639443f88805101e42b42bd84c69d2f39443b985451dfd39ae2b0850295c7023c25f8e6a95b73a5c6888adb15c53a5e74b8daf04ae2cfa74bc25904ba2c0a737c4ff092539b65388369150116262c490168d731af435c853e8b8300a40f686bd0d7217047ea4a318c3e28c2517c3fb1cd9186e315861b0c4228ba736c4ad090d393e7d28de8871b3acc0158429024614720c7c18f071939160cf8a94898b00d42624e3980762c44069c70d16e61de40698e389013203c404800a9c73200c0054e1f8a8a01d2709c64d09763eda6e8c6890d0a09343074d81809e406420b4a21809e2882692c4771a4935b605f845a9ab73f0472790a8988f05ac4734a4780ae311a51bd089090208e24c1c5ab108b12bc268465b8dae3a5a251c65b01da128a32dc98301de26ea2f0c0870a4612a432d40d38eee1fc472885e101a50e861638e44871b126415383a087132c440b290c8870f426c3b887e910890e0e1c18387071e0e2453643878706291c1c68a3687070e0c1c3837f1475299e19d832686ef0ddc1b8838b0712273a1bbc377136e0e3c533437786f20ddc4e14d4d87160de45314d4b8966134266bc5b109a1132e26585b2979f0dac1c2837d14cd2e5e2478bce91c32384593c25715b7098469548e1961e096456d48db85122e5a136c8db11c10196136806492fb1a944be49898d4a26223e3cb270f8d125e048849690af112442b4a238bba335a3dbc0d70f6d0c0e365830280bf017c5114d438da223b251fc29b21a1047e08f9010815b129c056455f896e28fa20ec55f08391c0604887009a6301047854d2587f23e9a120d005048116f622385bc9a2f013481546fb8df6121a1ebc3d715210abe72887f1055d34560cc907a9a17128402a9037216934262bd8dc687c31cc41f583e09a0f0f9c66745e18eee1dec3f887eb0aea185c20345b7886e16da2eac5d50bc1206e203881b0aa133a60258a2099af07a465fc6070b1532ee12b909c99573dac76042018066080484d4ca78fbe00345104c47893a10fc8224c298f3a0b22612c6031fd2304e342879d1e59303621d82388d6b1af435a850489a711542694c0b809e3dca5fdc45109a52fe67f0810297cb33046c7819f17f92a7e3ad8a9e97c71d043a4873d15092a7e3aa8a9e97c3362c6d184ed18c52f76175834103c529163a0874914892f5e299817f0ad9237e29e88de8b3b124c2ce86650ae5039e01880e697a740647204bd18f0a1fcc7f24bcf89f61e2a5bbc77716210aee3bb8e511eb60aea54dc1ad20f528d62d5852d0e36064c2b849c582ca3d0a04dc02f01350bfe1a286cf0dd5099617f901d04c90c0e19780ef0605218651a8861138a26dc1b589b8938b0df41b889c495072a0c5bb8a7f0e922a6a5cbc2931a612dde3a3875f150d2a0e3ad87590e822a0a5b1c5a716612d46026830b045d2d0e5c98b5102c22d8a59ec5a50b4e3842598ce130b5238822c5c64f0b8516162c58585090d2c460b280949617058c146809a95ef138408f80e0874701541d14ae58da21baa56fc64d1ab52b3e03384b9085d05263d28148959706247f54ac78942213255ec0b900091efe22287bf2169192e38d864a955b1bac31f4a978c9a12548284a2189222882516c505092528862f1844d082d276e26180ca92731124737492580762dcc04b815b20fd246624885e30cd5242e24a8fe891d30b0c25f865c91cf00dc77548e593b60dd44e248d3854e0cb22f0c5e111a5236e22288da91c324f458b48df81ae0d6454b48db889237a2468c4f709fe3f2a465cf7120e120f67e68f62849317845cb4245848a3d94124822a907717c4248840c8ecb00bc185804d00ae20ec03a8251024e20f43b248bb84ea17ac79848a983663cec2f58460914700bc03a8f372065216e230810c89d7125427548298b8a2342371c52f0dc50e6602b839890470a742f188da902700cc12e8e5e8f2b00e4821476991aa07ec47347259a860a4c67e471982ba334a037c06f1a0d1c4e75c816302de311a02cc03b0fd20164203463982b2054c0bb835e8bfb151c64944eb8e360602232c7130e310e7e1cf835d14690e7e4d08157134a3c441c089ac873713d406c810481cb0c2c0724315892a3c72123c8e9159e057455e40e5809a03920fac187114507c6245887d0b561ddc3f38724833708a44968f76825309c4134832681e706ac1ab895281cb101c20285c509ce2dda03cc92d0a4d01be1498d4a800b00146ba40598b8a19b2005c49d20bd00160628004800f091c1258326800b03240028b2b000e001401d800b012e1dec3f58407213e01e47b583f505a203946434007984a0016005811d00f23dac1688059000a001c0378639000e2b12037c03b012e1de440190ab0b421dec3f584070b8a1dfc3ee909f09ce23443838ac50d3201bc14d8b0b02d22b8417e875f072501be24a8e6715f1001e01d80970ef61fac203909f07ea03942f44005801601e47a68ab300160474094811d213e00ec04b877b0ee61fac203805909d6066c3ca877f0f66) (ReplayFast.packedGroup 6 0x2c1a251c5e50cc2198c75c85e50bba08743e48015001e19842b284a3096615842ac870f0c3a12e600885dd0bca12e427290ee8973109c834851c89670e4473d861c894716b42d885610ace04543e4871b044a013402180490be2179433284b31d2212e44308a9d03b62e0462e80ff0946277225ccdc719aa30445ca8b0f1ab631ca259c0110ace156438d9020822b1f2400a800f0cc2198c08a8d4b0966159208ac5e51cf61f24387871b03760134021821d009200442f88a57097e12f425c857f1eca187408a856120ce277c5da8c971b7203fa4efc9e113be1d0c4f24a57802a003c2ee86610cc61b544e6c7e5090d04562f285f1008615fc23b849b009a012401680110b8a43bc272850d022a232e5d38aab11962e8208ac57f093604542f3cdf31bb2378c6df8b1d18fe169c0b48efc822b101c3f5880509362dcc0ad8f85022a179a3e4c6d50cc619842f285f1001e010c2ee87e50f91206e6028005183d1cce3a3875914ad117625984b908b90b362f286610cc63ae20ddc1bb0de608940218015001e17742f885e50cc2198c33286d521de0b3439989cd0a423cb47d287e50f9a0f7439083b7043a199417c881a970701242f885e517421aa45c14ec5809217945dd86a9170d206e0ad8435009200b433086630cca17147628b7317622ecc2d2881a9d8b17c42f28de90d52362a4e6c4871e8212c422e42cd939a40747628486837706ec379821d0bba179433086630cca1b5483f90ee83771bcc2ee86610cc61b540dd8731209d06ee3308663002a003c3798043043a01240068665059a0f4c1ee81bb21de0be480e80caa0ff1ccc021804920fa41fc379800d209e3a2c1ef83dd07420be4065507f802a003c25884871e5a0c84307879ca0fb003c00684b7085a137c7f4504fa0aa00540078735139a413a80bc6f7202d188e7098491082d03d607a86230c4224fa83bc44d13ad41ae37986cd0e3d2d8681b8b61170d419e2b48f66a06b02c4164489586820bc41f948738a5a15c242cc2611529152600f800f020502ce2a480ff2069018e03180b286ab05141aa40f181e203b442c46c990e621ec0fd889484cb1b240fd8264a0cb03b46494355821e0d52126c685049a1a2282fc4910be219ba82ec0390526025a6c0c4911b01416e2488414a0b319343424f2b89ea3caa4d0c3751341413624a85090fca2b8a7ffc5d515c53dfe01d90d68c271c6c3eb8fff0c2507a63888717075e17c427b81e91efd412e0ae8cc4901306644045045819232ba821c4f3129b1f944a646e38dc62292820c4ad08a2414a729d0d71ca639924fac2d713e93c7e3f284f31e3e417281bc15d02d633aa81acc9302ca3112811c6610cc6121a2eac52f090611dc2ea4e13a046384a7f8c53b21dd3dfe1518b509ef71c4438b85089e43148c3848ff08f4711141d58f7e8f2f095c01987928aa7033429484ed1f161f9c3f687a30f2e39cc2a94eeb86420c6c140481b8ce219bc38385c510351f6e01d871b0fae19ac1428f2087933bac6df435587920d540d287ab0fb5206624484128a9b19342468eb8890b1fb43f58e73100a12142a6454f89da0fd42a7881510321e443f586451ef6207a819c03500ae01dc30f86c48763168c29183b0a057160c15987290d110eae02a84a1006a11141d5502989be163c29f5027a11a42a2295ce8d09250526854819f0a5603340a48784a03f1444219501d895e14d4243501789be43ba7ffc4811ffe404a7edc03b1fb540462468e669ebb00d47ae44c580aa13127aecf5d2135403e0358609085d157625f855c9fbb1a7441786c49fb708e48454fd58dae3f4e26d85048f27015484d87831cc915762b1855d0ad21e4a46bc64d11ad107627c841c9f973dcc006842c88cf015c23380769f83118c7af45cf8e221afa2b2c5650b9d3ec61ee86f320aa0b343908a970e3d3e9e1a28ae49f4b0f4c796479b8da20d2a181c3030f3641625b7c3a707e5172636985c88247048c5b7412f822604ba7cec5610a013dde11c87769ee3148c2d1881c9edb394c1d14f4980aa3d22544cbe3153e2a227a8c48b1305226603384b9113120ae4158f009d3f00bc74f4f4d805e025c79b8eaa9e9339446c347df8fbe003422689d708e2195420a841709b2175a207c40f0a053cf61708dae8c5318a44cf862d13c118a6315862913313b86699829116f127de01d8ee1081527ae4fb89eb13d927de3ac875313ed3cc6382850899f333e45be46138c261f5a4e6c6fd1cd11f1e5b28b9d02c22d4a2bfc57f0f8e27325b0c16116c13b1625a845c99f33b1467c4f2f89da31122a4cb590a922ec274ec491083138f62128e9c9b9f12447a74cfb893219aa0f4c1e90d7d33d66e1816d02ce310a66fcd8502d231925b5cd8502de059c5b04b5b88d611bc2cd4b3d9b8e169c6e14b31967a2cc25a1c06b096e33ea4f5c74d13d526365b68b9502ce2eea38cc46d08fa15b2389c98d16861c4c0b58718968726345a14b4d82c605bc67a49e79b7e2c3c2228eea939331cc5ca816b1b9d184e2388612935326a44e4837913cd2a761368de3146309b446349f199be36fc0b18ba093d727dc3ac89ee93d327843a089e48aff1f1c2bf8dd9087e378a306c2f50c19263e09c8462931b26344c78b4d02ce2d6a4c7c15f16d526360b48712931716a46e2461b8c3638f45188a9c8aff))) (q (q (ReplayFast.packedGroup 6 0x174625886951745156602185f100922a940268b530cc20b3400a800f0cc6121c24d8b651706033405e9027168d147608a82cd0a3a0324762454f8992121a28ec04d00922d6416681bb086a0124016870709da132c35480c91711132e29185a521a912e600a800f0cc2198c4ee449b8dee3fc221cc5a519150e4681b8c4118f90b360dd80430be2179423141bb843a14740dd85e50cc2198c1c8861c837714740268043093606ec30782cd088e10e425c8ac0859b147402680430be22afc22084b918ed06ee166849b0a3a06ec02185e50cc2132c22384390972153c34a8b2889970b3424d851d0376010c2f885e50cc212e42a784cb08821a5458f44cb8a9e1a546ed42cd8936207c28e82cd0b4204540268043009200b42f885e50e0e17142ac860b0996111c2e88b2c8c172a9c2238b988937207c16685a1022a012401685f10e0e126c4c1860b17322eac5d684ed0a4643524c1c51d037601340218049005a17c42f286610b8a2d5c5a98aa1080e12e43f38b550a9e1fc41cc8b5e8c1f0b3408a85b28937207c16685a1022a013401685f10e0e126c265860b843a14740dd85dd0bca198433184b90a9e182c30e44cb9bbe31e44e28de08937207c28e81150376010c10e802d0bca198433185c5080e1f9c3f884cb0c3a17ec4c1860f1196153c24d8b2d21b237f24c1c81f022a17742f2860b0972359a30eceb90c39153e25888ca899717145b9816502de1d5c0ad86610bca045416681bb0a9e183c26588cb849a3abc342454f8a3a1a54166804d002231d42a78c4a903f0b3408a84c30b65153e38890ef0a7607240a9451d859a168408a804d0086012401685f10bca198c33287070b8a207c465854f0a3a37c459f8e35088a101c24f8ff28a3b1ccc58e8ac91682127c28e48cb903e04540268043009200442f885e50b8a260a40fc2cd009a012400a800f0be2179433086630e0e171446589cd103e2ebc4eed01d095e1bd4877481f8b4216bc6468de302d613b4689881e939b04542f28e2291970b3408a804d009200b42f885e50e0e17144658e228973003c00686610cc628bc25684b8919716842a788cb1be631fc4e2c52302d62072465c757192d153e5dd8b5d17422ef429184ed21a6207a28ec523010e05ac2a742cd822a01340218049005a17c42f281ef0cc6171416688cb0a39210e70d8c8d1bc638742e8c16b09da148c2b2451d918614745dd8b5d17422ebc40f8d4b09a21f9c5a584ad096239445d38bbf0192210c5c5451d938a352c268849b095a12c428e8df11862383421d85d08a3b147463f8df7183e376483987771ca203244218d908a3b1d5c28e8bcb0ba3101c2e88ee4938b386c64687571bc5232e1668115009a010c024802d002217c42f285c51196260e5da88c3130637a4222875716e6059476886c11891260e6f88bbb193a11145b9815b1f8640da465c70711861ccc6f88e35088a127c20387eb100a169c26347338e662d745d08bbd09da207c22285a309091cce4658df30e6631fa465c4450eae101c4338ca091872cfc5558b1d0eae2b223e4c4492065179e0dd86610722179a399c16b1ee1183e00786610cc641f47a086f721dd179e25d86848acb41e440f455991863782251c5a510390b362f286610cc63ae416644279df23772166c04d0be204542818043043a1794331861d0bf61564213826d059a128c63d85651bc90e4600a800f0bba179433086630722121c37a85ad8a6a43ba2b2c04300920054016800f001a17742f885e50cc2198c3838b17173605ac7878f711baa379c1c884870973405c21644a3808617c42f2826d022a01340248015005a198433185c5080e1fbc3f58781100a128c6498b59158a271434b8f2f0aae326c7318c94894713b402185f10bca09b42e2802d080e1fbc3c087e70fe2045402486610cc62ec459986970d8a3d0c42a8e271c02056c81b8dc520fa12dc78c90ee884f140c2048ddd1c22321c27682cd943a18ac5464115808608742f885e50cc61f2425182cd084e18742ac8115096709b4204ca311bb904562ee821d0f920b34213861d0bca003c33080150cc61b542e285f10086128c2ac87e5090e0e4424d81150e1e1c6c026802d002212e427390670c5212cc2b284090fce39443538dc302c605a45e38ac31886015468a80aa8acb1a9c6e1816918f1156626884ad09623d92259c04916f9109e16684a3022a1f24387871b037601340218049002a00b400780110be2179433086630b8a109c296898320a2121c24d84b50afe43bc70a84b320ce277c2ac8ba11b7e05a463f44b38afe15b4272815b0a1a232c5b986991bed109e02185dd0be2179433086630daa159421385ad002a003c4e64427802a003c2ee86610cc61b544e6856509660b3425181150f921c3c38d81bb0086012400885f10bca11dc256842721de1394833902113be15644f845658966045438d81bb009a010c02485dd0be21794330860f0aca3d94126849b0962179c2acc9dd176912ce16684a3022a1c3c38d81bb002a003c2f885e50cc2198c33287330966121c29790ee896737a40218049176a156425984771d9a126c0f78f6f17e1277600280ca8bcf179c5d047338f92010c00685f10bca159421785ad895a2a722b2c0430be2179472745598e6629543a08a508a3b2b2421d8c8489672aac5878005051a) (ReplayFast.packedGroup 6 0xd9c1cf42f1896e39e2173c31f1f310b2e32b8caa8563123c2ce427989862d8a133c3f7094907f636d82ca83f701fc22d41f783ee232445f81fd117107e622c8946838301c40e081f90ea6249a0fcc1d5038201c41988563124611f423688830ae6152c0ec888312460054013885d020a41920e0c1dd066207ec23e83fd08ea0fec0e0832307a60f441e6826707d2259c48e88b50b361b4c28f891112ae0dd468441c183820cc415881f905ce11fc236867104f233e2173c75311c50ac60e08331068a0fcc1d4839703f60d2c1b381c703ae1bac3598e8b0aee1d4c48b86f106a9070606081fb06960fac19883450cea0cc423f846d08ea0fec0e082e70d0e18bc335833103820bc41f789c50561070619e81c086971d4c4b3433d866209e67f088d4838311fc236867107de0cc41a281fb08fa009c13c833d108e0d2c0e781c102b22b9423e846d002a009c1bc434b87de07ec23f846d0ce20cc413c833d108e11f42b889cd06950de6084856b032d0cf6477891107160cf21a5c47d004e055c1a5833d0e2621da1a5c34b10ee0dec46c434b871e0de443f433191ca210a17fc3cd06720e541f941fb80e21ca40fd874f05fe1cec0ee892e85ff07ec394874f00e20774499426788fe11f41e68f3083f722ac014801504ce0cc42b1834b1fc21cf474282ff12de100c4a18edd0c6208b40fd434b8e7a253a0fdc72908ea11fc342873d12de243c466897503f619ec69743318e7a1d1c4b1426780e21cf4499407180e21ca4443407187c6210c3aa898107fe0ff41fd86190b7e1b3c31788cd1d4225d44f2833105ca08ec48d861f0fc20d2c1e0895510d6044c3b687b504ce01c431a80f08c331d54455896f13ca158c4a786c70806250c0788edd0c2a18c44668fe112ea0cc4172823b121e16d40fd82630ba61a3c3da456387f200541fe80270f361b445728563067e1da2132c61904760da41324637928a25cc20189508ac70fe41fe85630c6d1eae3d587c490bf1dac09644598806256a078c3f907f6133c22c40eb81e22424075885e926f241c3a3893693e31b3446e49e58eaa1d7c4b149df8dae23722c6c47d004e055c2c6815293bb1b5c1fc83fd0a01241e3af874912cd2356014801511aa08ba40fc75f103d1f861fe83fb120d1a3e416868f0fc118de36885008bf30ffc1fc86cf0bf117d61ff83f90bea17e431b8896939f07742b849cd802a009c081810b03b61e6c45749c5805200541a2900c8f2b00a400a86d50f2923ae471875911d51cd61e7900a85df0bbc34446758cea1cd2486c6d7021507e6236801503f122ae1fc8d548607043c181458d8b1a1f323e3cee11bd50e461c887c68ed3040c283474f8ed21d3c4b3873b12c51d3e3a1874f13011da64bd897f0e7e257a1aac8ab1122245c1aa886283f3074c05141f78ed207dc0fc890c80e301c44a14983805200542f2822c92d31b5c7ce492b863a3a1a483c5870a2d23960ee88ae91bb1bcc28448d58b7e089a457c8af12be1d344b148af8ea61d644bd486990d21d243ad897e910f1d243aa898090d324dc3a0892e80e301c44354843908624cc3a6892e90871d6c3aa897a903f1d6c4af45bd80ae16f240ec891099e221a406ce510fe23f923d0c02f115d08ce31682328f2b1b6411647339256248a34ac69511ba0dc4483469586d60da446a466185c223720ffc00903fd187621b803b080a427c3f382d72121034e21b803b01a641b2307c3fb07f21162305c2610f2500fe0af803e8aa70ffc1fe8464807f00fc2a945e787f200541fe8027027243ea25ec4bd011e14dc785438784ba111c1c345d1826a210210fc20f043e00aa095c10f025505865b38b5702c22eaa2acc8e50a9f0da41c089ce8a3b05a43ca44cb812214cc48544c982ee06b483144b98376400a251c1071d06040a24dc5e51769117601a82cd888a21a215dc72f205d06ee06f90ee834f0c74189880c822b069c4b4404980aa3de2016c1bb086a04540268049005a17c42f2870709460aec5dd8b5d174213b42658bbd09720b3215dc4a3037610d408a804d005a00442f885e50b8a132415d815b08ba37c464e8407206e1f9c24d8153035a39440cc81a91c6a0e8c618445d809201342f28115037617c400a802d001e004433086630e0e17140b581651da23124360849b0e66153c42142bb837610d42f285f10946013408a84c90086005400786610cc61c1c2e28b731be231fc83982bb0efa117473984870dea3c3487785351be5132625181bb086a04540268043002a00b400785f10bca198433186650e0e171459f8b1d1592101c0b584ed0fda132c7398b411f8e12bc16642bb8bca17c40dd8435005a07bc3838c1f012a1df415d8e731bee3c342f38df2894704543318015001e0b340dd84c90b8a198421a84a3090e14745b9804d0d52156424d80ff019231922acc00f0cc2005433181bb0992121c21a85c516e6059424d8cb889470b340dd84c9002a003c3308663090e126c1668663001e198400a84870a42147425c8115009a010c01685f10e0e0e442ac8b1909462c6a2acc5f1009a045428e83910cc600540078661090e148416684b9005a1c1c35485591bde31f466e8d8d1ab602f460d4559903a16940648d8e8a3b0b3425c86610be20454166804d0092005400786630a3a2d4c5cf8b9d0ba2121c2ac849b0f41)) (q (ReplayFast.packedGroup 6 0x23c24a8fff1f4101c6087807084cb1adc29f41fb833e12a40b2900083f3013c28241f789be13847f4860c83831b6c793412f8ae6364c2228afc82571254789871b12c10486222800481d7005479686fb0e6d02fe555816b159102f621e861f0ae901c61e59108803b00bc23340159156007400a807081470bb475d4029893a002c3e9841e802b070400a801d00523e9c4bd4029803a1b8447240279c4a368c3528e108047090c3434015803a11f42368015004e07740eb81d30ad604140e0894f10d6227c4b180ed0bf9007600e80bd0b36133c19888dd0046007405e859b099e17d436b81d30e31008e00e80bd0b36133c19886f30da217d421a802308da00a400a80270e4643a438e89dd075a23ac05186d5021608bc67c82f7025604ba05ec3510d9a23740138fe1114e00541ff80bd07fa11944ee810903ee008c00e847d0a96133c31b85f90a3e0a841da815701661a3a05ec6cd0046007423684750e461b9c05e863519ad02f63668fe1114e008c391906b003a02f42b38120817b0fe400a83fd004e040c2838719099e18da011c01d08fe11d41fd8023099e166c36681f70ac623747bd80eb063a0c6c19f8345069218dc31786650d0a02fc3078d8505f202f416740eb803a008c2678e5d0b3502fe33088cf0e922312011c0bf0de60ab405f801d08fe11f423683ff004611d401381f9086a17d41e98f351ef6030c06481d3038e0fcc1a181530e2620743ac889a817f0484198401d817e03ac00e854a83ef1be4156401d83a60072095c1ef06fe0d4c0fb412186a2152a00ec01d07f20fec6b680eb003a0fe400a83fd004e048438c86d70cfe04ac5fc8506825703ac05f8330824300741fc83fb03f603ac05f801d08fa0fe423a802707f6116c2f389dd024202dc2ca8b31128e2244431812b01da054c6438c8310122f22097cc531a4e20cc5b8412b8bce02ca078cdc31dde2e42075c0eb004e075400e867f002a16740828ec90db202fc773886881d7075400e867f07f2005401383fb03ba121408180eb0df239ac445887b1106214c36582ab06560c0407787cb0ed61b24036812b025e21bc2c4888c81d714241fc801d004e00540818e6b01d6121437c86b303ba02fc13283f91cd603ac23f847507f621a434c80f10c62116c34280c518d5099623f83f908ea0fec630855305e60ba4434868901e218d4648863108b61bac2a7806d065223e445e88fd11ea23c413288fe8aa7183c1db8dc28a130fe400e8027002a040c73581dd017e1ab4075847510d21a8c34d80f1191e32443189058890b077405f8869055b1b3428440bf8aa607742a98e4d017e121437986d1004e0ab41b3860f0e46391c2b38e94855b154c37980bf0da218ec33d858d055919ee0ea85528c7712143678dca8c1f1a5448a867b1205154e00e860f0aa618ec2428ec105ee17d22a9c9f10aa602fc37986d1090a225c23680150bea23ac1d680a307de33e22a9c48511ba154c85c87228aa702fc24286f30da2225c1bf81f70aa51b3e3508dc28aa71a84680437f87fe0fe474c42ad9c920eda155c37f06d221fa05fc4850de6007436986cf01020aac2a9871d0f2a02fc15642ab8de61c7c3ca82aa8da700741fc83fb0da5121600e83f907f61214369c0c508b5121600e83f907f61214040845a890b277c24246cf803a1b261fd83f908b519fe1fc83fb03f5121600e83f907f607ec3678485004e1bcc3688015021211fc23e846d07fe008c23a81f70da63dec79a867f0d9203ac3568d8518ca059c8108c3c8da7121423f83ff004611d47d086f30da207dc0138015021211f433f86c901d632242848f7b19ea1b340a9858d038e17d233fc3b503aa074c33a85f4890b009c37986d1002a04243078983003a10d4383847f08da0ffc01184751ef63cd42428d231a1a370c62884ed02da0f9444581d31245121624286ad1899121624286ad1a2112162768f8b0b521212307c60f003b19fc1fd8fbb0b36005400e86d301060d2472e46d3914e166a31bc67f0e661d2431b468f91061d24450466185ca19822e8c28d1749166e0fc886903ba0cc2201c03b1fa10cc62e8859b12fd07e619881f9115d0cc60fc81dd00e107e64ef81f906621d6c20141f983f21a3a368c3ff07fa19f20fcc3310cfe277c399875903ba07e2198c6cf06611a3e46e86d70daa100a33fc67f0d1e1b4436989f100e11b4e347867f124224ec3ae89408da3248449d874b128919fe347893b0cfe1b4433f868f127625143a1835112811b4646e86cd0eb22502347c67f0da225044f889450e921a3a368c75b0d1d1b3e36a88dc8d1f0774490467f8382250a201c94b1282100c4b5467d8db21afa33dc37d11b119d637986198d9a1c822fac81f124e1d64497454b8a96241c4934343802a009c1a145d18e8e1d044af459d87f20ff44b4459b8e821d644b3454f8cfe153a2b9c43b086e2bfa28dc7f121b1145e18f83250501048623e83fd08ea0fec28b851b0242166a038c071038224ca2a7c67d12ed11e624084788a97168449b451f8d9e17d2252c0d50ba111661bf854e878300d485d432f87a62dba180c32f06010b2e26182ca87530e146a6439f8e922a7a1cbc03b080d0e3e258905286f3122c3d3417b808e05ea1aac491207901961628064869712dc80741c18e0e070211ac437046902b601780ac867b) (ReplayFast.packedGroup 6 0x130c21b803b06ae1d8476082a301ca1fbc3ba87650e911d86369803b086e056c0a18071093a05943ae828501ca1fbc3f58775100a1d942ab8ad507ce2cd21abc74b02b61b4c03884c30ec23b0415187690ed619b4824876d0d5a319460180ff033643d447b835704611db635686a71b5d1dae02b84370da601c42e285e5072e1f9c3f787f10f021dd48198f011e7a3bfa3b4c14315e11d863698143086e20cc55c85bd8b5208d6369849d001616f411a475da13e151c777474b8e961ab46c5474b80e21b4c0a1906d03de1d2c3178749109e1d3e16782048e97050c31787470e931ab458147478da641b43bd8773086e01c40f7805710ae3bfc17082048c5f1b4c8368779100618ba0a1c0c502851d0e0b78dbc828715cc0a14457979a05ac61941438d3203140a184571aed1cee46f9047116d18d66a7816f1af9115e22b86348e671a9c6d347239da205ac7c341e9875e13fc27b8fcd092217c40f4465d88fa1c822fdc64d0546417a16bc0ff11cd050e6aa8d77028618d430a86d300e212542f282d70b6e0a1473386ad1a810b5e21b86d300b21c5438780710d5a35042ec904d180109ee0b5816519020f9c6704143828635520ffc16f02d605946e38d0718d9050e2618ec10da600ec21b80710c6a09ec30a8043010e0fdc2f281ff00ba034c2db815b050a24b411581e105ae1c8c72887f10ec239544078575056606640a185fb20923df40a9865d19991c8e36980d3086e1f9c40090dd0016151c69d42d78c2a1b4c2db80d30c3a0b5c72a8e511002002c2a38d708e3f0a346a446358d4e18d238ecead072d1c660ad906c8e1713f48094703a1121dbc7924701811e0d0a37dc5a31f051bd629e8f9e8c9f13cc1d745d3802242ba2dac64f187501c63538070834b0af43d581a48b5b02e4559457b8b8a0e5a210c5a31dd90c0625d8a36852b10fc406876e80e301c4369421f826e3a8a102c437093a1ddc3bd87f10ee61fac86c8eab0dbe43741cb823b066a16d436385d280e301c421b8abd0cfd01c66818d75040a1bd46aa867f093a01c476b843f043e1b12038c071050a0a541aa86991af90a5614a8d7a80e319fc1688701166610fc03842f788421a1a10fc30105ed08166ba867f05a200e437a82050b5a15ec411821f00e20a4c6a3421f88ae208c24e80e9012e087c776457b8b5a081433f86f505a215ec03882850e4a1f5c34c8ade8b5b081421f85ad08ae2bba2bdc0c515d5081637a867f0df6081433f82d10072127404b8eed0e0201c410fc777101a39443f8880f215a15ec10f8b3a80e3017401c80970afa3eb43bb880d04b6094c7288e5500e2203a380c0c50cfd1bee21f8ed68deb19fc33cc0b917e110161fb867887f310dc20240cd819a0fe2167cdd30ef61dcc3bb87f1086e427c3b386c70d4a0b3c75546f196c2319233cc7910fe219e2375c35512321c6c15446d3840e2df210fc21f1669171e16d8f92897f200c40287790ee63c041708efe883314cc2e34343897e0d0c20c84608da3158448c46cf8d5631a2308c61105791b2e3c287f3047d1b2672887f1047d1b162d484c688330f1c2ec85eb1e3e10621e0c76f07811a5601a83868d1f1a7462f4207818219fa0ffc0b717e100f601e816d050e0bf40ff828705fa081a33fc6ad1a7106260c488d2876b0ed42ab467b822604b43cc882d1d363bda11fc80f1caa15d485683cb047e045c0d288110f5119865938cc887f301741fc465595ce19263558af48c771ab457346378fce3e2a31ac6ad1a7918c671b902c8c5f16a4005460f8de63d9a306c4bd0e4111ae237846b0e6206dc2cf4601a1ea3d5a25ec4bb097917f63498b008bf31a443528daa8beb35e434e8d388bcf0a8c432417d81ae3b7c4238ea1116e136c0be45d587be40ba2d6c4371aa915ce32b859c897b14dc32a843c866312f42d642e990b6360a124c4950c9a0cc42a582e9049215ca158c08d056111b606b87b708d916e62498e6f1ea516762618ec08b370044818458d897611f42c4458b8c02162a2c4c4bb1cd210f22c2c4431f1915ce38d866a853b0a743889056843f12ec24e80971dda1ddc2d08a3683d30a8c0f48672802b005410f44bd802a12f22b1c0152045157600a894c800f00540034123802a048a2a9c0151f61153e00a8f1c8a970054571438d802a0e3228fc0151ff9142600a8584890f005454b4485802a24c223fc01521c911f600a86f488eb0054828446d802a1c02233c0151a2d116e00a8e42887b00542434217802a085a015c0150055107e2c880ea883b14bc29890ef1149101638d8059893a0164142909f1dde249427385a11051016602c88030016168432440dd81ba43ba1ffc7f307fb1fa41cb43fba0924082174c015092a2b8c2ea82e887f342347ca43b5907e20021d6c70b0b523c8c855437fa03239621a8c70306c50d0e00a83c7091e12fc0478417082a177c2ae841d20850cfe7789058866323a430082a0865700cc4018801100a1fa43b98407080a01dc0f980e68653057c0a44301887e203440042f7811200cc02b849d087e0fdc4018801100a39443f887731caa203c362907100ee08fc1e5811704b61f443ea87a9106a17fc2dc87ad210214a40d242f38b46311a174c2a920910ac60d984fb03223cec69282b0859f09547ee42ad893e3912155c78f0aad0a8600a864d097e))))) (q (q (q (ReplayFast.packedGroup 6 0x25f461780b9046d08ee369823f02de05940b5815b000e01c411d8263052a02e45e6429584ea17ac14d80b91ec628fc6a38bc10902066a131c6d3047e05ac02b841b000e050c03884c310b6329434b8ca284771b4c11f816b00ae08ec34c8c6a84771b4c11f816b00ae1a3a043c5b303bd015e13d843f093a1b4c04383f70cee015c352813b02ca08ec0148f0100161a7c26385570cb2150c3d686ca8477015c13d86d30d4a04ec0b2816f02d608d433c823a83ff2fa40ff8cb08477001c35280711b0a1a7c69e85d90e7632ba11acc5501722f0a02bc27b087e127402b82058052002c3624057800e01c402b8ffb017b02e46174057817a038c33b86d3000e01c411a86150bb2015c0b2816f040a372c356873b1995081603880070bd612441028d4680af09ec21f849d0da600bc02b8f4302761ddc3bd84bf0fe21dcc2ab907121b23bfc03a823b04be19ea11ac0bd08361b4c003814300e2130c41d823502ca30bc11b86ab1c5d08de41d81ff199508d605e841b098601c40a18007107609ec36988571c5d02f613d843f093a1b4c11b8235017a08fc03880070bd61b4c0b782630922081463742638d5a31a211fc27b0d5a04ea11ac27b0da61504003807105a23fec09d80b908ad02f620d827b0da6001c0a18071098602f478782e8817b01c4369800704f608fc2a08235075e124432684e720be0a141518f01109e1df43918bcb1ce602f211fc43f093a17c411a82378b52311a11ac6cf194508161518e6683ff3e7c37a846f1016136c2f9840c82270f1c79f864f053620f205ec64d0a963f143354079891e0d0a02ccf9f0e7612042ef8c3a80531b4c02b843f00e207bc24e87770ef61de472887f10ee6395486c8eff05b6187c056400b8da63c040178057087e01c40f7849d1002201472887731caa203c77f807505a608dc08783cb20ea0cd418c86970c21001e6aa82cb001610fc3698059000e1dc43f987c91579001e005805905a20d5c08e800b087e1b4c3f483970b8a437436387791ba60a140178057000e1504043807103de12741fb8495209219bc76686450b421eb4523802909aa03b471d87f909e1016602c800b017a01e42fa40d38d32350205ec43f0da601c40f7849d0ee21fcc75586df0f9241c486c8113066a08ec05e8d85040a098c42a885f0f7902f636987f30ee21f24755807103de0b84167407989863b04005843f0da61fa41cb85c50ef2374c1428007092a399a02cc6d3000e0fe408e86d3000e0fe42ce400b846a016400586d3086e0294031c6a70009016602c859d0286135a02cc437000e1b4c0058abd00b2050c34b8af880b310dc36980590e2a1c3c24a814300e219347cd88370bba41343538ab48017050c31d4007800e143c0318de500f21a7400540798da601e408e843f00e207bc6d8869f0b6e02b432f83fc801710fc02e86d30d560eac30e84bf0b6e0e5c00582e1055e1dbc7554079887e0294369849d00f2001405e8eab1eba1dbc30b851a817b1b4c05e862507fd01e636980d302b610fc02e80710ed601e40ff80e3009a081c6d985e917a20a5414287e91d56149c128892c840f1a746be41ff80f207fc34c8db283ff1b4c069802f087e1aac34e861d0b6e327c07689f480f31b4c3b580d302b610fc02e8071040e19340ff80e3009a17a41428f7d003a08e4128876f0fce01e20ffc23f01a607fc66f423f8c9a10fc35585b7050a0b847be801c83ff1934069815b087e0a8c7be90490cda1db400e861504a216dc0cd82e10de1018e287843f000e1b4c03884050a4a056c0b281ff00c6151c14c83010ae61d943b78773052a39443f888051bf2155c34f823e860301c40ff85470532018c36980070a1e14940b2815b080a10fc24e86770ae61d943b787731ca21fc440284c70aae168411f83010d3e37d22b9c6d3000e143c292816b080a315a0ffc6d3000e143c292816b080a10fc24e805d03fe168c2ab90cd10023a5c40240638da6001c287852502d6056c202806318ad151e00380a50286081c4ed4525887e1b4c7a1813b0b8e0212202c43f093a1b4c0698e390eba10142de869f0d22197c38e86c88a1f1da40038143162e1b4c21b80d302de20cc0a18ab90ec22ba2202c4370da61f9c40090dd0a8e002a09dc6d3005e015c21f808700e207bc24e88571e861ddc3bd87790fe21dcc401907121b23bfc03a855704760cd408982630f6a20b474d850f0d5e149420285fe800f04ec60c80b9000d04ee003813b084302e45f943578da601c40f7906d10ae081209dc0071ed616f400381430b59001e09d8de502761b4c0038743027637943698357087e12747a1877910061b121abc13b046b050c58b413b85960d5c09d800709863b04369807103de08d43b584211b0a300c0b4816318ca331c7cf9049050a3c04427820488431b4c03881ef0d561c7c1674235886e1b4c24e816f0eba08d46c282e10a8e3aac7a290dc86af04ec00386d3028621c4599413b8ae61b4c836814300e207bc317813b166509ee0a18aee8277215c3a3874e800f15cc3a583570e92355c0ad81430da601c4103849d02ca001c21f802f00c609ec6fa87c70841018e21f86d300e2127415187650ee620143624007809a2ac4568808f03523e7c06b895908ee1b0c099813b000e018a3a4cd570da605ac62b43578e96056c0a186d300e2) (q (ReplayFast.packedGroup 6 0x1b6c231856b0b0e24d2179c4870042005c00f864d092a19ac38a870f197e0af629686bf0a2224d427284f308c5096e25b8efb0c060b0482c82e708661cb41378fe70a22395c31f858b0dc902ae29684b7090e1254326806f1e021ddc3bc8e51100630b4250805521562b1c05585a10566066434385971d72108c3ac893e84a707e446b8dc720ba1ddc728825b0892094a12dd05d0ef61dcc019825b04ba426c5fa425ba0ba1ddc728825384a62b1c1598efb1afd094e60e8ca7186907e63538120821f043c681412d896e04b20d2c8490009043e0878d70825b0b0c2a5884b0b2240ba087c10f093a2bba087c6a716fa149c20a84b7021e127c2d18523025a3bec653860305664164394825303f206944268e51100242d469941a5834a2ff20fcc49f00723f8c144877703f23bb20d2c039088a069477642538b46148c77d82b3096e180c82c8729007219343ce8ca7093e15dc0908beb00aa21340fd87850f1232cc3bc882120e6025c2c18c57050a06647ac905511f507e621a87cf0a4a275a096c10f16fa149c20a849d019612dc326812105a200e4616805503f604b421a8de9092233bc04881811f6e19ac20984170a761b5c0fc412d8a46168c24f80390cee0bcc2ab90cd10022014728850f0ee62b1c0d081a32136096c129812d1e0a0af2087c527093a043c06541a585122f9a087c5a9082a12dc2938b7d0cee35d477d8ca70c060b0482c810f086a11144eb909904de19046f3872d0a22395a087c2d1000a2fac01c84a100aa42f48558803100220143bc8e510ee62c440558e5b2136043c1e582530349149e05c867e8a4b14342c0451b865607ca287c4a11ca21f3c81580ae89d3127455442ab855632ea203c0550a1d0cae0cf85a31a1507ce22283f50066015404485a30aae342c4018805065606840d187e90ee6437c203909b09d2096c12981f30ec5143e49c8449055513c611d8e048083010426bc44310ce16121ffccff07fe2dea11ac2350a7e137c5a144d59c36190c70e44bf89da159224ecd65082a114c3538d7488f31a9c5da44658362210222bccc91b6a10fe0b290c920dd10de5a1832688431aac687441b896e193417381b10a2a181c34188410b3e007c23788fb0e2e099220cc4070b8a189a20ac23b1ab910360b28cb4880b1a9c69543ff852635121fec23b1bf50fe66ca86ab1c090f1e3568d34875708ec5bd43358c9a12447db8e13066904ce026830b030a04cc84a439d8b4a148c47943579006205c37d4343911e240219ac5351d3a433c3354333892a05e420c408b82ce022a198c2a311250c66334847d1d6d0c0633690491f9d0ba61228158859714d416542e18a66105c20980110ad24082167c16716cd0b2e25e8e571ccd0abe3ac89d885431e0c854429988ee3e94344427b84f63d3a14ac1b70ff509ee23e904684cb12f42c4426381da4372122c847205d08fe79b809a8477001c6b242378ab2276475889b8840b221410242358a7e1704271802a840f17ec7b383ae840b1ae429f86b70bed07fe06c80d70a7d01ee04880d7005500f603d87af007907a661486868373027c4cd419b88fa099439041818122406c21e414391c2361209dc4931faa33ea089c99d0c42267a079c499092633ec36b865c81a7138c070405980b22bb205ec51f0e6e06e41d0801902a101462e6805080f334dc038c2871a0101665938da104ba343202bc3310a95014601a839d080d00a61908eaf0f39009e2768f78801717c480840078d42015c20d84c300e2050c003827b0da6009c014800b11523c041428e250be20ebc24888d08017127413d843f0da6009c0148f430016131c2d08f01050a056c003807100b201e424780510bd602f40b480ff1b9603cc299818121ea08c40cd4051800e01e424780590da609ec21f849d004e00a400584c70b423d0c03880510286130c20d8461082e10542ef84f3017a05a407f8dcb08ca060205ec059193101e602b8d7b00b309ec369802700523c04142800700e20ebc82f903b00e2001c1d7827b0da6009c0148f01050a17c424e843f001619b436b905f0ca2193426385a10986141426c84791661009e003814300e2130c20d80271152034c0138057000e01c47fc807900b201c40038ff900ae081a03cc41b098601c40a1800710761ab403c40278226009c05e4113804e1ab46d440d380ae3892013c071000e1ab401381430986106c09d811301a504ee02b80598842368a013c6ad00b201e405e802680f301c42ec8057000e3fec6d182a118010166356805704f6001c0a186d300e2130c20d805902760ccc05e80511b6201e4603413b90ae36dc05c8c3680b3130c20d8ffb1e7e17ec6d78c651b0a05a442b402780e2001c02b80510286130c20d8027185e123c380405784f610fc24e820500ae09ec3698541000e01c40f486a5027608d402c85f911761a4431a4059846a1b4c13d81e90d4a04ec0b78165000e106c0a18071098607fc02b81e904f61b4c352813b046a26240b28007083601c402882990d3e1a441228c3900b233da11ac6d304f607a4352813b02d608d20f4c0070da601c411f816f047608dc0f488bb1a8d07a61318007047601c4369823f02de36140f48da884c7015c5908007047601c4369823f02de015c34e81e91b9908de11d86d3047e059402b841b000e050c03884c31076) (ReplayFast.packedGroup 6 0x14d429084bd0a3e091c020849d04760c9472b8cfb0c1a1b5c2498d45065a1ab46618d8902ce04bc1d6432d8d5a2ffa192c039050e0b5c020823b07f10b5e24c864d011a12ec21e84bd053e0b5a143c247008208ec18682871abe00e411d864d064a178c7f78919092610d438384e71ac20d5c2ab432584762fb46b08325214a0aaa192c51b1b110a1e1438d5e861b030401c428797da358c2038d608277365c6cd8d8909ae3662020c2470072010409d81f9093a126428f824b0ca906e60b383ac808312740fc8039048e0104125827f0276023424c8fe9096e0d445748b01050e2bd412c87c1033616cc50a8a0514560dec0dc424b811a12647f484b70c9a092a020c039058e096c02042c7811a12647f48249896e19343018c12808304ec0fc849d0d5a010458141eb908e08f41af41418d56361205ec08d09323fa429d853d096e3bec3018e57058e412482c835f013e02f2020cafb160e0104582413b83d600e4046813b096e05040258334840b06dc398859883d700e404684991fd207e4123813b0a6a12f43268141203207ac2dc4143808e060c196414183f20504123813b0072023424c8fe90a4212dc24e864d0496050a035c06b03d1050e13f826d08c6050c75c8a250eda16a43a08a1f0a1228a20a1cb2715b6097433081430492059c6028445075904ee01c849903f20504123820500960c34326808d1fd212dc09d85ed19d20c9403581e9084a0eae7e987d8861b12dc32681f9007233a404684991fd2050435c824701d217b425b804b0d720234192806b03d210943ec90470dfa0c32192c4b7046a1bf4126830d8d120b2418d83cf0dda16cc54142f388c624d2102c247028207e401c808d09323fa425b864d033633ec102824b9df6180c170824b03d108d625b823485c312dc301905908661bf481442d78cde3afc47d42c383d20a8619285191685050601c825b028109ee6d78d8502da319a12dc4b70c9a023424c818101e50926593825d1b2105061238039096e193404684991fd214e40fc8c2502821a9c3b6824904a71ab46c842498d4e1ab40f9cc0503e636d20f5c4b70c0e170c0f581e8848f02d401c41f98072023425b864d09320a7c7f488fb08fa3afc337412d896e0b0c096884b205e0f7c82a41a5915a3fa2087c4cb19c903a6248827b0cd502ae0338fa8812f01540fd403980723592039cd5b191101be150909a807308ec01c8d1d00722dc4087806f096e180c82c864d0f3a11fc00b8839086a092401c849d0196329c30a81a519f901be01c840480c708ec24e8b228073127411d806f164600e403784e8807312dc037810f093a193401c82490c0641643ce847f002e20e421a80cb194e18540d28aea8073127401c80cb011e12dc0318435021e125432690e71e6a152c3f2849d0cd617b4136403980c600e408784cb00de127446b80b900e603a4055844301d210d401c80970eee094c0d98aaf048e20fc56a40ab812e096c3bb407391ae127449e81f915e5018e24e8073019601cc01c810f00de127446b806303f203a405588d70996025c3bb8ad5156620fc0b18d4684b72ad456b90c1161d094e5588ad121822c220fcc64d090e14b417983cb003e005c1868aeb0bda176c15e870f171902ae3538b4080e7043c265806f092a1274047854b0172121c298852f00e602ac24f81f90d562bec80c8f3b1576169c16b41f98d5a2c1a055c10f093a02e403784cb092a02ac32681f9160e17345b981630fb636120fcc4950c9a0a243b385c50fb61492055cacd0d562b5a039cb050d562d02037c06f075601bc087849d00e6329c12480cb16f2180c25b90590c9a1e7423f801700423bec159825b16fe127c5a480551b0e394440085a7216901ce23c806f821e193403780ab049207e403986eb07fd01ce11d8253086a125432688d707fe24642f1903f05c2370461080731906052467143ff8476428c129c64d0c2a0ffc24f803309e2104c1aa828504a5104e60a84131b1113c624f88d70b4e13c477643ff893e00cc24a844502421f6c46d825283f308ec087806f015607e41ff44f1850a0a4c1aa8dba87ff19347018487001e00846a889190bc61c5438790b30b1640e20fcc2490c2a00cc24a864d088a04840fc40ab80de08ec05584491c0902ae037810f047602ac1fc849f0066235c1ff8252815701bc087849d0156032c11d808f090e10666cc86ab1c1d02ae0378033021e08ec46b83ff1e021dec3b980b909e2097484d8bec80df043c24e806f0156032a209c0551f5d07e63ed88db1e021dec3f58418815712dc047810f092a19340378249015607e421a90e7089211142a5852f0a623e8480c8d5883f3143c35384950a9614bc29882490c9a104c142828911b607e46c84413892a152c297853104921934209866b0e361492209c5c52032104c12b8d908a4b1254313450f8c9a143c14287d711b5143e24f85a71ddd07e680c81708157043c124808f090e1a9c714406f91ae02e40fc80ab00de3bec65382b30e4a3c043bb8e51158e2faa037c4cb11ae143c224806f1e021ddc7288bf7215233ba287c8d70d4e127c019806f04a7169c77640ab8172094c24380170042096c05584491ae902ae1298487002e008412d88d70d4e02aa209c7b11f590f2e1798487002e007c29684b70c9a125481786870e5a181c15e87150bda))) (q (q (ReplayFast.packedGroup 6 0xf2019c0d7009a0a6c019810b0206118c747842d003601a40948226808340bc1e982f8807b12dc01e82c10ba900f643c8039a00a24d2019c0d701220c3c18388ad0f6e408480284850cd9009e22284491b7d002602083fd0072023432684b70012009c30190590f3a11fa013c0390012023424c8fe90a62193424b8027031e0a9c0ca871b02e200cc1b2803306360f3475283be80670ef41dd83391d49009e020849d15da00243268039004e125c15880411b86012c0138247008200e400482b1011a121c023810e804f010424e80390012018c3268497011a121c24c8fe9004e0d4468080330079012e65b815f18b100ce02c827f08c610240198cb7142605145f78d6909522a5201ec05904fe00f465b804797de31640a48d68807b06446a98463118e2662013c039011a12647f4864d0012125c1a880411b861274031805904fe009c03c8a01007a0db41b9837b140627fc1a98a06807b062c4c840278082354c01c808d0c9a002424b8067004e00f421a834b21ce3d7c0f68af7013a00aa01ec039011a12647f4864d0012125c1a880411b861274031805904fe00f401c80090c9a125c020849d00c6016413f846300ce02341a590e71ebe26640f68af7014200aa013c49d1292002401c8191011a12647f4864d092e0d440208dc3093a018c02c827f004e00f623184b70932023432690e714263cd41bd8a26804f118c4cc40098072023424c8fe90012009c1538166804f00e400481f9011a12647f4802705c2019c1254027811a12647f48539058d002624e80411656010401c830d0012063c01e8d231a563434628824717be062402a804b004d00f601c80090082091c0c4804b00662fbc6a983871ad5009e0138d1a80130104680808b007201440258247008212741868059011a002409d8039009600cc0208dc309322fbc84d87711ace34dc01e8c58801300e404684991fd2011c24e8051048e0c34045804100b2027c2e285ed001210d41d540098066370c5f7909b0ee21e943d780090406080417e807118c1027e2958f390925022e028808b0072023432684b71c2603ca045c039011a12647f48047093a091c186814306a2014402580411b86016413f84b70c9a022c21a834b0fb239042e084db0cca14fc0f486fd071a1a2421682c900320c6c1e78311013e040c74981d916621164506408b8072023424c8fe90d72050c32684b7050a00cc0208dc317de426c3b887a5001208042e280e8801300246b38cb7011635a2028c49d048e0c3402080591aa63c5c5f7805500a235aa023c04704b600e2023c041048e0c3424e8059008e02d46a9803317de426c3b887e91ace00cc7c583871919011e01c808d09323fa43268046816b3c5c6a940418072010411d80c1078d010601c808d0082121c24c8fe9049200e40208063016a05ec24e80bd0c9105ee01c8041093a02f40318b00817b091c05e8039011a1934020849700c6121c0dc86ab08920974019817b030506e601c808d09323fa432680410a5e14c402590192166156c67d418397fa2f942508a9482f700cc1c38be6817b00e4020808d09323fa4297853102f610d422280bc82f700e4046864d0082125c1238033090e05ec12b8bf7197a0ab46bf417b80c6369a05ecbd31ab1018e04684991fd212dc243864d053e415c79a86071825010601c8499093a08ec02080bd031e0a9c0318d1f15ba313c01886a71a56399c12983550b8a34841668d1880c700e405e82a7093202347f4806302cf094c124412f8e2e19ca05ec23b008233fc01c8499025e147c16b8167017a092a0b3c041093a2b640208d050082091c01c812f05ae34ac224808d09323fa428f85210d5636145ed81b9195104be01c808d09323fa41248062817b023424c8fe900ce02f417040b5884234aa031c0410809011e06b853b0a7a060c02384b703d60bec0e287b902f5010601c8499011a127411d864d0082063c15380630976147c25e843d0a6a094c09780b5164a2b0456985a906fe15fc71f8b12816b04bc01c8041054e018c12984990a3e127411d864d061a059c05a413b886a188a05ac57f006602d47068dd7070e04ea05ac2a7031e126405a81f2825f127401c8041054e018c129812f01821952097c04100c608d401c82a7025e094e24c864d011a12ec165843c846b00e424c864d011a12ec21e8535097a0a9c0c7804b1ed24064516412f825e388c1238d5700660e1c615412f8072126432680630a3e0104153818f093a0304097826d03e71a9c12981f30d5a3e5c66441f380662f2c3d18c66825f127401c804100c61264326808d097610f429a84bd054e226430386bf0e2e19c2031c49d15de00e402082a7093208ec0198063025e382c24f85a70d4e38341aa8e671bae17143df413b816a308a097c063007201041538499047604bc1aa8e670b8a358422e8d50825f00e4020816700c600cc01c849d047615fc060813b016a106409782ab1829018e01c804100c6059e025818880c700e4020808d09323fa412480630eda00e4020808d09323fa41248063016a04bc0b386ab1ab1059e6c78bfd080e3642097c6ad0d4e30140f9832b1b69018e04684991fd212dc153864d053a399c82b8c130e2e180c30385f7115a1afc02584db046a10943ec40418082018c020823b1abe00e414382d70932193404684bb087a) (ReplayFast.packedGroup 6 0xc1c02090050006153a02cc0090002011c25b829b00b20b041f5902f03aa1cbc3988ebf166202bc6a34059801200cc0008197009a011c06284b705363fec511809d00b20fc40e7900501690166004829b096e00cc0008197013a01347fd80470bde0314511805904e209a48028ecf016b04243e1805f838201c202cc04d096e0be411381bf039a006c009803d069a3f9c4768124807b350c0384001801212dc01e800105820fac05a902f108e0162000c033007a1c4c0048ffb008e171406280b90002086c2e4805f0936230c0908d5880bf118c3144001806600241ae8001007a1c4c02380c5017212dc7fd805907e240141368183036d016600480c501720a6c7fd817a800300cc01e871300123fec02385ef0b8a031405c829b00b2086c75e897906260be40de82b303be168413684630002271c4d3836b13a100f6004804d008e04ec109829b096e086c020809d060e4014015910d1ff600f40eb8eb70f86041201ec009009a011c09d8213053612dc10d8041013a0c1c802802b1ff60be415f8fe71d9e017c08d8631007a072421987e30e8904ee00480c5096e0a6c7fd813b02260b04398902e80b3011c2e28009018a00cc05c829b1ff612dc09d8713031e0b041f5902f108e21846e380590316009c1da83b1199e13b461f418f8066011c09d87130012031405c84b705363fec1ae818f07e2401413681b7041a08740948bdd205e41548868190836f0a6c7fd81b703db198c0168ebf08fa06e60108226836f06540d5c377135a26844d1418f8e2617144308dc7031e09c4106821d025216fc8028ecb024610b421a81958d4e0f220c7c18f004f1a9c0134191824601c20c7c71305f20acc02c80010b46062e5868c711726356c669413b8012031425b829b1ff6013408982c1205e0fac423872f10c243bc75f8dc701b2169c081846303b209b41eb4113809a02740818463013f0d2c76740478066002414d8f9b0cda11cc7488047013e065c02689290276027417a8113064d04ee16081b707c1044e7678464813f011c0198009053619b47cd84732092031425b864d1ff604ec36c811303161c4c2e48ebd1d8e09c417c826d0aa6059c04f80a0831712dc0268929013a0bd404581b11e8d04ee023803300120a6c33680c5096e3fec830822904da09c409d87131d52057c1f5818382521454038415f88c6059a09dd061009a08bc7ba84630dae018a023c03300120a6c3368e91018a02e47fd8047032e04ec0af83eb02f7218435389e682771c4c0cb82d10b921b6475e8ec704e2043c17c82b302f605f4002813b163905f65ae8bbd17760e745d0417b95ea11146ac4027804e2c3a0b3c9d10eb627820afc009053619b411484b705da4154817404780120a6c33684b7009a011c0af82c1022640bc0e6822f0c1e42da0afc04700120a6c494804d1f3611cc3368ffb1446027480282f508ce0c9c76781bf024a144c0a190b7061e3ac40a4c6bf0de605160e981d51505050e36b88ec808f002414d866d096e3fec03c804702270b0475a902e808f002425b8ffb053624a40268f9b08e6031404e808b05ea011a087c1130c5618944f94079809a2d3c03c40a1896e1a14211859e813b013400c802501aa04a41138307064e3f9c127408b809a0bd402fc327200a046c216805f08c501e6026909720c208a408582731d1e01c6231842c806712dc0048a230066147c29c83e700f217bc331808b00e206ec2e48ebd0e5a03ca045c1ad0a72054c76f884703aa2d6a03cc29b0cda027405a808b00f224b2025c04b14820ea4536837114ed018e47689348067024405c84b70c9a0b44004829b1ff6288c062803300c602d405080110032009406d812904563efc2e285ef03760fc445682f90ac60acc087815b029a1c14341842f086a1a9c461849b02773d0c40d8f490eed000602c80012155043e00484b7018a00cc03180b50142036c094829b002200940488a23045617bc45685630b9216cc4f586a70e46126a079cbe315120e7c3a68a86816b0a6c18d80411d8e086c33640a18b92288c04585ef115a3af405081bf03aa05644238a828143055c0a98847013f0724541408b853601440df830080c712dc0048a2300e202742f788ad0116002425b809d00e202440318271200a116a031c009144612dc04e85ef115a17140388063018a00cc05c829b1ff6027c00484b7013a024451185ef115a158c2e2807100c6056c062829b1ff6075413680a0815f02bc05a8a7106fa2a02050c0a1017b169c2d48bb916e637ba050c463014102d61c5838514d102be51c8a530702290a050ca6f14960e2c548409f9b8e127c0ad81bf03aa074c02c815905f2211c15985a71432000426380270c5a230a000c80310021de47288d870002015404a8aa2813b01c414d866d209208a403c808b858206ac174407982523c4408a40718536004401280db01be089c11790ef04e204a47f382ba80c700240628033012202e425b864d05363fec51180510b8a17bc4568563097243d40ab8153108e0d6c0cc824d0d120c9c15983f10392018c1c1833d04f227bc1c589bc80c7371c24f85a700b202bc7288801098e009c35388c280b3303c6048bc50eae2d12019c4b700120a6c7fd8a2301ae05cc0198051058206ac2f7817d205d01461fd866c80830b04020404b87c62f3c520404788c6)) (q (ReplayFast.packedGroup 6 0x12dc0c881d3037e07547c081af0146046a0dec7550ea61d3453f41af80ce0e84326866b08de01140cb80090ba6056431c88470d661b9c07941918c9a19ac23780090002032c0228191035e071c744884b0ba6078c0a98345036f1c4c4f541af8002032c0ef81a90e263ba44f586e10206156411b875513850646326866b092211bc33680090002032c033808f008a12dc0ee81c921da0e840c88217014606bc57b84330d0603ca0d7c64d0cd611bc47b884701e506462e981530e260d7423181910ab226fc0d789950c4a2a720d7c9e3138e0dd44dd419d8ab226dc4e1836f137106466e18d85004e266417289d08317032c0e2896c8287050c6e441839662062a0a2c5a70b522ee438f8dac8287110c6de413b8a6e2e32080c5a70b5236b43558e3481fb21042d940fb809a024406b82f51ead02d635386a91b39011600480b5096e193407d80610f3a0c6c022804d0002288c09c818f03aa03f418780f9020204ec0418eb10846000c00a90491f661afc3978a8281fb011405a80610c9a12dc07d816f03aa0c8c0048f8f01fa020449a814509b214640a1873116b619aa0a2c0b500c203f40408935008a03ec18d8139001201340848eb30e621bbc0a241499c2a1ab40c841419c2a16a4711413d827a052435680f681fb011400080b500c2193425b80fb03aa0c6c0c7813900121e747c7815b009a020c85884350846139c3e1820503d6060c0a08b3120ce062a07dc0b500c20024022864d009a000407d830701f203f409d8083016e06fc0ce8061096e07a4211821e833b000c17a40fb81f6002405a8139008a074c0ce84a5156e013411690b103ce11ec193419d8012013425b80b5016e04e40308f8f000206741358081059224d48178eb302121f0c39b419d808a074c07d8009009a12dc32680b5016e05cc1ae813900c23e3c0ad8001010608a411690b1086a0a1401281e709ce060c0a082c903d240bc211821f069a19d40ce86ab035e026438687771b1e330441f8bfc835f2ecc1d88b86833b36740ce81af036e0da452f82db143506de5368a0f05b2296a0d7ca1714b906760ce837506de29ac3128a0a833b06741c08a750c4a28420ceca6314120b6452c418b831639b453c418b83160e041ba8a72831729941b78a68828305046e140b5896e193400080b502de25b406541498d5a370a074c35b03d502d60048001008a03a405a830f060e03e48028eb1029105ee335866d08e600520a4c4b70012288c065808f1f0201c400a90150a26052433640b58012000407484b70c9a013402c818b02f63b0c05a90b082f70024000804501d205ea0c5c31d03ce008c116417b896e000406581d303aa019c7c0811b95061a0c44c4103826a370a07dc1bf008903de5d784d51bc502d676190090079011625b864d000200245118045061e040c0b7811b1f1e05ec06b80d901f603dc35f872f0d120f3c0ef8eb1031602040ce81190d4e02d20cec167033a370c6a98d3707ca274a0cec19d088635520cec1911ab2274c1f28dc8832306746c8418b803e12dc3ce859b084616cc235826482f7002402284b70c9a046c0308f8f02060c1c187804d000204ec09c8083020a140426d817b031e05bc043418383062ebc3868de28307060c3868df3076237c20c1cbbd07622eea09ecdaf1716364422b8c048277082c10a802b08e619ba08dc1030c9a12dc0b7896d0002032a081c009008a0c1c18784b70c9a288c08180d501b20c9c35f8b43049a1cb47594103808a002402684b7060e000407481030272401405b830f020a1f0c4768b43043e3d1c16481b10e6e40ba08cc98d169a372205ac0b51b8503a625b864d144612441d780e90cd613dc092828b0d11041e19384630695040e000804500120c1c065808b896e1934004808b01aa0c9c80a86090d0d022e047804d05ea06bc04540238a2e008c140404580120134000813b020601140c5804d096e3bac0c14103800200240228001001212dc08181190276370c0268a2300b218142a49097020e02d400c802501b200f41ae822f112a046c33486d708fa1afa08cc009009a08b402280590c8d040e7c78103156e0184026811882070134116802503ce040c09e9006830708a4804822d050a3dd423184e7007a0a3c5d78de3153a427a09dc4b70c9a00240268001008a04ec0b78183031704e484b8025045a02040c5418f83c60f4c817418b8272041c2a48061096e19343ce89351a86050c1c687310d120f3c079418386360c8414090090742032a0bdc4b702de1cc4050416f87be0f6c344413b80120004022804d027608bc01281e70f3d011625b864d009a288c24883af008a03a433584f700421524092822d049a0d1a09dc009096e013400080590c0a425c0838019004a035406c822d156e00f444a813b0196212c231842f126a1a0c0a180f2827712dc01e813a8047392c011413b896e00040048a2301960724058902f024a27ac3b686ad16d504d63568d84824b1b5c753411b8ab227044dc87511385046606a811b026a0464092412182422eac0b68b56824305bc0b48c88816b3f641678baa813f056c6e181d303aa02bc04ec047013a377c2d28de0813b2dcc04e8b2d088e386a04ec757087101664c7809e800300046b24047975616945d64033915a054a000c4b700120a6c01980470002065c02c80f90436) (ReplayFast.packedGroup 6 0xf400a800900be03e4242405f8c9a12dc00080cb007a05cc080808b00ce023c0e6801500be012c04c405f8012013425b864d0bde17c451186630ac6163423e81ff00be042204ccdc3000204d2045c03d03a600f40048a23002a17bc25b864d0cce021c0cb82230442084410c80010196073404780671f0206f401582c501aa0c9c75c834c80b300444b840519dd60d04011403d807a002400a85f10002032c047806700b2014404580990909022e02c80090002005401e80cb00a21c4c32684b70202023c2f78a230116198c2b1858d0335022e0d58d4680a3023c25b864d0bde288c45681a911ee158c87a8153108e014400880250116172475e80f28117089c1a4834101e501663268001019606f400480150bde17c4026808b00b20c1c251403d8012288c00a85ef0cce17c4043822304220004065808f00ce00ac01e809995ee0bca01ec0010196193425b80150cce152c0048211011e088c033802b09c6288c2f785f1010e015c29f86fd049a06f433282210432022c02c8631007a0d340ee89eb016a0462043c091034901460f586ff06b60934193404582de0a0a00ac045002a07340008009010e02647c7804300fa01fc0288713114e043c0eb814902cd026604384b7008a00540e680010012288c065818b03ae07140478f1110960b141a381df1cfe1c4c087809908c6124423e8206813304340f940878c9a00540e680010cd619b42378491050a021c030807d00fe0d2c49a81d9038a04fc05b81371cfe1fec1478eb30e4e04f2043c64d0cd612440228015039a000406581d9038a212c16283471cfe118c14789eb01d2272200ac045010e065c04881bf002a0004004864d0142010c03080b7013202c413b90491d8e08bc012811a8133018400480431f1e01140cb8091096e020c04c8ec706320c6c49683008133011421a8009032e02440ad87070002193411485d3050a19a408d851f0a422cc407880b50131028625b864d008a021c0df819702b600540008009019602ac03381bd058a3c44050851714ce02c41808011169d02c6048864d0cd2050410b40a1801212dc0488a2301421b6418c892d1dbd02860048045096e193404887070002288c11485d3050a19a476f81590a3e11f436685211826081c0388423051e2a7459880991b91021e0508015000212dc004808704ee020405b80b101a7063c1f940b1808a0004058810301a60482074c72316ba05b45dd40d38d5a1a9c13d40b18012010c02282771d8e12dc87b80611f1e2574000864d016219bc824847301d23a444308dc30286059a058c009126a257402280b115ee3b2c10b40b18012082433489350122147c1c64087802a02844ae8045000212dc004864d01963bac28b8e8900ce3c4404387130162417c011833b10c2009c0af408780023bac7888e8911ee06a429c8086813303dc0be80990efa39cc2a8876c804f009c6e140b1811e19a406982168143005418b80450012000400a80a1008601443898f8f00c2020c21a810f007f33bc64b8e231b9200fc6f44051896e02440588319125a0142058c091096e193411485d30cd2408417a847d03d605440b7841f206a1a22050c4b70c9a005402280010012288c06581bd1e22077c38981e708de124433482290b923b240878eb70de61a2405881f9086a02840be820102060a3469e4201948a26ba0fcc713021e07ce54e816683cf0004065808f002a12dc23e8619011e12dc23e864d008a002451181bd1e22077c389810f03ce081c23141e7811e12dc23e864d1e821c4c0048067021a24d426f853f0b1e2a744f441df835223dc0a8853b0dee19f42e9414f83be053c59e8985147227e41818a4c829f02bc0a7873f1491077e51d8987149e0c0c4fd414f87021cfc51e4141829e3d0206dc0db13620b4c4cb40f19b8636143558dc881b70b544d987511369005600a80610012010c0228001096e1934335866d08e611bc05b80f1032e074c0df81d50236036c2e48215010606bc59885970846186c0a040db832e036c03085d301022adc49a81cf8ff63aca0bdc7590ebe2a1208dc4b705ea056442381eb0d120d6c16440f1801219b4326866b08de00540308043008a000425b80f10b9205ec10a8083039e1c4c57b810f086627ac0ee80f30d06046c6d341cf8b9207240e382ff02a907260e481df02aa16cc42380a0839307240d68191966206ba078c015016e002433680610c9a19ac2378473008a000407481910c9a12dc004866d00020054335847308de010c03080b701d204040228713050a3e3c04185d3086a0bd40f48423033a07740e38597166203c20cec19d020503a625b80430c9a43d40ab85d3156e05bc074815482af12dc0a9815705ea3b5412241bd896e05bc4b64191842e020457b893481e327bc4de89cb06ea03c208dc11b05ba0b6c4cb411b93260b944d84101908e08f41ae40f19b86371c24f84c710061de404c80f1171d034e069854a814726b44d587511349005600480010196019c0478045144612dc326866b0cda11bc24882850146172400a8215023606440cb81d31f02036c0a680df202a0c2435f870502761a0c30d8101035f06f454c875b1501040659e810101ed06462e489eb0e2606a447b82ff03bd046e03384b703aa07740e490ed01e6211c341815515ee10ca051c64d0cd6124400080cb00ce)))) (q (q (ReplayFast.packedGroup 6 0x8e2d98015007a008a02dc64d1e82014e2a5804b811a032a01ec00900020a8c511864d01223fa429d853d115a43bc09740238046002400082a3002a193401e86730e2e1c4402580531fd214fc26f84db075e118c49a800d20c201a441383051dd60902029c00f0042142c1158eeb20a900f60118009000200542f880470e2200f48778fe909be3f04004802d0312032a023c015001200041519056807b051c3a24033890a0efa011c5b3018200540008023006612dc0048f9b16ea056c54182a320aa1f3476980408067008c000803d030a00ca01ec05300f100ce00480151f36000414e90ef00461d147f482a30a42288c2f7808716ea1c1c2e2812d1ff6011401e805f0066016c02385a519ce01cc613405b89b6138c32684b718261d140048ffb15064154020845b084a109c545403d8b8a3fec05e8ffb096e2a0c82a804104a21a9c02d4023801200547cd85ef0dcd00560048001054612dc32680230e22198c00a83a71d1608a4126868906820bac140401580461264326803d20aa06f406585b30029017e58a8b2f165a0e74561405b85a205f403e881b010a2c7200acb310029014e3af82ae802b12dc00480010546008c01e905509320f747d187170c9a288c0de816f0f3a1f34331804b002a124423780630766055402d80790722014c03e86a700be058403d89fd14c2029c5ea407d800a2d745b68e3f1775014e21a893500a601ec2228443017e2cfa03dc16101fe2f5401d8c8b188607ec644407993da1d6c4ea40639f4641841db817700b601c202fc75b0c4229f202dc633008a2a3c3ad8a7a807b16cc01e405988de24b441384e5066e10b2025ceb11d0208a201ec023007a3aa4541403d8046198c00480010662257454140259dd6145c1408e4b04861a2a011c49108de11cc0048001054612dc326866d00460c141098225004a0e5439a9005005600f425b8735200a3a2c35d8ef500e100f6326824d0e0a0374193402580463ac42d981908047002400082a3096e193401e802500a23bac01183b906921f3407940258012000415180590c9a124401283e907da012c3e6834e809712dc12683270096072c0ed80fc809712cc2318b3115261cf4548404584da252463c8c1717322c546f08d5b19b10096000800905460efc0ea82a3004a19b201fc3ef07720f6437f83ef068500f60008009054619b41f7890103aa00965988e7b035d00560008185004a124400a4025800200241858491054612dc38b866316a201e4012805e802b12dc326800100120c2c151866d077e17bc00a805100c50056000800905460c2c1df83bd079a044a000c0090c9a00041528499011a3fa47f58175002a17bc51184b704ca066c33840339916386425f8de0802b000424c90e1001100060198009002a17bc794804b0012000400a803d0bde00cc75e864d096e1cd40eb80b7038e011438981dd03a6018402185f112563c240418435007e016c0f689ea80b7193425b87350bde288c33382c904ca0a647f4403f80b600fa022c0430bde288c3268091010e11bc333807b01020262019c04b007a00540008033001201842f785c914461934022819703aa024404384850cc606ec0a6813b0321011605b80090436018402186dd0106103c2f7831306360c7c11081a70b9217c40458485008a1c4c07086bb0e420d8405182c901b636145f089a8808b00242f78a230c9a021c4568663039100ce02584b7007a002400a85ef0002288c3268045039a39f403e807f03b207141a5809f00b207b409b803311f61fec080809c813f17bc51186670cca021c0db4045807a02dc02580610012010c00a85ef0002288c3268045032e06fc0ea8091010e11bc33380990102116c49a81cf00f5026604880590235011600485f1096e0184326809f0116026413b808108b643dc49a807b09c201147598af721de14e41ad81548133002402184b70c9a01640f688fb02ae026204fc0090bde288c25b864d0cce199404380998e2604040ce408b8a0602443898875110222241718be080f701840218083126a08340918ab68097012c004800100f612dc18380d280f7012c01e8009002a17bc2f881d703a6010c251404b809600f4004801500c2010c109807b01f2026203dc015001200f4030804b0c9a12dc021821300f6040404586630be23afc23e87c3003e3c1a04cc0030055022e18382210c9a415c47d8473090a036406a90ef02761c14759872f086d012e04580990012005425b817303aa012c33181ed1d7e16fc3a2847c809712dc00a864d0202012c6e18e7b131606ba045c099096e00f4030800900860054000864d0422199c332807b020206fc0ea809d027617bc51184b70c9a0994241808b21dd02760c181028133005401e8009008617bc2f881390945018e02c805f809a042c231909706960d1c113801b00c500f601e81d300bd022e288859680bf00f40ad84b70c9a002400a85ef0be217140008a230196075404780671f02017c0cb88ad0ac6022c2e48485029a06ec09d87050d062b3c21a8099013a06ba04cc0bd035d022e00a80010196023c25b80091446193402f85ef007a065c4568563010e019c7c081cd03aa06fc04585f10b8a07bc04c80af0142211c0f58b5b0d76027c0fe8145029d028605788ad1dbe04545208059202a0ea41a4817a80bf00040658067011e) (q (ReplayFast.packedGroup 6 0x1182003cd551af2130c000800700b6015c35384c3000238ba003c0070d3e35746ba805780f2015a03dc0011aed01e625d844d20ee180c28a85110fbe1a143ce872d04de175c3204057889a015a039c2511ea901c61d785f111a101a62948165210a41ba033c28d1e6501965a18eb305e901460ea805080c71a8c69c40619a721ab46b2405f896e2f62025c42b2132012a02dc0071c0d01665938af504b22b6202bc7df05e1014e3db860080a33acc13e810a80973acc73a40479d1a0702022c5ed0cd5010e0ee80f280833db4780403fa15220943954025892a1204012403d812210f201cc477182500ce2a68000805b12d4173402786720cba011c5dd0b69008624a87da8037064c30940018002105200acd450ba234d2004c4e30d7d00060048001002a12dc30190590de619343ce85e51446006c17382310c7e3f843669009203e1afa00dc4b70c9a180c19f40158002193400485e5096e180c82c8a3f0f3a438c2298a23002a0b9c39682310c7e3f8480484330a2237fc03280ca802b000432680090bca19ac23990d1096e180c82c8a3f096e180c3ce87370d761acc16184b70c061e7403380650866157c759831f042e2ab2000c4b70036002400084951446193400a80230e2a1c3c79a87e50d7e00840308043092a074c0eb81dd0ada0e6c26c8ec9085a02041168665044d008e0008015092a008c0e989ce804719340008495004a002200ac01b000200b438a800914461c3c35f8015004e132c74884830042007c0478023008612543268147020600cc33787450ace15840ec810509ca00e410a808101ea00f476583e5120a0dcc489403d811a319c5c5904b1d9500e60308043096e08b40418ec708460c740f440338002002400d80430046051c08184cb1d221c54241801f011e018425b864d0cca1d142b3856103b2218408284e50436069c041842303d100b600084950c9a19ac00485ef004e1b9c4584027801212dc00084950c9a288c79a8f41004b14c429790ef0cd5008e062801b8002006c243808f011a032c000801b090e005c00f84950012288c7cd8b750bde1c3c15e401b8012006c01280010c9a12547cd80230e2a19aa011c009054a000424a8a230045009600480010c9a12547cd8a23096e19cc79a808f0095006e00084950012288c2f780250002006c00a80090bde288c0138e89005a0fcc0f183d110961f94025890a805b288c19c87e51216003c0dc4027803600242f88001092a12dc32683eb07e22dd4802870f20aa118c877824d126a144c193401b801217bc00084951446006c012c2a50536008e3f2854b0195006e00a80090bde17c400084cb092a288c25b801b06461f94485854b002e023423189350a321aec1b180cb001217c404684950a9617bc18d86e900822dd410d87450ace21846e180270329006e00485ef0002288c00d87e500021254029890a803700242f880010996118c1a58e7b092a288c25b864d018202e45ba870f1e6a00b482a90ef002e008449a8513064e04a41138307008a22cc48f40158012000432682a30fad000600080c5002a1aa43568e14802b1ccc6ce40018002005400d80250046193400482a30ce61c4438b8a230d7e14d402d40238066002451180010546009400d8015004600e433687170b9d00e615184b70a222d0c14085e700b100ce012800900020a8c18290610922005451184b70cda1c5c38886bf0a2201c2012c01b002a00240008025007a00ca012c0090be2008c00a84b70c9a198c01c8735007e0094023403f87da000201cc4b70c9a0024331846f0be2008c00a8039004a00fc023d00500e100fe0b787310b3d009625b864d001217c42c38511004a1a2487783d5027500e6000866300120a8c18283bf077211bc23985ef0be2008c00a8a23096e19340bb81d10386061473d8463069a140c01c859f126a3a8400c84e4807312dc2c38af70d0a10a422d402380120004151864d004619bc0008039007b2b2c00440398046006c00a80090067015c06540258a2a041a011c0090002008c00a849108de0a8c51184b70cda1c5c38886bf0a222d0c2cb820503620c9c182906100e1008e00480010036005423784b700461cc439690ef0a222d0c2cb81b1064e0fb40008009002a006c01187310e5a43bc2888b43096e11bc2cb81b1064e0c147a5866305463fb2011c46f096e19341268b5b0d1206d476a401b802a00040048a23096e19347fd801b053a3e6c87785ef0a22099400b80708037002400a8ffb00020a8c511801b0cda155438b87110d7e144423584630071006e00a801b0002198c00482a3096e008c8178831043600fa011c3ef05460b040ea81d9077e106c1828fe68037000400a864d00123fec511801b053a3e6c87785ef0a22099400b82f280370024000801508de12dc1518a23003619b42aa87170e221afc2888b430b2e081478a401b8c9a0a8c51185ef0cc6006c26486c106b206ea00dcf0307de11bc00d83ef096e1cc439683650d7e0eec28881bf0b2d006e2378473096e2d6c2ca8685037e2bdc2148032802b00f4011800900020a8c00a84b70c9a006c3398711074e3a2c012822880370024000803d00460a8c00a8a23096e19342f885ef008e1c4401683a71d16014411386850d7e006c01081f700e100961a08024807b008c0008015096e193414e8e8b05dd) (ReplayFast.packedGroup 6 0x1c1c0358da5024e0984714406b81fe356c7da8cc519a20b641c94049800212c4326823901721ddc3f3826320d9009e087802d000212c43268129004e0004258864d014a2ecc5d880870a4602345d2802b170a01240358bb482531234096811f01862e445d9832916d102e600084b10c9a02e2092cfdb04720a143f3857b01f9043e01680010213031c57740d18a4602c627688330162421a034c0690e1a02c62d0843501f101e62208702805b00b46aa405f84c2012404284e70fea03fa016cd7718b601840168f6b1aea131469c402d80be01840658cab00f202c43ab88330b8a10d406886031ec20d2c31e8349005a043c07540d18d463dac6ca40b19956032c02f806101a202c2079c5af027103462288f511ae102c66ae80798876045c0f88833023a368a02fcc5b00be018405880f300f203443ab85cb1c51034671a8f6b098a36b203cc06101e602c403c812501a21a8c6d240d190661d5c2e284ed01a201b47e481091a510496058805f1c4103ce058807901862eca05ccc0d078102c605885e100be35c2058c0a300f1023621d810b0c6d01e605e807900be3dac04686a3017102362f0809880f302f405a805f00c2023426280b100f202642768f8b0fda39cc790407980aa10ec04c843507ea13b429184a9011202ac38485a51e4212dc30189d708d22054286864500f1017e62d805f00c2032c09280f2824f122c5fd8e02824b16c408b84c51aea122c5fd8d5c81e7033c02fc0bd00c2032c079805f0169045e01a90d70ef61dcc3bb87f11ca20a4402a80890806203c1d282b7056a045c092405f806a435c3bd87730eee3944148805500da02246ad80411f6a06640d181a1056a0494055805f20f602da092c3f5052210ec7308f4d1dca427c073825f03c903ce7b5808e8183023406480c31709023604680c1011d033607f80cd19e1017602e84a71ca21fc44078e5503320acc17b406195de031c76b806081d716bc42240a98e360a8c0c6841d1f21022e000848d0c9a3ae401cc3c31232003c014c0010b5e16c4258848d0c9a3edc23e808b007200a4075881880530004258848d0c9a178c01440398072193400084b1091a181c05490db01d7105c0278044815317b445690191e72137c7e5408b899e0002006c44b091a19ac0228f73001a10b426f90190dfa03ca014c8cb005203aa013c0c30001004e00084b10b5e1234422864d0906022c00b80c909ea004c2a48027024a02a42c98806802700042d781d70e890026000848d0c9a12c421e804d144600241078e710025019638787150e3603e400080c708be03240328315025213d487740658a5e409401c402580021234326866b030e15bc7c884fd090600e40128126805703240004009887a01940f48425001200aa094c0010962193415480fd025217dc0f486bd05410096000848d0c9a12c4012843c823f16c4246864b0e3606347c8866b0a5e2302088c48909a5011e2d78489097602441f381ad0a723d2c25e82950c7203d40088047023d042e25383f701121e44322823881eb12c42d88077891e02443fa812d0ca603d2039c0c90272012e088800d0c06114425881d903aa012a033c0730fde00d402a8077010a1dc40ad877900ce3c02039c7810e3201ca033c28501ca019a039c0350f021dd4780909b1fea0a14039806681c300d402a87810eea3c04070906d1fea01dc142815b00e63152040c5b10916020446f810a8277122c23a413997f611c40354137a08e302a09ac02f1db2098479b909a825f12c4301845108561a1484c8f8880d712c4301806b0221044e1cb8285022504b604885330879022e04586848243000407c844b020e037432684b1091a3cec27d85db0fca04842b5412b891a28d2022c4db008904a636a81278b7617da091c0010962193406a86d107890486465802920a9046e22882f08233232c39b803906423aba02dc04f092212b42258c0b082e13dc02d41158a66024421e870b0255011686780450a09044e2e280fc821f1cc423884b1099a05bc5ad4081891612c404040d389160de432d80d2821714cc0488f2b17ad042613a8f60820f013c1e14047889612247b98047082d041629d853d21de4122038c29b00e1040e2d8848b09a101ce093807280f312a403c4039890200e2005c00b0001036606c905881b7036c7cd410181b63fa207ed011000103e61c7800081ef036c28f40f589f23c7a078c4910301014e0b9805281d31a3469f40e190a23c0206ec5ed09fe373a06dc48d000103662588000805b00b419340d588aa178c40c40d38b5621ca065cb7d018b030c04e40bf8f761fd438a850709ba0cca002c0051c2d02f60028c86817300146cf40b7800a32da05ac0051ad102c60028d6a815f00146b740ab800a37ea053c0051a01028e0618b7c81432e6c2238aa8813f03245c240478d6a011a04ec0051ac902660028e10811f00146ce408d9752001633f80c5000900c613080308117108c2ca403180621e4a02fc0191d6624d402f8462800b0014577408796b213b45d840058d5a0012041ce271066326a040c53302fe11b2003c1f50981001669c80c109860014000811c800b02e46bc8007088a2df434b800480ff0974687407d8dc615c2003c0071a7101e672887cf1cb616041598a32800f1a64003405b892217b47e6818080af013c6e7905b0bc6))) (q (q (ReplayFast.packedGroup 6 0x66402687850ef216c402f84eb00d204346a38169004e026a034c5b100be13ac24580e3017d017e0108009007a00d471980c90d3636a201ac5b10962003c07c807719e100460108019007a16c4245800900c2015401a801119e201643bb8e511cca411202cc0ff01360a1402c906d19a2336c0c6871b00f9016642a851d19b6043465640118b62122c07187bb02f21fd44a9907b0dae1ce437c801101be3acc283841700b2406471540598df215e40b4805909d635da02cd0191b9500d66798e331c5a13ac0bc895320f6373439c8eb30069013677183a3095638b200cc03d0012038c00c804d004233c2026c4af0b62414a00cc4af0b6214b424580910f7605e43fa8f4b1536034c87a86d709e63b6c00880190aba10c420b403d806e057404a802100c200243bb8e51006216c46bb80f91af100c602a8e65019d00567328d388013002401e84551ae900260048015086a01840268135006201640078df880b301840268435006e098484d87710ef241cc3b78031026a00542258e251c0e38cc43e80f5019a38aa024c0491c59013600a80c9004236a2024cd5b19e500f60048d548077112c6ca4009802a10d403084010012047401e848b0b6200ec02480e91a81012602f8060807704742008009007601242288dab1c66045c704404988020024718403b807a10d408e84ab009a0ae401d848b086a047404484511b5236543fe80ad04ce1484766403d886a047441984010012389c255804d0572368a00ac657086a018402a80e3007a00540078ded010603246d58faf1a5e02a46e6816910aa02143868b730eee098412a84ef0fe238c441784510aea382200ac03d086a112c22a80c900c20154024801500b2018c6bc80678962193400e406384c201fa02ccd1d1f5e365200ac049006e024c02c8e091b2a17ec1308dc1002a426c0b4823e80b335e4258864d0bf6002c11c82850eee026c0b48d46809338146d38e310962193411c801d0eee2c9c2fd800b1b920a140b4809a807b10d4030804908aa00f2026c037109a1e843c287790fd222748364049886a03240308d55106634e425582b90f2e35c44158d030152052a01ec0c91aea00c469c403b9c5e1a4c6d3403582d215e2013c2931a05009669481fb19590086040806280271934078400f9aaa0026034806b00f600242d780b3016203e421a8021007600946ba804d004a0084007806900120f9c059806b00f6123406480b10b5e03e421a8033002635d46d18cc502ca08cc042402580d6042403d402180d6028c03d4013830e1e2c7798013090d0026034806b00f6003c0638049001200840138025006a00ec0258059088e00f4728804d00cb36948548cc480b32cd456a843f1665012e59b8e2919de025c711403580d6032403d4025801e01a4035807b009205cc06480270076123401a804b088e3eac012804d84c2426c3b887790fd2019a012c0251a1d012e01a800f00d201ac03d8049004205cc0648027091a031c580802500b22b847f18fd70b9a0a243bf843513ee1ecc07c81d91a6100d6007806900d601ec02480211ae9009e007806900d601ec0248021018e030c5548bb3176a02840258b69033e12a401a869521522a545b8878504c21fa40138b848097003c035807b018601a40248021176a031c554848d02e60234012c091020214ec29e80d70c9a013451190ef115a19ac36c890c8043012c820400980d212dc024864d00d601ec00780c7018602940c385b1019201d408d8103086a01bc01080250e1e1c5403280fd050a427c27382df00120aa2037c09f15522ecc5b48bb504c200d4037404980d201ac03d800f018e030c0528bb7167201cc71784471f56047469680491b5102c62468603016102ce0358d7681631ac406c406b814a003c034809d1ed602cc03580c7016101ae034809d001e031c0358f6b01c6029458080b31b4e39dc2238fab0fde038468740b381e601ca035c069001e0294060809d0186031c55484c5176a01cc2d7806a81632bbc2628d74811b1a545b8405d896208e402e843508de2112034cd551aba02340658069013902366ae80870196003c07184a7011a0a447bf877715de394421d8f4d0a8a15f2046cf6b1a71021e063809c80d335dc034843b02110206064809c80eb12c4040406b819204e2034c0010962193409240678226374a024c26100cd00b67bb8f00804f3ee406d400f9aaa00b4000848d096219340878055004e03dc0078049012603242d780eb18c610d401e8c0d1906410464b82611ef20214273815b06f202ca024c00f005a00040618b58807b1ddc3f381131e01003e016802701ee043c02a83f500021234258864d011200f404980ff20da1ddc3bd8c0d0ee603242d780eb086a20cc0428b730e1a09442e280e703c2003c6d18e0104c24104711400f81fa0004064864d027621b4007800312c900f601680a30001009e62d810f005a000424684b10c9a009c03580491c4213b40b580b100d2148401e8cec8093356c068802b00aa193400084b1091a368c6758091087a01d40248faf1c02349c09781051c460a141308f79114603b4042407580da000432684471f7a046c711406b821e009c01a8055005a000424684b10c9a04b407f906d0efe1ddc3bd87dd1ca230343b980c90b62040c08f8435010a2dcc38680750b8a03bc07e866b050a) (ReplayFast.packedGroup 5 0xa24836815b0296340c07281330d8610ec07d8d5c8027020469c400d9ae20e2465c4007805e02641c480b6800735cc0048c5b0002000c25582b9105600bc02a8e5305a2001c65c8d77029613ac2d8809c800f3d6c3c284ab057220ac3f4802f00aa394c1688d77050a00bc0a5805507ea1ffc322871b02e2171420584e70ade168401f4003800606640cf8007089e411405b4007801202f40648c628007000c002c00918b5000e00084ab026201040018d47050a033c0478f6b00360012001c15b000219dc0528367052e0a4c0b18003000a02dc0538495000e0452001d0450b62122c06b8fde80032bbc6bc802f0012003c00680350026000c64a8ced020e00047148e2102ca2c442948777002a03e4086803303aa032401e4015801a12c400784350896042c7014003802600d400684b1001e00bc00484a9000631140cf838919260324091810318c6325c21a88588007004c01a864d001a12c4007802f020e00647db801f002e000c847804b003a32e485483890f0e38043b98014803b013c258844b01f201442164019806a003c006810700261934258802f00aa009c2a081fb00961ae400c8dd119c61bf4220801d1e7209741d780248033120c08384b109120062013c483006a003c0068107002612c4244802f0002012c35c8ceb21521e1c3b980151c020066225813701f211f437e8033008500567928ff71b463fec6934013801e003401a864d096212240968091087a14ec00c853d005e00540098d8101fa10d422582851e0200b4064877b007638143b98f1a802b00d4326800d001e12242588091087a04b402a8009002a01140158435075e318c7d78c528033041c06a90cf1231000600085b102410046057800d804201ea004c09d004200446b8806120e61ddc7288009019200da004c00d001203aa00ac48d012212c4007864d087a03c40228818801b018483987771ca20064008800901c6032401b8d77001a009c00a8daa804f018483987771ca2009a006c0910962003c07c864d03ba00a40458fb70cd6246429e800d023100de24684891b52003c863401580aa005200cc019006b00846bb401980c2015400c87771ca200d401b800f0092399401c4037806a00643bb8e5100c200dc01cc0c900c900de004810d006a00643bb8e5101fe0044030803705a23d6c02480f9011619340ea803900da012c01ec27f0c5100d600c87771ca2002403085af019203e469c80279eb635e200cc0ff002200240309073013641b46f2810d1a4e0a240648da280230024030848b0b6200f400c8021006a00440cc804d0f0a1de4013805919e1009e0308019001200f401080350022)) (q (ReplayFast.packedGroup 4 0x47469c40059aee000c25582b9052220ac1688003010e17f2001c0110192021c57780070022021c00085af1af2003c002800301f210d4225800b1c46368c700826100cd002e0178011010e00042d78d79001e001425780090a5a2e5c6318c9700f2320a001cd79001e00840438001001238945cb8002800f00846bb802f1af200440438001001e011c2d780050c9a03e421a844b000e002c7028cef00ba2dda005cd790c9a003c0438001002212bc031826100163654142802c800f35e4008808500ce1032002c5af0221000e0108c9880032bbc00180011aee01540178e530025000e0008003000a001c6aa804f092203740838a21207e178c05a80570156026420b84f7086a3f3400682851ec5003625580891e0220ac3bb87f108221a0487c4007800e000c6aa40078002001c04e8d73005e01542558009001a10d422580151a5634741cc8e5f0fee1dd43c68e1e802b000404e8d73001a112c00a400d800200140d98007001a027402d8d03002b35d44098d5c800f001406e804f1ff2043400a80b5000e118404880d705ea014c4568e3d004500560868001000a00546ba8435005e005c305803a802f3a7c69c4015892201c2001c00918b6000c00a8d73001b00bc0064015810200bc00084ab01ae004c7ad82b90f0a20ac3bc87e9050a) (ReplayFast.packedGroup 2 0x80bb013900065f880c516fa02740648061005e00140018087000200246b88c5b1a723d6c3c2877916220f9c65c4005810e2bbc0438001095e00142468009005e001c3c287790192316c69c812b022a351c5858cb8800f00c40014005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25878 : (runProg 6 (evenMask 217) (s25878,get4 s25878 0) p25878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h44 h56 h72 h80 h85 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s25878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,Z5315,Z906,Z906⟩,⟨Z1712,(R (R Z7111 u44 44) u108 108),Z1712,Z1712⟩,⟨Z2621,(R (R Z7776 u44 44) u108 108),Z2621,Z2621⟩⟩,⟨⟨(R u72 Z186 72),Z4146,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1040,Z5736,Z1040,Z1040⟩,⟨(R u101 Z1901 101),Z7254,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2819⟩,⟨⟨Z504,Z4414,Z504,Z504⟩,⟨(R Z1330 u25 25),(R (R Z6822 u44 44) u108 108),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2164 u108 108),(R (R Z7493 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z707,Z4732,Z707,Z707⟩,⟨Z1513,(R (R Z6967 u21 21) u85 85),Z1513,Z1513⟩,⟨Z2403,(R (R Z7624 u21 21) u85 85),Z2403,Z2403⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,Z5376,Z927,Z927⟩,⟨Z1791,(R (R Z7138 u44 44) u108 108),Z1791,Z1791⟩,⟨(R u56 Z2658 56),(R (R Z7818 u44 44) u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z290,Z4188,Z290,Z290⟩,⟨Z1138,Z6714,Z1138,Z1138⟩,⟨(R u37 Z1962 37),Z7283,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨(R u91 Z557 91),Z4516,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z6848,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z7534,Z2276,Z2276⟩,(R Z3207 u128 128)⟩,⟨⟨Z742,Z5089,Z742,Z742⟩,⟨Z1535,Z6997,Z1535,Z1535⟩,⟨Z2435,Z7663,Z2435,Z2435⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z964 91),Z5452,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1828,Z7178,Z1828,Z1828⟩,(R Z2696 u120 120)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4266,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1183,Z6755,Z1183,Z1183⟩,⟨Z2009,Z7333,Z2009,Z2009⟩,(R u57 Z2948 57)⟩,⟨⟨Z618,Z4580,Z618,Z618⟩,⟨(R u91 Z1425 91),Z6874,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,(R (R Z7576 u21 21) u85 85),Z2329,Z2329⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R u80 Z806 80),Z5124,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1554 27),Z7037,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2532 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,Z5569,Z1008,Z1008⟩,⟨(R Z1869 u108 108),Z7230,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2784⟩,⟨⟨(R Z455 u89 89),Z4342,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u56 Z1214 56),(R (R Z6799 u44 44) u108 108),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2106 121),Z7359,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3052⟩,⟨⟨Z678,Z4666,Z678,Z678⟩,⟨(R Z1496 u89 89),Z6920,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2367,(R (R Z7600 u21 21) u85 85),Z2367,Z2367⟩,Z3317⟩,⟨⟨Z830,Z5154,Z830,Z830⟩,⟨Z1603,(R (R Z7088 u44 44) u108 108),Z1603,Z1603⟩,⟨Z2578,Z7743,Z2578,Z2578⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,Z5340,Z910,Z910⟩,⟨Z1736,Z7118,Z1736,Z1736⟩,⟨Z2639,(R (R Z7780 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4154,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1107,Z5752,Z1107,Z1107⟩,⟨(R u101 Z1932 101),Z7266,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R Z2856 u120 120)⟩,⟨⟨Z509,Z4436,Z509,Z509⟩,⟨Z1348,Z6829,Z1348,Z1348⟩,⟨Z2168,(R (R Z7498 u21 21) u85 85),Z2168,Z2168⟩,(R u64 Z3172 64)⟩,⟨⟨(R u80 Z711 80),Z4981,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1517,Z6977,Z1517,Z1517⟩,⟨Z2415,Z7643,Z2415,Z2415⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z5381,Z931,Z931⟩,⟨Z1811,Z7148,Z1811,Z1811⟩,⟨(R u56 Z2664 56),(R (R Z7823 u44 44) u108 108),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4210,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1142 u85 85),(R (R Z6724 u44 44) u108 108),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1973 37),Z7308,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u64 (R u56 Z2877 56) 64)⟩,⟨⟨Z579,Z4530,Z579,Z579⟩,⟨Z1394,Z6854,Z1394,Z1394⟩,⟨(R u37 Z2285 37),(R (R Z7547 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3211⟩,⟨⟨(R u80 Z752 80),Z5093,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1540,(R (R Z7009 u44 44) u108 108),Z1540,Z1540⟩,⟨(R u64 Z2449 64),(R (R Z7670 u44 44) u108 108),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z5463,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1837,Z7184,Z1837,Z1837⟩,(R u37 Z2712 37)⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4292,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R Z1195 u85 85),Z6760,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u72 Z2044 72),Z7339,(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u57 Z2955 57)⟩,⟨⟨Z640,Z4598,Z640,Z640⟩,⟨(R u91 Z1429 91),(R (R Z6894 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2345,(R (R Z7582 u21 21) u85 85),Z2345,Z2345⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5129,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u27 Z1565 27),(R (R Z7046 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2551,(R (R Z7714 u44 44) u108 108),Z2551,Z2551⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,Z5601,Z1016,Z1016⟩,⟨(R (R u37 Z1888 37) u38 38),Z7235,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2799⟩,⟨⟨Z466,Z4358,Z466,Z466⟩,⟨(R u72 Z1230 72),(R (R Z6807 u21 21) u85 85),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2122,Z7373,Z2122,Z2122⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z688,Z4682,Z688,Z688⟩,⟨Z1501,(R (R Z6925 u44 44) u108 108),Z1501,Z1501⟩,⟨Z2374,(R (R Z7607 u21 21) u85 85),Z2374,Z2374⟩,Z3327⟩,⟨⟨(R u65 Z866 65),Z5165,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1635 80),(R (R Z7096 u21 21) u85 85),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2582,(R (R Z7750 u44 44) u108 108),Z2582,Z2582⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z5352,Z916,Z916⟩,⟨Z1755,Z7124,Z1755,Z1755⟩,⟨(R Z2645 u123 123),(R (R Z7797 u44 44) u108 108),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4164,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1111,Z5772,Z1111,Z1111⟩,⟨(R u101 Z1937 101),Z7270,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u56 Z2862 56)⟩,⟨⟨(R u27 Z520 27),Z4468,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1355 u89 89),Z6836,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2207,Z7506,Z2207,Z2207⟩,Z3193⟩,⟨⟨Z715,Z5073,Z715,Z715⟩,⟨Z1525,(R (R Z6985 u44 44) u108 108),Z1525,Z1525⟩,⟨Z2424,Z7648,Z2424,Z2424⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z5405,Z935,Z935⟩,⟨Z1815,Z7159,Z1815,Z1815⟩,⟨Z2681,(R (R Z7828 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z334 72),Z4246,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1146 u85 85),Z6738,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1987 101),(R (R Z7321 u21 21) u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4546,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1399 27),Z6859,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),(R (R Z7567 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3257⟩,⟨⟨(R u80 Z757 80),Z5104,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1544,(R (R Z7016 u44 44) u108 108),Z1544,Z1544⟩,⟨(R u80 Z2476 80),Z7675,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z5491,Z989,Z989⟩,⟨Z1850,Z7207,Z1850,Z1850⟩,(R u101 Z2734 101)⟩,⟨⟨(R u1 Z424 1),Z4314,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1201,Z6769,Z1201,Z1201⟩,⟨(R Z2058 u120 120),(R (R Z7346 u44 44) u108 108),(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u121 Z2975 121)⟩,⟨⟨Z665,Z4620,Z665,Z665⟩,⟨Z1457,Z6906,Z1457,Z1457⟩,⟨(R Z2353 u38 38),(R (R Z7588 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u80 Z816 80),Z5138,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1585 91),(R (R Z7055 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2561,Z7724,Z2561,Z2561⟩,Z3575⟩⟩,⟨⟨⟨Z161,Z4126,Z161,Z161⟩,⟨Z1026,Z5636,Z1026,Z1026⟩,⟨(R u101 Z1892 101),Z7242,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2803 u120 120)⟩,⟨⟨Z478,Z4372,Z478,Z478⟩,⟨Z1238,(R (R Z6812 u21 21) u85 85),Z1238,Z1238⟩,⟨(R Z2140 u44 44),(R (R Z7380 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z694 u16 16),Z4690,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1505,(R (R Z6952 u44 44) u108 108),Z1505,Z1505⟩,⟨Z2379,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z2379,Z2379⟩,Z3352⟩,⟨⟨Z884,Z5177,Z884,Z884⟩,⟨(R u80 Z1649 80),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2586,Z7755,Z2586,Z2586⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z5366,Z922,Z922⟩,⟨Z1763,(R (R Z7130 u44 44) u108 108),Z1763,Z1763⟩,⟨Z2651,Z7803,Z2651,Z2651⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4178,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1132,Z5850,Z1132,Z1132⟩,⟨(R u101 Z1941 101),(R (R Z7275 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨(R u91 Z544 91),Z4490,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6842,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7522,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3203⟩,⟨⟨Z724,Z5078,Z724,Z724⟩,⟨Z1530,Z6993,Z1530,Z1530⟩,⟨Z2431,Z7655,Z2431,Z2431⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z944 27),Z5436,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1821,Z7168,Z1821,Z1821⟩,Z2689⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4256,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1158,(R (R Z6751 u21 21) u85 85),Z1158,Z1158⟩,⟨(R u101 Z1997 101),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u80 Z602 80),Z4562,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1421 91),(R (R Z6866 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3263 u123 123)⟩,⟨⟨Z764,Z5116,Z764,Z764⟩,⟨Z1548,Z7022,Z1548,Z1548⟩,⟨(R u57 Z2499 57),Z7683,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4072,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1002,Z5509,Z1002,Z1002⟩,⟨(R Z1865 u108 108),(R (R Z7219 u21 21) u85 85),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u56 Z2757 56)⟩,⟨⟨(R u65 Z441 65),Z4324,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1206,(R (R Z6793 u21 21) u85 85),Z1206,Z1206⟩,⟨(R u121 Z2093 121),Z7354,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z670,Z4650,Z670,Z670⟩,⟨Z1483,(R (R Z6910 u44 44) u108 108),Z1483,Z1483⟩,⟨Z2358,(R (R Z7593 u21 21) u85 85),Z2358,Z2358⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5145,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u91 Z1592 91),Z7065,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2571,Z7737,Z2571,Z2571⟩,Z3593⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4134,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1030,Z5691,Z1030,Z1030⟩,⟨(R u101 Z1896 101),Z7249,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u56 Z2807 56)⟩,⟨⟨Z491,Z4380,Z491,Z491⟩,⟨(R Z1249 u120 120),(R (R Z6816 u21 21) u85 85),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2160,(R (R Z7489 u21 21) u85 85),Z2160,Z2160⟩,(R u121 Z3138 121)⟩,⟨⟨(R u80 Z701 80),Z4722,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1509,(R (R Z6961 u21 21) u85 85),Z1509,Z1509⟩,⟨Z2388,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z2388,Z2388⟩,Z3373⟩,⟨⟨Z896,Z5215,Z896,Z896⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7104 u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2592,Z7766,Z2592,Z2592⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z5316,Z907,Z907⟩,⟨Z1726,Z7112,Z1726,Z1726⟩,⟨Z2626,(R (R Z7777 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z191,Z4148,Z191,Z191⟩,⟨Z1041,Z5737,Z1041,Z1041⟩,⟨(R u101 Z1902 101),(R (R Z7258 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2850⟩,⟨⟨Z506,Z4424,Z506,Z506⟩,⟨(R Z1331 u25 25),Z6823,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2165 u108 108),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 Z708 80),Z4911,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1514,Z6972,Z1514,Z1514⟩,⟨Z2406,(R (R Z7627 u21 21) u85 85),Z2406,Z2406⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,Z5377,Z928,Z928⟩,⟨Z1799,Z7139,Z1799,Z1799⟩,⟨(R u56 Z2659 56),(R (R Z7819 u44 44) u108 108),(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨Z298,Z4190,Z298,Z298⟩,⟨Z1139,Z6720,Z1139,Z1139⟩,⟨(R u37 Z1969 37),Z7287,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨(R u91 Z558 91),Z4520,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),(R (R Z6849 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z7540,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3208 u128 128)⟩,⟨⟨Z744,Z5090,Z744,Z744⟩,⟨Z1537,Z6999,Z1537,Z1537⟩,⟨Z2437,(R (R Z7667 u44 44) u108 108),Z2437,Z2437⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),Z5457,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1830,Z7180,Z1830,Z1830⟩,(R Z2699 u120 120)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4270,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1184,Z6756,Z1184,Z1184⟩,⟨Z2011,Z7334,Z2011,Z2011⟩,(R u57 Z2949 57)⟩,⟨⟨Z619,Z4584,Z619,Z619⟩,⟨(R u91 Z1426 91),Z6878,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2333,(R (R Z7578 u21 21) u85 85),Z2333,Z2333⟩,(R u64 Z3270 64)⟩,⟨⟨(R u80 Z807 80),Z5125,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u27 Z1558 27),(R (R Z7040 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,(R (R Z7705 u44 44) u108 108),Z2537,Z2537⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4096,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1011,Z5587,Z1011,Z1011⟩,⟨(R Z1870 u108 108),(R (R Z7231 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2796⟩,⟨⟨Z459,Z4344,Z459,Z459⟩,⟨(R u56 Z1216 56),Z6800,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2109 121),(R (R Z7363 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z679,Z4668,Z679,Z679⟩,⟨(R (R Z1498 u85 85) u89 89),Z6921,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2368,(R (R Z7601 u21 21) u85 85),Z2368,Z2368⟩,Z3319⟩,⟨⟨(R u1 Z833 1),Z5155,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1606,Z7089,Z1606,Z1606⟩,⟨Z2579,Z7744,Z2579,Z2579⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,Z5341,Z911,Z911⟩,⟨(R Z1737 u38 38),Z7119,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2641 u123 123),Z7782,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4156,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1108,Z5754,Z1108,Z1108⟩,⟨(R u101 Z1933 101),Z7267,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2858⟩,⟨⟨Z510,Z4446,Z510,Z510⟩,⟨Z1350,(R (R Z6832 u44 44) u108 108),Z1350,Z1350⟩,⟨(R Z2169 u108 108),(R (R Z7499 u21 21) u85 85),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u80 Z712 80),Z5065,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1518,Z6978,Z1518,Z1518⟩,⟨Z2416,(R (R Z7645 u44 44) u108 108),Z2416,Z2416⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,Z5401,Z932,Z932⟩,⟨Z1812,(R (R Z7152 u44 44) u108 108),Z1812,Z1812⟩,⟨(R u56 Z2665 56),(R (R Z7824 u44 44) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R Z322 u8 8),Z4228,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1143 u85 85),Z6727,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1974 37),Z7309,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u56 Z2878 56)⟩,⟨⟨(R Z586 u16 16),Z4532,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1395 27),(R (R Z6856 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),(R (R Z7548 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u80 Z753 80),Z5099,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1541,Z7010,Z1541,Z1541⟩,⟨Z2463,(R (R Z7671 u44 44) u108 108),Z2463,Z2463⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z979 91),Z5466,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1845,Z7186,Z1845,Z1845⟩,(R u37 Z2714 37)⟩,⟨⟨(R u72 Z402 72),Z4306,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1197 u85 85),(R (R Z6766 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u72 Z2046 72),Z7340,(R u72 Z2046 72),(R u72 Z2046 72)⟩,(R u57 Z2956 57)⟩,⟨⟨Z643,Z4612,Z643,Z643⟩,⟨(R u91 Z1430 91),Z6897,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2348,(R (R Z7584 u21 21) u85 85),Z2348,Z2348⟩,(R u64 Z3274 64)⟩,⟨⟨(R u80 Z813 80),Z5131,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u27 Z1570 27),Z7049,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2553,(R (R Z7715 u44 44) u108 108),Z2553,Z2553⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z5602,Z1018,Z1018⟩,⟨(R u101 Z1889 101),Z7236,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2800 u120 120)⟩,⟨⟨Z471,Z4360,Z471,Z471⟩,⟨Z1232,(R (R Z6808 u21 21) u85 85),Z1232,Z1232⟩,⟨Z2134,(R (R Z7377 u44 44) u108 108),Z2134,Z2134⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨Z689,Z4684,Z689,Z689⟩,⟨Z1502,Z6926,Z1502,Z1502⟩,⟨Z2376,(R (R Z7608 u21 21) u85 85),Z2376,Z2376⟩,Z3337⟩,⟨⟨(R u65 Z872 65),Z5171,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u80 Z1640 80),(R (R Z7097 u21 21) u85 85),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2583,(R (R Z7751 u44 44) u108 108),Z2583,Z2583⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z918,Z5353,Z918,Z918⟩,⟨Z1759,Z7126,Z1759,Z1759⟩,⟨(R Z2646 u123 123),(R (R Z7798 u44 44) u108 108),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z247,Z4166,Z247,Z247⟩,⟨Z1112,Z5773,Z1112,Z1112⟩,⟨(R u101 Z1938 101),(R (R Z7272 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u56 Z2863 56)⟩,⟨⟨(R u27 Z522 27),Z4470,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1356 u89 89),Z6839,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2211,Z7509,Z2211,Z2211⟩,Z3194⟩,⟨⟨Z716,Z5074,Z716,Z716⟩,⟨Z1526,Z6986,Z1526,Z1526⟩,⟨Z2427,Z7652,Z2427,Z2427⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z5409,Z936,Z936⟩,⟨Z1817,Z7160,Z1817,Z1817⟩,⟨Z2683,(R (R Z7830 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z352,Z4250,Z352,Z352⟩,⟨Z1148,(R (R Z6741 u44 44) u108 108),Z1148,Z1148⟩,⟨(R u101 Z1988 101),(R (R Z7322 u21 21) u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u80 Z592 80),Z4548,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1400 27),(R (R Z6863 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),(R (R Z7568 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u80 Z758 80),Z5112,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1545,(R (R Z7017 u44 44) u108 108),Z1545,Z1545⟩,⟨(R (R Z2482 u108 108) u128 128),Z7676,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,⟨Z992,Z5492,Z992,Z992⟩,⟨Z1854,(R (R Z7208 u44 44) u108 108),Z1854,Z1854⟩,(R u101 Z2738 101)⟩,⟨⟨(R Z429 u25 25),Z4318,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1202,Z6770,Z1202,Z1202⟩,⟨(R u57 Z2067 57),Z7347,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2976 121)⟩,⟨⟨Z666,Z4626,Z666,Z666⟩,⟨(R (R Z1469 u21 21) u25 25),Z6907,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R Z2354 u38 38),(R (R Z7589 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5139,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1586 91),Z7057,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2563,Z7733,Z2563,Z2563⟩,Z3577⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4128,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1027,Z5656,Z1027,Z1027⟩,⟨(R u101 Z1893 101),Z7244,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2804⟩,⟨⟨Z480,Z4374,Z480,Z480⟩,⟨(R u72 Z1239 72),(R (R Z6813 u21 21) u85 85),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2148,(R (R Z7381 u44 44) u108 108),Z2148,Z2148⟩,(R u121 Z3132 121)⟩,⟨⟨(R u80 Z698 80),Z4692,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1506,Z6956,Z1506,Z1506⟩,⟨Z2380,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z2380,Z2380⟩,Z3353⟩,⟨⟨Z887,Z5180,Z887,Z887⟩,⟨(R Z1654 u128 128),(R (R Z7101 u21 21) u85 85),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2587,Z7759,Z2587,Z2587⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z5371,Z924,Z924⟩,⟨Z1765,Z7131,Z1765,Z1765⟩,⟨(R u56 Z2652 56),Z7804,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R Z272 u38 38),Z4180,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1134,Z5851,Z1134,Z1134⟩,⟨Z1958,(R (R Z7276 u44 44) u108 108),Z1958,Z1958⟩,(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨(R u91 Z548 91),Z4508,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),Z6843,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7523,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3204⟩,⟨⟨Z735,Z5081,Z735,Z735⟩,⟨Z1531,(R (R Z6994 u44 44) u108 108),Z1531,Z1531⟩,⟨Z2432,Z7656,Z2432,Z2432⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z945 27),Z5441,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1822,(R (R Z7175 u21 21) u85 85),Z1822,Z1822⟩,Z2693⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4258,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1167,Z6752,Z1167,Z1167⟩,⟨(R u101 Z1998 101),(R (R Z7326 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u80 Z603 80),Z4564,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1422 91),(R (R Z6867 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R (R Z7572 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u64 Z3265 64)⟩,⟨⟨Z770,Z5117,Z770,Z770⟩,⟨Z1550,Z7023,Z1550,Z1550⟩,⟨(R u121 Z2516 121),Z7688,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,Z5519,Z1003,Z1003⟩,⟨(R Z1866 u108 108),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2758⟩,⟨⟨(R u65 Z443 65),Z4326,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1208 56),Z6795,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2096 121),(R (R Z7355 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2980 121)⟩,⟨⟨Z671,Z4652,Z671,Z671⟩,⟨Z1489,Z6911,Z1489,Z1489⟩,⟨Z2361,(R (R Z7595 u21 21) u85 85),Z2361,Z2361⟩,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R u80 Z822 80),Z5146,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1596 91),Z7083,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z7739,Z2573,Z2573⟩,Z3595⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4140,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1031,Z5710,Z1031,Z1031⟩,⟨(R u101 Z1897 101),(R (R Z7250 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u56 Z2811 56)⟩,⟨⟨Z495,Z4398,Z495,Z495⟩,⟨Z1307,Z6819,Z1307,Z1307⟩,⟨Z2161,(R (R Z7490 u21 21) u85 85),Z2161,Z2161⟩,(R u121 Z3142 121)⟩,⟨⟨Z702,Z4724,Z702,Z702⟩,⟨Z1510,(R (R Z6962 u21 21) u85 85),Z1510,Z1510⟩,⟨Z2389,(R (R Z7620 u21 21) u85 85),Z2389,Z2389⟩,Z3375⟩,⟨⟨Z898,Z5220,Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7105 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,(R (R Z7769 u44 44) u108 108),Z2594,Z2594⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,Z5320,Z908,Z908⟩,⟨(R Z1734 u38 38),Z7114,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2627,(R (R Z7778 u44 44) u108 108),Z2627,Z2627⟩⟩,⟨⟨Z194,Z4150,Z194,Z194⟩,⟨Z1095,Z5750,Z1095,Z1095⟩,⟨(R u101 Z1903 101),Z7261,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2853 u120 120)⟩,⟨⟨Z507,Z4426,Z507,Z507⟩,⟨Z1344,Z6824,Z1344,Z1344⟩,⟨(R Z2166 u108 108),(R (R Z7495 u21 21) u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3155⟩,⟨⟨(R u80 Z709 80),Z4959,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1515,(R (R Z6975 u44 44) u108 108),Z1515,Z1515⟩,⟨Z2411,(R (R Z7636 u44 44) u108 108),Z2411,Z2411⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,Z5379,Z929,Z929⟩,⟨Z1801,(R (R Z7145 u44 44) u108 108),Z1801,Z1801⟩,⟨(R u56 Z2660 56),(R (R Z7820 u44 44) u108 108),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z300,Z4194,Z300,Z300⟩,⟨Z1140,Z6721,Z1140,Z1140⟩,⟨(R u37 Z1970 37),Z7290,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u56 Z2875 56)⟩,⟨⟨Z560,Z4526,Z560,Z560⟩,⟨(R u91 Z1390 91),Z6850,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2281 37),Z7543,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3209⟩,⟨⟨(R Z747 u16 16),Z5091,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1538,(R (R Z7002 u44 44) u108 108),Z1538,Z1538⟩,⟨(R u64 Z2438 64),(R (R Z7668 u44 44) u108 108),(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z971 91),Z5461,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1831,(R (R Z7181 u44 44) u108 108),Z1831,Z1831⟩,Z2700⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4272,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1193,(R (R Z6757 u44 44) u108 108),Z1193,Z1193⟩,⟨(R u56 Z2028 56),(R (R Z7336 u44 44) u108 108),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u57 Z2953 57)⟩,⟨⟨Z621,Z4588,Z621,Z621⟩,⟨(R u91 Z1427 91),Z6890,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2341,(R (R Z7579 u21 21) u85 85),Z2341,Z2341⟩,(R u64 Z3271 64)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5127,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u27 Z1559 27),Z7042,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,(R (R Z7712 u44 44) u108 108),Z2541,Z2541⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4098,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1013,Z5591,Z1013,Z1013⟩,⟨(R u37 Z1879 37),Z7232,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2797⟩,⟨⟨Z460,Z4346,Z460,Z460⟩,⟨(R u56 Z1219 56),Z6803,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2112,(R (R Z7370 u44 44) u108 108),Z2112,Z2112⟩,Z3093⟩,⟨⟨Z680,Z4670,Z680,Z680⟩,⟨(R (R Z1499 u85 85) u89 89),Z6922,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2369,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z2369,Z2369⟩,Z3321⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z5156,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u64 Z1621 64),Z7093,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2580,(R (R Z7748 u44 44) u108 108),Z2580,Z2580⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z913,Z5345,Z913,Z913⟩,⟨Z1749,(R (R Z7121 u44 44) u108 108),Z1749,Z1749⟩,⟨(R Z2642 u123 123),Z7783,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4160,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1109,Z5758,Z1109,Z1109⟩,⟨(R u101 Z1934 101),Z7268,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u56 Z2860 56)⟩,⟨⟨Z511,Z4448,Z511,Z511⟩,⟨Z1351,Z6833,Z1351,Z1351⟩,⟨Z2170,Z7504,Z2170,Z2170⟩,Z3178⟩,⟨⟨(R u80 Z713 80),Z5066,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1519,Z6979,Z1519,Z1519⟩,⟨Z2418,Z7646,Z2418,Z2418⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3784,Z35,Z35⟩,⟨Z933,Z5402,Z933,Z933⟩,⟨Z1813,(R (R Z7154 u44 44) u108 108),Z1813,Z1813⟩,⟨(R u56 Z2666 56),(R (R Z7825 u44 44) u108 108),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4230,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1144 u85 85),Z6734,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1985 101),(R (R Z7313 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4542,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1396 27),Z6857,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2304 101),(R (R Z7549 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3251⟩,⟨⟨(R u80 Z754 80),Z5100,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1542,Z7011,Z1542,Z1542⟩,⟨(R u80 Z2465 80),Z7673,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z5474,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1847,Z7203,Z1847,Z1847⟩,(R u101 Z2729 101)⟩,⟨⟨(R u1 Z411 1),Z4308,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1198 u85 85),Z6767,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u72 Z2052 72),Z7341,(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u121 Z2973 121)⟩,⟨⟨Z650,Z4614,Z650,Z650⟩,⟨Z1446,Z6901,Z1446,Z1446⟩,⟨(R Z2350 u38 38),(R (R Z7585 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5132,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u91 Z1580 91),Z7050,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2557,(R (R Z7716 u44 44) u108 108),Z2557,Z2557⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,⟨Z1019,Z5606,Z1019,Z1019⟩,⟨(R u101 Z1890 101),Z7238,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2801 u120 120)⟩,⟨⟨Z472,Z4362,Z472,Z472⟩,⟨(R u72 Z1233 72),(R (R Z6810 u21 21) u85 85),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2135,(R (R Z7378 u44 44) u108 108),Z2135,Z2135⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z690,Z4686,Z690,Z690⟩,⟨Z1503,Z6928,Z1503,Z1503⟩,⟨Z2377,(R (R Z7609 u21 21) u85 85),Z2377,Z2377⟩,Z3341⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5175,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u80 Z1644 80),(R (R Z7098 u21 21) u85 85),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2584,(R (R Z7752 u44 44) u108 108),Z2584,Z2584⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z920,Z5356,Z920,Z920⟩,⟨Z1760,Z7128,Z1760,Z1760⟩,⟨Z2647,(R (R Z7799 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4168,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1114,Z5776,Z1114,Z1114⟩,⟨(R u101 Z1939 101),(R (R Z7273 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u64 (R u56 Z2864 56) 64)⟩,⟨⟨(R u27 Z524 27),Z4472,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1357 u89 89),Z6840,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2214,Z7516,Z2214,Z2214⟩,Z3201⟩,⟨⟨Z717,Z5075,Z717,Z717⟩,⟨Z1527,Z6988,Z1527,Z1527⟩,⟨Z2429,(R (R Z7653 u44 44) u108 108),Z2429,Z2429⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z938 27),Z5431,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1818,Z7163,Z1818,Z1818⟩,⟨Z2687,Z7833,Z2687,Z2687⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4252,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1154,Z6744,Z1154,Z1154⟩,⟨(R u101 Z1995 101),(R (R Z7323 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z593,Z4550,Z593,Z593⟩,⟨(R u27 Z1402 27),(R (R Z6864 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),(R (R Z7569 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u80 Z759 80),Z5113,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1546,(R (R Z7018 u44 44) u108 108),Z1546,Z1546⟩,⟨(R u57 Z2490 57),Z7678,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4058,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,Z5493,Z995,Z995⟩,⟨Z1856,(R (R Z7215 u21 21) u85 85),Z1856,Z1856⟩,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z434 65),Z4320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1203,(R (R Z6772 u44 44) u108 108),Z1203,Z1203⟩,⟨(R u57 Z2070 57),Z7349,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2977 121)⟩,⟨⟨Z668,Z4644,Z668,Z668⟩,⟨(R Z1470 u25 25),Z6908,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2355 u38 38),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5141,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u91 Z1590 91),Z7060,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2568,(R (R Z7734 u44 44) u108 108),Z2568,Z2568⟩,Z3579⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4130,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1028,Z5657,Z1028,Z1028⟩,⟨(R u101 Z1894 101),Z7246,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2805 u120 120)⟩,⟨⟨Z484,Z4376,Z484,Z484⟩,⟨(R u72 Z1241 72),(R (R Z6814 u21 21) u85 85),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2150,Z7384,Z2150,Z2150⟩,(R u121 Z3136 121)⟩,⟨⟨(R u80 Z699 80),Z4704,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1507,(R (R Z6959 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2381,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z2381,Z2381⟩,Z3359⟩,⟨⟨Z890,Z5181,Z890,Z890⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7102 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2588,Z7760,Z2588,Z2588⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3749,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z5373,Z925,Z925⟩,⟨Z1787,Z7132,Z1787,Z1787⟩,⟨(R u56 Z2653 56),Z7808,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨(R u72 Z285 72),Z4182,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1136,Z5854,Z1136,Z1136⟩,⟨(R u37 Z1959 37),Z7279,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u91 Z550 91),Z4512,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),Z6844,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7532 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R Z3205 u128 128)⟩,⟨⟨Z738,Z5082,Z738,Z738⟩,⟨Z1532,Z6995,Z1532,Z1532⟩,⟨Z2433,(R (R Z7660 u44 44) u108 108),Z2433,Z2433⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z947 27),Z5442,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1824,Z7176,Z1824,Z1824⟩,(R Z2694 u120 120)⟩,⟨⟨(R u72 Z389 72),Z4260,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1170 u21 21),Z6753,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1999 101),(R (R Z7328 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z605,Z4566,Z605,Z605⟩,⟨(R u91 Z1423 91),Z6869,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),(R (R Z7574 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z776,Z5120,Z776,Z776⟩,⟨Z1551,Z7027,Z1551,Z1551⟩,⟨(R u121 Z2523 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4080,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1005,Z5530,Z1005,Z1005⟩,⟨Z1867,(R (R Z7223 u21 21) u85 85),Z1867,Z1867⟩,(R u56 Z2764 56)⟩,⟨⟨(R u65 Z447 65),Z4328,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 Z1210 56),Z6797,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u121 Z2100 121),Z7356,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2981 121)⟩,⟨⟨Z676,Z4662,Z676,Z676⟩,⟨(R (R Z1494 u85 85) u89 89),Z6913,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2362,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z2362,Z2362⟩,(R u64 Z3283 64)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5148,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u91 Z1597 91),Z7086,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,(R (R Z7741 u44 44) u108 108),Z2574,Z2574⟩,Z3603⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4142,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1033,Z5732,Z1033,Z1033⟩,⟨(R u101 Z1898 101),Z7251,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u56 Z2813 56)⟩,⟨⟨Z497,Z4400,Z497,Z497⟩,⟨Z1324,Z6820,Z1324,Z1324⟩,⟨Z2162,(R (R Z7491 u21 21) u85 85),Z2162,Z2162⟩,(R u121 Z3143 121)⟩,⟨⟨Z703,Z4726,Z703,Z703⟩,⟨Z1511,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z1511,Z1511⟩,⟨Z2392,(R (R Z7621 u21 21) u85 85),Z2392,Z2392⟩,Z3376⟩,⟨⟨Z901,Z5295,Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7108,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2600,Z7770,Z2600,Z2600⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3692,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,Z5325,Z909,Z909⟩,⟨(R Z1735 u38 38),Z7115,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2632,(R (R Z7779 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4152,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1106,Z5751,Z1106,Z1106⟩,⟨(R u101 Z1904 101),(R (R Z7265 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R Z2855 u120 120)⟩,⟨⟨Z508,Z4428,Z508,Z508⟩,⟨Z1347,Z6825,Z1347,Z1347⟩,⟨(R Z2167 u108 108),(R (R Z7497 u21 21) u85 85),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z3158⟩,⟨⟨(R u80 Z710 80),Z4964,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1516,Z6976,Z1516,Z1516⟩,⟨Z2414,Z7640,Z2414,Z2414⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,Z5380,Z930,Z930⟩,⟨Z1808,Z7146,Z1808,Z1808⟩,⟨Z2662,(R (R Z7821 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z317,Z4206,Z317,Z317⟩,⟨Z1141,Z6723,Z1141,Z1141⟩,⟨(R u37 Z1971 37),(R (R Z7307 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u64 (R u56 Z2876 56) 64)⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6852,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2284 37),(R (R Z7546 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u80 Z751 80),Z5092,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1539,Z7005,Z1539,Z1539⟩,⟨(R u64 Z2443 64),(R (R Z7669 u44 44) u108 108),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z973 91),Z5462,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1834,Z7182,Z1834,Z1834⟩,(R u37 Z2703 37)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4290,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1194,Z6758,Z1194,Z1194⟩,⟨(R (R Z2033 u8 8) u38 38),Z7337,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2954 57)⟩,⟨⟨Z630,Z4596,Z630,Z630⟩,⟨(R u91 Z1428 91),Z6891,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2342,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z2342,Z2342⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5128,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u27 Z1560 27),Z7045,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2547,(R (R Z7713 u44 44) u108 108),Z2547,Z2547⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4110,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1014,Z5596,Z1014,Z1014⟩,⟨(R u37 Z1881 37),Z7234,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2798⟩,⟨⟨Z463,Z4348,Z463,Z463⟩,⟨Z1229,(R (R Z6806 u21 21) u85 85),Z1229,Z1229⟩,⟨Z2117,Z7371,Z2117,Z2117⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z681,Z4672,Z681,Z681⟩,⟨Z1500,Z6924,Z1500,Z1500⟩,⟨Z2371,(R (R Z7606 u21 21) u85 85),Z2371,Z2371⟩,Z3322⟩,⟨⟨(R u65 Z859 65),Z5163,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1627 u16 16),(R (R Z7095 u21 21) u85 85),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2581,(R (R Z7749 u44 44) u108 108),Z2581,Z2581⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z914,Z5350,Z914,Z914⟩,⟨Z1752,Z7122,Z1752,Z1752⟩,⟨(R Z2644 u123 123),Z7787,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4162,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1110,Z5771,Z1110,Z1110⟩,⟨(R u101 Z1936 101),Z7269,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨(R u27 Z518 27),Z4464,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1353,Z6835,Z1353,Z1353⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7505 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3192⟩,⟨⟨Z714,Z5072,Z714,Z714⟩,⟨Z1520,Z6982,Z1520,Z1520⟩,⟨Z2420,Z7647,Z2420,Z2420⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z5403,Z934,Z934⟩,⟨Z1814,(R (R Z7155 u44 44) u108 108),Z1814,Z1814⟩,⟨Z2675,(R (R Z7827 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R Z324 u8 8),Z4242,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1145 u85 85),(R (R Z6735 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1986 101),(R (R Z7320 u21 21) u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z589 u44 44),Z4544,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1397 27),Z6858,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),(R (R Z7550 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3252⟩,⟨⟨(R u80 Z755 80),Z5101,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1543,Z7012,Z1543,Z1543⟩,⟨(R u80 Z2470 80),Z7674,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,Z5479,Z985,Z985⟩,⟨Z1848,Z7206,Z1848,Z1848⟩,(R u101 Z2732 101)⟩,⟨⟨(R u1 Z417 1),Z4312,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1200 u85 85),Z6768,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u72 Z2055 72),Z7343,(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z2974 121)⟩,⟨⟨Z651,Z4616,Z651,Z651⟩,⟨Z1450,Z6905,Z1450,Z1450⟩,⟨(R Z2351 u38 38),(R (R Z7586 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u80 Z815 80),Z5136,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1584 91),Z7054,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2560,Z7719,Z2560,Z2560⟩,Z3574⟩⟩,⟨⟨⟨Z149,Z4124,Z149,Z149⟩,⟨Z1022,Z5610,Z1022,Z1022⟩,⟨(R u101 Z1891 101),(R (R Z7241 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2802 u120 120)⟩,⟨⟨Z475,Z4368,Z475,Z475⟩,⟨(R u72 Z1235 72),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2137,(R (R Z7379 u44 44) u108 108),Z2137,Z2137⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z691,Z4688,Z691,Z691⟩,⟨Z1504,Z6948,Z1504,Z1504⟩,⟨Z2378,(R (R Z7610 u21 21) u85 85),Z2378,Z2378⟩,Z3351⟩,⟨⟨Z883,Z5176,Z883,Z883⟩,⟨(R u80 Z1646 80),(R (R Z7099 u21 21) u85 85),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2585,Z7754,Z2585,Z2585⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3743,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z921,Z5361,Z921,Z921⟩,⟨Z1761,Z7129,Z1761,Z1761⟩,⟨(R u56 Z2648 56),(R (R Z7800 u44 44) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4170,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1115,Z5780,Z1115,Z1115⟩,⟨(R u101 Z1940 101),(R (R Z7274 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u56 Z2865 56)⟩,⟨⟨(R u27 Z531 27),Z4488,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1358 u89 89),(R (R Z6841 u44 44) u108 108),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7519,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3202⟩,⟨⟨Z722,Z5077,Z722,Z722⟩,⟨Z1528,Z6989,Z1528,Z1528⟩,⟨Z2430,Z7654,Z2430,Z2430⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z5432,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1819,Z7167,Z1819,Z1819⟩,⟨Z2688,Z7849,Z2688,Z2688⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4254,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1156,Z6748,Z1156,Z1156⟩,⟨(R u101 Z1996 101),(R (R Z7324 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u80 Z596 80),Z4552,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1403 27),(R (R Z6865 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),(R (R Z7570 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u80 Z760 80),Z5115,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1547,(R (R Z7019 u44 44) u108 108),Z1547,Z1547⟩,⟨(R u57 Z2497 57),Z7682,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4062,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1001,Z5507,Z1001,Z1001⟩,⟨Z1860,(R (R Z7217 u21 21) u85 85),Z1860,Z1860⟩,Z2753⟩,⟨⟨(R u65 Z437 65),Z4322,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1205 56),Z6775,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u57 Z2074 57),Z7350,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2978 121)⟩,⟨⟨Z669,Z4648,Z669,Z669⟩,⟨Z1476,Z6909,Z1476,Z1476⟩,⟨Z2356,(R (R Z7591 u21 21) u85 85),Z2356,Z2356⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5142,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u91 Z1591 91),Z7064,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2570,Z7735,Z2570,Z2570⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4132,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1029,Z5661,Z1029,Z1029⟩,⟨(R u101 Z1895 101),Z7248,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2806⟩,⟨⟨Z488,Z4378,Z488,Z488⟩,⟨(R u72 Z1244 72),(R (R Z6815 u21 21) u85 85),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2152,Z7393,Z2152,Z2152⟩,(R u121 Z3137 121)⟩,⟨⟨(R u80 Z700 80),Z4708,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1508,(R (R Z6960 u21 21) u85 85),Z1508,Z1508⟩,⟨Z2382,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z2382,Z2382⟩,Z3372⟩,⟨⟨Z894,Z5190,Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7103 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2591,Z7764,Z2591,Z2591⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z5375,Z926,Z926⟩,⟨Z1788,Z7133,Z1788,Z1788⟩,⟨(R u56 Z2654 56),Z7812,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u72 Z287 72),Z4184,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1137,Z5872,Z1137,Z1137⟩,⟨(R u37 Z1960 37),Z7281,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2871 56)⟩,⟨⟨(R u91 Z554 91),Z4514,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),Z6846,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2222 u123 123),Z7533,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R Z3206 u128 128)⟩,⟨⟨Z739,Z5085,Z739,Z739⟩,⟨Z1533,Z6996,Z1533,Z1533⟩,⟨Z2434,Z7662,Z2434,Z2434⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z954 27),Z5443,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1825,Z7177,Z1825,Z1825⟩,(R Z2695 u120 120)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4264,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1181,Z6754,Z1181,Z1181⟩,⟨(R u101 Z2000 101),(R (R Z7329 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u80 Z608 80),Z4578,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1424 91),Z6870,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,(R (R Z7575 u21 21) u85 85),Z2325,Z2325⟩,(R u64 Z3267 64)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5121,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1552,Z7032,Z1552,Z1552⟩,⟨(R u121 Z2529 121),Z7693,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,Z5540,Z1006,Z1006⟩,⟨(R Z1868 u108 108),(R (R Z7225 u21 21) u85 85),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u56 Z2766 56)⟩,⟨⟨(R u65 Z450 65),Z4334,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,Z6798,Z1212,Z1212⟩,⟨(R u121 Z2102 121),Z7358,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z677,Z4664,Z677,Z677⟩,⟨(R (R Z1495 u85 85) u89 89),Z6915,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2366,(R (R Z7599 u21 21) u85 85),Z2366,Z2366⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u80 Z826 80),Z5150,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u91 Z1598 91),Z7087,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2577,Z7742,Z2577,Z2577⟩,Z3613⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4144,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1038,Z5735,Z1038,Z1038⟩,⟨(R u101 Z1899 101),Z7253,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u56 Z2815 56)⟩,⟨⟨Z501,Z4404,Z501,Z501⟩,⟨(R Z1329 u25 25),Z6821,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2163,(R (R Z7492 u21 21) u85 85),Z2163,Z2163⟩,(R u121 Z3144 121)⟩,⟨⟨Z704,Z4728,Z704,Z704⟩,⟨Z1512,(R (R Z6966 u21 21) u85 85),Z1512,Z1512⟩,⟨Z2401,(R (R Z7623 u21 21) u85 85),Z2401,Z2401⟩,Z3378⟩,⟨⟨Z904,Z5314,Z904,Z904⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7109,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2616 u59 59),Z7772,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25878 ok25878)
