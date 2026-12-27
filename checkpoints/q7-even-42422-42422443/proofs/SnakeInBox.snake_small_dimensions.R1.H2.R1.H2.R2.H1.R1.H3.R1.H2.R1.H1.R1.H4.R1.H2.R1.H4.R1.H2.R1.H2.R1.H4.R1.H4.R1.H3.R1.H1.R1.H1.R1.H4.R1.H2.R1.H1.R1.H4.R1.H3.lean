import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s36241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658083961) (lf 1062970465587003472) (lf 57349)) (node (lf 106113677893777) (lf 1026937276360065108) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100905971869) (lf 9298167921729048674362) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010214945) (lf 6493992582353198022670) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 900812294652477572) (lf 3178785) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 12416524453) (lf 837768496401563700) (lf 12416524453) (lf 12416524453)) (node (lf 1728707) (lf 806241101060374560) (lf 1728707) (lf 1728707)) (node (lf 6778593321) (lf 990899680496549914) (lf 6778593321) (lf 6778593321))) (node (node (lf 10268893319) (lf 3277151) (lf 10268893319) (lf 10268893319)) (node (lf 131403384938639) (lf 8486276978811053899804) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 120959433146419) (lf 14966972559) (lf 14966972559)) (node (lf 8657936465) (lf 882802294994108452) (lf 8657936465) (lf 8657936465))) (node (node (lf 121508719730843) (lf 878300893853155356) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120705081) (lf 7822257249148155150376) (lf 8120705081) (lf 8120705081)) (node (lf 6241869907) (lf 6936696424625011425292) (lf 6241869907) (lf 6241869907)) (node (lf 17114833147) (lf 8707863098672456384560) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1335431) (lf 141304358969569) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 9150621005030519259220) (lf 4228243487) (lf 4228243487)) (node (lf 15369789603) (lf 846754800640425998) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828892453707908) (lf 3309873) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 59926672416781) (lf 1135012668878323776) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486430125394151096454) (lf 135800692539428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958123) (lf 8781713113267584204826) (lf 1958123) (lf 1958123))) (node (node (lf 1515673) (lf 3375481) (lf 1515673) (lf 1515673)) (node (lf 106114751766673) (lf 8486340029205837201436) (lf 106114751766673) (lf 106114751766673)) (node (lf 7852499029) (lf 1112519963132674118) (lf 7852499029) (lf 7852499029)) (node (lf 2023651) (lf 1071964474460454948) (lf 2023651) (lf 2023651))) (node (node (lf 34636831121423) (lf 878297596123529256) (lf 34636831121423) (lf 34636831121423)) (node (lf 11584834534455804051482) (lf 9150620980841263448104) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 68725987057749) (lf 882802293383495692) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 9445624781828193304636) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 1134992877669023772) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221944865) (lf 806241099718197260) (lf 35738221944865) (lf 35738221944865)) (node (lf 1062975421309026468) (lf 1152999578523009038) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10805715087) (lf 3375425) (lf 10805715087) (lf 10805715087)) (node (lf 15906218125) (lf 1117015862554853472) (lf 15906218125) (lf 15906218125)) (node (lf 1679555) (lf 98418102501424) (lf 1679555) (lf 1679555)) (node (lf 1067481769849749676) (lf 9445525687243228184608) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 9150611967044938924060) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 1112518865097424988) (lf 14430134471) (lf 14430134471)) (node (lf 8389566517) (lf 8781713118765142343716) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014032031887) (lf 1144021519413788718) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026781) (lf 9371783753541599313964) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 999906878811783180) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224653501) (lf 990900782826750022) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13490069639) (lf 3195157) (lf 13490069639) (lf 13490069639)) (node (lf 6912598055) (lf 1026913083681701928) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 1112510063769780238) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870067985174806694) (lf 882795697253154842) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3557007385) (lf 3342673) (lf 3557007385) (lf 3557007385)) (node (lf 61027123585039) (lf 7822176177757792567324) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062970472097415308) (lf 135802840907836) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1144045712696787118) (lf 8191246169420499304480) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 51131384569883) (lf 126456924602470) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023609) (lf 7084360459103108497438) (lf 2023609) (lf 2023609)) (node (lf 15101239449) (lf 8117206980551277395980) (lf 15101239449) (lf 15101239449)) (node (lf 974951) (lf 1153029268558577712) (lf 974951) (lf 974951))) (node (node (lf 53330676293661) (lf 963877535526600768) (lf 53330676293661) (lf 53330676293661)) (node (lf 95507501207548606221221916) (lf 9298276001523035996206) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194702) (lf 9445723834631716569100) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985967) (lf 1153043563551916126) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 155655) (lf 8658067577) (lf 1071978764487606352) (lf 155655)) (node (lf 123705863905425) (lf 1008923977362178134) (lf 123705863905425) (lf 123705863905425)) (node (lf 9298023808194401697948) (lf 9298276011418640646208) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025212065) (lf 8191093037137563779086) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 122891) (lf 3293473) (lf 122891) (lf 122891)) (node (lf 15772115117) (lf 1035926880006225972) (lf 15772115117) (lf 15772115117)) (node (lf 8412670172896167502018) (lf 98417028759584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8120770601) (lf 1153029267082182682) (lf 8120770601) (lf 8120770601))) (node (node (lf 10671546503) (lf 3391851) (lf 10671546503) (lf 10671546503)) (node (lf 26941189365801) (lf 7379481341585722294300) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513262256791076936) (lf 129755526881388) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1056817) (lf 8191147092427720228900) (lf 1056817) (lf 1056817))) (node (node (lf 121508719730829) (lf 954870333855924252) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526453) (lf 8486403086197690269736) (lf 12953526453) (lf 12953526453)) (node (lf 14967087323) (lf 8117288045344570212364) (lf 14967087323) (lf 14967087323)) (node (lf 17114816747) (lf 9445795912016963928112) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597603) (lf 141304224751809) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 756690508969213980) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 9372081013107238862932) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 107761669636110) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105864873598986) (lf 3522871) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 59927477723149) (lf 1035937875122503752) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436416071) (lf 1071946878650048548) (lf 5436416071) (lf 5436416071)) (node (lf 8389501035) (lf 8117306070738196004896) (lf 8389501035) (lf 8389501035))) (node (node (lf 85231410240267290920763402) (lf 3473785) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 797232803100295312) (lf 9298023790048298139676) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510330785989) (lf 135804584968272) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 990882084149657636) (lf 2056371) (lf 2056371))) (node (node (lf 52228882915343) (lf 1026927928699289640) (lf 52228882915343) (lf 52228882915343)) (node (lf 105016045559963) (lf 9372080988917983051816) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366271999406669852) (lf 8191147079233580695564) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852565098911132447113276) (lf 1071960072789819452) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764917767) (lf 3195149) (lf 4764917767) (lf 4764917767)) (node (lf 125905424130181) (lf 810734804009386014) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 1112510063635562508) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 8781650056275731136526) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3162439) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511117) (lf 1135032460087623780) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 1112510066051481648) (lf 1794255) (lf 1794255)) (node (lf 1957999) (lf 8117414157129253093408) (lf 1957999) (lf 1957999))) (node (node (lf 981886983818403986) (lf 107212853870620) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134702859460773) (lf 9298275991627431346204) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631447) (lf 1112519964743286878) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114405) (lf 846773492338098224) (lf 16712114405) (lf 16712114405))) (node (node (lf 122608365592719) (lf 954870335466537012) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860085) (lf 9371810775139363586092) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 891789697402585100) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664395965) (lf 1153030369412382790) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10268844165) (lf 3326229) (lf 10268844165) (lf 10268844165)) (node (lf 15503532199) (lf 1144006673993547816) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 806234503587856410) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040425) (lf 882802294323019802) (lf 6913040425) (lf 6913040425))) (node (node (lf 10182836931263069306884) (lf 3408215) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11879702671) (lf 8486258964412544385052) (lf 11879702671) (lf 11879702671)) (node (lf 7449747535) (lf 135802303152188) (lf 7449747535) (lf 7449747535)) (node (lf 8657952877) (lf 999887084515360800) (lf 8657952877) (lf 8657952877))) (node (node (lf 33537319477261) (lf 878287699444989976) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 9298113863140357341214) (lf 1564839) (lf 1564839)) (node (lf 16711950537) (lf 9445372553860781031436) (lf 16711950537) (lf 16711950537)) (node (lf 2023655) (lf 8707755012281399296048) (lf 2023655) (lf 2023655))) (node (node (lf 10625756967207516225564) (lf 1116999922857476160) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714830349899516968988) (lf 9297996781644673400884) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918370892693662) (lf 8781713105571002810380) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887615) (lf 990900775847329862) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 548883) (lf 8658067521) (lf 1153052355081388112) (lf 548883)) (node (lf 8265006124671624773784) (lf 1117015865977405536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1564735) (lf 9298113886230101524552) (lf 1564735) (lf 1564735)) (node (lf 17248821469) (lf 792711605111881742) (lf 17248821469) (lf 17248821469))) (node (node (lf 1206988890263601156) (lf 3227941) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128655344107682) (lf 954865385248292922) (lf 128655344107682) (lf 128655344107682)) (node (lf 8412670172895966150788) (lf 1062947929088426016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255283307) (lf 990876586591518746) (lf 8255283307) (lf 8255283307))) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 7084360458003596869660) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 108857020432435) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 882808892063973412) (lf 1007699) (lf 1007699))) (node (node (lf 8117414157133615939724) (lf 1116978477548462108) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526441) (lf 8265096200508301541416) (lf 12953526441) (lf 12953526441)) (node (lf 14967070931) (lf 882795696313630732) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 999906882033008700) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2483134469) (lf 1157564759124410560) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 837755302262030364) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 9372081019704308629600) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 1071964472984059918) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 783713206245908614) (lf 3473723) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685025453) (lf 1026937272937513044) (lf 12685025453) (lf 12685025453)) (node (lf 1646791) (lf 846775148047990832) (lf 1646791) (lf 1646791)) (node (lf 68726792429613) (lf 6936768493214165762080) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85232590957989897410068490) (lf 3219847) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434227) (lf 8486403079600620503068) (lf 434227) (lf 434227)) (node (lf 134705007206597) (lf 135805524607056) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056518695862450) (lf 1153011673150914596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282395) (lf 878300894926897196) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001394393243) (lf 7084360466799689891884) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441811996) (lf 882808890453360652) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224768189) (lf 9445723861019995635772) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 963857191340261406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228420168508112928) (lf 1071933684510515212) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7449927719) (lf 6493974574551758274586) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3539273) (lf 1204243) (lf 1204243)) (node (lf 130304812884133) (lf 6346382606463792283672) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 1071953475719815216) (lf 1925339) (lf 1925339)) (node (lf 7449927727) (lf 107762877595680) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888236557) (lf 107214061830190) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098979476296319140) (lf 7379454321087469649950) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430150809) (lf 1112519965682810988) (lf 14430150809) (lf 14430150809)) (node (lf 16980549845) (lf 8781496952580097933360) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104910) (lf 1116999922052169780) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221977645) (lf 9298113870836938735660) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 990868890010124300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345000124) (lf 130855037943888) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13490135173) (lf 3490073) (lf 13490135173) (lf 13490135173)) (node (lf 15503515783) (lf 900814493138354220) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 107764153270298) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121016393) (lf 8707655920994969059354) (lf 8121016393) (lf 8121016393))) (node (node (lf 10182981059645553131524) (lf 3178845) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 105015240155279) (lf 6641602571436743295004) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302181903) (lf 1112518862949941308) (lf 5302181903) (lf 5302181903)) (node (lf 909393) (lf 8191345248612301635616) (lf 909393) (lf 909393))) (node (node (lf 6241361933) (lf 900827138058944536) (lf 6241361933) (lf 6241361933)) (node (lf 2023591) (lf 6862963506918730334248) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227720) (lf 882790198755409932) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114361) (lf 999895880608383024) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521357631633) (lf 1008916280780783688) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100906021045) (lf 9298023803242437673012) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329693) (lf 882790198889627662) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099734106334) (lf 1153030364848586822) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204357) (lf 8657838145) (lf 9445795936206219739228) (lf 1204357)) (node (lf 1335331) (lf 1135032463510175844) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 9150620998433449492552) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564941984) (lf 8781442890692871716878) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 774704907479523460) (lf 3457325) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055082509) (lf 1135009370343440442) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 1112485875990003748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 1153006175592775706) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805780631) (lf 3391859) (lf 10805780631) (lf 10805780631)) (node (lf 97318524493969) (lf 9297969746852769595420) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698569875) (lf 990900781685899334) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 107763146031140) (lf 2007267) (lf 2007267))) (node (node (lf 18144022454287) (lf 878300893987373086) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 9371900844932887904296) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 8707601870102859120652) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 891816085681651772) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1613957) (lf 1157563659344150720) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 1008892088102420508) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 1112467182681440268) (lf 17114325151) (lf 17114325151)) (node (lf 130307497435301) (lf 990869989521752078) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 927837191354310790) (lf 3277117) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11611185293) (lf 1008923973939626070) (lf 11611185293) (lf 11611185293)) (node (lf 647179) (lf 135802840809520) (lf 647179) (lf 647179)) (node (lf 139104127590573) (lf 8117360113933724549152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120407060603027) (lf 3441021) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482931) (lf 9150539909450900865052) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 140754065293392) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131093) (lf 9445723847825856102436) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014166282383) (lf 1116999921515298860) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150620029082) (lf 7084387488397454164012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344076) (lf 9445579719443640451084) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719085) (lf 8781713131959281877052) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355901063) (lf 3260687) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 1144001176435408926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744817) (lf 107761669955598) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720846534) (lf 8117288053041151606810) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 6346436651858344083484) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1153019922709741616) (lf 13758931085) (lf 13758931085)) (node (lf 140203773255855) (lf 1071964474192019488) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4093878299) (lf 116561319952468) (lf 4093878299) (lf 4093878299)) (node (lf 1515699) (lf 7084324430306089467934) (lf 1515699) (lf 1515699)) (node (lf 14430052505) (lf 6493893502061884063756) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 990899681972944944) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342749209) (lf 1008913531397734458) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311917) (lf 9150620983040286703660) (lf 68723839311917) (lf 68723839311917)) (node (lf 122610245099679) (lf 1152998479011381260) (lf 122610245099679) (lf 122610245099679)) (node (lf 2089087) (lf 1071977670747471964) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13490266265) (lf 3277083) (lf 13490266265) (lf 13490266265)) (node (lf 10920724719606218145828) (lf 1026915282704957484) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602263833815416992) (lf 990890334647713818) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 827465) (lf 846761397710192666) (lf 827465) (lf 827465))) (node (node (lf 5838725143) (lf 3293533) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 7822194192156302082076) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 135802975191110) (lf 14966972615) (lf 14966972615)) (node (lf 7449747505) (lf 9445732852826087604256) (lf 7449747505) (lf 7449747505))) (node (node (lf 103914654638235) (lf 1116999920173121560) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639449) (lf 9371720700947792756776) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253129368) (lf 8707556834106585333772) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8523849851) (lf 8191345257408394657840) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677910161) (lf 1135017070347386952) (lf 106113677910161) (lf 106113677910161)) (node (lf 139101174472885) (lf 9298023806540972556346) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329633) (lf 6936696425724523053070) (lf 70925010329633) (lf 70925010329633)) (node (lf 2105473) (lf 8781713137456840015942) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155653) (lf 70927023808577) (lf 1071977664975962192) (lf 155653)) (node (lf 123705863938193) (lf 1035944475614822484) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100905906333) (lf 9298276008120105762874) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976450695200) (lf 882795696447848462) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 900812294652559494) (lf 3211553) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 12416589993) (lf 864790094165835828) (lf 12416589993) (lf 12416589993)) (node (lf 1859779) (lf 1112485875721568288) (lf 1859779) (lf 1859779)) (node (lf 991305) (lf 999906879751307290) (lf 991305) (lf 991305))) (node (node (lf 14429659287) (lf 3318163) (lf 14429659287) (lf 14429659287)) (node (lf 131404458745999) (lf 9150359765465805717532) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714383) (lf 120959433859164) (lf 16040714383) (lf 16040714383)) (node (lf 8657936433) (lf 7305703376888051138596) (lf 8657936433) (lf 8657936433))) (node (node (lf 103914654638221) (lf 878304192388087836) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825541145) (lf 9150422822457658785832) (lf 3825541145) (lf 3825541145)) (node (lf 6241869851) (lf 882793497290342412) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 8781650074967428808752) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597575) (lf 141304358969537) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 1144050657881211000) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 9298194957620464107604) (lf 8523341871) (lf 8523341871)) (node (lf 15772475619) (lf 8117414147233648443406) (lf 15772475619) (lf 15772475619))) (node (node (lf 1171471) (lf 3359031) (lf 1171471) (lf 1171471)) (node (lf 33538124849165) (lf 1144019868133081152) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 990890335318802468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925347) (lf 6936714450018637217824) (lf 1925347) (lf 1925347))) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 106114751733905) (lf 9150422815860589019164) (lf 106114751733905) (lf 106114751733905)) (node (lf 1531287651155091538) (lf 120958292295760) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2023635) (lf 1153029267753271332) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165839) (lf 878300894658461736) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751533025091634) (lf 9298194933431208296488) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555767837) (lf 7305703363693911605260) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 990895278289190972) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 99517413531813) (lf 1144000076923781148) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862567473) (lf 1112485874379390988) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099004218327990436) (lf 8707854072781503954958) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11879456911) (lf 3440961) (lf 11879456911) (lf 11879456911)) (node (lf 103915728511141) (lf 1135030261064368224) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794253) (lf 96765009854512) (lf 1794253) (lf 1794253)) (node (lf 1135037413930401964) (lf 882808891795537952) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 837756402579759250) (lf 3441023) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639461) (lf 9298185919634883772444) (lf 3825639461) (lf 3825639461)) (node (lf 14967038151) (lf 1071977664975962163) (lf 14967038151) (lf 14967038151)) (node (lf 7852564565) (lf 9445795905419894161444) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218076303) (lf 878304193998700596) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311931) (lf 8265006130714777223212) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976408625308) (lf 1062957273595084812) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224522429) (lf 999907982081507398) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11342651527) (lf 3227925) (lf 11342651527) (lf 11342651527)) (node (lf 11342766243) (lf 1035920282936459304) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 1062947927880466446) (lf 141300197728433) (lf 141300197728433)) (node (lf 843877) (lf 738675006653104154) (lf 843877) (lf 843877))) (node (node (lf 5704491033) (lf 3375445) (lf 5704491033) (lf 5704491033)) (node (lf 11142328850567662002214) (lf 7895963154052764991516) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695823) (lf 103359462211635) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 8707755003485306273824) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214830093) (lf 136352529252472) (lf 2214830093) (lf 2214830093)) (node (lf 1564851) (lf 8412526032412612132894) (lf 1564851) (lf 1564851)) (node (lf 16711852233) (lf 8190993956846249820172) (lf 16711852233) (lf 16711852233)) (node (lf 974935) (lf 891809488611885104) (lf 974935) (lf 974935))) (node (node (lf 53330676293657) (lf 1008913531800387648) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899919687708) (lf 7084387492795500675124) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8265145767599913156766) (lf 8707863078881247084556) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985951) (lf 1071986466840494188) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 286727) (lf 70926889590881) (lf 1153043558988234832) (lf 286727)) (node (lf 123708011454617) (lf 1035945575126450262) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401632412) (lf 9372062987713613070400) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17248821471) (lf 8707601871202370748430) (lf 17248821471) (lf 17248821471))) (node (node (lf 221195) (lf 3326241) (lf 221195) (lf 221195)) (node (lf 102266259734690) (lf 1116991673299042356) (lf 102266259734690) (lf 102266259734690)) (node (lf 7822338331541218279556) (lf 135800424103968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 891797393983979546) (lf 1925227) (lf 1925227))) (node (node (lf 14429708439) (lf 3441003) (lf 14429708439) (lf 14429708439)) (node (lf 35737416622125) (lf 9150368772665060474908) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 130855037943859) (lf 5839167571) (lf 5839167571)) (node (lf 663601) (lf 8707655926492527198244) (lf 663601) (lf 663601))) (node (node (lf 846764701413228684) (lf 1008913529384468508) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622761) (lf 9150485872852442087464) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 8191075021639542636556) (lf 14832853203) (lf 14832853203)) (node (lf 17114816731) (lf 9445804919216218685488) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 873787397950718084) (lf 141304224555201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741763391493) (lf 774704907478728732) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575583) (lf 9298185957018279116896) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 990899679691243534) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938927759) (lf 3359035) (lf 96217938927759) (lf 96217938927759)) (node (lf 11068532865974057410596) (lf 1117002668415320136) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 180325276262470) (lf 1071955128611618852) (lf 180325276262470) (lf 180325276262470)) (node (lf 8389501029) (lf 8191093047033168429088) (lf 8389501029) (lf 8389501029))) (node (node (lf 85232590831888008332066826) (lf 3506553) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864788446912544912) (lf 7822320292945868685340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832804037) (lf 129749620490291) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 999889283538616356) (lf 1859795) (lf 1859795))) (node (node (lf 86441664369572614550765582) (lf 1035935127954047016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 138001528627387) (lf 6641611587432091074604) (lf 138001528627387) (lf 138001528627387)) (node (lf 105181121531399715726983196) (lf 8707655913298387664908) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792886373586534460) (lf 1153024867290447932) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1171591) (lf 3244301) (lf 1171591) (lf 1171591)) (node (lf 99517413499013) (lf 837756401773658142) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241696) (lf 1112511163147206668) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927779) (lf 8781713106670514438158) (lf 7449927779) (lf 7449927779))) (node (node (lf 97317584773261) (lf 3211591) (lf 97317584773261) (lf 97317584773261)) (node (lf 130304812916909) (lf 1135033559599251558) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925327) (lf 999897535378866224) (lf 1925327) (lf 1925327)) (node (lf 8523735147) (lf 8707709967489032486944) (lf 8523735147) (lf 8523735147))) (node (node (lf 981886983952621714) (lf 107212988088350) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163571364) (lf 9372062967922403770396) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798001593970114710) (lf 1153057309192093790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114389) (lf 8117414165925346115632) (lf 16712114389) (lf 16712114389))) (node (node (lf 7010483411371519295630) (lf 1008913530995081268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064438813) (lf 9298059827641410191404) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701855) (lf 8117459182130410602508) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104127525053) (lf 120959433146448) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11342585989) (lf 3227927) (lf 11342585989) (lf 11342585989)) (node (lf 15503515811) (lf 810742500590780460) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695649) (lf 806241100657721370) (lf 141300197695649) (lf 141300197695649)) (node (lf 991335) (lf 792718202181648410) (lf 991335) (lf 991335))) (node (node (lf 10182981046451145162756) (lf 3424599) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16040468655) (lf 9150341751067296202780) (lf 16040468655) (lf 16040468655)) (node (lf 5436465167) (lf 999902483382517820) (lf 5436465167) (lf 5436465167)) (node (lf 7449976913) (lf 1062937480238071840) (lf 7449976913) (lf 7449976913))) (node (node (lf 51129505521677) (lf 878294296514854936) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564823) (lf 9298194927933650157598) (lf 1564823) (lf 1564823)) (node (lf 15101141145) (lf 5903651734897633214476) (lf 15101141145) (lf 15101141145)) (node (lf 2023639) (lf 8781541988576371720240) (lf 2023639) (lf 2023639))) (node (node (lf 10625756967207516225560) (lf 1135014321366990912) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557187765) (lf 7379562419573154644020) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371950412022486253726) (lf 9445795892225754628108) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824415) (lf 999907975236288582) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 548899) (lf 8658034785) (lf 8707863122861712195676) (lf 548899)) (node (lf 8265006124671624773776) (lf 1135030264486920288) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362592315) (lf 9298167929425630068808) (lf 4362592315) (lf 4362592315)) (node (lf 15101304993) (lf 8117360104038119899150) (lf 15101304993) (lf 15101304993))) (node (node (lf 1206988891270258698) (lf 3260709) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128655344124066) (lf 1008908580776837178) (lf 128655344124066) (lf 128655344124066)) (node (lf 1630279) (lf 1112518861070893088) (lf 1630279) (lf 1630279)) (node (lf 13355992209000642732130) (lf 999883785980477466) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 2214797335) (lf 3285391) (lf 2214797335) (lf 2214797335)) (node (lf 4362477613) (lf 7379508363183486566428) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 108863664291910) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 846766895268331556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990895282651873420) (lf 1116999920441557020) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 8486457129393218813992) (lf 12953526425) (lf 12953526425)) (node (lf 16846151899) (lf 738667310071709708) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 1062957276816310332) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 9482770506747171569856) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 864776900026302492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 9150621013826612281444) (lf 17114325179) (lf 17114325179)) (node (lf 125909316706469) (lf 1153029266276876302) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 927828394321764486) (lf 3522875) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686285) (lf 1117009265485086804) (lf 11879686285) (lf 11879686285)) (node (lf 1646789) (lf 846773494955343920) (lf 1646789) (lf 1646789)) (node (lf 13429788191944845590572) (lf 882802294725672992) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 87421711769747) (lf 3375485) (lf 87421711769747) (lf 87421711769747)) (node (lf 483379) (lf 9150485866255372320796) (lf 483379) (lf 483379)) (node (lf 1098999269653364932) (lf 130849266335795) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 8191345250811324891172) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326811) (lf 878304193461829676) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325083) (lf 8264952087519248678956) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766813) (lf 846753701128798220) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 8707863105269526151228) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10134610055) (lf 3162383) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 1008893187614048286) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421873) (lf 1071955127001006092) (lf 106115691421873) (lf 106115691421873)) (node (lf 6912794663) (lf 6936696432321592819738) (lf 6912794663) (lf 6912794663))) (node (node (lf 188435) (lf 3162443) (lf 188435) (lf 188435)) (node (lf 130303739076749) (lf 7379508360984463310872) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173398220994) (lf 1071955129416925232) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8523735087) (lf 990899680899203104) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537319477275) (lf 107214464483380) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098981675319574692) (lf 7822176178857304195102) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950551) (lf 1153051258992459884) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 9445579739234849751088) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843072142) (lf 1135014320561684532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221977629) (lf 9150593961442522431532) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 999876089399083020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513899808129212) (lf 140750642741328) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11342651537) (lf 3162395) (lf 11342651537) (lf 11342651537)) (node (lf 8486285992611741450374) (lf 954857688666898476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545760) (lf 891811142845382682) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121016361) (lf 8781442897289941483546) (lf 8121016361) (lf 8121016361))) (node (node (lf 10182981059645553180676) (lf 3195229) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 131404458762415) (lf 6862963500321660567580) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449862223) (lf 1071960072789655603) (lf 7449862223) (lf 7449862223)) (node (lf 909361) (lf 8707854082677108604960) (lf 909361) (lf 909361))) (node (node (lf 6241624093) (lf 954870333587488792) (lf 6241624093) (lf 6241624093)) (node (lf 2023575) (lf 7822194198753371848744) (lf 2023575) (lf 2023575)) (node (lf 1008923978503880856) (lf 693631313797922828) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249018041) (lf 1062946276331094064) (lf 17249018041) (lf 17249018041))) (node (node (lf 106113677910173) (lf 1026930679290298440) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021021) (lf 8265042163909842763828) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051105) (lf 693632413309550606) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881521099734106302) (lf 8707854103567829532742) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1335429) (lf 141304359002361) (lf 9445804943405474496604) (lf 1335429)) (node (lf 2617548835) (lf 1117019164512288870) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 9298276015816687157320) (lf 4228341807) (lf 4228341807)) (node (lf 1859683) (lf 9445525677347623534606) (lf 1859683) (lf 1859683))) (node (node (lf 918820095555379332) (lf 3408175) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 59926672416805) (lf 900825488254632000) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821735768159698950) (lf 107764153352228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941739) (lf 8191345245313766752282) (lf 1941739) (lf 1941739))) (node (node (lf 1253527) (lf 3424627) (lf 1253527) (lf 1253527)) (node (lf 106114751783057) (lf 7084387479601361141788) (lf 106114751783057) (lf 106114751783057)) (node (lf 8043744303020015894674) (lf 999907980940656710) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 990899681167638564) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165851) (lf 963877533244899358) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 9298167911833444024360) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 8781388846397831544844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 8191246184813662093372) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 11074117765) (lf 11074117765)) (node (lf 125905424130211) (lf 1026906486611935260) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 806229005090111500) (lf 1581121) (lf 1581121)) (node (lf 134705543946405) (lf 999877188910710798) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9731956877) (lf 3309885) (lf 9731956877) (lf 9731956877)) (node (lf 15906218149) (lf 1117010364996714582) (lf 15906218149) (lf 15906218149)) (node (lf 876635) (lf 891811144321777712) (lf 876635) (lf 876635)) (node (lf 130307497500845) (lf 8191147090228696973344) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 120409073885339) (lf 3539325) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532083) (lf 9298113862040845713436) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672278) (lf 999920075568562268) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131061) (lf 8707863092075386617892) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606352326799) (lf 1135014320024813612) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548349) (lf 8264979109117012951084) (lf 1548349) (lf 1548349)) (node (lf 8265136760400524181660) (lf 891820487754694668) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719069) (lf 9445795918614033694780) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13356032135) (lf 3293455) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855876) (lf 837761899331797032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744801) (lf 135802840530958) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365720846502) (lf 8707583863400931000346) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161207443) (lf 3178833) (lf 14161207443) (lf 14161207443)) (node (lf 34637904994319) (lf 6420223628153316507676) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906611405) (lf 1153018270221000752) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712696983758) (lf 1153029267484835872) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6241361947) (lf 117660831580246) (lf 6241361947) (lf 6241361947)) (node (lf 1564857) (lf 9150359766565317345310) (lf 1564857) (lf 1564857)) (node (lf 16711868569) (lf 6936615359831718608908) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 999906881227702320) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53328528793625) (lf 1035935129162006586) (lf 53328528793625) (lf 53328528793625)) (node (lf 33538661785629) (lf 9298276000423524368428) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612319) (lf 8191345237617185357836) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023726687) (lf 1153042464040288348) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 756688309946728580) (lf 3293467) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 11342766245) (lf 1116987275252531244) (lf 11342766245) (lf 11342766245)) (node (lf 581699) (lf 1112511164086730778) (lf 581699) (lf 581699)) (node (lf 827433) (lf 8117414153830718210074) (lf 827433) (lf 827433))) (node (node (lf 84023517438318590189256710) (lf 3342685) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226767) (lf 7895981168451274506268) (lf 12819226767) (lf 12819226767)) (node (lf 16040714439) (lf 13153992755) (lf 16040714439) (lf 16040714439)) (node (lf 1056877) (lf 8781713116566119088160) (lf 1056877) (lf 1056877))) (node (node (lf 121506840682651) (lf 711654507528044572) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639541) (lf 7822203205952626606120) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867118911640) (lf 8781343810401557757964) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615723) (lf 8707854091473201627184) (lf 8389615723) (lf 8389615723))) (node (node (lf 123708011454623) (lf 1144024269602144328) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557073053) (lf 8412670162993851039802) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 882793497424560142) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841401) (lf 9445795924111591833670) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 286725) (lf 8658083937) (lf 1153042459476590672) (lf 286725)) (node (lf 123708011454621) (lf 1117009268907638868) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084401006900703232156) (lf 9298167925027583557696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321437) (lf 738668409583337486) (lf 15101321437) (lf 15101321437))) (node (node (lf 900812294652559492) (lf 3244321) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 828759099802173604) (lf 900818891184865332) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125908377215173) (lf 1112492472791433248) (lf 125908377215173) (lf 125908377215173)) (node (lf 991273) (lf 1062957274534608922) (lf 991273) (lf 991273))) (node (node (lf 10671546515) (lf 3342687) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715618958) (lf 9297933718055750565916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770998018190) (lf 122058945486942) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7315529777) (lf 792723699739787300) (lf 7315529777) (lf 7315529777))) (node (node (lf 121506840682637) (lf 878307490923020316) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639529) (lf 9297996775047603634216) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 7305631306099873546252) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 9445732861622180626480) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335443) (lf 141304358772929) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 900803498022076440) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 9298276022413756923988) (lf 8523341855) (lf 8523341855)) (node (lf 15504007331) (lf 8707709957593427836942) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593097067773902854) (lf 3408183) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 59927477723173) (lf 963880281084444744) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486466157489704943750) (lf 1112510065246175268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 882795697655808032) (lf 2056427) (lf 2056427))) (node (node (lf 32437673631771) (lf 3424633) (lf 32437673631771) (lf 32437673631771)) (node (lf 7084346957107568115856) (lf 9297996768450533867548) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832804051) (lf 135804450734160) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 891802891542118436) (lf 2056419) (lf 2056419))) (node (node (lf 52231030448159) (lf 878307491728326696) (lf 52231030448159) (lf 52231030448159)) (node (lf 94905178124558541550665754) (lf 9298275998224501112872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 792710505600253964) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 999902477678149692) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 756691608480841758) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567457) (lf 98415686582284) (lf 70922862567457) (lf 70922862567457)) (node (lf 9003074083391570215076) (lf 8781641049076476379150) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 97317584773263) (lf 3522881) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318390243469) (lf 1144037460319125600) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925325) (lf 135801497845808) (lf 1925325) (lf 1925325)) (node (lf 9298226494919463764140) (lf 7305757417884556427296) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 981871590655615122) (lf 3539327) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094074917) (lf 9150620974244193681436) (lf 4094074917) (lf 4094074917)) (node (lf 14967038103) (lf 1112519964609069148) (lf 14967038103) (lf 14967038103)) (node (lf 7852433461) (lf 882808892869279792) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365592731) (lf 878307492533633076) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064504365) (lf 9150449846254446313516) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1071964472849842188) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 1062958376864809030) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13490135175) (lf 3277077) (lf 13490135175) (lf 13490135175)) (node (lf 11745435815) (lf 1116985076229275688) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 1112518859862933518) (lf 141300197728417) (lf 141300197728417)) (node (lf 8121016421) (lf 8191093043734633545754) (lf 8121016421) (lf 8121016421))) (node (node (lf 5704687641) (lf 3424597) (lf 5704687641) (lf 5704687641)) (node (lf 11879702695) (lf 8264898035527627112476) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 103366106153020) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 8781541979780278698016) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4093911069) (lf 138551552508028) (lf 4093911069) (lf 4093911069)) (node (lf 1466535) (lf 9297969747952281223198) (lf 1466535) (lf 1466535)) (node (lf 14295834777) (lf 8707502790911056789516) (lf 14295834777) (lf 14295834777)) (node (lf 2040055) (lf 8117459201921619902512) (lf 2040055) (lf 2040055))) (node (node (lf 10625612834976808796184) (lf 1026927930309902400) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899919622172) (lf 8264979113515059462196) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194654) (lf 8781650055176219508748) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358985919) (lf 1153051260133310572) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 548871) (lf 70926889590849) (lf 1071986461069115472) (lf 548871)) (node (lf 123708011454609) (lf 1135024766928781398) (lf 123708011454609) (lf 123708011454609)) (node (lf 9298010295745849426076) (lf 9372081002112122585152) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321377) (lf 6936768483318561112078) (lf 15101321377) (lf 15101321377))) (node (node (lf 1155085) (lf 3178789) (lf 1155085) (lf 1155085)) (node (lf 128654538801314) (lf 1135006071808557108) (lf 128654538801314) (lf 128654538801314)) (node (lf 8412634141899923931268) (lf 1112510064977739808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 8707755000186771390490) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3195245) (lf 14429642887) (lf 14429642887)) (node (lf 3288719405) (lf 9297942725255005323292) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 130855038509166) (lf 6107619411) (lf 6107619411)) (node (lf 8657707057) (lf 8781442902787499622436) (lf 8657707057) (lf 8657707057))) (node (node (lf 990879889489084556) (lf 1026927927893983260) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416622745) (lf 9298059825442386935848) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 8707583855704349605900) (lf 16846135515) (lf 16846135515)) (node (lf 17114816699) (lf 107764756643900) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1089541) (lf 141303956119745) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 783712106733486108) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 9298276029010826690656) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 999906878946000910) (lf 7315693605) (lf 7315693605))) (node (node (lf 113811198713999) (lf 3391803) (lf 113811198713999) (lf 113811198713999)) (node (lf 11068532865974057410572) (lf 1135017066924834888) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13490512069) (lf 1112519960850972708) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 8707601881097975398432) (lf 7315693613) (lf 7315693613))) (node (node (lf 85232590957989897477251082) (lf 3539321) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864788446912512144) (lf 8265042150715703230492) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16443482325) (lf 129754385449040) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 1062939679261327396) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615255) (lf 1116999921246863400) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107355) (lf 9150368781461153497132) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861148) (lf 8781442889593360089100) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768237) (lf 8707854098070271393852) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 864777999537930270) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288176160) (lf 1062947927746248716) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6913024071) (lf 9445795893325266255886) (lf 6913024071) (lf 6913024071))) (node (node (lf 11879587985) (lf 3227975) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577741) (lf 1135043455203901560) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 1062947930162167856) (lf 1794243) (lf 1794243)) (node (lf 7449960495) (lf 9445579730438756728864) (lf 7449960495) (lf 7449960495))) (node (node (lf 1286173) (lf 107213659177000) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759972) (lf 9372080982320913285148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255893) (lf 1071986461069115443) (lf 15101255893) (lf 15101255893)) (node (lf 16712114357) (lf 8191201142220318539824) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191075032088930599054) (lf 1026927929504596020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860077) (lf 8265096202707324796972) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 8707754992490189996044) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131228) (lf 122058944790608) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13490069637) (lf 3375385) (lf 13490069637) (lf 13490069637)) (node (lf 11745419399) (lf 837764098355052588) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 1112485875318915098) (lf 141300197630113) (lf 141300197630113)) (node (lf 843849) (lf 8117360110635189665818) (lf 843849) (lf 843849))) (node (node (lf 10182981059645553180690) (lf 3473751) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318524477583) (lf 9297915703657241051164) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 1112511166368432188) (lf 6375989319) (lf 6375989319)) (node (lf 7449976881) (lf 1071944679627030560) (lf 7449976881) (lf 7449976881))) (node (node (lf 51131384602653) (lf 878300893584719896) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023615) (lf 9372080983420424912926) (lf 2023615) (lf 2023615)) (node (lf 16711950489) (lf 6493947545257412608012) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515448) (lf 9445624775231123537968) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10625756967207516209176) (lf 954873085252239432) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472891) (lf 8265006135112823734324) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 9445804899425009385484) (lf 1843297) (lf 1843297)) (node (lf 140204578824383) (lf 1062958370958999622) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034753) (lf 9445732885811436437596) (lf 77978150488493595035746308)) (node (lf 8265006124671624741008) (lf 1035953271707844708) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4362592303) (lf 8486529204579442917448) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474209) (lf 8191147080333092323342) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9887652997285959254020) (lf 3309861) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1417261) (lf 1026922979286351930) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768226848834) (lf 1112519960582537248) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 1062934181703188506) (lf 16040960235) (lf 16040960235))) (node (node (lf 3825475609) (lf 3482023) (lf 3825475609) (lf 3825475609)) (node (lf 11215908654132681343016) (lf 8264952078723155656732) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 108859637760070) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 8707709969688055742500) (lf 2023669) (lf 2023669))) (node (node (lf 990895282853224588) (lf 1135014318951071772) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711688377) (lf 9150539916047970631720) (lf 16711688377) (lf 16711688377)) (node (lf 14967070875) (lf 8117306059743079727116) (lf 14967070875) (lf 14967070875)) (node (lf 68727732019293) (lf 1071964476071067708) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1155205) (lf 1157564759124213952) (lf 1155205) (lf 1155205)) (node (lf 88255274414894044026257412) (lf 900805697045331996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9298276032309361573990) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079493) (lf 891790796914212878) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 927837190414786694) (lf 3178813) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15906250925) (lf 1135023663994601556) (lf 15906250925) (lf 15906250925)) (node (lf 745551) (lf 1112492473865175088) (lf 745551) (lf 745551)) (node (lf 139104127639781) (lf 7305703374689027883040) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 102815008792731) (lf 3391869) (lf 102815008792731) (lf 102815008792731)) (node (lf 417827) (lf 9298059818845317169180) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 130853897093200) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 8707854084876131860516) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357582479) (lf 878307491996762156) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845889723) (lf 8486313016404165951532) (lf 16845889723) (lf 16845889723)) (node (lf 139103053717661) (lf 8117414146134136815628) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180221) (lf 8781650081564498575420) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208351879) (lf 3211535) (lf 11208351879) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 1116979578671136798) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744829) (lf 1112519959240359948) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143526599) (lf 882793498229866522) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221203) (lf 3195211) (lf 221203) (lf 221203)) (node (lf 130304812884109) (lf 9150395792063801491480) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738501) (lf 1112519961656279088) (lf 14832738501) (lf 14832738501)) (node (lf 7449731119) (lf 999906880153960480) (lf 7449731119) (lf 7449731119))) (node (node (lf 51129505521691) (lf 107214867136570) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 9150341752166807830558) (lf 516153) (lf 516153)) (node (lf 15101255833) (lf 1153052355081388083) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 891820490170613808) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140077751713934) (lf 878307492936286266) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311925) (lf 9298167914032467279916) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862871) (lf 1062926485121794060) (lf 140202833862871) (lf 140202833862871)) (node (lf 9335178535360133824700) (lf 999920076709412956) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13490135185) (lf 3195163) (lf 13490135185) (lf 13490135185)) (node (lf 1384489) (lf 963864887921655852) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595480224) (lf 98416626106394) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6912811049) (lf 9445525683944693301274) (lf 6912811049) (lf 6912811049))) (node (node (lf 2080579607) (lf 3244381) (lf 2080579607) (lf 2080579607)) (node (lf 131403519221903) (lf 7084324429206577840156) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989263) (lf 108864805060659) (lf 6375989263) (lf 6375989263)) (node (lf 8657952849) (lf 9445723845626832846880) (lf 8657952849) (lf 8657952849))) (node (node (lf 51131384569869) (lf 1008913529116033048) (lf 51131384569869) (lf 51131384569869)) (node (lf 9076653869361316282518) (lf 8486276985408123666472) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 8117261023746805940236) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1153058410315284664) (lf 1071953475720052784) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357598865) (lf 1035937878545055816) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557138605) (lf 9298167918430513791028) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329681) (lf 6051252710184853962766) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099733975230) (lf 8707863110767084290118) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 8781713150650979549278) (lf 1597573)) (node (lf 6644080675) (lf 1135033563021803622) (lf 6644080675) (lf 6644080675)) (node (lf 4228341791) (lf 8412724220483030745172) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 882808890587578382) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828891648401540) (lf 3440943) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538393350157) (lf 1008911879311720512) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489772093634) (lf 891811143516471332) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943843) (lf 8707854079378573721626) (lf 16040943843) (lf 16040943843))) (node (node (lf 12416458905) (lf 3539315) (lf 12416458905) (lf 12416458905)) (node (lf 106114751766697) (lf 7379535384781250838556) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 1062958375723958342) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 999906880422395940) (lf 2007219) (lf 2007219))) (node (node (lf 18144022421519) (lf 1008913529518686238) (lf 18144022421519) (lf 18144022421519)) (node (lf 9150449853405299277976) (lf 8486529186987256873000) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1810525) (lf 9445471633052583362572) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 8707755018878469062716) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13221601413) (lf 3195139) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499043) (lf 1035913685866692636) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356162593) (lf 1112473779751305228) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260036) (lf 1062927584633421838) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 88520417992845) (lf 3326269) (lf 88520417992845) (lf 88520417992845)) (node (lf 12684992653) (lf 1144031962760986710) (lf 12684992653) (lf 12684992653)) (node (lf 12175328519692063621130) (lf 1112497971423395888) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135037413930598604) (lf 8707655924293503942688) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 102815008776339) (lf 3359103) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466531) (lf 8412724189696705167388) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 1112511168515915868) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 8781650068370359042084) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365609119) (lf 1035935128356700206) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026805) (lf 9150422824656682041388) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344028) (lf 107761535418380) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719037) (lf 9445804925813288452156) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10268844167) (lf 3326223) (lf 10268844167) (lf 10268844167)) (node (lf 3154452519) (lf 954855489643642920) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171361) (lf 98415820800014) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108012517094375590) (lf 8781370839695903424538) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161240211) (lf 3211601) (lf 14161240211) (lf 14161240211)) (node (lf 61026184060943) (lf 6862945485923151052828) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738445) (lf 1153057306105086000) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696983726) (lf 891800692518862880) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 33537051025421) (lf 123158389719136) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515687) (lf 9297942726354516951070) (lf 1515687) (lf 1515687)) (node (lf 15101239497) (lf 882783601685544972) (lf 15101239497) (lf 15101239497)) (node (lf 991351) (lf 1062957276011003952) (lf 991351) (lf 991351))) (node (node (lf 53330676293663) (lf 900827140743299136) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810925) (lf 9372062976718496792620) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579551) (lf 8707854071681992327180) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634747966) (lf 1062971571004342366) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 900803498022584452) (lf 3326235) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 11879653543) (lf 1135001673762045996) (lf 11879653543) (lf 11879653543)) (node (lf 1614019) (lf 1062947928685772826) (lf 1614019) (lf 1614019)) (node (lf 8121000009) (lf 8707709964190497603610) (lf 8121000009) (lf 8121000009))) (node (node (lf 10268893331) (lf 3162463) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 8264916049926136627228) (lf 16040583343) (lf 16040583343)) (node (lf 13893165199) (lf 13154803792) (lf 13893165199) (lf 13893165199)) (node (lf 893009) (lf 9445804910420125663264) (lf 893009) (lf 893009))) (node (node (lf 103914386186381) (lf 878288799225069596) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 9297942731852075089960) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 6051252709085342334988) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 8781641067768174051376) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223381137) (lf 963886881576763476) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472877) (lf 9150539925943575281722) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555735073) (lf 720654011073822734) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658083965) (lf 9445804931310846591046) (lf 8658083965) (lf 8658083965)))))) (node (node (node (node (node (lf 548869) (lf 8658083905) (lf 1062971565098647632) (lf 548869)) (node (lf 106113677861009) (lf 1135023667417153620) (lf 106113677861009) (lf 106113677861009)) (node (lf 9298023808194401697964) (lf 9371954901322555981888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490653) (lf 8117306060842591354894) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 106507) (lf 3277089) (lf 106507) (lf 106507)) (node (lf 12550791341) (lf 1008905282241953844) (lf 12550791341) (lf 12550791341)) (node (lf 125908377247941) (lf 1112497970349654048) (lf 125908377247941) (lf 125908377247941)) (node (lf 598057) (lf 1071964473789366298) (lf 598057) (lf 598057))) (node (node (lf 14429642899) (lf 3375457) (lf 14429642899) (lf 14429642899)) (node (lf 1450033) (lf 9371720694350722990108) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 135804585803870) (lf 6510223433) (lf 6510223433)) (node (lf 1056849) (lf 8117360116132747804708) (lf 1056849) (lf 1056849))) (node (node (lf 121508719763613) (lf 900827138327379996) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120639513) (lf 8412616109902717845544) (lf 8120639513) (lf 8120639513)) (node (lf 6107586587) (lf 720652911562194956) (lf 6107586587) (lf 6107586587)) (node (lf 16980598971) (lf 8781713125362212110384) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 141304224751841) (lf 1597587) (lf 1597587)) (node (lf 1859747) (lf 711654512695427100) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 9372062998708729348180) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 9445579720543152078862) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9961593105863866925062) (lf 3424567) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926403915789) (lf 1008916277358231624) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 1062947929356861476) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 738678305187987488) (lf 1941613) (lf 1941613))) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (node (lf 864788446912544936) (lf 8265006121918684200988) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916741) (lf 122057803939920) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 8707755005684329529380) (lf 2056403) (lf 2056403))) (node (node (lf 17044242358287) (lf 900827139132686376) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819341499) (lf 9372062974519473537064) (lf 12819341499) (lf 12819341499)) (node (lf 68725718556701) (lf 8117360102938608271372) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 1062952873400860732) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4764852231) (lf 3178765) (lf 4764852231) (lf 4764852231)) (node (lf 125906229469349) (lf 774706006990356510) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 135799081926668) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008066820014244) (lf 8707863079980758712334) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10805715085) (lf 3547567) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577765) (lf 1117018061578109028) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695939) (lf 990890336124108848) (lf 1695939) (lf 1695939)) (node (lf 1135037413527748780) (lf 846764696245076000) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 981886983952629915) (lf 107212585435160) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 9298194926834138529820) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 1062971569863491678) (lf 14430036119) (lf 14430036119)) (node (lf 16980582645) (lf 7305757426680649449520) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218043535) (lf 900827139937992756) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504349) (lf 9298023798844391161900) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 1153029266142658572) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527037) (lf 1071965576119566406) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13490266247) (lf 3293461) (lf 13490266247) (lf 13490266247)) (node (lf 11342766215) (lf 1134999474738790440) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 1112477079225761818) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040457) (lf 6936768489915630878746) (lf 6913040457) (lf 6913040457))) (node (node (lf 5704687645) (lf 3359063) (lf 5704687645) (lf 5704687645)) (node (lf 12819243183) (lf 8412471988117571960860) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 103362079621180) (lf 6376005711) (lf 6376005711)) (node (lf 909421) (lf 990879885126402080) (lf 909421) (lf 909421))) (node (node (lf 6241394717) (lf 139651064135806) (lf 6241394717) (lf 6241394717)) (node (lf 1466519) (lf 9150539910550412492830) (lf 1466519) (lf 1466519)) (node (lf 16711852185) (lf 8781289767206029213708) (lf 16711852185) (lf 16711852185)) (node (lf 2089207) (lf 8191246178216592326704) (lf 2089207) (lf 2089207))) (node (node (lf 10625756950164884652056) (lf 1035935129564659776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714816837451367415836) (lf 8486340042399976734772) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161129118) (lf 9445732841830971326476) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887647) (lf 1153052359644938350) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 286739) (lf 8658067553) (lf 1153051255569743952) (lf 286739)) (node (lf 7084274890716363292816) (lf 1035951072684589152) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9298023808193998979228) (lf 8265096218100487585864) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490593) (lf 882802293517713422) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1206980094170578948) (lf 3195173) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128655344124076) (lf 864793392700719162) (lf 128655344124076) (lf 128655344124076)) (node (lf 8412670170696942895236) (lf 1112511164489383968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742819) (lf 8781541976481743814682) (lf 7315742819) (lf 7315742819))) (node (node (lf 7895918115861830975622) (lf 3244397) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477615) (lf 6862999529118679597084) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 135805659545710) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 9445525689442251440164) (lf 1007733) (lf 1007733))) (node (node (lf 990895282853224602) (lf 1116978477548142603) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16711622837) (lf 9371846801737359360040) (lf 16711622837) (lf 16711622837)) (node (lf 14832853147) (lf 6493992581253686394892) (lf 14832853147) (lf 14832853147)) (node (lf 16846119099) (lf 990899682778251324) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 106501) (lf 1157564759124410592) (lf 106501) (lf 106501)) (node (lf 88253503491431971867082756) (lf 810733704497758236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 9372063005305799114848) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681093) (lf 1062957273729302542) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 113811198828687) (lf 3440955) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686309) (lf 1008922874427998292) (lf 11879686309) (lf 11879686309)) (node (lf 13490512069) (lf 846773490995847216) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 9445471644047699640352) (lf 8389500973) (lf 8389500973))) (node (node (lf 85232590957988797898440714) (lf 3187075) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864788446778294416) (lf 8412616103305648078876) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16443416773) (lf 129750358917200) (lf 16443416773) (lf 16443416773)) (node (lf 1728691) (lf 1071946878650286116) (lf 1728691) (lf 1728691))) (node (node (lf 88521357615247) (lf 1135014319756378152) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845873339) (lf 6862999537914772619308) (lf 16845873339) (lf 16845873339)) (node (lf 12839492372788973043740) (lf 9445525676248111906828) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 8781641074365243818044) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 125906229436549) (lf 900806796556959774) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268019740704) (lf 1112518859728715788) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449927751) (lf 6051252716781923729434) (lf 7449927751) (lf 7449927751))) (node (node (lf 792721505079378060) (lf 3457353) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 103915460010125) (lf 1144050654458658936) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925315) (lf 1112518862144634928) (lf 1925315) (lf 1925315)) (node (lf 8523735143) (lf 891820489096871968) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214830107) (lf 107213927612460) (lf 2214830107) (lf 2214830107)) (node (lf 1098981675520925874) (lf 6346436652957855711262) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711868629) (lf 1071986465699643500) (lf 16711868629) (lf 16711868629)) (node (lf 16980549861) (lf 8707709976285125509168) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140627843104918) (lf 1035935128759353396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860061) (lf 9150539918246993887276) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 8781541968785162420236) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345131196) (lf 129755526299728) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11342651525) (lf 3424537) (lf 11342651525) (lf 11342651525)) (node (lf 15503581351) (lf 864785696119324716) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 846775146571595802) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 843817) (lf 8191147086930162090010) (lf 843817) (lf 843817))) (node (node (lf 10182981059645284696068) (lf 3539287) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 131403519221927) (lf 9371702679952213475356) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731143) (lf 1062952878165819452) (lf 7449731143) (lf 7449731143)) (node (lf 1056879) (lf 1153009474127659040) (lf 1056879) (lf 1056879))) (node (node (lf 4093878285) (lf 878307490654584856) (lf 4093878285) (lf 4093878285)) (node (lf 1368215) (lf 6641602578033813061672) (lf 1368215) (lf 1368215)) (node (lf 16711753881) (lf 6936669403027247153164) (lf 16711753881) (lf 16711753881)) (node (lf 17249018101) (lf 990888681219424304) (lf 17249018101) (lf 17249018101))) (node (node (lf 88521357631641) (lf 963880284506996808) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399665309) (lf 8486367063997741006900) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051153) (lf 6493947546356924235790) (lf 53332690051153) (lf 53332690051153)) (node (lf 140203773386943) (lf 1071965570347958342) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1106053) (lf 70926620958785) (lf 8781713149551467921500) (lf 1106053)) (node (lf 8265006124671490523280) (lf 1117018065000661092) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362592287) (lf 9150611991234194735176) (lf 4362592287) (lf 4362592287)) (node (lf 17248821409) (lf 8707655914397899292686) (lf 17248821409) (lf 17248821409))) (node (node (lf 95118293082253) (lf 3457321) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350181) (lf 1116994971833925690) (lf 33538393350181) (lf 33538393350181)) (node (lf 98530627489893313900199942) (lf 806241101328810020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726115) (lf 1071941381092147226) (lf 15906726115) (lf 15906726115))) (node (node (lf 1261038684137005078) (lf 3359091) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106114751783081) (lf 8486313007608072929308) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 135802974240838) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 9445579732637779984420) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 1144021518205829148) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 9298113868637915480104) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 8191093036038052151308) (lf 14698569883) (lf 14698569883)) (node (lf 68727731888189) (lf 1153029269363884092) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1351813) (lf 1157564758855778496) (lf 1351813) (lf 1351813)) (node (lf 88255274414894044227608580) (lf 954848892573876252) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 9372081032898448162936) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 8707754993589701623822) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 927837191354318991) (lf 3195197) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12684992677) (lf 1144030863249358932) (lf 12684992677) (lf 12684992677)) (node (lf 876623) (lf 107764153450544) (lf 876623) (lf 876623)) (node (lf 139104127590605) (lf 792721500716531744) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (node (lf 417811) (lf 8412670146501176623132) (lf 417811) (lf 417811)) (node (lf 52232641470535) (lf 135805658841168) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131109) (lf 8781641061171104284708) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326807) (lf 1026927928967725100) (lf 122606352326807) (lf 122606352326807)) (node (lf 16845856923) (lf 9297969755648862617644) (lf 16845856923) (lf 16845856923)) (node (lf 139103053652125) (lf 8707709956493916209164) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067049149) (lf 9445732868219250393148) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355835527) (lf 3244303) (lf 13355835527) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 1134993977180651550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691323553) (lf 806241099852414990) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 720660608143589402) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 3260747) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 8264852999531353325596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480325) (lf 1153018270220443696) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452463) (lf 1062957274937262112) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1946378253) (lf 107215269789760) (lf 1946378253) (lf 1946378253)) (node (lf 93696104730989123072213014) (lf 6641602572536254922782) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868617) (lf 6051171644292049518604) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 107763951337520) (lf 16443547829) (lf 16443547829))) (node (node (lf 1318945) (lf 900827140340645946) (lf 1318945) (lf 1318945)) (node (lf 35738221912093) (lf 9371954890327439704108) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862815) (lf 1071933684510752780) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872510601273245884) (lf 1062970471492714588) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13490266257) (lf 3244315) (lf 13490266257) (lf 13490266257)) (node (lf 3288670245) (lf 1008900884195442732) (lf 3288670245) (lf 3288670245)) (node (lf 9445602264933327044768) (lf 135800021450778) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 991333) (lf 882808891392884762) (lf 991333) (lf 991333))) (node (node (lf 5838675991) (lf 3277149) (lf 5838675991) (lf 5838675991)) (node (lf 11745419407) (lf 7379472334386467536924) (lf 11745419407) (lf 11745419407)) (node (lf 7449731087) (lf 108864805953606) (lf 7449731087) (lf 7449731087)) (node (lf 8657952817) (lf 8707863089876363362336) (lf 8657952817) (lf 8657952817))) (node (node (lf 88521223397517) (lf 1035935126880305176) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 9297933724652820332584) (lf 4362543157) (lf 4362543157)) (node (lf 1117010369560772760) (lf 8191048000041778364428) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2056315) (lf 1153018270220681264) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910169) (lf 1117002671837872200) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138589) (lf 8265006138411358617658) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332689952801) (lf 6493974567954688507918) (lf 53332689952801) (lf 53332689952801)) (node (lf 9408965512754617893054) (lf 8781650087062056714310) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 9445795937305731367006) (lf 1204359)) (node (lf 11208532131) (lf 1144040762276560998) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 9298185950421209350228) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 7305757407988951777294) (lf 15772459235) (lf 15772459235))) (node (node (lf 918828892453732493) (lf 3457327) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 59927477755949) (lf 1116998270368809024) (lf 59927477755949) (lf 59927477755949)) (node (lf 7896134315035445444742) (lf 98417297195044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846282987) (lf 9445723842328297963546) (lf 16846282987) (lf 16846282987))) (node (node (lf 1319065) (lf 3252619) (lf 1319065) (lf 1319065)) (node (lf 97318390276241) (lf 8264979100320919928860) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241820755) (lf 1071965570347876403) (lf 6241820755) (lf 6241820755)) (node (lf 2056439) (lf 1062957275205697572) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165847) (lf 1035935127282958366) (lf 52229017165847) (lf 52229017165847)) (node (lf 1531963) (lf 9150611973642008690728) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 6936768482219049484300) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 8781541995173441486908) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13221798021) (lf 3227907) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 1116978479159509020) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738222010401) (lf 1112477078286237708) (lf 35738222010401) (lf 35738222010401)) (node (lf 1099008066820260004) (lf 1071934784022380558) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 97316511015053) (lf 3350935) (lf 97316511015053) (lf 97316511015053)) (node (lf 15906349229) (lf 1026943870007279712) (lf 15906349229) (lf 15906349229)) (node (lf 1695949) (lf 96762392371248) (lf 1695949) (lf 1695949)) (node (lf 1135037413930598572) (lf 8781442900588476366880) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (node (lf 1466515) (lf 8486511165991677591580) (lf 1466515) (lf 1466515)) (node (lf 14967038163) (lf 1062970470351863900) (lf 14967038163) (lf 14967038163)) (node (lf 8389566549) (lf 9445732855025110859812) (lf 8389566549) (lf 8389566549))) (node (node (lf 87421577519247) (lf 1116999921649516590) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026797) (lf 9297996777246626889772) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811278492) (lf 990899679557025804) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224653533) (lf 108864805142598) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11342585991) (lf 3178773) (lf 11342585991) (lf 11342585991)) (node (lf 3154436131) (lf 963862688898400296) (lf 3154436131) (lf 3154436131)) (node (lf 141300197728441) (lf 135799216144398) (lf 141300197728441) (lf 141300197728441)) (node (lf 1108016365720617126) (lf 9445453626350655242266) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 945853788618670227) (lf 3260753) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 61026049777679) (lf 7379454319987958022172) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480269) (lf 107764757454908) (lf 15906480269) (lf 15906480269)) (node (lf 1076488969238724782) (lf 8117459193125526880288) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 51129237069837) (lf 125357412974692) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515671) (lf 6862999530218191224862) (lf 1515671) (lf 1515671)) (node (lf 16711950549) (lf 639588118269378572) (lf 16711950549) (lf 16711950549)) (node (lf 1040503) (lf 1071964475265761328) (lf 1040503) (lf 1040503))) (node (node (lf 35736342732825) (lf 954870336271843392) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570745373) (lf 9150539919346505515054) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699514015) (lf 8781641047976964751372) (lf 140202699514015) (lf 140202699514015)) (node (lf 115457138711704186634616894) (lf 1071978770259099742) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 900812294115606660) (lf 3440927) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 11879653541) (lf 1144008873016803372) (lf 11879653541) (lf 11879653541)) (node (lf 1630403) (lf 1112479278651703328) (lf 1630403) (lf 1630403)) (node (lf 8120999977) (lf 107762474942490) (lf 8120999977) (lf 8120999977))) (node (node (lf 10671562903) (lf 3211615) (lf 10671562903) (lf 10671562903)) (node (lf 16040452239) (lf 8412490002516081475612) (lf 16040452239) (lf 16040452239)) (node (lf 16040845519) (lf 16577495120) (lf 16040845519) (lf 16040845519)) (node (lf 892977) (lf 6936768495413189017636) (lf 892977) (lf 892977))) (node (node (lf 121506572230797) (lf 878294296783290396) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543129) (lf 7379535391378320605224) (lf 4362543129) (lf 4362543129)) (node (lf 6376104027) (lf 6493974566855176880140) (lf 6376104027) (lf 6376104027)) (node (lf 8523833403) (lf 9445723854422925869104) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677893785) (lf 1008922877850550356) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472861) (lf 9298113878533520130106) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313249) (lf 8707583856803861233678) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841377) (lf 999920069864292432) (lf 70927023841377) (lf 70927023841377)))))))
set_option maxRecDepth 524288 in
private def p36241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc80651afa35e3fb42748ff8a35f1bb43828feea35b46b46c08d6f02aa36d28d6d1ad02a205ac73d51ad9d92057c72951ab926221228d4c48109a540b619d902ca34f007c05951a58f161fd28d1c2fb06e946863f483030dc1467e8c38a6e87730cec21883b8a337466c0b4815302da35d28cec2ff2055466e8cd817502c235aa8cdcd8902ba39628ccc5ff0b59449619d83b8916b449445a51978d4a1cc28cac11f0429464e15c906ca3230ae48c7c22105214636350828ea31705bc0b98dd0a2ff0a7c8bf51898a1e1cc28c3c2d705fe1a84879491992321c4a45ac4b9096a22d2884d109165146160108254a2c30bfc3509160a3070bfc88d518182a635ca8bfc295052e445c79648b587ca04b481d88b4a24b0e7c892512d89ca13bc80684e3225945f627784e509c61e6c8969010a2ef45dc398512585fe44928bdd12911b9218649888608eb71d6c3985179873e0f82431c91f10c523ae49388eaa2ef120c35184d2a2eb1a943518730a2e721cc4978880a2e3012c05d80b4a2df0bfc893516d8fce4472863c589218d45ae0258035017601fa8b4c6110b7d222e45f888aa2cf134c34fc69f0d3a1cc28b2c1bb21e1458e22081e8a2c30a4c01080b8a2bf11f401c84b3091945760d9910aa2b70e7c14851598b2a051a8abc227052543c630790f0a2ab1fbc2f351538e321c943ea49858fce1b824bec97d03f226128a8c7470fa944be01d912ea29f134c8a6c4830e61452e3509149857221928a3c221051545161108250a27b05dc89e809a916f24c445b5143872611ba8a0c5f10b5944fe1c88470a27b130c0a250b9897212d485c513b8032052289cc4d1052544de13b862d0465447e01d8221223d44d62ca814aa267244c45c4851917e2142898c52b0b7544be15c80a0910f244c443512d809602ec86f512b8d4243d614990f5051d44a649888f2a24f1a8437051258d420a4c01484d2a2470bfc05b51218d42134a88fc2b904a1447630585e6a237012c05c51198b121f9c30385e6a22f0bfc3508864a22b012c05d80b2a22705b42d6511180960304059510f873e44363508292a21716540a25109978e025c55051078ed61d9c2f551058ed61d9c2f05103844200aa880c187042d43fe06290fd85ea02d287dc3ad028d43e63168234a1ef054486b80d5216d21e64898878a1eb088416b50f384420a4a878c7e70bcd43be01c80808f631ec43de8730a1db014425784a0a1d70adc874c22104a9116e22d846b06e9439e26090e5867e0cf401550e385fa1b82870c7731071437e17f80b49143240c45050dd88d620e286dc8e111f6142425a85a8a1b3137c050505f89b6417a86bc087005e058c04750d5836a06e41ba491192062442869c4d9014117a601f848e8bcb17a426485e4a1a3132c26885e2a10f1d9c21990868feb1d9c3fa50cf807212cc24750cd8ef21d7c3fe86d30fb9432e19c838d069d43266bf815f1d71431e30485be91b3236425e50c58122430e28490c190a222fc470490d926224321d2c333024a0e9285fc333074924fe1af835b039524f649f893c8eeb1d941cc8774a17b16140d4812aa177080423a50b981aa04aa85bc12b216b40ec42350b386de072a858c8cd123e215a462c8c5118e24ea455c93f115542be134865ca15b1d943ba46f78e1a1c0c37b900ca157047c03e50858eca4212854c5430bc5429e08f8210a14b149439850a38eca0e648425097886e1b7a473d09711cd42863a98350a13f05cc6ba509d8ece1e043f8509b82b6395284cc33907f20e243a9834ea1131da48445097927e248284ac8c3124b249c49250938e9e1f421a9c33906a5225e44b89151251074619c8389069d07360e6836b03a142460ad8d6aa11f079c846c849211724c4441484390862312437c92710dd245e3b2874d071e1dd2422c845122e1c4a844c61d0cb9421e3c687f4914721144518356a10b1d1c3ba50838f021cc2840c75706a141fe08f808090e3043c1ba4841908221c283ec33b0ece1e34398434d86720d321a8c33906a141ee20d90798efa0e8e19983a28fe71e043f950778d362196110828c8faf244c432434b86720d2a3e9c7d70e2e1f4a824c74f0faa1c9431f464786ae412446046418ed209ac312865a88f3190438c864688eb11e41ad8474a0eb00f404d50738eaa18f2234c46908b20dd2838c543093d41be16984df00760272814c03d2051128623f84a0a0db00f426c809ca0d70e441cb8214a0d30b1404e489f922a227a32fc2690cbd419e137861d0cb5419605980b500fe01f40858435072e40ba831c2eb0dbd418642688f7922623da82fc69b09a5417634a84d2a0b7089c39848959206225282cc5910e610ea61d481b10285415e16e80a6a0ab214c44650538b2a134a828c275206f00c481b8091810e0242053c089014d413e17480b4a09b0e5c14248e98e2623a4825c9371231232649788c8a09324fc451504785b20ca2822c27f00fd410e2bf85d2a083011c053503f908e214e4978852a07b04641ba503b925e21ca81cc8751262215281bc233206b212c448c91f112140ce2d0873f0f4940c6285853aa05f1da41348374a05b10cc3c683b8a057140c05c424984760924015502989b2123220bc41703ba113a813c6630cf62e82812c2690cb5408e2a581030af540861bb83bd08912b561bb837f15a9) (ReplayFast.packedGroup 6 0x3346728ce922aa440c0de81f3036e458419682eb216d458613e828306e9440e88185e2a2ab05340bd8e791f4e00bc85e8095108e40ec06a890b1f4a232429a91190a863e6288cc047092e19b424d51039f4e13fc85b50f7a0460ba405b80b10996140401082931f4a0e7c2c2812ea1e31bec7d550bd852a0a9c1508f131e92088489190b78dce3ea2838c84710a6029a832c47b10d524d627c8934a063014423f9102a047065c0dd891f0b0a3e92810c4bb0d1a04bc7d4839f0a06458249bc4e3018a02dc05982f500ae3ea42778f98926b1624854493180964192497c08b21ed249e3b59022923f00bc85b491d855e476248dc5032341246627f90f0922b13fc8aa490b811642f2484c4f920e10e8619983a08a771d8c29d47df8ec640c23b6c75d0ed914f63b1853c8ebf1d7c3ef47dd8ebe1f7224dc47b093504c604581308253022c094412f811604ba096c08b0259125623d8494893311ec24c412b811604aa054c0890151029604480a4892f11ec24b490388264082047c087011d024e0438092812b021c04a48e58a0645ba463c4ff223122ce46388b291a7249c4694357924e0d5a45fc92711c922f645f88bc90fb22fc43e4869917e21a242ec8bf10b9229649888a4802b24c400a488f9262223a44cc9151131233e48a88ce91fb24dc48c48a7926e229a46bc937126922b649b88ac9177240c45d40fb923e03ea41fc91f107d233648f88cc90d724bc435483b925e20ea46ac92f11f91c4e48e871291a7246c389469392161a4a453c9090d2512f646b84bc914b235425e486b91a612f21abc8a706ad20f6452835681f721ac07d4015907a005241fc83f002920ee41d8014a08313c40449040a3b700e424650cf88fa433a866c423219942be3b490ae8fe71d9c3f945e988fa17a2833c76920cd197e3b4865e894b11fc252449d88fe12723f8c7670fe12b561c08ad48fef1d9c3fb451b8902146a245c47d0915037e19f80de869f0ce41a7465d8ed21972330c7690cc119663b48658a04b1da4812465b8ed2196a251c47f0945127e23f849e8c4f120c313448988fa1222248c47d0921123e23e848e891b11f4246454b8ed6152a88ec503223941de15d9076a05311f481451d9818a0ba40d780b7099621928ebc0c51227015c27e904e9203244c48050b7810e055c06a90b7012947561578864a3a712c403e51d1855e09528e7c58f2263184c89851cd89f6134a45ac58d1169440e01b9102a3970a0c13e81b1239306b41ba513189aa44c28e3c4f9215146ee141827d21aa46ec10751bf854e46fc78942ed85da0dd28dfc295237d471626a847d0a5612428e0c2af237f0ba4110828b10ca132c35283b9016d46f628182f50dbd43f628190fca37743540628457062e0dd402980b0a37300e426a847d0a5612cc24551b788ce46ba8d9c787052146be02691aea303031c8c051af809e0dd28cfc357114e249c44e82e2a30713fc2c486090bc5460626e818522ff00d404d517d8442448a042c51d0a6a04442b940838106005c042512d8e9e1f3a891c6a105d60a3225cc79f0b59096e25c825b1f4e138c7cc84ef1f521c0c7d584ed236e3e92825c3570e26412c452425b89ca1c147ce425384b6006c129511d80aa0c0405a4ff58e9e1f525e2c1bf06e922d62c58730897312e445a8bc509da2f2637f9006978b22d437f8fec916b139427387051fe912e627188b503762f148dd84e5097202dc27782ff23712f1627184b9116a06ec05b91c105fe2f2245ad183237613945e28165230646ec27284ef237212e488e88b509c645ba45ac4e509de46e45e28441060e11d445a87d3154122d63f5917f178a1104183847509c61624891819703860ee445a84dd233d44768c191bb0972447427184e509de45bc8dc511d89ca13bc8dc917f178a1104183847509c61fac89181c30772467c8be912c90e721cc497888103d12f268d991ae917322e40b491809173361c0ae8e56915300cc1a280f090930d5c46388a889730c1c25c8849223a02f48c187d32376139427791bd231646e48df917f238a471c8c3839f07ca22e4489884d01262f228e3cb0504022f1a8e2c4e50886470e37f900ea307138c8e09183236e46ca8a8c83522a220da8c1c4e32305470627184e5230746dc8d7511d90920c1c271911d237613942778bc5237211048bf91bd237e05b423a87d3178e460c04b8b28a37f1e743cf900ea37b40043819004a30711d48c181c303222bd48c3902d22dd4476271911d236f1f9c8b74875926221d28dad1b502c205b472b51b59dce054c748511da36a44728abc6a322ad422e1ba805505ee02e2479d08b11e5447627191af0fce46dc88e84e30156449a8dbc4e309a20bfc370516585b209d418a4849909246ec27286ff0e12403a424c4e30b1221248b291b6916b45fc27191bd0e0622d474a51bd89c622d474c51b98dee4042424c0bb237a13948dc8bc5109205a45e4cdd50e0637625e2ceeb0e063bba424c307237211d48db91bd09ca45fc27184b90dfe3bac6ea900f0882024c4278849120624c445d8883237e2014407881307ca0e7c8c38bc717922f143f587470f9d46fe8b18197230546e68db84e3237146f68db84e3237646e635091b8a37746ec7f6870d1ff546ee38187051fe146e63f3911901561b828dbd1af236b13948d9c4ef2363)) (q (ReplayFast.packedGroup 6 0x13bc8ee525f8c3a196a92ec4bf09961b0292dc3b70521493634a86c0a0b7001c14a905b09be00d4063809ca0b7001c82d8e21249a496c7a4907705fe1bcc7d4525b806e0304025827f24b3047c03d524da4b2416c7108db3052a001c78982991e921a6c17480c5051e0a340108227016202d40d783b9097e1c5c9265259a0b638846d98295000e496478982991e921a6c06282e9051a008405881f306554966003829524af00fc31c869b044248dc12c825524ab0e2c1a752538a4e14bc398505ba0b63e32928c583025d493e2bf85a8a07b047481e524d8f0e492e32186c4a49321440475247908e023a920c547021d416e6d98295000e135c82d869524823c4c14c8f4905d6448c147801b0d8648dc9219245819a0caa921c78708ae11b4892817b0fa1490634a84d7052a48fe31c86c0a0b736cc82d923f1e260a640668f48a47f001c26b8295007e18e4246822100ee095282dc00720b648f626b8039095e0144915848d091601fc317902524771544251523385b241da82dd23320b548e62179124a0b746e4003869b000e135c23e829519ca33a401c84d3246e064c09d85970b32416c148523789ae18d43628751092148ce6d9800709ae028c14a84cb0a0a48cc7a482991e2600fc31c82210d8a124412a82590ea20a041a7523389960a548dc8193036648ca91ac7510fa148ce01c860d0966047c03e82150106008418b828ca45f135c01f863909661232909cf490dfe3e9a003cfa7000e36cc909922ea46300ec1628098a45f3e340038db31f4e41b415991e4a45b144c06f522b895e014403e52298fce1782913c0d502b604aa912c78f0771488e08281090055488643c88590149487e42a80a4a43b185c55f521b8eaa14ca90cc01f00f9485e1599122a42b0864886521381964792829c4ff20a5484616c80a6a41f1234245920d8eaa18fa905c51d23f312cc24551f3806608dc07886290a3a12428adc051005544de2a8849ea1ff150c24e50f181aa160c04490f105b2029c42a8875002a478c10c915aa1e30a341478219073e20fc43b812ea17b1aa42d750b78c5208ca854c0d5025541d608f8082896b00ec25a493791e216a2304c0cb002112de8d7807a896b0ae404c401389b241d2008c2b320d9001e7d386091f46001c2718011126e3ea40098e2103763e942768f9900ae43fc8f24013926e3ea48be84b7096a13c427a8f991f4a06cc73c815f0126004c8f2493789e613dc7d281bb1c41004600386091f463e9c0088fa922fa47b47d3800700223ea43048fa3126e42a4710493780223ea425b84b509e213d47cc8fa50dfe3d240b88013909a23dc427891122fa47e435985af0a3a18a431680131f19004637684f71e9224dc71040079f4e18247d190b722fa47b485b8007032e18247d18847226e38840dd81af1f4a39e42bf8010a153477c8f240079f4e18247d190bd23da42dc7d386091f46213447b800702e21aa425d85ad21523e9427f868b0df61bfc7d58f490fce0bac37050a98bda17c47d5811f23ca419623680cd0429001e42688f7109e244442390b71f4e18247d190bd010e41948788f9921523e3400386b323e614740b885aea3e718a431680139e2612bc2f440079f4e021c42386091f4642dc83290f11f3242a44358f8d000e004c4278895217a1aac02884af00721bfc7a480cd00fe09d413f82331e2542a62be857f1f4a183485450f1810e3e9c3048fa3216e211c23d886b23e643c2832c4ff09f64192904c2e706e900463048fa302be3e9c046808720760044096868d073e3ea417f910d0a0644ac01090fea40f1b942f292058c9214d424d50659f4a3e642bf9064a3f31e648fc860f1f5547c62c1812ca26f065c4238853109a23dc81d884f112a3e9c8be86091f4602340b8802f23e23d2405480a505b2002c0238f9922560e7c8f18e79027a40c489b8f12a3e345f48f48171032e021c6728ce9019a47c425d891f1cf20bac0d981ad1f4a45849018fab0f324502901c46d065925164598944a2fb0a848be8f48a40312ec2d651ff80360a328fec6330c761cc248cc595123147ee3a4861d0c7d47e63c987991f5611b48fbc7e71069046608c9160a3eb192424d51f38afa15fc48c8fa4a3e3065c0088e79019a339467481b3036206b47d291610afe21ac23d8f8d1f3247be01c8051095e01fa008d03b0b06004409551ed82e2024a4a1c357128547ae28e85a88023004443551e38b06035409751dd8c9e12628cac0cd232946de22b91b6a3b314d42f246098c26182285bd0b71f4d18268ee86091f4e1b9c7d491e522fa47640668ce519d2085c07f811d23d245848f151e9832e06f40d88fa51cf2479e2c2891ea3cb1bfc7a4517d852a0a9c8be8f12a3bb184c8ee51e386ea0bbc19651e189f6127a8eecfa70dfe47728efc0c505ea140c05b51dd9f4e18247a480cd0426476623690f0a04706bc8118e78a37f132c14651a1918a1e928b7c4fd00ae02e28aac2dd2081440e0d4890b21ef002405246099f4e43dc37f817b1cf205347a491030c123882881ce79018a24dc8df90228c13138c01784f109ea3e647d2808f0c121624423903b2172065c85450f79f4e1bfc0a68fa7005e42f404a8847207605ec73c80d51e92033488190f71c41440e0a6817b1cf23e9c01790bd012a211c81d80d512163e942c486091e92) (q (ReplayFast.packedGroup 6 0x3e8c0b5808f108e214c02393051f4a4c0473c859509e202940cb825f25c206540a2814700323e346728ce909ae476c245862f076e494a12fcdb3000e3b1c86b8db3000e3b1c98a8fa302d6097c7cc92f908fe338c6738847109a214c46a888711ee4c4e02889091f4a13d40d185f30afe4c142e885d30152079c0f485a9008a010c211837f0a162124477853ca2fb160c0cc92210255097e6d9802f04bd2bfe34f905284bf3e347d386e7000e3b1c6d993151f464c0473c804702d6023c4238853260a3e942ca84f1014a065c0ca814501ba0344013801f00323e9c425886325c2028c6728ce91f5245f412f851d0a5e03ac34f811120a601f49858081090e033c789831f0c5a2bfa12fcdb3000e4c540ca8ec71f4605ac047884710a64104043804708f64c0473c93051f4a165427880a5032e0514068883b04be036406e8025003e00640a381a1033a0b64425886311924b846728ce9091e122c26283b3076e0a348fe82d7060e4c4c8b082e321de09cc44e81110c9223ac07587df09354c568dc8f8ca62745841ba812101014a9e23f92a6a623065c052530fa60a079c986c88710b14c2e01b807d010209fc067530980b60dd2982c4f5260942e60cc90b901494c1e06a80eaa60b068c05253038a7e146a980c04709e206640a892ff814a40fc04751f5a3ea1b7a8e8c22123a14bf634a9052a5f718e494452f9895a3e3297bc4ff0d421b7a16dc00721ae3b1a0f7c6a120a5001e0f782db000e137c97852f5851a0a44132842f06094bb626f92eca5e70a3400d80a0a5e300d4063809aa5df137c169803b01414bb616080a0a5d71f5c42652e990c621da973c299012146ee1138626a04706a448f42db823e0b6c060804b25c236cc0f78ce519d201f404180371e2646ec7a48299204602c4107826525cb0e4414251bb818246ea971c2e505194a5627a81a9015147a611c802a85b7388416d8f8c89c71e1c1dc42db823e36cc00392e124fa3c4c01884d70072122c28e91db0c52075c8dc8fa302e247a47a4829904ee024481b884f108e212c005800f043622544298863046e03ac34d834305b63e6494a84e309f6029c16e8fa885b7338c67384f12082029416d80f5114621b408b51e9807236cc0f78ce519d20334041807d050600848d78457041e47a42188435052a0a2a970c4b31f194b7e0dd850122214b760608503223a435488852db81824b6602590df8a06437a96bc8552356024296ac69925a71a5c39852d189b61b02967c157011d4b363ac834ca5971d5c1a952c9856a448a963c0d502ae242a962c2270c854b0e12882550c6e0d3a960c499257f0b6432486dea57b1a6434b9252a57722d4398869909a54ae633e8aeaa56f0bfc14952b582e2023a959c8a511fd4ac623e84d709a54abe2a0851aa55b16641db8148a5570ad4360529588fe135c2698ce519d218bc31a9295002e122c46992531f4a1664955529588fe33946748909093e3e9428a84f50e6202942cc9294a4fb135c93e52ab9cf249c627a9270a553009412a52a78d2a4732952d233014d4a8e4299233208142c624c90b120814a8615d8254a53f16342c79124a53b0b6494dc69b056a0a3294cc00b206d4a5e14a8090a51f136c31b8631251d4a560d48e78a527165c398529185fe41da8d4c7c50f6622d48d48730a51f22d42df85bb0f664292946c15721514a2634a82c70d8149c60d480a4a4b70aec36051c5807e18e48e241ef800e07bc921c4df006a031c91dc2c10139416e281911491a711f4246848b24e2134a0f7c1ef1f191a4e1cc828483fb234c34941ef800e3394674803924ae07f4257905b1c42490c0f7505b800e135c0fe84af23b618d431786290072122c6d992571e2600c423e869b20b605346728ce9247613ec93d84d31e92144413b8731012a164c2cc8847206e3e9473c903b001e242a91dc0071f5248ec93341fd800e495c01c8ce519d207f47109243096607be060804b007201f403f81ef023a02c417b8284a487030402582e9251202c20fecf991b66001c92b8f13006200e426b869b20b605346728ce924b63ea49218f49012a213c423889510a6410416c928f03fa12cc8ed848b0c5218bc31a8277046608641499291009e4a32948c03908fa020401590af0a2641f436e528f9b66001c7cc92571e2600c492d8fa924863d2482d814d012a211c429904105b2212c431884f112a00e426b84b323b6122c314851d04ee4a3c03e82330222003c075528f89ae476c317803909161a6c6728ce90042013c149928da1121b743c69252a48700e426b869b056a0bac0669237051e0cac92186c2a4af0aec92b525b9b66416c0a6925b1e920b7404a928ba07e410292dc04709e236cc82d814d0c9e496c24c88cb2356025292dc0070d360ad401c9237019a135c6728ce9094e476c24591b9023e149c317807d03261cc4010925aa45700e491552898182012c0f781b9036a4a1e8b0807aa50b1ee4398528389b64a063df86bca4ff135c257927d8c72476a93dc0cd24f300e408f922aa4ef0bcc370523b819a014426b8039095e48ac8ed848b00fe18bc13e865b247549d642a91ab012549ce3f09252a4e3164c3179252a4df0e2c3ac834ea4db032c166906ca4d7185c41c5269807e18e424852678de63d22932c839106e498e3c087f6a4c310cc3c687f6a3bb) (ReplayFast.packedGroup 6 0x16540d985e2926300e42578930a50f40f4943539b8f3e16ba913c583244d4e6616093978d360a42888c503222122f645e88faa72b185c2328216a50f03349435393800202929c8c4c509860eb49c7c149271b009414852b5805e4ad2144c017003e163c0bf84d302920a24050538b80fa01fc07f9160a7130eb40a4531d89be4c729c3c50322e11b1e25880810ab6127a35fc6bf098a1b1a9c2c0f503b6045a9c1c7830f0a134a9c0c1f50156074a9bfc4230fb94df618181b9016d475635091d4a6f71dfc85f5379884e44929bbc73f0b4e1e929bac7790fb94dce028849f0aaa01f29b8c7530f0e44941ad842f20ee0d32200c40121954dbe09a83b88cd319a45c58b890cca2e1a334c6690cfe19cc60a4669983219a460b5095a12a112a9b6c6950d8545062bf9140a6d7162427f84d2a6d313fc890536780620a9c04853658002023a9b1c2a7238318b481b491d923a4702763c16b1d8e3e9a9b0c4390fed3e7e3088f9ea6bf09cc86a5069807641a29aec4d10d814d6e16c90408c0f181c91453598a4a14b496a535782d6023a914c4ff24514d560af85830b514b4e36386c10f064b4a9a9c83f10954d4628081bb01654d3e23682168a631a6434b85310a521cc28f2c46d065d477e42e88e0802b035400a50c1833202927d3c5fd0a113e8e3f385e49f3f1efc2dc425b89d6096a7cdc84f108e225446484990cde198c1194ec7a182023a762d17b0b61387e28085e289d3160c452425b89ca139c2748ec51f3e3d1c70f8f9b0376477a0dfc02f0121001e0038ec704b606fc7d1825b006a06fc0a680a105823e9c04d80c923c94d3627a81a30151459e23f9166a697214c9995349803e02029a3c59503a54d1606492309f4713747d14f8d8eae3e3295bc6a1256d3e8e0b38fa2a5674acc2e853438c521e4c36253418f0e449291dc4df24754cfe05f82b3267d0bb617681c701654cfe174809d016a1314010828ca43f164c90f533d8b26164499a5333808e13c405253318a8e127a7c6c24d069906fe0df8f8ca22b445421a9170a4cf174429a849ea2cf13ec8b3520b85ba02a2498c4fd00a21284498849ea0af014423f84b11211233e01a88cea09f13dc82b4fa985ba410442b88cd23b93e963cc85ff0b613e6631184a49e93150c32d84a49c4340ec0954ce98b7e16ec3a887830e61339606a9316837f096c0038ce519d2136401e91b91c42012c05d809b013a063c259902900fe01f412283971e92140c88e81bf05093d2612d80bb007a136404e8fa9209e3d2437682c11f4d39e628081c3222938867cc825b09b200f473c84af091640a43aa80511c4246e47d1847d000e3b1c6728ce909f6127c250850f0c3a1a7c39889090a9a134c7d28599034617cc0c781cd15ad3e6673c8e2123723e8c7d4825b09b200f42578051241611f40038ec712123e947cc8fa724ce4c760649315859a02727ccc57f09ee0224346932f249e00349984e79a3723e8c259825b09b200f424590290eaa001c7638e211f32011c27893151cf2482c23e8ce519d2149c98e869f26654c767d4825b09b200f498e9266a6770edc3c8531d84b6032498e809ca673068c2f9930ea66f16642cb93348d3b1a74929486990d2236299ac62f0c6a1cc2999d053265e3e92827d04f04b54cc647b84bca65f493c982885d11f54c76159825aa62b03548be521f8d4a134a827c0bf04bd3c4e2958db3895a122a568c2b3014124a601e84d9119f032412fc2b301390056045847b008e066400a921e84b7097c710825b09fa124c23f8db31e2600c4114804b000e3b1c6728ce902c64c547d18195209e3d2414c808f109a12c448488f7093e3e942bf85f3249e4c742d685211cf23e3498d8fa705ae1e6457e8af70aaa154c2558ad11606233c08a89290ed9096e6d980071d8e058c12d532d8c0a16e2990c57d0b51484e13a822ea09f097c71082db8096413a12dcce919ca097c710825b05b63e3401c84b3037e484c98dc03908fa135c8ed848b0c5e4af49909252837f012c06180b300fe06fc0e0916085b74c547c680071d8e097c71085011f4a3e8c2f9857f097e00e490585a911f6214416d52e18242046c1ba514fa356435a12dce7904b63e32469c58909b618142dd85bf0a5a14943d992d5229d096e98d92e101aa001c7638ce519d200e48dc8fa304b6135c905932b1f4a1a6c469532b8b064c5c2f98937a07624da12dcdb326363c4c0188fa7054e0254423885104b54c6e6d9825f1c42001c763850126363e9216dc2db1b654ca62c4905e89e713cc435502185e202c2176c0b305da02d2789cf1320423e32993c02501a2095c1a080e886030c041818374a543088495053258c0a16ea991c39f0251468e17b91a285db10d41765021896649f47d3825f1c42479401b804b0186411212dd03b0b063e9c6d980071d8e05ac7cc847b04be3884025808701aa489c0cb80b301863d2412d902111b1493e2f9924ea6431664269504f8186413a98fc24100554c760038ec71b664c6e0cd93198b0a24ba389c8b30e254c5e0cd93138b0a04aa97dc6110b71014e029805506e94be626b92fa99cf00fc26185990b2e47f42484bc583822f12671d2d509a5097e6d9802f1b664c547d180071d8e05ac047884d11ee221c42388d510a6338c67392e104be3e6423f931284bf001c7638db3262a)))) (q (q (ReplayFast.packedGroup 6 0x29416c86490b921b7c27f8fb6a4d3530493454cf9f2e533ca76d1b91f61533e8d58f53299d539e02891d2a9af535c7d88f531b72435c8d588dd298e3e9c7db84e529cd535e8dc8f969ea73eac3858f52a7e7531c9f98ce49ea73d4c98e94d6a9d713e426954e9806a0acc0648098a9cf415c7d054e590a6235405280a90ba2174c02080470a6a1b4c7d0849f09f63ef2a71c145099202caa70c4e70bde1422a6fc69b25a1531e27394c6a9bb15fc2d654db908a24cc3d2514d89024532672c14f19c953663828006a60f053c98354d78dfa3eea908c4eb2421535623d857f09da21aaa69c629091144c62c7817b226153462bf85aea99f4ad46dc48df8b52139c47b88dea99b1a6c14654cb89ea499a934c6f11f79489626b92689b6700e46d94f1389aa3c4a0a0c1412449532614a828ca98f17dc284545b834613d42f9857f28b553162758fa6a9871c2c7a95211a4220a32279c57f09e5477625491dca983012c06190fca97f0a6404a530f83464c3a371c41f0efe0e8c4a287dc8dbb1b8c26586dca97b190c26b863ea977121c31e84db0a65475617591d4a9731df43d251ad8e7a1df435587a2a337466c8d654b78eb2432aa5ac10b03a91cee3a9834c86f71cec1bd54b384fe0952a58c93d26e952be49e87dca95b235c4915035a06a08d29a9d353012152ae3e185bea9531dfc3af54a787161d5c1238350a94b0e3c1a754a3871e1d341a654a189e246faa4fd133109952763ac81d0a9371f04361549981d24bac04a54978f961b0aa4ac95d005544f60d78177227a026c00f84bf0165524e1378304a9231d243ba545ba8b61742a47c85d120952361cb8374a9170fec23a548982f63a12a43c16b01254e1e17f9386a90b00dc1a3828104a1520e15e93faa90305fc05052e780624b9aa3fc295222d4e262c79388a8fb1f2439850fb8b1e060487d40d781ae03d4095547b80ae00aaa3cc5470cae0dd2a39c03b28e551de398869f09064daaa3ac03b059e0272a39c2cf014151c61c6834aa8df1a8437250ff89f243faa0dc543283551b60669074a8d7011c8ee5469898a0a42a33c39f232145ee8bd85aca8cb133c01540bf856602fa9dcc47f27710676021819d0149461600b9184a8c7008432084a0a8c300dc8e8545f80a21282a2ec61d0cb1516e482885d0149516614580250291515e0a5802505154356025828304fa4354058545590aa514e8d592b4a2031184880545183060b2404c544f89ba05fc8bf544d87160d2aa25c2bd2893060c04c544782da458aa22c59522db13fc8b6544384f6087c1285441a0c2024aa1fc27f019a0cbaa1ec2d10d3650caa1dc6370c621cc2a1cc50101654d76261935ca86f00e424753bb875a0a3a99fc4f127754b0615d918ea3ff1a5426d936b234a134a8dfc04710a6232496080a6817f02fc17491ff013a005c00d91bf016947fe17484bf098a47fc99f543589be0b5404f53a58b06055409551f9806a13648fc517182da17cc2bf84b8a22b012c05d9171222a4e92933c57f11aa214c2f993050346010493353bb9192214c023939f014a14d49dd5433844250c61d68290a85f0a84048542d8c5e18d445a85b8a49316b492488faa7634ec404a542b88fe12b44845429a16a023aa13c7c10d7d50969d880929f3f136c7cf47df81f21f7a1bdc37b0ed94c2602c9308a847136424554218386052aa0fc1ed211a435aa0ec16f02c63b2aa0dc58909f21782a0cc323227d505e01e8490a82b249c2b848df91be1422861d0c3011d473623f91cc88e7015c27e849e87270e4c2395413947e504651d867f1451503e26a8490a81b0c8423a540b89aa502601c8490a80f13c49cf540589d61422a01c16f28030a8c04a53ff8e721db29fece030c5a38ba9fdc4dd031202829f3c21f099a00dc027802aa7a747f401f849087af0f5c1ed83cb17c52ebe5d78b8b15e20ef457a4b8b975e0f041e38bb097134f4c5c5866b17112ee6163936c825f035401793e7025d2ebe5798baf07a62ee29fcc345192d2f1e78a8daa977f4fe45e38bb7077a2efa9fcd3f917720f245d853f987860f545d740fd820203f40154a618d0a2982816d02d0dc14fde17c82fd06e94fd631e82bb0c85440e81d885309ea440a9f9c87911bd4fc67ad81a91c1d4fbe4488876a7db0d1413b8236a7d7041c01553e98dfe1c2c7e753e790f2213404a53e58ed21d9c37253e38eb20d4277fc2a9054e3bfa78acf151e9e0a8c7854f15853a0a6478a53e1852e36629efc435086244329eec77926ea1e949edc8d712814f6629688b4920f24f448353d789d602a29e1c70b1ab12e1e9e18b86a7ab22ac49953d38d0a19bc60c53d18cda1a0c3438ba0a79f134426493cd8ed21d9c36d53cb89a2130c050801b05214f2637e8cc0a52b4a549e3d03912154f1663190411a394f0e34186870cf22e7a9e0d1af01012e1e5c3867b0d0a305a5c3cb8b0cee2e1a9dfc019002e043a9dec6a910d54eee0cb85e2a773015c48453b7a1ee04aa9dac035018e01f29d9c171256a4ec683085a8a75f15fc27388a48b8711b408f85c2a75b153c24f4499808e12622e1c0cd042d16f62de84c30b854eae0b581e7110622049c9d1ab10a64e4c04753a9898a0a4a9d3c07d00fe099482653a580fa01fc13292e0a63b00d498e53a38fb6174a9d0c01901354e7e0238496a73b) (ReplayFast.packedGroup 6 0x16b2301c75f120e180aab3c6a5051955961c48374aac70cec19e910ca89301cc2bd42cf80760b3a89ed4492279519ea3391e2aac3012c058555fa6e20eb40bc84d1028d55761a787172471538e29a81972049512600b8019017a06bc0bb94e2859f0b3ca24555b8ed61d9c2f255598f3e05842d647f3903e1fcaaabd4b7069e1d4c2de5555806e0474a6755538eca15e2aa8d13b1cd5110e2218eeeaa9f44ec74a54678d16519aaa6c68d09de21aaaa5c68d09de2292a3bc7af0f7651daaa4d1bb0e61535e28182ff11ca535c05c5547868a08baaa2c53f245143a601d82b921d145263459148aa87142c8255541911607a2a37c5030ece1da417f946eaa7f1b9c7ba510f804a0344887553d8dda375aa9dc6f32019036606c802aaa7313942738f66aa631f9ca9855378e163da2a9ad3870e1654ce3788f86aa63182c41b443d809646720f5c43d034a07a407181ea82270a0413d837481f71bf4069c70b1b5501260698049022614e407d552f81fe0dd2a96c0b5098e132c280802b052602c4a85c1052a1554ae0cd9522aa530adc88b55278bba20caa92c02504a1548e0a99162aa430c0c8b742f189fa0bc2a8fc34507c1469e28081c3234e052a854c14f2151443e8878130aa37160ca8d5215873e4852979c4dd03120af4979551d801e03c2a8dc1550b51520626e9480aa33111c2fc81e8a79708849e555178c0a13742c481890b75545606c814aa7970eb415b828aa723066c2c285d0a2770af41d6817d27224f2c89d80a0aa2705fc2c78146a56715fc2f992b2aa2318449ec550f875a102aa86c42b08dd542e218813d039d23ce0b685f322e223cc8b147c9a7b216ec3e488b4a7b316fc9ec85bcaa1305a40f455078bfe541622281e8aa07012c01b90e4aa0333947484e5982ae058c0b88e58a63f093c98f52a980324aa2a7fc339067a09629bec4c309a21b0a178c7690ed6015c25241b982e205bc7644109818a0bc40dc80b0816f031417a80b726fa1a5428186e102120cac394846d0fe94aae34d92aaa9fb175c2ee85749df317bc2fd8ef8a9f71da425254f9859643e295dc4db257553de0b5924ea9eb136c35e84d10b714d4625f9350a9e7160c2bf8e9285db140402580c305d904b60cd812ca9e31a6c174828ea9df0cfc19d8148a9db17dc3009014a9cb1a2c43554d7832e1f642e954cf850201eaa61c75721954a4e2cc9292a4730a4491c828c87e309641f886c4a96700940a154a98986134436254998a821cc205bc501037602daa4bc01d00520942a28c501017146f63ab834ca1fb1c5c392864282130bd42818695237a43f43708329065602dc0848439072240baa21c76b02160dd2a19c469064d4fb634d829125824b12863c4db0f96061c863412982ae04a29e8c74f0c8504660668118a1ab030486a517d80664fb200ac4f1002942e60a790b8971705548be428989ba0a221ebc3d717151b1e02886c6a0471614811412f82ae04ba9b9c4b126e54cae0aa932a9e9313e47a44eff85423bfa5c4d3d117112476062891ca70310d49c04fa9857e3ea27d0c4df1f41508e01b9442a27b02f489e54178196514224cc4f109314f8e20f94a8a6e30adca1943f187e24dc29bdc41f26f54df6281937ca60716449814919836624628f1c15b23c54b0634d92c0a75700f4a11539f89b2505a8ddc6a323754d4e1c693e288031d4c200535189961b0a996c0cd08c20cba94bc6f1000d49462148304a12f1a6c36150258afe17426aac6d30ba535362f893a29a871d5c31e4d3385d60caa484c47f1211347e17593ba99e70cdc199925099a3425c36d4ca9806e52ca198c3311a65314630e902486630cc46a191b91a150cc66858cd118a20cdc1988cf3195200bc95a81711096218c078851d244a4cb2679d29719a2314468f82a70546353467984d70d361b0c3e087071aa94a5e94b932d8dfa353294bc69b19a2314468f9351265a4a5a9a8ccd1037e3142996c4d71a154a5e42788950d8218a494b8ca90c72342a94bc335066200c411a50f989b6525a7ddd1ab037d33466998fbb0e163342869c0c9208b13648344fbb9a3e03248368d0a9f6f00f48694d1f9a3e33447db82af19513ede68f8cd11f763eda7dec4af23b53eee68f8cd1056631440188295066a0cc47dd884f112a43e27ddcd1f19a20acc6288031252d3ede15a8d4c9a3f347c1608d4d0e0a34ca68fcc511a66347c67982bf1f75347e14a8d1f109e06fa68fc2951f6e347c017804708f6022419b833526a53ede14a8fb7112a0cd419880511a1600e4257808104ea3ef46548031045d3ef669982bb1f771c146a64fb7866e0cc4088802f02de52627d8c55121dd3eae2c4932c875305e41d441199f5601f408c807e9f57013c026903d22c2020a7d4c69b074e0a3a7d0c2d501393e5e2f98f538afe4eca6dccdb91f553c5e0238fa89d9b00dc8224db99b723eec2548fa11f2e047c91580cd298536e66dc8f969c4f4b840404db99d9a3d4c6dc8fbd1c4e13ac7dd84a723723ec42fe816b26a23e8402890571f6e068c2bf93ab0222539498588471e2e00c4047535189523eea934c04b018242aa7ded26929853eeea6b8ecd299e23747cb8fbb1c4e030402593511f6e5384a764fbba986533c46e84eb0a123e5c465885529ae3b3437886fd1f7a3eec93d86951f42011c820939f0932)) (q (ReplayFast.packedGroup 6 0x24720e0d2d52b6d06d621f89428187042401b804b01860ba4110952c8213530408481b51a1e070416d8c94838304240da94c11a1e02fc62a8d3705e2348427284a921ae46ac46e8fa7237235120dac1b503820b6e01c84b324d107063788109038202fc62341c18212070461e8d28838304241788d17036a193c0848c8b0b8a030c025836d06e61da416d82e9097e02c40e781c123ae0ad41d6813511fa001c0b48b0083831c8438a863f22bd06d608486f119fd042602594c1038204249c58d0c8213070406194c1021206d41768931017e373a176c1c10212244a0dac10903820bb40da891285db4e4408481c10096030c489893108ce4d7c1764467a982030c4988ee50072012c06194c121ae211c8d5903b11ba3394a638e8f094e119a489c0c32982244a9c8c1090382030ca6093911227244c7e3539192623fba810d39119c9119e03f807d050609f48104109821206d42334f37a3723cda9afc35d06b65852233c1090186012c01c82e92a5a089c2598466821353040e08109017e3712084d4c10382124c7e8935f02123b629afd4c121ae46ac46e935f187a3f7a9afc4a9298d07060e0804b26be4e2e23e803921c94d7e67e833b0dd634248ebc2b529e143561d7933488cf0b6c25f82e9091a122caf8920c865b00c4a0041c18382475c084c04b0212030ca6082db05d2132c05890d5035e496400d82932bda4494196872508ce19649af4273807212cc08c41b5818624c401c847d00960424a6082e9016243540da81af00f640f4112802b04e6037c3958658838302fc0e086e70de24e2a9c8d3912b3b21f4482538b9b7a4e2c6ea41c181860704ace86f11e3224c4792559d8de2070478c961b1d4d07060e086e705465674378804b0186001c174891301623efc7f684b32be55676378864f09de070415182950dce012c061800705d202d405884cb0a02065cace9619096657c4775559d9f9e3f3476893bb2b3a39fc7e98ce50b0a58129c5c2e9096657c20e0c6f103812cfea53840e8383030cb0b893100721b9c02594c12c3a37546c38dc909ae193c17480b5016214046e984b3237212349c5807d09163744a2e81c10ac2059c2f9818d167d58760619617126200e402582e9016a02c428081972c3a3fac259938b0382479c745561d8096030cb0b82e90162065c05a85010072587477484b3271607048f38e56ac3b585cb0dc64f05d25866061804b016a12fc05889310072530425991b9091a4e2c0b1945d0382063451e5615807212ccb0a56178de2030c4898dbd1da21b9c7e78fbf05d2030c02580b50a023f340588163032e193ca6091e71cfe0ad4a78960b026a19045805615a5c201f2b09c03302ca0d140744235868a08d2b08c02f0066364281ac16f068a40d404a560f8dfa37a2b06c6f10dce375261ec50105b530ee61e8c3b06e9582e174929aa7a3120c26084cf0d864f443605609806e56bab03c6f10dde3762b02c7db0bf2580e43a88ff0ba558063eb8892abff17f42f78d8aabfb1c1c6f655fba8e2020a73dc1571cf557360b895ccabf3047c30b9064abef11b430a82169dfb1c1c77e55f5a102101aad8c2cb2b61576630887bf106902be26480af02955676165959c8253035409448fdabb2328241ec7cb2add0d0e47e8343107957c602580c301620ad4a7894cd086257c2af9c2cb299a3ea4af8c01b271551f600782348f6f1edca3e54ed8bfa53b2af7c5ff1ffd57b6158828cabd71ad42dc55e9966219ac59955e78cf62b7aaf2c44507c9578e9a38148abc3149428d55df8e0e36e287bc19921ee4e92aeed5dd02d205d477955dd9d9605ac7d655db843220eaaecc2a3000d56ee13f80372b75551e10c9546abaf0d1458955d581ba0522ae9c3ad080957469818730a83f058ca0f55cfa0fa1b72a2cc3ad28b157360b78facab97014425880810eea15ea8d9d1b32471572615a86c2ab8f1e748a054278596509aae2c4d10b81570e112829287c74b0434d8221073e1b0c128879306820f8aae0c79d0b6156fe0cc93a4ab7b0b9c7d455bb80f646dc19755b98f5a1cc2ad5c8532b5556de3e584db0d8956d634d94f8ab67065c9a553a389ee16140d493a2a0434b845e29020838b071448a4ff7885a1b82176d4c11fee348417655a985de56a2ad8c463065d56be19c833d04a156b628081c30165418e3509062ab570b6405455a985e60dd29c4c1812711569e82086d1093156963c983e8aacb0ce4ab255a385d64432ad0c60b2451567e3f3912785d6449aacec4630655566e19d833d052556660ba815d1d212476062891d08c20ba4192559789ea21aaacac2b12245564e010801b00f9564602884a2a8c309fca3051018c26047c0669100ab1f1bf4003558d82de36e2ac5c16f000d56263b386dcab0f0ce419d8404ab0b0abc14855838a8a06dc2f255818c524742abfc16f012955f60288ecca0eb033413f9074aaf71d943b38836aaf306cc0bc83ad22b151e627d8839106a1dcc3f49309093e51e425055778c521acaabad293029555ce17987e90db955c610c8292a14b14b485251998f324662ab7c58f030216fa8cbc29322ae465aa6ec5f329b9555602580c12aaa4b72ab6c13d01bd55ae30b8834a85311940bc8210a097104c82553bf82a250a49df4fa38c163e8aab4c58f02954efe0a89316a77b15149df4907a77a) (q (ReplayFast.packedGroup 6 0xad49cb480d855e1d123d2c6fd19211d1613f96088e83030c116472f89b64a9a1e0c2f50a061a5436f43a1805e430a116cc810782332c273822d1882435c42391ab2076237467294c718d6129cb028853199632041b1836706760cfc62b81d30346052c99984c90b1e32ec9338cc6845b58146408035078e32ec1e08ccb074208b42f6836306ce0cec19f8c5703a6068c023933310aa44a443a872f19ca4c3c63580e50296544c2be85a9198d1cbe19d833f029a053c0a18c6a878f0cf419f847f22b50f065fb84a92c0a13941e08cc71902315c7d388e106760cfc1e345b380964e2a1e3c85d10fa43dc9998c6b032e44d21e0c60504590e8619c83c107422a1465b872f27150e861e085b307420d8c1ac847719020cf419c833f176600d41e3802b17d61cbe02884a919750f1e2d98cd9067a0ce419f8035017600ac62b805100ba32ec1e384a915a50f1e2d9833d067e00d40158051197613ac02084451962077c0ec80a510a6236c2548339298a2c4c0c48cc687830f041d08cd906c60d6423b822d06722a0c2b4881515150e861d083c7078232dc9c593ab0096033a1e0c3c10b6711f465b43c7878e0e84116851d0b66184466346b580a24e2a2d9cc810d6a05340aa85b318d51ad66658c8106c60cf41b38339067e581462b80cf03a6068c99780351332010401545b386c60d9c19d833f29de050c26881d30156566a1e3c60b04590f06030806d21c90e8611686110c16332c6638c810e3a1cbc0b383a10a3a14cc9c5804100964cbc62b43a187420d8c1b3833b067e32dc9c580390966012c24581d30986052a1d0cccb19020d8c1b3833918d6073c0cd8a48845b32041e083c7045a272c1d045878e8252e21d0c36306b211dc3fc846f077610ec6208c8106760ce45498a8707422b0c3be87410b6605341fd85870d4e1e8c49c8933124a22ac49e86b521ae06344268123110e42fc20e81e88e030d541d146b58b660ce4543833b15261fe40c08c6b01aa00bc9df93e3158a208c1bd8ac08b6728e40b58151198e2c7c6354587999a1abc53b43a18f860ffc663816b147108b664083c718820f0419d83390b6632c43d28587198e17f40b58a93150e28e420987451586100c11686b512062304455870107411ad6394871d067a0cec3fc87cd0d6a0a42116cc810b0e331c2fe83c1078e31040b58a390b6632c43d287451586100c53b8339150e0cf455f822d192e00dc12c474586722a1c19d8a93082631046408cc702d628e438e8359101a1d14481480d8efa230445590bf0e03048c0c6458799020f041e38c410b661e94658833b067216742c38a93150e1c043be8741101a4684481480d8e3a0d643a2c7f9101a42b4560470195861f0c3e58cd90e0233322c3c59d19620cec19c860103ba078c0f08cd90f8610242038181052a31ac049802f123e0354423884b0b0e40ec431812901d603a44818745118622fe45f85228f4b32c419d8339151e2a0c54e86010bfa17dc66c8cc719961f0c550877d0e821e94499893d27c62a8c3f386f119a516ce64083c718820f0419d833902d22eec5258a8f15062a744ab83c90c0217f42fb8aa119b2331c66587bf0b6e16cc66686eb26d2334a525c3c7188232041dd83c10676292c2fe85f703ba331c66585890316435c8d3884718ae214c9998bf7a0ae32ea525c33b06722a4c1de8a86878f0f1c658836306b211bc1e08c8106760ce45258cc70bfa2a4c54383bd1539292e1e0836306b20f1c2378cb1190205945dd833d06ce0cec19c833f02fe2fdc5408a93151e25549fc81dd0076292c015804b03952fde1e0836306b20f1c2378cb1190205945dd817f06ce0ce45fb8a8715060774524960503952fde1e293f9077a0ae45374bbb86760ce45188a2f077a28ca1e3c3c1078e062426e917e878f331c1e08cb719020cf419f847d002600f4015817d008231ac06a804b18ae13ac5c543c199020f041e38bbb17652fd616a90d8977702ec62b84eb006a331c0b396030082018465b84d9091614749978ccb177631ac5f2c0d517152eee2ca817d29dd2eceb0280ce963f163ca7743c199020f044e5c5fd198e0f1e8dc8cb6878332c41b1835908de0cec19c8bf507822fb45fb89e3078e0f145938c0117850f0619d833907822f944ec83d307a22c7c6008bba87830ce41de83c1077e2ecc58a89cb1803025c16b9503019d2fd6658836306b211bc64087290e3a0cec19c8bf519b211145f68bf7078e0f141e48b27178630143e885b50d72502c65b4bf586760ce45fa8bed17ee0f1c1e283c9164e2f0cb0b8c0497eb0cec19c8bf517ca0f4c1ea83d1163e3004b0b8bbaac33025c0ca4bf586720ef41e183c1077e2ecc58a8bf52c2f025c3df8194ac0b012cb01d38b196d57ce26d92d30f8a1afaaf8c1511ced579644081e6887f05b421f46238c46196aaf0c7570e61555e0f3902511aa2202a78d0050be6402aa60c1671b7d0bb615882eca6bf15049af545988d249929c8c2c920d94d7e06e95e0a6b30e34aab5315838602e270fc5950386387a934c0dd26053a3e3c985b09b9f18443df84db29ea4d6435e483d89b620f261ec19b19ca1614b014b018d364ac24a1c3451629247626f93149227160c0aa919891fb1e6caf2446785624eea21fc79f0b610bb62c7818128b104263a983528187042413f80c3055e) (ReplayFast.packedGroup 6 0x5d4196534ba51647b29a3d3f11cd13c5600c801f00fd3bfe77f8f14a64b008400d807ea61f0a641508f34a5e310bc148522d902a48b2604c801100e1ff460452cf886a0c12916c811186d36ee6dd80471ab9480626f9134a3ef059c99c50398352489c81c9332a34f17b49d9514fa29e21528d0d4f702d64cbc47d800110a24d5a85ac02f251a42d4967508f82c6423c86b51698176513a8adc7bf22d144d60bb92f0a1cb035499550c38b1214ac9924d198072476c24587551a3141c630e92529ea71a6426580511b66326c287849e9adf13fc36f4d53832a45626a7c59508fe53aa6a3c2d527f534fe43a885321ed34ee02595ac9a3b215446595a69a371a6c68cc6a30c7d341627f959e99a7027400d9238999b183c8fb4ccb85aa331e3e0936c99773ef49068db2996f05f4a394cab80965142312c26b0c4a1972653c19926652ebe049884f109a244447b8b1ba4021aca1ebc0c7002504065d783d702022c3c1df8b1082030f441e28b1a816703fc08080b28d2f36d40ad8d6e8c4f1a5c3134ca38ac64eb264ec105026648b264dd3351f79325e05a8435016532463bf83a2990300dc12a838b022646bc06c4c7d89b61efc9b64c7982be023a631c517020e037a62bc6112955314e1168cfc989b12bcabe4c418dfa049a58fc05709fa128212bc8750255049e09382570e16266465b498589fe2612569c18328690cf619e833f08fe51ea3a2c17b163d1ad634a84db26d5095e684812798ae095c0938ccd0d6a13ac04480a3007208b43a28d3f15a6313495a884710a60f1c9e24ad38676031c26c917f180220340a681831a3a4f1463e8cef08f6215406a8583114a21843459191194e0d1401980f1150714748fc474598ae095c0938ccd0d6a028c01c822d23020f1c62693c5005e21548d58091052a1e9235ac2d905ba314a093c6b504ae08b419c8c410e8a049c63e880d189a2a0c5178b1f02e234fa541c33906762a04394871d02f205ec6778d3f0faa2a341e1879d150611b46a9480d89b205dc8bf412784ae049c4948c4c824f095c620833906761d145408c57101a329c68e804708f613ac1168031024e211c048829515a63202093c08910a6029c05282d9024e21ac345959a98830334116474584ae34743a282b104ae33bc3a28345055e329a3a2c25718ae13ac116906d0e8a31346538c9b15a700c4023833b06721184202814d011e211c4298c91014d095e01c8ad304ae26643858c9694c719ac3428a6295a7315c01c899915a61c2c3548c4095a72b4c0188091108e214c38583c7197631e48204c5798c616cc3858c5684af49f412b80672715095e19e83390c72095a64dc34519dd318e061899918c5324619e833b05b2314c14582dd05623332640c299054632c44cc8cee98f30b64639c69b2b3531be16c956298d717bc7a94c69867a0cec95b4c53867a0cec8868d4e97d7012c8154ad3852a2a3a525c03f05a2292a551c2bf151f0cf419d9396951711044da4a49813a241e26291908f4b0d941b1833d06760a2c14886a106091d065418a8f07922a82354c33d06764e62116c70b04590d9e25d85ae845b08b43a087a515460d9c37e8c6286cf13ac3548907033205441b38a49052a1d14545805115a64e2c64d4ad3852a0cf419d8031011e211cad5828a951734741538c9c949313ac354890706ce0a540239301000600c45c58745193646e465149cb91ba4e4c46d436786c60d9c483812303961aa40a8819909d6024c42391ab10a640ec88188dd014a4ccc87b8009025615f44e585090bda292467b91c71a09292635a91b91a31272e354890702a2024c2758199108e214c05280412666440c25386fd1a3a24246a3490798d62b4c02386a909d6272c4238853120e02924e5cc690126053454549078d522b4c635804708f6065c0d18a4917d6241c63491ab2372237463c84a92989241e275808906760cfc545814d0126211c426885311ee0294982819718a6052c48389ca98d72b4c02386a909d60cf419d829518d631f45458745029a329c145803105b241c40474c6b852a0a9c3a28bb30dd632aa483c57d0bfa241a569c6a915a6211c6348a8b029a023c049802d00620a541e38745193931a663e936718d21d14161829518de05a40494c5386760cfcab44ad390a613ac19d833f15a60294982819718e601449c58a4897d70cec19f8c7d226a351a569c0410dfa4e2c68446a98d522fac5698c6b006a0f1c6298041008e4e2c67b4c7398e644d468d4c5389d6214c052819718a60cec19f814b0986233a638d139029531ae5698beb0d521ca438e80c918a62a2c0a6817d0faa24a46358d090bfa23c444083391492337c0f3879f087e03945464c6b8dfa34fa11ac0330469314e0648c7117ef41b400982c9031d1aa656986a917d71bf462646a986c60d9c09181cb033213ac0448beb029e03545fb85fd0b062e2c9d2800d10f240ec25e88f10d51300601a83c697ef053c0cc81230192289c0c782c920da340a354c6a90b592fae69f84eb01aa2e2c0238035078e3472569cad3177713744674ad3989a2b4c5d9c33d0676568a569c6eb18a52a8e4cc822c95170d8c1b3833b067e050c9a394ee950f4d2c4234a4b867a0ce431c825894930cec19f81970332068c63891351a09272e19d833f18f244d469d47a5845a1e944ccc33d0676))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1433586771739337623e933d19c533662758d3f29892fa60db81bd02252c9634a84ff256123d626b8db2915314d4323c4f502d63e7231fc04720e1069e7b09327034e36bc7b080390c8e12cc16d8e1b1eee4ad442388a91f0a183482b8f6d0c7e23d4246463f8c7e39d432388a91f0a06cc7b084b30072336466e8b2517d2187c815878924a52fa67b08b25090e18fc73a88a91f0a3ddc23e90531f152c964548f8520ae3db4323860d034e36bc7b082db1c363ddc95a8847096600e424588f589522fa2454c1a71b5e3d847bb84b300724cfc635463f9eee191c7b082db1c3612cc2c181a71b5e00bc0438b25256a42d4423863f10a63db4820847b008e0b647cb41a78c8e075c7b09181018e0f5c4068f7f029a060c73a8db90b06436c7c292df1c3643fc9d5851d115216bc3cf811f20ae3e249da8f6d24fa010423d81a71e1d22a67b090ff27561474323880d1cea03541eb81831b72053426c8039018e027447a8863057222a478750ff8c8e436c7c292df1c363d844068e7523023dfc26c8039018e02740eb84af1eda11ec02381a724c5436e7b084b30c8e46047bf8f770bde3d844068e7501aa160c1eb814d018e336466e93ab0a3a16a4478903b244e242c0cb8e1b009602c417d82f7207a4ed27cbd03b0b0603548f1886b10760e7c34595709d8305c41d04b2589ca13ac2738f6d1c364ee47c24a9ba44e5674812463f8c8e3d8466c8cdd032e06a47c2860d1212471c87f80170c7d191e7b093271ec22c947c484d71ec200e47608a9b1b5e058c7bb90d70bfa2144259848b0a3a3e5c86d8f850952191a7cbca9b1b5e3e5c7604a9b953646b27c5c6f11f15498e15c8f0e95372a6c8dc8f6095373ddc9338f61002605347608f7f1536129c25493ab1eda147449892631c352a6e76092671ec2004c836948b0bfa004c0a691f9096614745538a9b21b6158442e922b272628947b6804b03b24ccc70d5267a35a3d849339327a3723dfa933cf6109663ddc7609267017636bc7b080390bfa4c9c99fc51d0916135c37e8f88a64f31ac9d98f850b0633b473a52679eee3b047b0847d19b2337470d80cf09d613648dc91f909663dfc28e85270a5e059c8d692631eda011c9978f8515fe2f9473a5263a0ae13ec7c2924f299623c28d6cf8b0de23dda850d33f09a2528283cc38b04864282833c5f3276540ae26584c509a217ac2f3854d0915336e012814a99af020c03f804f25c12fa626184bf267e191e82b8f6c86070c0c815444f8a2614440a441a79d82004c836814d03060a546dc81a70f3e0b047c441a789b200d42c18cdb19ae069c54185ae834f0d1406a8033011623e447888f5112a22ec81d883b10c60f9c1f49227043647cc20e837d089e069c3234b258dfa3dda58cc7550a661cac83948c590220f0c22488c523591eae3be87a30f4f4f5485f470f8f4e1c3c3d54b0f8dae419a0fdc42b03f6074a228c43724c5113620e907887bf11441aa844c87b7201c61843cb87960f141ee83db16490f2e1e58b0f07be2fa21e5c3cd07962c625f1c3dd079a2f8a903c20d08dd465e1db9196a39f13242658790a22b0efc1ec83d117d143c602884af007248ac03f855118a25642838d4c723be4c127dcc4d91f6702ec8bf4c9b89ae326a7d6c039095e014404045878792161a0cfc47d27a101260cf80489df317f477c428980460a22111c63104452036063880c9923107c6484ccb89be332a7c9c59726bd24c62d989309e9f0884ac24d1f8d42347a07fc0ff270132261168c889a5b049c6964ecb82b643c273ec4ff240d389600c932699d313446744497892e001a6dbc78909a533be06a815b2529125e7c9849700723c4c7d68e7d1d96125c7c984af00a2415c67584e719de36dca0e8f4f093e14d47ce8e2501863eca7ced26728b6211c9b24f4f897e13f46d98e250a3a4682677c49720ae33ac2bf84e71f2612bc01c8e7d1d964eac28e8167249e23c44298cef09f613f47dc8e2503463e44678c6cd015133be7658cf119de44549338e249cfb125c7c98051023e4e4c0668fb28c7f130c2c9848b20e2123224bcf9323723eb424b8db7096640a426c91f90a4e14bc28e8f9d08fa33c467784a90e163d3c06180c91c4a004c82280470c7e1874554864f1f72473c89a82731cfa0bcc81c86dd0fde33aa8e7c14d1f5a33c46778ecb031e4cbc57f8ceaa37f14fca3b44979f3a473c24b8ecb09ca3e4c8dc8fad0bfa12a41d050d18b2a070c8b644979f3a51447d684a91f260b6c71292b5008e139442391ab10a6232446e8d1d014a125c28494e11f72065c29a85ed19d613fc86891bea8a346e47c951cfa8a23b2c7c991cf02ae39f28e7c14d239e5732a28c1d7283942c682b8cea9f6b011c3f384ff0dc21b6c16c864921613ece3858f4e9f2313d4044885310d600349824f4d88f65532676c2ff038632aa675cf912b1e3ecc26b8039252e3ed40038ced19d612cc246848b0c5e494c38587071e9a36e43d682b526d950d6236956aa26f3ef4a1b84bf226d34fe46e8d3f11b5502e01a92eca7f3066456b462785821b12111c2230caa189a9f8c72b0c7d4f1614d8232a75b111c6dc4367a3b600e4314848b0d6614741b353a58a4e122a9ccc39f25814e5e11091b2a41713dc9054d1f8562347a9c9c039096601f290cc0192431463e15b918ea6d3) (ReplayFast.packedGroup 6 0x2cae5958b350b422cb2125c38d04962c863a6834e963b11f431e424b995251c4125831b0642451a574cb1d0d0a19ac5744b1d95d619bc5a24adf8856367a530ca610ce21a245744a6195be19cc5984897963a19c459043298ece10b4ab2424b9b7651c46198329049609345308ce284f30e1413c88970ed93c3e23f865c9b77338c6198a631b5f10a43b4826f2ac9367e75881ca96672ccc57586751689338e12590cb0eae2b1a619c27f28e1092ea388ca904960c5c18e82390515306627d86e109a24abc34f4b9f8cc619e433b8c18849718a4a5b8c3300ea433c12585d98c5219dc6d7424b973e0e341a787190c5217646718c33096219741b480c3072619642b59099105e1f9c0e9806528e20b1c125823d058a0a54253811100563c3c6dd86291b3d3c3e06183070b3a3c3c7ee86fd1f993c3e7878ed71e8a38ba787cf0f0dfa3b42787cf450dfa3c3a7a2c1a30cee29526ddcdc11b0636f46ae8dbb20e11766a388f45003617627a2d58128e130ce3148b86982f05bc0ac909e973b2b7c33f8b328cd32e743344ba1869e1c6c06f4b9fa8e2081c3148ce308ae1da4ab2826f0652092c1389258973b2e7433386810cfa2e825cecb9d0ce219d45cf4b9d973a1a246194c15982a19b43418c32982b305c3358c149d63578c0a14daf935a19ec50b4ca9995251c2671cce3204e36bc6194e678b4e16944ff4055844a0154a964e258b4e16945574ca9871a109c654846f04420abc2ec4baf85521e7c5d74ca983fe081c105839f296e10ec1a09359213212d4654829505760abc7128e6702de0f84a4f80929c4b399c7128ddd02e639d67068a390b4228da712ce251ba21c146d34e6780ce536424b4e258f3e38365208ab50b462b0a6cfc02f037e212c4318e2502e205bc7c74d559aaa3d7c3758f569aab1c143768fd099e301540584ca9884e0e341a787170e2a4de43ab8221067232a40138c80995307dc0ff838d069e109c38a95650e2e4de49f381448f0b2bf458285a115f117661c6834f0eae32a2131c26704c5160613280ab259d096e5c49089170d019e00380670bb2367c2c0825b1d61019e03385811d621e147a28cb1823e12cc0414067800e32c40334cb580a2047c8e94cb19e8a12cc93e8e7480cf3d1425980670b023ac43c28f45007242aa49bc5852169019e7a28067009a014400b8ceb23723d2c2bf89370a96143c38d872b286e52f42454937a3723d2c03380630bb2367c49b851d1962469c2bc4cb1809e1a4a49bc06700c6013c34985768bb316047588785196a32c48c08f4b1e8a004c406814d1cce03546788e0d023e12cc8fc9393010614742978527009e355434f85d919d624dc00345d9a05241b4122869309b211f430684ff0af20a1426985d920d524de2c1890b0bde24da6aad2971ea133c62c08eb105b63d12659c11f00a212c49da45818b02498c7a548ef8332440caf24581800e3d140eb878511de004c2ce818f029a160470689311cf23d1c675953909523e9c46e9129195f2a0c92748ef8b0238342fe8785196a32c46cf816b0de23d44498803901663d1c25384e5074116066788f47095233c47a3804702ce3d1427585fd0f0a32cc65794c5074241c446e88db1b3e44a442988c920824ccc0ce94070932108413084b3154e4eac28e85a90b0214ec2b088ef144a04544244cf19e8a12b47a287852456044485881671e8a17f42bf81a3211e079c6cf8883275644a48f54c9b834615fc27585fd10aa23fc6aa80a895ff13ac044888311024ebc4298cf08f0b3d14003878511b6232442988dd10ea44a464d8e0d08fa498c7a58cb5196213ac99f8d9f018e13648fc8eb10a3a149c29790f702ce399c9278ceb20ae2bfc7a38f5123bb011c8ee533fa4c63d2c99f8785800e1e1426b8e748f0b12cc3c28eb1018e367c003803924c63d2c245851d18d633ac3c28eb1018e367c003825ba0ae096a3c2c7851936075c0674785800e1e1473a536582ce4cba3c2cc9b1c1a498c7a58007298a129c81493ab09b232d4658862f0de212a43838f511e8e36e427d8051254e328c929849f0f161e149afc54d105d326e9318f4b01823ac400385fd19363d1c272935f095214229afd2631e9602ec99f8d9e993712bc239854119354cfea2988dc9937001c65a8cb10de21bf43838f51092e36e464d87e111c94c9e3cc91408a63137429895eb273d4b5e0bf92ec84b73d1c12d8e74a4cf1efc6dc425b8926075c12d8f450952498c7a58171074217bc2fd86f105b633ac6dc8f511c1a1a547da5263a3723d127cec4f51f3940fe81f9304a38f4b5c98251ad8d360aec96082210d821b0c31b863123661e1c8a687310b2e134a87fc01b242d436e01a80bb0139325e0d1920a8167140c025911d00fa01fc64b80b32919417699994070b921422815d0870db93e5eaed82929f170bac8c6426384c600aa524c2b914911fc63c487f09f1351f40784f85868a00127bfc26506093dde8fe93d30e623db63ac82589e1f3c3c0618f571ec346e47b74f0f9c7246e47144ec58a06417273ac6fd092d386e2fe8ec51f4d2db608f946d050609f45b681bd036e510caa9916096db51b408f80cd2ab608548db845700fa4ef48b042378de23d7a118c69b051d001611b800504612c6e39587250b352436894890d16352d765ae86d316d936be3378b9e99c7)) (q (ReplayFast.packedGroup 6 0x290c1fa83f716a62cbc2b58f071e161e14356806e96a701c400b807921d52cde37e8f7a965f15ac8678f5d1eb218b40374ae19ef60a9c8758f0680df3074037426d966e0894136828a8f0b1e145708b2f17a92b862d385a517992ae65a98ab90b4a16845704b53972e2e6c2d18aec9687202c3ff8bdc967b4c3c6ee829b1b292cde112946505212ae655c8ae4965f168c5e84b2194fa29b453d873529712ade627816b19252a4e266802a8e2b005c1fa8a930ac20fe41fb8d9f07d64e3438a4ab5885607ec06184768e2b2a4c2aa8a93156a2adc2608714956f005c1fc8a930ac20fdc55a85c1099a1c563b287210e2a0dc43b4838d0ad60d44ac88a5518292ad600b83f51526082c2b083f907ee367c1f5838d0c222adc55a8476956f005c1c68a9307f20fdc2b0856b1b3e0fd41f5833908a655948d79161156e01a473d4ab7a64a0a4255ac429051d2abeab287690cd12a4e00b83f707f216f49a983f707f20fac53485bf152313148c74a6989a2463a52bc27b043d295601b806323d1294e01a90d88ebf4f6c3af4a4598c6037c28985708f4f00dc8c2807e8cff1d943b58a5118f6352c3d3867e9487005c1fc83f50d7d289e6ad8e74931b19fc3d3941102b6055c6f047a78f4e26340928a39101629024c6ca9910162a4a3d3ca531016295a33fca3f152e049452a4603927224cc49288ab0c064dec5678a690e762ada301ca9714b61cec5484491948228c4521841f0f5510960b38d82879f130426786c486ab135c248424b82e24ad497580f280df2d0c59b85a11679005e654801700de0994597947080df42641c68b2100de0e34125801706d211bc1038ca9152e0e34125801706d211bc1038ca90d0a296a0ffc7790b961094301406f83fe0e34125801706d211bc03784710ff207dc103867f0b4e1cfc1e7877d047a24e4499892511560e941aa824b071a005c1b4846f03ee081c52a43a5883a0e921aac73b27fe0d5485f8125148919fe1c6824b002e0da4237820714ce092c1c6801706d211bc103834f0eae2b2433f8acc83ff0e34125801706d211bc10394b7156a0e34125801706d211bc10594b7040e2abc037838d0496005c1b484710ff211bc0fb8ca9296e16940ff8b6717fa107409283cf0efa42fc459893b069e1ccc11e41ff80de16941c6824b002e0da423887f908de07dc65494b70e6a07fc1c2867f0f4e08f4483c939124a1db23d3d4b7071a307c5fd423d879e52e20ffcb531702107409283cf0efa1e9ca5c406f871a2c84a61838d0496005c1b4846f03fe081ca094017871a2c8400b8b9f174208f4513824b120e0e34142806f00c601e41238239130e263433e8993005526364c6802a930f261c0154907973e08f451380172986241c5ce80752825307e3ab834e983328dc39c8a3e96831ce439f8b48966724f49f14a2783fe062a11ec23d09ba432c3ab9471006e42aa39dc38527fd08f611e875308020e3439d92ef0fa620a48a98017144e01cc5cf8ba1002e409c1b6906b065252dc19c8ae90cba306432d4a27871a1cec200803b01323e3451f8677147508f600b902708560ca4125823d08ea07fc10394b7146e11d40ff820704160e34a38834f00761d3404d8a59147229042d08a2710161ffc5a54a27944e4052597c23904860a2a573cae70d0e2cba530ca611665241e48386812571241e5a0868915cd08f65cf8339204e0db422d818f174232a4a388907071a0d3c3ab874d0e3251c401d8c1f0142026c11e807500ba3d4423f8c14973f409c215824b195252dc5cf84c509a2051c0a581ff0802432c00c84750eae51c497d81952157307c874509f804a0a4a712ca7114f619f453c4e0d95922b3433e8aac985717cc2f78eb6983f090c039809c982b19743344a279472289c2e58a42973b2e745974b9fa0d632a48799470802f409c215906b1952053400b814728e213448794927973e305200bc9270496082c23a882b029a41ac65494b7071a2e8460f8e0d099e131461580a1002e006c7a84e0d995241ac1478c2ba8e20e347c6824b124e082c23a882d048615ac5c34c1f829a466c6cf90f525063e3426d86c2983b30742d185a5183d307660e85a71855305e7068c171da6054c7404e0d9f1e39dc0aa8ec2982f05b40b08e54924f092c7069027085641ac1948ca9071a0d3c3a69471006e1c6ca5b8c1700ea017403985711c4a249c8b780cf071a0d3c3ab90e928e138960a6935928e2456452c8ba10d2e028411e802b098e13342f34c17a8e200dc0a69359182e456452c809b0d2d305ea38838d006e05341a7874d0e3652dc60b809b01321304261823d028e2e847a8806500a2505260bc14d1c4a305a706c14d204e10ac8358ca9040e3834712c143028e009489c4e0d829a4d64a388697149300ec5244d5b829a38947064b9182e6001a55ec1731ab52ae65c885a71735296625f84c30bcd294655c8abd14b2171c5284abd8b92172c55e5027871a409a835c38d0852409eab28715069d3d46015803728e13d2e0fb842b039d3d1e214826d2ac92e861c68ba09e8b07dc56f4e7b85ca0894a3282929b7720245964c17829a4d6434b421f843e095234bcc170d2e05c473d4697982e1a5a6cfc4c52b8922e645c800699c717343ef4ab9958a2ae42e68a529867564424f84fb0c812cc63b28767105d2cb65a488011699) (q (ReplayFast.packedGroup 6 0xfac1fc844f0d0a300a227c125104a1fe422788ab127a1694031801707f220943428c368b4b005c1fc83bb083e1dfc1d2937b27c61f7409185c51e962d746d786cf16d5113e2278125002e1fe403183f912421cec2b586871835113e09280170ac2018c1fc844f0d0a30920fbc77f115624f41d2937b27c607dc5b4444f824a1584031801707d6113c248c68517f9113e0928069104a1fe42b08063002e0eec3be844f184e1abc3878933115624f41d2937b27c607dc5b3444f802e1fe41dd83850e6a241ca5c4125885620943fc856100c6005c1f583f9077604945ca8b9917022e5c20f873527ba1b3c3698b931b5e2dea215d4a70059049600b806307d60fe41dd8124843f4dec9f181f7824617147a54125904a1fe42b5860b043e07dc09181251e962d543418b50843f2dfc3418b8283ef07dc5d38683171d07de9bd877f116624ec9bb8ba50d062e32034c825002e1fe4105856100c600b41fa83f707d60fe41dd94a70ad61844034809900de048c0fb8b7316ee2dc410f8b7883ef07dc11cc685179d087e0fd93d526f507de0378123043e07ec0fb86851779087e5ed8689179507ee39f8a7683ef24cc455868526f62f7204ccb030d0a2b6203ccda7283e3ae2034c38d0c1615ac00b83f5005a529c840824f0eae0fdc1f592ef1f6e0264050916b00ba130426181fb263e051c06f872b0c79018e016801707ea0fdc1f5838d2102093c0318a910141018e1c68063002e00b484094a70ade159c2b6855b00d2017410f823907ee0fe42de83f507d60eec48b87f900f2113c21581f70d0e2ae2227caf915fa2c1457d8af3160e1de481985c714f910ae2158ae515de2b745768ae3083e1df4357870f0b8e1d7a215c3111eb249f43438f7b0d5e2cd203cc06f00f203ba11cc42d104611da10fc463122d03be38094c11b0501e61278765067211f42458ce7263e245c26280dd10461e448fe406f9cb201e46ba814f1b1101a612794a70eca0fd41f5807f1e8e451a031c21f002d00b6037856700de4d4c00b83f5005a114c077827f0aca2aba016c02d002e0fdc1fa806f26a601a452887590e2a290c1f583f907760e3419c80ef0652047c2a885610aca1e9c031851301be14cc09191db097e130c2f081470856074c5e284770ff208e451d8a2b148228fc39b86b1092108e655b8e0d1c4a1ac42d28abe80c7018c11c803714aa52544a485a512c903be01b8a56805b005c1fb83f500de4d4c0348a510e2a290c1f5838d067200b4077844f152a29d453f444f80de00dc9a940ef80d219a2016c01707ee0fd4037935300d2294438a8da70e2a3124037875926a6147400b83f507ee0fac1c6811106820ce48a3918f085236bc7a391a327ee132c35186a52aca35846ef873104ca113c28790eb1aea129401680d51b9603bc8aa885310bd294601d80988cd301bc2b2801707ea3892034c06f26a6005c039806921d517a60aa93f8884b059c84d41f795922caa038c4c3097e10ac21685ea80df01c438a801707ea0fdc33490cf156236fc334801707ee0fd41fc8a7300de19a400b83f707ea2ac48678ac700e20fe43578425148101e60b3909080df19a400b83f707f2082c513801708c219a4038806f0e2a290c1fa83f707d601e45288da7167a17a46df4079802e07dc334807100de1c541fa83f707d601e46df848f091200642618a6d1456291c0a481251ae901e60098099013e0064261814900f1294604c8a51013d2b2656485a70b46304a564cc110b4a303a563c66900e2290c00b83f507ee433c6e18ab1806a0262145c7691b5e5594135828a8cd30e34034807300de005c1fa83eb21d60d443a68ab11b5e19a2558c28b231a19043344aada95a52e253ec41f0ebd29de11e93770ef22f02380c17102c63b4a038c06f00e229dc380424b805e092a53bc073170d1c0600b83f70e0201c40378171146a28ec33e8a3e94e729f451585a714e5263621584292ac11c06380820b00e201bc38a801707ea0fdc7128a771476263415082a702c63ae4a308ea894ef005c1fc83eb07ea01bc0388e250e2a290c5568acd0d6229da556c01707ea01bc03887011c4a082c33e801707ee0fe45568a350d622632380c07100de005c1fa8e25002e0fdc1fc8a270e0129fe8c7914714fe43aa54accc915c2463c8a38a7f8d4210a413291a3060929de7eb848f0912294600d94688e0301c403787151486005c1fb83eb07f20eec38090cf1fad1c065288701147529463588e0c8e032afc5638ab1152a2b2440587350efa08f449c8933124a22ac38093fe931b1c5452181631de522fe3be83a527aa08f210fc465122d01e65368a2b148e049474040718e9a01bc00b838d06a200dc038807321d501c61c6874d06a21d9400b83f506721e9c48b8455022501be2b7801707ee0fe42b58075144e005c03784630e2a290c8678fd70df63f6a037c075002e0eec1fc83eb07ea15ac2ac83f7144e087c19488bf00de1c54521807101322cf403c92a914ea559421584550bca29440a1898d1d3529d66a082a1189122fe53a8a7d14da29dc5a18b2114fe24cc2e38b32843f005c1fc83f70ad6289c03785590e2a290c1fa83eb07760e341b4811f00e211dc04c87f9043e2cf453c8a7514fa29cc590850b0e7a22fc49c421f80e2005c1fa8079043d1e165d68daf17b101be00b83f90e2a) (ReplayFast.packedGroup 6 0x13042668c5704ba0524037823d1312264c4ca898312fe2d0439d85a11559019602e8017013200b41278241048e028403480630eae0fd41fb83eb07f204441a0802b00ca1da4390872301be01c428e8565297655bc03c824b191a058c53040798ed2312461f816714c101c6390876b0ae212cc9f6863c80cb0e3400b83bb07f20fac1fb802d00c601a409284550142026402e8241049e00ac12387f90eae0ce40fb856500ea156403c8a27043e01c4091822b0eba1a145338a5d14be296c39a850b06661df4a5c806529b508ae09187f9043e289c5668a9715662aec199877d0e7e1d8c28594db26ee019630d80650c05087e513827880f3005c1fb83f900d20e3404c802d0482093c02e802b03ee12c42ac8075024a1154ab283f500c6118c050824706724474a2e80791c3e087a03cc5650b7a01d421d8111144e08ac03c4279946e28a45208c19147e28c4a5c94ad0e7508ae1158a6314c908ae342831114f501e67b78f791d7217dc03c421f80e228a451f8673147907de00b812507d60fdc1fa802d00c601a4050809900ba093c12082470eae0ce40fb861f052107de52280dd00fe118c06787310b32051c055914682873aec6158eb880cb037439885990fc6074c0a3405d871a005c04c802d049e091c050812508aa01a403183f707d60fe419c801f00ca017402591af1d621da40388a60814300b41c69081002e0fd41fb8035014213141f5918e824b07dc00b809907ea0fac13c838d0456005c1fb83f5013229440a1802d049e10ac03483eb07f20ce40388eb11e2a15942de8a27024a37843838dd0824b058c77a87071dcd01c603785bd0aca01fc66b804f00e204920a1c38d002e0264016824f085601a41fa83f707d60fe419c821f0aa215940fb822b00fe3c547a2804f02860ca42f2828b08a619fc66b428b88ee09e6214914683ef0e3400b81f701310976240847d098216fc299423d93164c7a0fbc3eb07ea07da10fc38d002e02641fa83eb03ee087a11cc24f04821d5c19c931f28ca2a4c0fd421f802e10ac03183f7089e005c04c8229085601a403183f507ee0fe410f422b8186263423b421f945a28a45208c19147e28e4515830904ba202c13c420b9a360a3a0fdc791229902661c69081005901a601694a700d101c60ab816318cd01a60fd838d002e0fac016908114d20e3400b83f707ea082c0348555005a42041278071013201bc1f5856b02923c540fbc1f7228d07ee00b83eb07ee0e3401690810ac20fe46cf918e824b30ec0a78c3e80e32ac406493fb014211dc03886188133018c00b83f7089e005c1fb809915b604942b58b08824b005c1fb80630d122c2a04cc09900d21584031801707ee0fac1fc838d0416049423b842d061a069c6dd8b2d0ffa2d2a092c56b07760c1c0928b4915da1a2459a41258d5e049459c8991131e2c8c5758b410efa106c83d825d116222cc44f889912760b8c15582ad0f521b54366822b0b3e21ac923412590121a1456e907b27aa1c0204cc063002e0fd41fb8125013107de214831b08ed04962b08063002e0fd411c838d002e0eec1f583f500c6158403481f7024a1cfc0fd821f047a20243428b71117e2d3a11ec73f00c6005c1fa83eb07762ef43be8b5b074a22cc49d823d0df61ea210fc20b0bae2ad20fdc73f00c6005c1fa83eb077607ec5de8bdd0ffa107c9ee86d30d9e1e120fdc80903f624cc455893d0d0a2de45b88779043e0e945a741f780c6005c1fa83f916ee1a145ed41258b4e08e2034c42b00d204940fb85a7104a005c3fc856100c60fd41f583bb04721abc0ad828b09222e02145c3850e6a309c145937b184222b46d78941219a2f7a1c2c7ab083e309c3428b98847308e45b9428b883e1b3c9bd894526e907de412801708aa1fe42b083eb07f20eec1c68339070a2ffc61481f7172e40bc61186cf0dc507de00b83bb07f215843fc8125070a0fac5ff8825185207dc4908063051630921c2c01700c60fac1fc8385180610ac3428b84870b20941c28063002e0fe461b802d294e1a145d44385824a209400b84550ff20eec1c289210dc6018c00b83f90da61b3c1d1873b17c236bc61a43a3802e0fe41c683a3174601cc56543a3867236bc8178b7c870b22ac49e85a485170e142b5876d0e721cd43448c10824b0ce41c6801707ee0fd40318455024a2c0c342866915b104961d18339071a005c1dd83f907d60fdc03185610ff21154412828b0e022d245a6812512421ac45768669a05e15ac33441258efe107c455893d024a1f7458686cf1b5e2d1a380c77d0d5e1e8c5a0873516710e8e19c838d002e0eec1f583f700c6115414589391266249445583a304ea1ac43be8685024a113c58546b1802e1fe42b0806307ee0fe45a4873b16750e8e499893d06720e3400b83f907d60fdc03187f908aa209414583a315da2d34817841f0efe1f743678b46874724cc4558339071a005c1dd83eb07ee018c22a882505160e8c499893d06720e3400b83eb07ee018c3fc8455104a0a2c817856b0cd22d145a5841f0d9e4dd2334c6832bd10a2e591868515ba40bc2b5889680d3005c22a83f507d60a2c034842b00c6005c1fb8ae8889f36bc57443a399222bba092c41b074501a6227812500d2005c231820b0bda00b41fb843b071a04448408611062201e497786af1ef5113e092801700c6)))) (q (q (ReplayFast.packedGroup 6 0x2b6e4d48685142d097e12f8ad988fa3f4a12fc70b034e032412f4acb959226d41e289c495930efc1de89b0951b133c546425f8e16097a563cab508fa3b6a560d4a111b52afe007822e95773fc455bc70b034d2ad623e8ab5156e069a55ac0cd15692ae6a508d1d1fcd1ea626784c105961ea212fc1a70982007412f4ab78e163f4a55ac483003a008c23f9259215e2584331866b12be52444b14ab38de64042557c74f0c79018e26b8062955b4584a194a999ae6056c6e84a97898a346254ad1ab11bd2a4e2c7872e95231a6c1d682bf19b60a42546c029052129fe1d682bf271d29f61db92c094f713b402381a3014a29de986916294eb18c431b863927ea425a19fc1132781037619f80dd287529ce1ae834f284529b63788dde94d31c2c4c8c707034d06e60dc81651321299e49d90890db529962f784e71d8129763b48a5c94c7164ca1d4a5f951e22d2528ca5117ae20045e945718eca15c252ec7651711296e6dc829d034d295e3778d0e94ab20045604a51900a204c5ee4a458e9e4fb218ec7ff09ae1232041c321063a020a521c3690fd2196a51ec05104e2197251dd09f029109f60648453050609f48d79614899312cc01c88bf09ae4c6c297852723b6132499a83b719b6465a51cd03f21ad114e01c84b319ad0e5e1cb84528f9f1e043a3881b0f9d28de214831b040f081c8a14a3182de360a516c221056e52120dcc1b9132205cc6c44a298f0e1f52513c7490c79264e1ad835d06b20d841af9286871b0a0401b8083264a0e3412849919322058c0b38db4932306e46c040d9809a03621fbc3f703a1249641483948b0f24942c3498f8d723fd24c1c1350862107a4bfc391063a11ba224c4150891251625990ee894b4c24252405380a602e24a0c0e701c625b249cc0252219249649c892506f524f649f950c92771b6c13786e09243135c91f4907a1fa4d82473c4b31ab9237e018940291b3487c8bb48bf89ae122a366c6250cba120c01546cb8afe13ac04485fd19364ebc36686cb0152523c2e948b38bfe5702292c7bf09b60b1c6e786c326fa18dc96a85251f3d1f263b595528eff1a5426d8503279a453445a8ec488a7099422941c185a2070230ac6152955055e3bf81570f9246e473f48b189621954a2f477f915a058c0ab85650f9205bc0a691010efe577a456c70b02ae1f248dc8e688f9305340ab817102c6159404686971d221c2c37e87071cda3a7474f80cd08c2509c16587c1167e56c23dbd3d90f9214943db449d8ed61da424e48ab8e1639a244cc6fd1ce1225e37e8e8490bf0d7c1ad81d290171f0415f936c8fff4cf459245e5857208842f290e88fe3109c214910c8f531ea436147dd8f5a1ee48a647ab901227a23d4c7b50f8e45323d3c22505ee53323d2c2c10d36140c17f94cd051e008401480b902821ac23c2c17d05923eda3bfc0cd023e57da3afc4eb014a477ca6245598afe15623aec4b30e7718345b647398bde15fc46f47378a3a534a391c5d305b21f643704715a63a125a387c29b00cd1c068d986c28dab0ecc1738c708d631a6c26f84d28cff0eac202425784ae2152339c3b7232119c623d80471d9519a637c8efa8caf0a341478227075e494a1e7c2a1079e1c2c775461b8d4a0ebc8c743cf85320f3c30d86390e163a9a30fd10311e10f3e14a86bf052a0a6414e94df0c3e3aa41e78a8f0d361e4c3da87c70f823abc33493bb0cae1592334c61f05320a5414e94df079e3aa43e08eaf151e1ed463f87c70f261a6c01781710cae15941d68291004a089caba819705b2023c423884d10a623dc8a08eab038637d405484eb1d4d195e0b8802f18fe160c63c9249108e21342f8903b11ee3aac8f185af073e14741488025044e574230fc29505320a741e7943d07e2186e3858ed0879f2a3c34d8ea3190a219411092c1085e186c1e7803704aa09641c58c812ab9186e110803704aa09641c586038ea60d3a2f2d25504b10fc634d84d72582088431c803f07e115962b28e5689430d6c182405b80b6195c25045d7858253322b2c5650e1639422d3c4df0582436a2cfc0c917ed159672a8e570b4e35ac37e8e5b09ae1bc472e87070d2a397c2eb81bf109e225434a8e570e0e397c2eb859f1c9e0ad489192ab0aca086431482351ca5175e98e8d6b0b3e393c14a82a32936394a2dfc05109623b322d3ce57263a169a2cfc59f0de2395a2d3c6fd1cb5169634a94f88b3f475472e45658e0e1b0c3e08e5e8ab30224acb41ff8b42076c3ff81fe89231ce467188e70ed9118e40b8462872b0e5485644638702078484a93fe88a710d4a97444f81ee045a215c74d294904363a6838f06a103f608693ea802f03f400b441f87e64d0220dc7f1213a1b0a1fccc4119f90e9635e82c70c850e8e34684f711b10e166208d34865331146008d12861b1474867430986760cfc2ca9420855b15fc2f7924885571f9c8a8428b814209e65d98c411a6a26643738d2c849f158c2ae8838849731044948c44847b1f6c61e422b981248b460640a1a792028210fc1271a2507de2f99024824b310463a40a1824e330204ccc690f4901e63388a1680e316cc67e40698306004a032ca8d077a2a62031c63519b901762fd85ff1da1005e08f8016805b013c03f401780d2018c016801707ee0fac1fc81250142026402e8065048e1fe43ab83bb004e) (ReplayFast.packedGroup 6 0x1a5c4a447f38d2e2622344c47d090214ca30ac36106da11ba238c4cd004e1e1c3d78149233510b623e84810b6a14ca1fec48308fe26d432c431187fe1fcc21686890f021d9c30a82750906120418887310e9e1d1c2ec431187fe0d641458307062211c41fe894e8fe71a2412f83ff12ce200449289628d1318541ff88290d0a258a330c9af142d18561ff894d0d121fcc30a896712c22b64414866095b30ffc12f88012146258a344c94d136a2b64572839107fe133c014881f0d112b962678483098e11fc18b8ae496671b4c5994b3586e20d943ee4b2f9ec6193c7ba49af8b8a171c085895a8c8b09343224415899e130435e8f8d0d850ffe20a83ff12c5105620a8b349347268c4d74aef95da26ac3428a1a942f172c4a549b5899e007401184c7004e11fc49d86cd0db50ffe20a83fe8c8b120c23e86449363120c24083392bc125be4b789c501ca277a4b2c9b507aa26c21e4cb2f07911d6e3f0875a918b125c77f93e1178d1056241847f082a1abc4b1866b15dd1b463b287671061105620a826512be1b4433189609007200c331866b142d1b462418f0e882b131c26784150dc218544b0866312be1abc330c66b12c510560cf84151046258c33084cf0906131c23f8ae48cc32d2c30ac48308fe198220ac965033e2ce42678029003a008c263802712ae25441878615169210544b688210dbe2584a4a86d11eea17dc7c1441592a20c3c20a84cf0906131c23f896315ca0e049308955118a257c6288b4b8cd625825a4c957061e0a2c0cf8767090612045a4461592a2255c187828b12ca067c3b38483090218545a4c7e70fc61cc43058957061e067c59c84cd098200a400e8023004e20e4a4a896d0e9625842dc89590da216847be461592a2255c187819f098e008c59c84cf099a1304014801d004e2d245a5949512da1b7c4b092610da225547ba8f83078617bc03386151ef92d2e30b819e96932ce423e8eb28217120423f810b0a950e1e1c3876c968f10bc9604b459f8e12a47e84b4380f2295c4fa867d14352d061329250967f00a400e8023004e255ca4a81e3128d2cf613292ce9677067c240847f0216152c30595268d5f133c260848308fa19943a482450d8618f2355c6af0d5626ea357c6af0d5a286259cc47f09062ce4857896104fe19ac33189630cca257a59ccb3512c60ffe00e802307fd2cd6342894c87ff0ffc03f4b338da2287a4dec6cf13792cbe1ea83c3138526961e189da9347268c1ea89a48cdf19bc50a4665890611f43324afd80662bf20fdc42d03f529fe34d8a7e8c2b061c30a4b2d8596526a595c0511865015617b805496470f645f14b21900e48b2458c4fb11610fc615d83f0926b181449a458186321602492c7471249016e27d805a81332ecc04c47f3885a1fca58ec01b24752c3619c8c8087c70aec1f14b0baaf651e2584c4f11f692c1e2f99556960713147a94afd854640d257dc4b326352be62628ce8939311ecaa5498b82da541a4b9c29722f925b6241847f215d038e0d4856481c303844b6898101c62722070c0e1131203944b44941899a13042dc8192840b2504102820d12912506014801d0046009c4c58201292907ee26784cd06da109c0fd43eb86721d9426784cd0e9a45343c883eb0855045e437811681c325044e480e112e52b7e241847d1a85289e241847d144d2ade40c8ab68c8b1d5c3224adb89062c7256cc4cf098e10a62148ff68d571aac4db419f84be067c23e8ac68bb3176456d4ac78df61c1c7e74ab5899e1304241847d0d861af416886648d1311c41f683fd05211a063408689142d295e241847f142a42bc4d44803943619dc50a419f84be067c23e87090e0e3d5a3fdc12719f90e963b38781229901e61d2807913e50e9633383a48f5716844c547a988fa11fc7af864f1ea919963a4864287ff15bc03d43a58cca27da0cfc3070516130412f83a5056a067c3d483ff098e46b23d4c47d14ad0e963d484c7099e4f34260848308fa11fc48b87ab0ff60d741cc87710cba453440186db0f020e92401c4c1090611f424094970c864b4a3fdc4cf0982421485687490d791eae1ac871d21591ea623f83ff060e0a2c26384cf279a1eac3fd87a914cd1fee26092aa8f57097c26784c10d861eac1908ab48f53133c2608483098e46a43c0909287ff097c267847d098e1ea41ff87dba79a343a1ffc47d08fe33e43b3876506e61da426684c7004e193c50d8a1f0ff6200c3ed8a1d13ce341c23083ed07fe441c0618ade8ceb287433a89ae8f530c1c14587a895734a74820405d80ba3f2c3008ed28f572ae43d589ea957320544088a20956f20545084ab592c620244b24a8b83464bfa12fc47d08fe3f2412f847d1b8e2b1c55a8ad9156e133c23e80291516030c719804721ae211c42992109517296c5454ab5956a11f476d825f08fa371c56c84a915b211f486b91ab11ba211c2728ab7099e3e9c55c8fdb1c6643e40618fe50e0a069a545c1a7156e2ad46dc847515152bce3f58a6695df42bc4b04ab7956e0afc23e8fe50dfa3f4a576c66b0cde26b2575c66313cd2b9685786de8cc309a43304ab788fa11fc7e48ad9156e097c14a8ac71b7211f46e38e3302d2024c42391ab09522ae623e84cf098e2ae255bc0c3156e2b62571c3f305212b8606a84f1008e2e2a56ec75906a50f264e283c913a9)) (q (ReplayFast.packedGroup 6 0x171c3678fde84bb0ddc4fc84cd04ba067c3fc8483090227dc41c882f07ee41f44e3858713ad1a26337847d08fe33dc8a68fbf07f61bc47e343778d5a0dda340c70b1ea90dde23f847d06ee1a0c67b866f003a008c7df85070e96159c8a680810d021bf47e245078a0e28421bbc09b090611fc1bb856700e61a241fd865917111a26337847d06ee047c62985670d1245321bbc4a906ed1a060cf84cf0982120c23e87ad0d861af4122864287f71a040cf437788fa130426386ad19fa007401180810cde026c26787ab07f6031c06680c11b7a3d5c714802f06ee1af47e7942f0dda211c7e8885320820b644b686de86ef067c04d83770d5e080441c43fb88fa33f43d5819f0136133c24184810d961abc3aa8377107214cc0fd8391064611bc1fd90f920e51b2e23e8cfd0f56133c26086bd0d963f3a3d5c19f08fa12043a885330f5e4532365c47d01361aac18f86ff1ead1ab60cf847d0902157c30885330d131d5403c46818fc226d233dc1a30d9519be23e847f19f217842548cfe8bc3133c23e84c70ed21d9c9e689f513f61b3c68745b588fa0fe2224c4490b69173650285a1144107c60f8814a8b9741f414945bb87f658622d1c5bb140e26542d18a128b77399c3d5898881cf281c4ca80e713a5081603b83fd15dd07fe0cf843b0136133401380c708ca08040fc81450d2e1fcc102897d03fe25a22dac66f135107fe4cb81ff13291246241847f100642bc2ec4463890611f455744498cf6198c4d5443186761e1c20b442d82ca05642b2441980ee026a20bc7650e8e4532189cacb13aa0c4c4e14403824e327a1e8c4cd098e1f8c2f043bd87a227ac1de89c487a3100c4e983d11375100e1ec8964880346d400343ff82fa2fd21efc831105e0e44903437b95be11f4014801d06f50f76218829284bf253c41b825e80f3120c23f868100f22d0c52b90af0cfa26b21e9c3d3133a171c4cd43d38b961734504432f89061204197430f861e11221dec34107ba25921bdc25108f10dde266875504b90d362ce853283c307844d3431187fa27d20f0c48308fe19ac85789f483bf00a400e8023004e15844b881df085a261a04dc1e104be026c188834d12ae254c40a89630abe15b44ac80e5128d0d361ff83390ea60e940f0825f0622255c403896683c30d3433581e0869b026c1ff882712c50cbe19c87530e61078604d83ff103a0ff44b0409b8622255c04d83ff005200740118027292a2b9412f87bf01360ffc1a685b512b2120c240825f0f761ebc0f0895306ee0cbc1de89550676260c83e87311296259c3b5876512b612444b1432f87fe026c3d787bb0f860cba1a6c09b07fe133426089490b761d443de825f0f861ebc3df81e112a60f4c197cad9092e5364145431387a226ca0f0c3ff01361ebc3dd87c30906120419c873106c2180a04dc313065e00a4013801d0046525418889570982027404d83ff1032097cabd81e112a6100483c807a83c30c444ab881904be0ffc00e84c1013a026c201837b03c21d1c1a6437b87fe0074260809d0136100c4a683bd11890d36188895707fe120c240828b00ce1cc41de878712a90cbe188895707fe00742608313013a026c201830720d224741bd94a30fa61f3c3a389530ff2259c51487d5083225543bb846286270c441ff848309020c4c183895706f61d943a387bd04be206c4b3828b08321cc43ee87b10eee1e1c4aa846312a60e3c1a6827f0d120cba1bdc029004e007401194950622255c18383ff12c6205c12f81e112a60ce43a983a5106d0786188895712c60e0440b83ff06f624b442184171206252c4aa8983129207841e983de88c70ef44818007092e230437594ae86270c444ab83110f7a097cabd846307fe0c4c20186ad00ce23160038705092e049c3ee46ad87fe118c18983110f7a097cabd86ad118a1f741ff840312aa1e1c514898f0e8e257c33b8962929b2554143830f12a1231619d89548d5b0c443de825f2af60ffc1de86ad0fba0ce44a946ad87fe0c4c1de895320f21a26322894d0cf6257a189c3110f7a097cabd83ff09061204189828b0f621f74356875314521a22356c31309020c443de825f2af60ffc241828b0f62019c3ee8029003a2b244628747144e28a412c86ad1365231618984810622097cabd83ff09060a2c3d880670fba00a400e8837074a1d3c12c895d0d5a19dc4db46ad87a2231435689cc92bb27441e889b8929f2adc4f1881313d11ef6572895c86270c4c4a7468980ce253c1df895488e3100c571446386220ffc23182170d1211c43a887bd0ea606e4330c969131203944c044718d120c442318b3f042e32241ff84cd098e0e944ae894912ce11c43309105191d11c624184810f6211c4398468992ba2b9412f4463935e0ffc2668029003a008c0138949292a2b9412f87c108c60a2ca778d2d0e0a055c54c44638052009c00e8023292a285c572825f0622255c4a483bb07fe120c24087b1074a1d944b389630832118c344895895cb0c4440c8956942f0c444ab83ff0f7a1d1c12f881712c526be18883ff099a009c4d794ef255a255c4a48a1712a60f4c56c875101ce256256cc029004e0074011949507fe13342418481098e0e943988967220a19846754a178052009c00e8023292a0ffc26684830902131ca5b875312b20e9439885a312ce44143308d3c935f) (q (ReplayFast.packedGroup 6 0xa404d80770216067c40d83fd087601e422441df821610c4546407982161d1c2188765033e2b6c3d681e10d720cbc189401d803a0ce408587650e9a45343bb843b0052067c24184810ad2155c41a83d107f641f4014810b0ac615a42ab80790ec6120c23f8659099a13042dc847d03be3f647e38d0b1fbe14dc29c81e30bde3f420f1ca0f13b2194c326904a83bf00a408585630ad2155c03c8763090611fc32c84cd098216e42b7847d03be193c325865119ea3f0c7e081e313b225d44ff841301ee550a0f1c47d08fe17bc7df41df899a13042dc810b08fa28745078a0313b61b9c2d083c31fae2ad47c74079890611fc32c84cd098216e423e8a0d13fa282450585a11f82193c7ec401d8876042c014801d0e922b6c55a85630ad215bc013401d8052026c03b801d0891009e2418481033e20d483e84cf0982009c36183bd15b61aac24b402781c2009c26684c10b72026c04b961903e22502011c01d021600a40cf809b0ede2b6c03b8448803b042c3b2819f09060074011802708fe0ff4366865906ca1f8403c410b8052067c26784c108fe042c0fc81ff03be1da40f1856b0d7a20c4a2e87e113621574102897913a20394502420583be1da426084cf021607fc35e819f03f220c423f802928ba1f844d881e30ad61fe42ae8205229a1ccc4b78ad5161e25b43b6892d10861a144d089a3061d078e0ff81f91072067a0efc1ff03f2077c014819f0ff2026c50d8a1d13ce1cd41c08243141e1db403a892b12ee21040f19385089e267c59d8a0a8487077c50d81f913ce0e040ff8a1d0e6a042c353819f0ff2133c26086bd0da220c43b6892311ae090c4d887770f1a26943d1424383be00a42b58977139e03942ae8a02840b042c353847d0ff507fe085819f0d4e11f43fd87dd04861bc40ff41f98216067c23f8205166a07e44b690890bb107e604d81f906462bba0fcc19f040a133c40f84c70db6077c50f810b0f8220ac23e81f90fba0a2c3798d0c83f3026c266847d098e1dac88286151a0e07e41e942058052026c102807715dd081610284c1099e042c0cf82650d8620943b380290136120c00e8023004e11fc32c86cd0fc20d948a6825f04ba01d4070425d8136080412e42658712133c26086c307ea1052102c029040a026a085c26502160dec2ec42c38fd21b82132c2c3052a026c132814d012e1bf401481df094e11f423f8fc51b86024c42388c9093238bc06193e91eb90996014809b00ea0994070848308fa41cc24842c38052026c0ef847d00ea0994188819f099a1304241849108c611e483992fb01c2586416193e91ead0c4623e829501360c440638dbc862311fc23e8fbf0052129c04d80c11c5212647dd88ca84cb1914248425f899e13043a887550d79097604d84cd098216e42dd4243899e11f426387da83ff11f467f41fb854a1c3a0f0c19f0f8211f466f8ce10fb9077e576810b883200a207fc2bb0d8901e63b7914c8053078403c825f005207840cf809b099e133400e8023004e1d943b787730ada154c4108827229a0ff44da879101020d3419982650b0210bc43840e782d62a2a03cc48308fe1a0c3368687143642bc4d6402983be067c12e825f00f20d5c3b7914d00521f940fd88348053120c23f81df04ba097c0cf83570ede45341fd865903c20d3426780290902039c2e5833281cf120c23f81df04ba130412f8079033e0d5c3b7914d07f619643b9847d099a4bec04d80e7106a03fc1888a3681ff026c18d84cf099a1e440ff83af08dd039e0ef825d0982097c03c819f06ae1dbc8a683fb0ee6133497d809b099e120c014801d0902008c013882320fa1f8c07f92e10ae60204085831902963dfc14291910522030430d819304860ddc07340ff8982097c0ef825d033e0d5c3b7914d0fc6120c240907d104611fc03c83fb0cb211f40f084cd25f6026c00e8023004e09940408675023e03fc0a5837708560c4655a863d06210dde04d847d07920ddc20485a31f1d0dde0c7818d012e101a1abc4c103c2067c0ef84cd04ba097c03c92fb0d0611f42838a110b9a3f2a12fc1e108fa11fc67b84a919f909763b5857080f3078412e914d082e1d3c03c425d8902067c24187b10fba131c0f081df0136133c266847d00520074011802708fe1c5c3c387810f5e097412f87730c7a26d41fe83110ae602041a6833304ca160418c85e702960a142a5836b060a46cc15c80c120f2466c0c88660869b11f423f8b4486672ccc4de89c08623026c039844884bf131c0f081df0136133c23e857b04be141c5118a370dc226fc3698fd084bb1a0c0f0c1e1003a008c12e83330ada0d34357808084bb16d40cf83110bc21f741d2846304b90cce4f883110bc216d48a681df13da067c26684c108fa27e497d85a106650d360cf882104bb09744f94311833e1dbc0f0425d8cc60c420efc19f06ee077c3b7875513ee19dc4f941e193ee1a140f041df8cde16d48a6847d09020d341bb819f0ff211f43bb825d0abe185c308856113ee3b4c7e5897103be27e439a83871246235c37e87a083bf067c41581df13b9097623e825d06673f2c23e83fb0de23f6212ec37713e21a240cf87f90906120423f87af13f20fec12e85670a9e19644b889ef07a227d43b180f707ee27ec411907d13ba275c1bf81e30666104c1e1844b1186194c1ab43f788fa) (ReplayFast.packedGroup 6 0x53422082970ad30e7ca8f44e99aae011c83894a109fe365a1fdc035017602ca1c0c79329b90cde04584e8866b0b049ae925d0bc1017619a805d07f50cd602e833500ba3b7c7678039066e0e046c28c87045a12cc45f851d18d60c74770433780ba0cda283c4ff0add0fee8dc8ece87eb347c2b243d38762473a02ec05d0ad20fd48ea86f1096649f41e943eb87d626121fac38100ba15a41fd83f5018613948dc84b30cda2a5c28384a90dfa3bcc95a8171108e0e84a5085ef09fe3bda336c05d096615a41fa803909ae22fc8ed87550a4e18bc15a82eb253608c431295ce8cd313fc5794661856a31f21fdc4a907ea08b41fd84b3237230fc01c84d7117e476c3aa85270c5e1cc433086658596198e3da936c8cc335f46c0865986a606540dc95d687eb0fd42598039045a135c45f91db0eaa149c31782b50d361b0c3788c950e621eb477e465189fe2b02325c3af052119160cb82d91cf918ae91b81f88ad31bf42b446158dc202ac52c456986fa15a402e822d0e16320c75e8039237212cc18e88bf1d723aec06cc51d18d5007600e80d88c0f007446c45e7803a488a00bc01d002d03f600e80fc8bc300743584263803a098a2ecc01d1d89173600e92fc8b97007458645c7803a4c7a2ddc01d2a0516d600e92ba8b47007499445a1803a47fa2c3c01d224107be00e81ee8b0300749c14571803a4daa2b7c01d243d15b600e90528abf007482f4249803a0922269c01d09a500ae00e802a8a470e9c17d828e83f3007415f880b0d2a140c76282ff1f524634a6683af044e189439886e50b2207e20a0c01d0d2a012c2818ec505fe46740a0910d0c4a1b7a1e8c345162d017637e8ed70a160f442af80c31bf61bc476c869529f212a476984e51d823b4c02e85ef0a4515ae77c8ef48abf0e046c143d18abe0f442854569870214622afc3810a16360c7528ed71d8628c4b0880c3065a37ec42391ab10a6232482082d90952139402392ff1a3a0e8424c94071db2172432486951ade3b522a9d44d2bf514e600e86b48a473b5425c8eda8a331c2c6bf450b8e163aca267d1b30e2e1c9492543a5a78e49c21c0c4cf074a00441c04431896647e42188a84874b133c01a8381123a0e92283c6fd1bfd133e06483818e160e04241d1b91d650e9637e8ed6870f4a8c46d438187020e943858eb51bee120c1c38eb9190600d41168bf502fa159481c8ebb1d661336259831c889700cc76543a5874a1c2c1c3801d1d723ad403384df1d6612a43788ebf25fa3aec22591f8874b12041d244c7894e0c721bfd1290ffe0dfa260c6a1161112e634a8b0889231e742fd917b2809120e3788ebe890300d40c792ec88ff10d4859830488fb48848f84381817e0e02231c3d50009112e28e81730e710e069c383810dd61c1475f43818176112c01e923b07023af2225c5a71dad112628c943a886314bc1a944198d361c0220bc7692b11105616493fa8827514c68e43fdabfe36221fdc6fd1b190fde3f38a6687eb1bc41e943eb89a245b21e9c6fd1df50f4637891d51db10f262c48606877b0b0463e43a58e160e1e37e8ebc87031c14334437fa73e147426f8fb70d8a0534747437d8de21c2c75f42f58de23b620f1c01d09ae49349b682f50a060f0476287ff2706422499a836f06ba0da42cb81e286f705d425c4377868a0d4c5894365832e070c913856486af1eb4942434d8af609c42bc43378de23b9219ac6fd1dc50cce34d8292865f0cd419b883a86371d641c5835084d309a4844431390c65472188c1a909ea057c97f430f8b32459a138c755231109ae2c1892e84cb0af4836425f8dfa3e0212ec3452a3a08d2079c51d286d03b6079800301d9090e02384f11716000c98042058716091c8de4201a236033a0ffc01d04d609c401541f9803a46946db87f483e31d24297943683c7073c02941e1a4ea329a0efd0c90ac9067e278819d266641040d0919e821746e47bd40e180a213ec04dc4b1093d01e61d6829280eb12bc2394029875a05e4013d4b30525008e14688652589007600e87330136008c3538adb00ea009c0ef83fd136a00a450a84490dfe0c7c3d44029804618ac00e4027803a1ccc014810b00461a9c56d8563004d01d600e87330052042c01186a715b6067c411881b049e009e00e802714321d0c5034027803a1cfc39e8a008047042c0cf8023004e206c4da402780460074399810b0eca133c260847d004e1af468483fb2299009e085819f099e131c23f8a671042009a011c10b0eca067c26784c108fa008c7f18d0d0fba1af400e8733021613043328adb00ea29d2013c10b00ea133c260801d0e6600a456d86c3156a07840cf85630ee6105401340758216067c4148078804700a404d810b00ea007439984cf0982078c0118ab50d861af4332824d0ac615a4013c0e104ba009a011c47d0045078e23e87fb02161d940cf87dd00471bc47e7401d8216067c00e8023103620a403c89e507fa2baa011c10b0052067c04d84cf099a13040f081e3105a208c2b185b907d6038410085bb0d86008a0f1c01d13d6042c3b28029033e1334260848308fa120423f85630ad21dbc2ab85b913be278c41a89e10a16168483e87630a463f046818d0113aa238c8a6877d108a0fec326865913cd0786085856f00510076014801d06fa0dfc20c810b005215bc4b5401d803a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b401e83ff09ca124c26c913500ba3e9c46e91290bfa1c2c033816d068a47e4259852f0a3a0d4c92788b317e61db470a4425aa6a10922f2c70b1f0d109601e84d91c2e09dc2f241a18dfa067c0d0931d0186382a0d0c4e5092616b40cf86fd034201747d388dd2252109431ec70b0de23c322f5c70b1e1510969c384d91c16059c2e68caf1c11068689e8e0b24da1c2c700419f892618f437e819f00ba109437881a10bd64c747f145eb834213947d388db11921264324885320820b640239071263a3f7436e87e70bc31c1c7f241a189ca3e9c46d885311ba22dc37880a303423f8c01a8f210bc23d7a0d0c4e51f4e236c46484990c92214c82082d9008e41c42d681a109be1734164c70b1eb5068697b8fdc833f1bf426c819f03420b2498e819f03420cbe378870b1ef90b2680b8f17119e3dea0d0c19f0dfa16b40d0832f263a16b437e819f03421364164432f89b20b242e6870b1ef10b260f790128343124c31e863f00b9067e37e84930c7a08b402e80470b5a13943af8fa720e21bc40cb88db10a623248208499280e19243b086530a6a17ac16483070f0a1c5446d8853208206840cf88230fbd0b26249805d045a236c42990410a6a17ac378803d065e1c2c1648f86865f124c02e822d11b6214c82085350bd60b64378803d0e161c14164c4b3275614740cf83ff00cd067e46d8089008e11ec019832f02ce214c2fe82c9022a067a382cf810e0a35ba2f5c6f10e1e17ac98e8f408bd74c7479d859509fe1c1c2f587e71e851c3e37882d90e1e3d0465684c88e1f13643858f0b0b9a3c22382c4b3152d18f62d6863d0d7b05dca74463d8dfa18f2336c3b70e9118f62d6870b101a48047ae45e5a276248c24b45ad8dfa16b45dd84908b5b124438585ad230239c438584910b5a124c02e85e50b4e37ba2f2c63f1cde14e43788e728b5b1bf424884dd119e12448dc870b1eba16b438580350922351c033815301aa1af465383a510ae3d6c466853923ba3d7a2d6c4910926460402e44198d3643e420c4491817a12442d6859f0e162cdc2cf8e6d092601740a780d50bca384c6538199074a215442b8f7910ea233485491dd0afa2c947be45e5807a238a2d6c491018e41b415c80bd092217942d687328bcb124406383d7030613642d688cf045224b22d6c705092202f42d680c720da0b0415c8f348b5b124411480c720da0f5c0c182c1099f10c424b42ab8a0e0aaa248c6fd017a10967eb931d059d0dfe569891d00360b3434d84cf19a50b3e3858f58817b02f4167859f059e182405e42cf86fe02f424982cf00ba109444b84e51f4e237443a91290bfa11ec2c18cd9066e546c67985ad0ef61cfc05f8e2f18b2489c8f1851f0e1e1a3c33642cf86fe225c05e837f0922032c83484c5059e0b1401d822124721c5c392863d0bc912460658307006a030ca0b8479056612442d8868527fa210470e449182b6160c81c86f10dfa12421bfd31d017b0dfc38588d91132139423d8493104a02f402e89391f4d02f6272847b05721cf483688dd017a1bf4a7087070de2130470b49398e7a237246cc70b06fe23641f88e688e7b21d4a33833686ff1c2c39e88990e161cf4734803d18da028427284930d360b0491d85a7018e37bc02e804720e217f47d386f11cde23741bf8e728e7b1c2c46c873d0dfa3c2a39ec4e50926209439e805d018e01a4496c43100cd24ae37e95328983069c37e8f8109823e1a46cc4e50926236401e873d10e2017239ec5fd1f4e2374894873c91b31c2c249803510e200d426f805d19b2383c05d88d91f65248e0198173052e0d1455f8297068a47ca218c345086124360c18bf492070d4c2978757273d12467f18fdd0d42512c584849709223f92476c0c72325238e7dc80bb11b33e840c748d78e16384a462c6fd263a030c72148c389be088420c48c18e163c1a1d2c0470749227e25c81a690e3031c91d48459ebe14e47ad470189be0b0434d8b1d0e01210e0bb915c90830a9453c482d8de23f8a415c70b1c1d20a62be84d2904f1c2c7ae48258dfa3d72411c2e3113e23b240ec70b166d0fde27f83f68b27164c269481b8a024c5240cc2d917d5205e26c81ee90071a849b847fb8b2a56823f9c3871f4d1f9601b8221145a4f2c00e91a28fbb137c26c8fd68fb70dcc1b681cb220d1ea626a87a88f7b163c3de47cf8d360afcadb47bd830229fa3ddc58f0b0d1ebe34a92808f5703248bf47a98b12161a3d0c1652a311e0626e85890c0a545c7d5922922591df604b8b128eef00d46a346b58d6a069c22280668edb182c0d34763854a1e7c0b6890c861b18a4186474d85620eb4a2b474b832a250a3a4d3332082065c16c87479272052a3a1d18d05220bf417c87348e7b2a0ca8d4735a5c2564a0bec0c902f916c670180c31e010b2646e88e12252218444585b101da0f540f6417d859205f455846859c5e030c7ae456f89fe15bc342473392523c1a12ec033052e0972389c00f04691c3e3cf9112892b1d843b1849484bb059412e46eb89fe4f3c88246d185b21322367c01926911b2e27f85810d091af62d38e0e8d7305b445946b588824eb2358c63503f11abe3f086ad8f5a4cea355c2ff05191a26986898a8d0b13fc9e6905909a519d628e932e8cdf0894928466d8e2611322f0ce3119b2410474382d922760b049768f950462) (ReplayFast.packedGroup 6 0x4cd4332819506ee388a29dc0c31c89143637886fd01f20b8c10b850d024e02f424980cd098212cca3682830fbe0134066811f2b26030c6328a97018a56a4af682f28a1b049c06184b30072392c722873b117e0364724421785c603e427284a900621bf43788493042e011c286805d20e23b1c7eb8fd90d2a0bac15a852325360a3c151862520c61b7425f84ff210e2cb4675450d842e0b8c3788493023e0334286853b0982011c25486fd09ca1a843228fdd16121782322c0310bde0c448628e850546347c24b453b89521bf47f18a651fbe183429182a31f2a1184abc82151d0e065c2c190b48a47011c01884a909ca02444238f9b10a6086455c450d85c6033407c86fd0de2124c7eb8fd909830bac15a91231f160cac312845708da418c36e84ff0f1a1fd210bc2e301f2085c06184e5095200c4249805d1d8e38aa10bc2e301f21bc425480310186047c06684211c561c1c719861708da085c0a6808f23562374a708d051c5910860618e3085c703e427284a90e161bf401886f109260b8c286805d08421c2c37884b30072047c29184c109ae22fc8ed85270a761394254870b0dfa049c0188091218a211c38385ed10a623240d387c92082126499a82d90c921f8436e453b8546019c4058990898312a438586fd1ef64ad48d588dd0e0e53842604523807212cc02384e509521c2c37e812700623df466a8f8709ae22fc8ed851d0a4e05c495a83a118d64cd497f88470e0e17b47c181971192069ca0387e323b114360938ec719923dec7be84b300720c747bc81630bee0e82210c2e301f212a438586fd0de2124c3b687852356237438381a709ae0b6c2598e131c32476ca70869507ee3852171c0f90de20b8c254870b1ebe1d8c7ac88472356214c46488dd2666501c38394e1032e14d40d38fa31eb50b8e17184e509521c2c018849300ba3b1c7ac42e38e163d7c96d882a81f346e407c42618c4a418a07cc26101f20a8c14a85230dfa1bc417184db0d361c1c36194f924cd0b8e01884931fc6125c68f91011d0a4c0402e426181f20a8c29186fd060e1a14061873281f3148c183803109521bf4378808709ca11ec04890c5108e1c1c42988c90c8a41049999407093209842e4842101f21934171889d113623ac29d87110a1a229c4354645860e1a140618e310cc238ca291d1b90de2124c291864500ba12a402390710dfa1c2c41146458de2148c02380310dfa139432282990546019c0518f5d0e921ef4863934725fd191601884a90dfa139404890c5108e1c2c42988c91eba3d7c34d9333280e19142e48f5a8a471bf4249881d00ba209414a829905463d7403384db0f963d7c707869b0d8a140c63e85390bb2148c3d382ff234a210684486e4904b00c425486fd09ca431438585f7104721147ae481d8c261bf4093870b0e0e3d740d387bf1ebe32e470792dd08d643823efc0cd0f6f047c9c94785a5ce1d8c16d92b51c251db616d8e168ec74b9c95a8f588e93019c8dc86131eba20f4456425784ae4cca0acc0d502b203c239ec4ff214102c615a80b085e70bcc22b811f019a44349ef83b30326083a174c629219d09ce0618e06830f061c3db40c5860e0a2c13940b5aaf2055a058c0c523ae582c1748021065602d4058846126a206bc2714733ab6a38721dac2b5076a082a38ac34502de03b2387c0d507491c1630b8aa68d7b162c2dc46af91aa535a351c19b04d519ce02594d68cdb0b6c6b1464589fe011c42988c9014e4ccc16c81970dbe48148c145ad82ea571a267c695130912d635089848923160c09780d5073e3e5a212c5990cd90cce1cf821906650e3e2cc86950d5d05f602388531192029c322933281e718a407940bf913e36a205ec0bf017a13740be87aa834343fc568417d817a05fc25485ac817f12a405e85ad02fe502c37e8827237202f605f80bd0dfa05f406487dd20d105f637e80bd017e06840be8fd705a6137c86d88d682fb12a424880bf0076028c0be92ef071e0f8e1109077258204dc1d9802b009e0c121c7c493095212440be80bf058b00ec1ff92ef20de0b4c110914b25820be409b802b00c2017c12d911f071e4b0a0d0c4a9092202fc26c8cb724ae05f20cfc0cb02ee48c20bec81d017b02fc272849302fa067c162934501924c7413f84a9017a1bf40bb805d1f4e236c42983070d0a011c82380a6833f12a405e86fd02fa02fc0938493034201742728fa711ba22dc46d8853084a00ec110913b033e007470e8e2f1c1e316c0b2844109be41dc960842f02260f8a212c4e5008e4a9441341a1a402209a0cfc221007602ec02584b5149204dc015417d89261bf40be84a900ba136405f80bd196e067c92b812709b20ae486d8c65096647e42978527205245d433991fc833f136465b9257095213942fe850911b62324a03853510a6011c05382d928d6049c26c803b05720884897914b10ca559c8a38d5109a21a8c09b8f770a4e146a0bec8ed017f12a40cf80bf118a067c05f88d70b4e207205fc19f0b5a139424981a1084a133c35e805d0bfa3e9c46e80bf263a05f49fe8e2f0ec6387235ec4250d7a16b2267c4250342067c0618e02884b06840cf882b0dfa1c2c2d38f5c834316b437e81a1084a1e14064931d099d18fe0bb80cb002510960d086fd09b2067c2d684e5092644d402e8fa711ba218444784250b4e)) (q (ReplayFast.packedGroup 6 0x2f462a86a7024e02fc2f082c7098302fc01b80cd04fe49648db943e88231a642c940f78e0e14946f640bf817a03dc05f84110dfa3662208c0f7017a02fc2088d9523723642208c411017a02fc07b86950952139424984c100ba3e9c46d84e901ee02f405f85088983104405e80bf01ee13046cb84a925be355c25c8522898302f407b80bf0982148e3838d9c83ff07fc36644c1882212a4a7088db10a61a5405f80f7017a124c2918d5709d24ccc02e81972bf21302291c4110952538446d88d50afe17bc27286728a13030c260c70b1b1d104605f80f7017a1bc46cd43b19bce14e46f041fda8de18ac0a041b18f2e07f2069c69b0a4502fe20880d3098214242fd83b1017e1a5401c859d0d4e049c07b84a9017a124c25985b1117e18bc38381b100ba531446d885311925284820849909fe0b643248c4b1bce49cc36e41b189ae12cc39d8c4b0362379a05fc3b101a617ec05f84c08763034c2fd84c1008e12a4249907100ba0cc4260850909521044a7088db10a64ccc0cb804724e200e406986a7024e03dc05e84b30b6222fc317851d0e721c2c0a68c431ada494c2cc8173028e0ec403345fb8a12034c20884c1008e1bc4353812701ee12a405e84e50926315425985fb1bca1c2c6d6873b00ba53143af8d3f11b6065c6bd88530da241022fdc0bd18aa028c35381270926171481c850515f635ea284c4c101a603dc25480bd09ca18f434a86450bf614243288dc08bf7034c20880f7095202f42fd8652817f1c1c07b84a9017a1c2c05f46539b8212e46e34645898218f402380d30952124c838805d0662191231ec6f101ee02f46e244c18822034c07b84a9017a139424984c10c7a196401c84d70d4e049c25988bf0a3a19a428488dd225219ac2ec8653264119ae61c831d1ac519a62d886950bf617f402e82db0cda0fdc6b446598072135c35381270cb2030c61c88e70b6222fc317851d24a61ce43328abc8cb300e425988bf0a3a1ce49e1865385b6059c02e464581ee02f42f5463d81ee02f46ae80c30bd71c2c6d04523857e4eea260c0f7017a17ac244c6f10a45113e99a84888823034c07b84a9017a1bc438587070822113c6d38ddf1bc21a546df84d7096616c459686350cb236d2208c7070e161bc406980f7017a130434a844f082236fc6248de109ae06c606295f905e62cb40d88192889f02f407b86f101a61a9c093844f092609cc26044cd80721332315c4d70d2a0afc31545eb81ee178605e85c38de21c2c6d645b189ae457a171d1b91ab9034e17186fd01ee02f406980c31aca011c3788de90952139424987071bd616c402e94c50ebe34fc83881971af251146f145b1817a03dc3838deb01a6030c6b28127095257e40cb933310a6236ca708dc30eba378a069c0f7017a034a29dc6a10a0610f417f81971ade1b946f187d92085148e0618d668a1b18942c1910f00550b8e07b80bd0dfa0b8c6ee44c19bbe46e46e2444f81ee02f438584119b4e46e46d042e3a372370a139c4db0d2a0bac15a92ab299a4db463e874f0c4a089c07c421789ca215446588dd20b906be0d7911081ef09cc10b82e3060e0a2c07b86f10952139424984b30072130414a841109ae22fc8ed851d0a5e149c317844f26da1e4c286805d019a51b41348aa90cd62aac3b295b9214514360b58e1a88230b8c139821701ee1bc420844c185c6085c1398307051603dc37884a9017a13942498707082212cc01c88bf0a3a1674017817118d6431476385ed00ba047c066946d0e761f7c3e48a71146a0a0c79f91af0596064c0d89064889f00bc6358ec71e7a1cec02e44118e0e1bf406184b30952124c54b8f411c163d0c0238b091e7617bc838805d019a1c12139c6f101ee085c79b82e3060e0a2c2548493237212cc01c8ca504e6011c37e87071e6a3ce426b88bf0972476c2938f33266a28e43f087ad286a0172171c44f0822085c07b8493096600e417186a709ae1a5445f812723b61c2c28e852719324cd463586691e11113e07b863c8823085c07b91b911810dde30b934e8663033426042f38c2e170a10bc2f3060e0cc410b80f70952124c2d88f1b008e1bf478f87071e4612e478e907129c2017446d95b32bf10cc638380f705e61bf478f82170d2a53e418384a9017a139424985b11e463c4402384b91e3a41c402e95f92c22065c0b792fe85e703dc3858f0085c703dc37e85ea842f03dc3788f2081f30bac7c586cb205503de27284a900621bf4378849301f20b8c10b8377008e03dc02e90711d8e1c1c17984b300720cc426b88bf23b614bc293862f05d60ad4105907d2536189436e4331a026406454b8b0885e71bf480b901b09ae1a6c2918b2d05463eba07bc0f705c602f407c82170dfa049c259946d05061f7c026802105d60bcc062902f2b110bceaca82f281ef1bc41bb833103ae011c051821705c603e425486fd024e00c424984b300721f7c08f80cd28da1cec0268a250cbe141455487610ca6143429d88bf0a3a149c18d854b150a2a941bc80f7089e21b44518411018a31ac6a4453b8fbe008400f901d1aa20c440628ea103621b52286c7df004200e425990171a8a22fc57d80c5056a1a6c17386572ace48e21bbc21705c603e425486fd024e00c437880bd09ca124c286805d1d8e14ec06184b30072390c63088bf09ae14bc29391db02c6) (q (ReplayFast.packedGroup 6 0x2e221f9c4df0d2a0b545fa86c126da0fcc52242c585a6137c9b692ef0d2a124c8a5919105fa0b1420f406d8b6607f2035c06b094e14ec93e806c8a771a9c04c80bd1c523f2c29d8f1925ce211c46a87091fa6239496d843d0fb21f9c0cb8fcd1da213b42bf85f30ba501ae2c9806b00db135c3538099017a124c01c84b30b6222fc31486350c5e149c0368c5d18be381439892e7109e22544b98007057e198a036c4d70d2a140c2ec85b3279a299c3c5933d266e166a035c0bd1f9602f435380991c52140c34a84930096239417f92db087a437c36f85250c4a1f9c3f086ab05260afc9b7950b000e050401581750d7601ac03695e715cd164e917853b817a14ea0fec03909ae07f229dd2911c5114963848fd2886343f421844e980ee5122272cea717ca398a260c3f1013110c658d859b0e36190a1f8c1e30072135c05e8dd1188a36946238431000e0fc46c982770e123764254885520824ccc16c8197099e374c81c84c91ae512a6430888f12450fc601c863907e20aec11084a9258110c605e84d71b4a202c21844a98766172a218c7091bb10e1e26b8b250ffe141c2c89548813302f404c8e3d070e4c742544387895202641c380bd1c2200d443880bd1c7238a462f8c5d0d2a124c6fe81670862129c814927d275618a43178e0524a6130466587e10f5a001c5338441068a25cc8e78893073e44cc1f044c18e123902218ce391bfa059c01a8c5f18ba48bc25991f90b6238142978527266a13047d08431000d130670284df0e12390466587ad000e0d4c9b683450ef912a604c84a888874cdc2694099813202f49c38dd487834ba491341f9800e1ad42218eb6813307e43d2849305aa02620fcc38703c60f040fc84d709260afc0a041f9817a364c34a8dd103f2001c0b98345007248dc1a98af114d603040ca41f9817a135c6228c470d2a124c26086c50f8e07e2260c4d7188a311c35843c1a45e078e05e8dbc816f0f0405b876903c50e1e1c380bd018638f498e84a9817a357a1c3c4e5098202f424983871c7a384405e8d5f052a3edc0a6906d1c72317462f8e05018e0a5c6fe80072276332c6f98e410bfe111c2668e3b19ca066c4394387852a12a4274838689530a5425444e9852a02646238c451b2600e414b862b000d139605e84e48133137c2ec86950a060bfc04c87a528de1aac0fc93bb0042189438d87170b3646742ed86e489cb38a46de8fcf052a085a1b4c36921123342260c295017a124c88b84c11abe38f416283f08983445c71444a99baa108605d906c870f3dcc6d2821789be436a085c2a90542019a07bd28b21ad02fe1d58790817b1bf437880f7024e042c10b8fe309d202f4017812701ee042c7f180bf09ca124c259907500ba12a476342178ca203da085c0bf245e042c05f82c7017a124c0b1805d019a02fc13f80bd0e0e4cb48f2958c821702fc16380bd09ca124c328810b1a1e12a4260805d1a1e0e8430085251fcd042e32880bf058e10847ec83871a1e124c25484c1298a017207bc10b01ee085c2f2410b81ee085c05e853b0e1605c4085453b8a7603dc10b870b021612a405e84e507424ad42f685ef108e1cf47c0453b824e03dc10b80bd017e124c3858f871c2e333caaa805d02c646e424980bf024e333caaa805d017a13947bd84a91f4e23748d5947f012513a68dc9016842f48bc05f40f7904e03dc09380bf017a124c254870b1ebe13a470780bd0d2a1394017853b00ce05bc1d0808f0bda211c8d5873d042e3d6a29dc0bf0a530b4487c44e98d2a32e426d95550bb214e402e858d0b16163c7ad943b1cd217dca63863d0a4605440cd88e10d6a550207bc0f709521c2c7af8f59017a13940b892b50742211c2f685ef0e7a3d6a1d8c29d145507fea238441032e206418a40f7904e03dc07dc70b1ebd03de05f870b2522383a05ec6f101f602f4b0785fb03fe03ec05e84e918aa075c11680f7017d03ee05f91d5076202f407d43b18a52011c0ff859d09d202fc05e84a90e0e14ec1638c7d20e20ec229dc7070e1607fc05f80bd034e18f431c8da08a5307fc26d84e903ae08b405f80bd0a520b1c9448bb918fa18dc31887b30efe1c1c6b44529817a13a40ff84a90a72136c3858d591b5217649f9858f1ad9148e16895b683ff14a40ff85228a5307fc05e853b14d907fe05e85930a5202fc8ea84e9095207fc2728fa711b6232424c864910a6410416c8047017a41c438592f71b51164e05e853b0b2614ec05f80bd25f236fa29dc1ff09d212a405f84e50fe514a637e8ddc83ff02fc05e81ff0a521bc46b345298bc21bf46b241ff818602f42c980c303fe13a425480bf017a13942fe8fa711ba44a438585c3018633b494895291ada36ac294806683ff02f40ff8d6301861c2c6d441ff89d212a4a6386fd03fd1226061804b006e088421e9529222e194c01541ff817a02fc24481ff1bba4a446b041ff891202fc8ea88db11aa02f405f848909d217dc24981d709ca17846b2804b0a7654a488b8037087a07fc329d50b230d1786948922f1ab9122605e84890bc1172e2e582588ca3475405f4645896641d2274c5fb017e4754274463d89b61eba2fdc6fd017a17ac05f80bd0e1648bc6d5459984d228f44a245938e16369a294c5832ab1148e05e86f12c1d13a605e86f12c1e124c02e86f109d11426294922489d3) (ReplayFast.packedGroup 6 0x140c26d869502820bfc15f880b0f9e3ea43d385a1108106f609b80bd037a369422380bd037a1a5426d81371b4a15c47b880471cd649c442a88752302339475b41e3806a351c003918105820ccc63e847c837b04dc0de84472372078a223c03525ad06f626d86950ae2028c09b80bd088e07340de8f2b1d26374c77480350332351c0038297066506f605e8137088e1a54071933310b2221c225829518fa06f423ec2971cc63a9c79881532a31112e05e8137088e038c05181cd08961ddc05180cf057e291a225c0bd026e111c07180a3039a46e46de8333806a0ccc9764447a37246046de441f83f211d45268b590582033a20cd5191bb10cce1608035247631f485d81f916b1038e0d180e2826f008c09b83330c2646e426d80bd08321d140bd841f084b1a5492d441f99fe4a3a20cc3330046136c11082bb08310fce017957e86670cd41f98333004602f48dc8fcd1c52107c3de8e7f02ae1c3a20fcf19053200c4003816f012a213c44a870912e63f4c314863c87e74b6c09bc02306660fcc05e91b91da238a429c8fcd008e068c9828859110e058c09b9519052a31f47e943f3a522008c19980bd09b617642c7857d0d2a15c48dc8ed11e323f3473f82990336247a1f8c04714710e3e26d85d90b1a18f431886370efd0cd629c8022866702f47ab91b9004506f687c800683630d1404a949f07d102de0de891480ef33b47e6406b888e17fc0f4405f835e48046af402380be02f40118f6f263a374405b8f29006201ac74880c31c72124c9808076816f02f402f802323aa3dba035c0bd00be008c7b780c31c72011c98e8dd1092602dc26b92f90b9a3ca47ff806b00ee04de01791c6816f017c05e8fca80ef0cc4773406d98f24d5c2b2406b8546347c003405f80ee008c02f806d00d6124c19880770046017c036806b25f20a2c02384f1011202f423d81b11cb21394018808f108e212c429903b20820b6405b8031026e159205bc85300721a5405e8243016e31dc27f84c7294106c603b802300be01b4145804709e202f40178171256a4bfc423819710a6410416c81b11472322c26441b190a6410416c84d70b9a02f469484c880d7011c04480bd08f600bc95a88471096214c82081b100d639aa0d8c2d9207604de06a91e3066620fa035c039198a0a2c26b85cd1ee215fc03585f1096616c40d388bf0c5e0e3c929406d80ee017c03680bd09264c7409b83311b0d04de05e931d0072135c02384f102ce2f946b985cd1ba612cc33a88be80db008c03b805f0d4e130405e803d00da21c475b406d817a13c4023803d00da001c0b984d717ca39ac2e68f710afe17cc0d1930510aa21648948861111e221c91785b123f207a478286290a3a00cc1a285ab01e20f6438940b7808e02f49828ca71d2501de05b807700be124c198808d008e13c405e81372b160654768802f256a28e412192ff108e3f3473f819710a6442c8208025253904de05e8ed10486347c73f40b780ee02f498e8dbc8133066423e4077817a008c7ab406d921a0ffc75b8be51cd5017e02f806d25f21a9c04c80770d2a02f400380c31c0a0a8c0ba808d068a0ad401c923706a629ac57880cd032901de011805f0516135c35380990d2a02f4249806d165a0b2c9b686c1016e390462f879302e24ad442688f722821ffc71d406d80be008c05e8e11092601b2035c039276614740d8405f8046017c05e80c31c51017e05e8f56804702f409b8023066a3ca413b869500be00f4160923724763494691806b008e0fc40038353052e0d145b78077018e13348148ee71ffe18a4982905500090fc601e80bd121a0ffc1f88ee71d2221e442c8ca687e300f46928d23121a0ffc7738e91099a33947ff405f80d60c1c1f88137004602f419a8f29053200c402f800702de0254427889507e625ca02fc0bd09ae202c02f433589ae1a5431c925a826f008c19a803d25da48ec354813709ae01ac02384f1017a11ec2d891f9018e149c20f82770896001c0c7842509522152212c4d70b9a011c05e8425266a322c9828d28889716c4317803d23f21aa416084d70d2a0ffc2259253092b1ed4361444b889631da20fc03d25da0534354804709e202f46508ea70ffe139479583ff0be629ec003433580d60c1c1f8813700461a5405e8335000e0a740ba8093108e214c9998197017a410463782d9109e225402380890d2a11ec2d88629005e25cc2488ca10992398a19ac2bf066a09dc14c92e7108e214c82082d9051a086481b83f38c5216c219ad2b5017a328415f8aa3108e214c82082d90cae00e40d8c4b3117d04de9178023817a3f2c035830700460fc434a80bd092604dc0d88cfd19fe3c6414c827725ce213c423889510a6410416c8335000e19e44b94335894e0afc7d4828d0432008400d8625044a40dc970867d0cce02043498bd8836301ac183802307e204dc27880890d4e1b2405e8335000e0a740ba8093108e214c4649333280e126424a864d19f63c6401887091fa612e47e6857f29aa14dc2e4942524921cfc0d84335808e13c434a80bd057e3c64018829925ce211c429904105b20a3410c8f9a826f01ac183802307e241dc16c94552081017e3849004804700d416284df0d2a0fcc16086a9066a48ec976936d21fa1d3c32193ed00461f44390861d0c4248e400e813727ee00ac3b9805f00c2)))) (q (q (ReplayFast.packedGroup 6 0x82c82b80d909d6082c02880f9045e12c48f0837107023e3c7ea8f1b054605a40d185f70062431497f86790d0e4a621c0c20b00a212c48f0854709f6127445886a7024e03e426b8db31f7a494c3aa855124563eb40678319076a45821b8cdbf1b2a36d46ed84d71b6617dc2a681b9066a1d2a117c0d90d4e049c10584fb00a203e42fe822f0962478424e853506e205ac7ce8f1d09ae36cc57d854d032a07342f48e6486e30e046c8422f81b213ac10584fb045e05ac018808f1d8e211c25394cb19d60a8c38586790d0e40dc1b8821925923d6a117c0d90bfa1a9c093820b09f6014407c84b123c214d41c08db11b8205b40d194cb28b6220444688db11e2002c00081e9298e53741ec83d50d0e08ba1c0c4b1093a135c6d98afb0a9a06e40ca81cd0bd22b5c0d18d7681b3082c82b80d8863b13ec01c84af093a0c7206cc6a7024e03641fa80f91d4a0e0476943f5841603e41fe438181f2082c06c86a7024e0e0401883fd1daa03bc04788470e16440c1fa8eb287fb13ec258849d00a2478426b8db308961544067922a87031a9c09384fb0d2a360c6c583fd187e0d64037838081b303e43538127041613ec34a80d918fe3aa46be8eab1d4617bc0ba8ea5070315fc26b8db306b214742b2861f0b51036607c820b01b23b247698d8905460dc206cc0f904160e046c08ceb1d86135c06c8db2870303e410584eb09f6014425891e10a6a0e0415188df108e23541b88ed50bde15fc2e7870b0fb2449c759437180a212c48f084d71b663ef41b885510c5208648288fac870312c424e86a7024e360c6c583fd09ae36cc57d854d037206540e680e315ad0dc602884b123c215042a384fb093a1a9c093803915f6037c015435989ae110c7de42738346423a105c0f90416008c79282730582137c98e835906e10cce0d1833286e3008c7df435980463d8c68985b109660e3c1b8835884e7008c76e8d171a2638d46e4803104e63d8c0678381000e12a47df4381853209dc0188023088205a404a884f108e21344508853110e1c2418a8ff105b2133c7f581a3260a0794020811127263efa139c0231a2609cc17582b51fd24a6c0b593570c4a213483188f709fe4d441c08fea882f0b0426f86950b620e3c24a9334841703e420b842500461c2c1054371a6da1eb499a836106e20a1452e420b9eaa082c25ccccb14d1082e65e803525da0b0435381270d2a16c48dc838f246e4cd40c783b715f6082c36c8a690f5a473a212c41700461c2c21244a9871e12cc2d882bf0d2a43543a144259e06368c2128a691eaa135c405442580ce3d548dc84b3084a3d9224cc4412a11105e353812705d60ad47c584172536189411390630dba13fc9a8925d0f1a421c3dc8643071e4cd2225c4d70b620e3c3329334884b00e42d888bf0c5214742124447806a0ffa07cd24301f10d663848ff08663086415f943081f30cc402884b123c215042a388b106b203e42238cfd1eae0d5c292444780a212c48f085410a8e13ec4589057060e0a2c1ab838686b30d6435381270662014425888b123c2151c2a08a6906af13ec24e805b0c2e116c1ab8b0a86b30cc427d8695279a0334353812700a20d621c3c2b51f16421c8934359996a12c400d946d23c20a0c2a395a92535027e1a2816f013d0cc601180f91f7e008c198868101f346e407c42118546112a07cc387095e014448480f9070e135c6d984af00a247847de862f09f6127402d86950aa23eb4142835f06b20d6c1c583910a9a110c13881d50422064c3da8695239a1e3c15f8406870f008c07c8695070e3d8c7928dc91a26345c14c803104ee024442788950b620e3c3149335206e25cc10c82c5000d0e1e01180f9070e1c2c7b243878d4e049c223811f096616c430686350c5e16643e48386888f008c07c8039088e12cc45f851d0e1611f66358f6688970a640334447804603e43858da2884b00c40ba8312874b12bc91591ef00b6413207cc279019a00e493d80f8871f00e42598527117d03e626b869505d60ad4891923726da0cac312822701f2207c36e4355823e4e5202fcad300bd08161418205259a0d521a9d1af01b600aa19ac4d706a61d6431a940886270d1446f8afd0626212a169c033068a25ccb0080f0858b0afc32541bd81aa25cc9f7890a82f7160c0af93b082c3136c2c785d8813f2afc078405f89be0b043808177013d008e02f83070516124c1398022826317e4a82409989e2011c04c405f80be0b14098413780760b4c9fd9481118504c619a8137017a04c46c38dd31b4a017c01184db02c235cc2c785d91abe011c98281a310b2221c0bd86391b7905ee34a863d0a4637643d0800682c302f409b80230262361c6e98c451b4a017c0cd80d519ca053c1d2903b1abe22041c78418828305846b94131826e02f46e98137017a3114623805f0046136c30981bd1abe04c46b9817b028106f6948805e82834a3c2124131808e161406a81a924e2215443a93990261017e0118137017a06f40a084db0b1e17646af817f1c0a384402f944f006a294c6fe83ff000e0d142208165088e2c448ad940c888f136c1a987590f8a17020a0c1bd026e02f40a08da51c221a5417f92f30f4905060de8137017a050420fc0351a8e001c34a84db0ae246042d382c11bfa38146f981cd1c7631f40cd8297083d050605e84931abe) (ReplayFast.packedGroup 6 0x135c6d9831d0a3a14ac7848c6b1e0d030603585a7018103662968695123618440e78142818303e403580d90182012c25891e10a8e415c0eb80c30d2a29a448d81908287012c5f5830306024b843b8857a818303e482b870b018201ac06192db09063ae2060c15301f20364035870b0b3a00c406192d901821594036850b03be050c2c1884d09ae36cc47b91ea8323073c21e415381f2415c0a9806b01b203e40c881e3237237042fb84e71ae2012c25881af23c1078e6ed8dbf1aea139c2fb8075035f14d481041918e16167402580c30a061a546d084d71b664ac403a85110b3616043c58a6919464d7a0a9c06b01864b6c28c40f9804603e403540d980d633b406c806b0096030c281869502a603bc0b0870b1eb63d646d084e70bee15fc0b58031011e1abc4234153804603e638586a7024e030c0fe8f5481b301ac0d785030d2a017407781af0186142a035c0f9041603640358a930322081498e80351a8e1cbc29c80070afa07341648e631c0a3cac7828153033213d416181e28593082c06c806b1526081498e82c9083e3842164c0f9041603640358a930322081429c82c9039a1cbc2c580351a8e001c600931d09b613ec34a8199096222c424e85b523520b0463e86c508ea1ad43ab834516c10b2629c81cd006a351c003931d1be639ac74982970665081603582c90a720812164c191041601ac54980d901f222e42d280cf074a39fc0a88dbc840b01ac06c820523723c62102c20b00d62a4c06c84fb237238a473f8dbd1f9a00c48818847012a0a5414c8c7d070e3d5a0c8c0f901b23b448dc806b8592036410584fb01f21a540c884df263a300417191cd1eae3c647148fcb0afa09dc1028e7f03320554167800719963f4c854917300d50b3e1de8155033213d42f982c32a55081698e8f5709be1a5422385cd000e3f340b682970882068c27a85f303d2222444088a111aa1c8c18a41918592036410583fd032236f47148f191f9613ec1674191841601440c8938b07e9064610584d71b66014425791e101f206442a880d9000e082c27d84af093a01448f084d71f7a18bc6d9803901f248ac7d680cf040a0c7c191827926da04043c3827087fb036410584fb0d2a03bc1fe8f1886630cc411943fd81b21a5410584fb01de3f2c1648dbd1c520b3e0189357059e0ef682b8fcc859f211c25894ca81df014426b938b01de4ac2164c0d901f23b4407c80d91d4e3224645820b09f61a5426b8db31f7a0b8c1ac851d0c52361c1fa840100620c4c00342c39106220443a8853276d036610580d9263a03e416182c9237220aa164d31d0d4e049c171882a85870364161870b263a1c1c1de81a6858703e410580d90d4e049c17184df05860b5422390570d2a4734218935c858703e410580d905861a9c09382e30d2a137c8e6857d263a01441fe8c1720ae0b2416784251d0633647ea442591c2222c46d81a30bee440c0f48e77088239a21fec0f90416036416186a7024e0b8c34a84df239a15f498e80510b9a0ff4164c4a723c214d416481a3070223fc4829129111e222c38585f71e02019c7ac816d29ba07a420bc6790d0e0f6423143fd81b24c7407c820b0d4e049c17182c309be173416788db11aa1a548e6857d00a212c48f0853505920e0627581a30bee1742167d4c5059d0b8e34a84df239a13ec07782e309010b0e161931d09710b8e27d84af093a105a161c4810d2a137c8e6931d0d4e049c27d850b01df3ef4257849d266d036610584fb01b2168c07780d90d4e049c16185a507ea20aa161c2e301de082c06c8a9309b603e41fe83811c0637c47168e1d058600c427385f7277e0a8c427800f218a225433c868704650ff66fd8df50aca37e46d98fbd0062057428e862906250b8e07782e301b108be3088b0a81df036429c80f90416036454981cd045e03bc27584db00a21a541c083fd094e478429a84250b4a112c78e8e610bee4082225c4eb006222ac0cc815125fe023c8e68009108e15f47104425841613ec06c80ef045e03e454981cd07020ff4253945f0caa435c27d849d1526136c3538127108e21344438707084a05448818fe10f7e062ca88442595261a9c0938e771d063a240d185f70f7e1844a84843b16150ff62758a9308961c2c1fe85a51eb639a49a38424889713ac78e8e6103461096a63815113950ff654986a7024e1c2c16191ab11ba5014a6387070bda3a0c7ad8fe10962066463e87bf149e0c8458542c38062237caf8808e845f036429c820b01b203bc11780d90d4e049c2d283f50bd508be549822f237235c40a98db0845f2a4c8dc8d711b8236c40cc85f722062204a9181311b4219846e340ef81b2082c27d85a301de082c06c8a9301f215948dc8ed501c624da077c0d901f246e46c140d98416415c06c86a7024e082c27d805101f20e046ae8dfb1c06316c7158e2d0062139c763870b094e383c8f0805b0a8e0bac1c39127056a1fa455640d981b21a9c093820b01f208bc1fa905705863f546df8f1b01de00c40d184eb25fe002438593bf1eb2347c74042c389d613ec02884b123c214d42a382c302d63e7478e803126ae211c385885320763d6c87b8d1f1d050b0e02891e10a6a13ec24e805b09d61a9c09386951b82068c0fb89050e0e21743858dc727ae368416c82cb05862ab21b8d3571d8e211c25394ca845f)) (q (ReplayFast.packedGroup 6 0xc04539908903710c060e7842b0aae0b3c28d423b840201ac11186bf26da1a549a893cd00e60da406c87e12876073c080842b24d5080603582230d7e4db434a9351279a01cc1b480d90fc250ec18181cf806e0a0411d83530225048603580370286088c34a9351279a1afc039936d01b21f84a1d836909be4df403f80cf0096020410088390ac2155409081ce8403033c035943b0736159c2ad81cf8a36046c06e8301039e080203fc03700fe0e348d7430380d600dc111869526a24f3435f807326da03643f0943b06d245141208347235e00ac06d837505f241da126cf550e163efa0dcc1b9032a2ba2123c11f0af108e67b18da308fa3d92111c14300e6008c55d8709044508be3b3878b0e6214542888576844729a47b142038a2e030206cc695097e299a060c0fd0a9501d6258822e80e701ac03a82bb00e61a54968407580d60aec035863700e6088c03a836d06c6030203ac07500d618dc0398a930446036452f872f00e5036638f9125258101d603580730d2a14a2039c4b100d601cc03a84fb00a200dc16894ff03fe088c8f086bf0f8e1ed4a4c40bf80a212c483f407580ea01ac05f807305a2331c27d869501b2080c13f8281085211da101c69509f60364214820281f303e412683032bde3ba2101c06b00e60b4401b95af023b13ec02881ff0962016c71340d980e602fc08e80d883231ed41d58406823b01ac11d819100d60b4408e40d980d601cc05f82230c6e00dc06c806b05a200dcad784fb00a207fc258805b23c202042a08c6325c250ec3da87ed075608e420341918f6a064203ac073017e01d4101806a813701440ff84b10135080e168869506621b0a03ac06b00e60b4427d805103fe00dc03a84b126e6047c8f082030102151c2a09587048e044c33f943a823b091c11d8407254e1e3c0c8407580e602fc03582d1198e18dc27d811d215a49fc08f8074823b00dc14086c705020d1c22e811d073902fe035807306ae00dc02890e70d6e130c27d81ff0d2a12c402d809b23c21504a1d87ed017d0d5e0398a2d00d50d3e1a78811102a2b321a7ca9f10122a82199c59114c50cc61f692c0864713ec02d849d013503e607c94f11ddd0c0e2fc85f11dcd09363008ef90bea3bc2103c5351f39078e54e8807158904e64098805159d026e984933106e901ce039806b20de031c97784df254e063c09c903080e713ec035803700e6026c10381e281370144a73855b0135081e03580371969078e03981b9032a12c451f8683146901ce039806b006e078c0a184fb0d2a10a410384b1078e0c8a0c8c4fb00a207fc01b83c700561124953407580a212c42bd91e10a1e486a039c1e300e601ac0288637069e0d7c12682410d2a171c03a84fb00a207fc0358a7d01b901d606f8727247101ce035803700ea01cc15d9144820300dc8a24075860613ec02881ff00d600dc0f186370c72088c34a84b123c202042a38541048a486c5478075022650eca4895cb0fda080c370842f020236e40c886b70b010c8e27d805103fe00dc04091e1047603f4089431d806e11bc8a194ce860701ac0a19291019d036627d805103fe0f1c06c42cf80325492161d18b000d054e02d815283c70b3c161806b006e0a0430181e285c7318c01542cf80d60b2601b92a0858701ac115c2bb0d7d082e27d81df2a4108163fe880f180d07fe3b594fa83fb510ca5a85dd127501963a0806507860f5454041e384420aec12c41418282001a0efc439086a1b820d7c75121050506acc81411ba1066e3f3860f106d05860b08bbf16462fc41e28bf8832330241158b211012302a0b0c43b222a2efa0a9d443261247820a1d1d500d503e6a76856a81df103420583892101036694992a6818322d4397407789d60dc203ac5410a8e0d5a037c01b091501ae03585a700ea01bc03591b90a7205840a180c1018639fc7e68f571e3205440cd8031053209dc04a884f108e225481d870926263f4c00790b70c7901d603780f900d6050c06081611ae614e46e9819b0e5e030c6d28c450b1615f40eb82f10096140c0a790a92076220425888b123c2016c2da854701b21062037c14301f20304353815300ee01bc2018f291cc63c642c1831d11ea3cac28e906680df054c07782990062050c03b81d701f203040378095108e213481d88f70322415c384807483230644a80407580d603e417880c10096140c34a8d271f9a402c26b8fbd256201d447a862f04e2328c2a685810f1620ba0c8d4f70a3a23d46728e7e81df01dc0a180f9018201ac06180a11ede39ac7ab84d71b660c7428e90e51ee101de0a9814301f2030403585030d2a03bc7e58f190d2a140c07780770d2a140c07780c31eae09dc14c803102d6025442788a10e123f4c48d884d11ee221c44a8cfd05e2012c2f994f729ba07fc28e8793000e12c4458833123c2016c31485410a8e0dd43b9845f170e20c41c5875a82a7050c0eb806b01f20bc4060804b0186140c34a8c451ba236f426b8db31f7a12bc1ac92b100ea0c742a88ca30a4e153499a805b21de35cc6e985810f1e1e2c142831b072205542f9818d081220cc0fc8b26828701ac06080f905e2140c34a92db19123b4426b8db31f7a4ac429393350f16239207cc0c100463efc01180c100d6344c0fe40c180d6169c011806b01821c2c0618f031e02030c6c786a7024e) (q (ReplayFast.packedGroup 6 0x18a4018829904ee40dc002800f04324efc74a897301ca125c0f683ad08760a4c587883080531bfc00c900f0272073c05f8fed1e5a09dc6ea8031053212cc16d8a971c7a4b9c0238311109e211c74a889510a6410499982d9032e00a400382d72a8e0a3205fc4af00a200e46968d31023e02fc30b86f3201a22c48f0805b0a82151c142845b0ee601fc2bd81af106d00668dc86ff1baa0064775813905023fb41f88e3d0dfe1bcc806801909110a066ea90011dd605ac02884af0de6403427d91e10a6a3e742448e3c848f314486740198dfe00640e7d1b92001006609c86ff201e091c69886f3201a073c00c42478de6403401f8d2d0501006671e8dd51fda05c4110804709da00fc6968d31005e40e495a92ff1d2a211c0cb84b3023e185c00e88532abe4554820900d05b20064895824707661dcc19f41b185e20cf40d843278f622c2a190c3451e510a0605f8281059103f60ba8320803312cc35080390032030407e802b0e56149c51e848b0af612fc3b993f70dbd0c86a20837a86271c6c9f841b189fa015c2398b1f194615342a8861d03620d3213dc4d91b663ef483691ef062643c2122c4d91b66149c2578fbd180200f4458827b241d004e259902923f241b4009803d009645ac9c98245209a4e9c1318c9d19e10c5e0d188f2862709141d2430f808e4d92181c219043d09a62bf816b0be65092016d08904d200b212ec85510c2223c12e4301800e0bbe0b78312859b410495f849a84bf00e46d9848f097e47ec876422ba6a60c6c0404139827208ac12f42c9896613ec35088b1064643b452190e2855b40a49d58b1f0c3a483213dd1fd00a21d548f0822f861e01442a88c6304923eb2115c70b027101d625887c300ea117c22a8322843f0a8413b91c083eb144c90d8f6d0a65078e3899612836316042a6882f0f1208bc269415da1e236ca09ccbc91ee102c642e806a80ff12bc58540618ff2005c102931d0e0e01fc030820d002e1fe484e86ef0f96001c00b8dd7027217e477691c522623cbc74b80310546057404a8847220602c471f41398f96001c3c983070516005c09c8eed088a05a40f18295058e3cbc01881b083c7005c69b87cb000e1f140f18f2f054629444928bc283c7135c31c850925a504e63e58007002e47140f18f2f124a0a8c09c832114a1018637780170ff201fc84e8707041a375c801821f0afe018400b90030f2607d4776816b005e49220fac7f9002e078c492846114a2001c11582a31e5d078e06681e280ff0834183828b0e0e135c3fc801704f60b3493686c303ea17e407c8c8b00fd07d635f863509ae1fe420d82c903ea0e54156427b8dde09ea164c4d70ff2106c35f81f5186218d44048395185d09ee00b87071a6e0834183828b04f614ac26b942d29e909ee38380171bae400c10f857f04f6018616582c7000e3cbc018806084f709ec10642c5871e4cd42d842ad8ffa2004616427b89ae425a0fac1f507b63012126c017049909c6474853c80e755d4012807284b712fca65424f82d60ab403b879326a109363fc8204841b1c1c00b820c80c31e74030424191be41842d6420594d20812115d22512421e0c91a422382f2575210fd0030be24022106c6ef1fa1082626d869b05761b0a102c6ef0e123dd2101cb471efd08063059544827304e452a8ac48133055404c41bb83760d92039c72700e5006600c820283eb204410241af8ece06ba02cc059248107c63b58270839f16ecaaa41b98d4a0b120a1c4dd0fb9048625981f082030c5c5a040ff807e3dda06dd59b0cad01fe268853080e71c7c8cb406b81120e8a011c4af1605005e03586a7004601cc10f801704461f0403f80db006e1a5411082bb20ee46cc92e82fd003a4f3408940db80d601fc16440d995ce19e4af3407f80d618e4039802302860932030c1752491005e039806b0d2a048427f807f00d61a5400b80ff00d629d400bc06b045601ac030812100e618dc06c86bb072a1d9c3f787eb2876073c0a18101039e00dc1208389002e46bc23b84b70b8e083428985170ae9018609084ff00e601ac34a806100ff1f9c533822a80c301ac115806b2522048427f807300d61a549e68a6706d21faca1d81cf024201ac31886370d2a0804035812109fe1a549e6807314ce1faca1d83330c6218dc06d807f004601840dc91d51576033c1a741b9922e158c167930280c301ac31c80730a7e13fc34a8a670046183408f81010bc63f2448b94fd069e144c03085c680ff01ac948806b0c6e18c409084ff00e61a549e68a6706d21faca1d80db039e01fa06dc69509be15ba03fc0db024213fc039869506d24f3403581b9019e0aec03f41b981b601ac09084ff0d2a4f340398a6706d200dc1638bb9064e136c17786d725c24c2c9e08021290a06e4215825081b701ac09084ff0d2a4f340398a670fd650ec1b481f5050209ec0898be9235e40f42a480db021d07d6039806b024213fc34a93cd066607d435d84d283eb13fc34a93cd14ce1faca1d833306d2040403f891703ea0d7412d41f5806e46bc9e085c7041207d428b85e28477017476e42018d7615ba090c06b0576088c039806b0d2a1afc9b69351279a0da4100812101b21f84a1d81cf0c6e07440804121840201ac11186bf26da1a549a893cd00e60da406c87e12876073c26f863726fa31f411d8121049e) (ReplayFast.packedGroup 6 0x415c96f86a102821f9c07e8157200237447b78fe91c7213c40be8847037d055e463857103e616dc6664141816e40148dc8fd281fb1a8427f905725be1f9c48c898502ea24ec17e80fd118e0f240cb819b1a2634b41458c5d188a0a840ab804481fb24643f3860d200237447b78d231fd238e40a080fd054229640cb8044830713c40be413989a2080434f40b780ce13fc82b92df0d4202dcabc8183034e403c7f88dd91c823a64150847b010e00bc8f68047108e214c072d35b092102de350859d00ce13fc306905725be02dc0c98919273a3fc46ec8e4114b614d427891ed008e211c42988c9059902de2ce82c3027212cc01c806709fe415c96f80b701ca0b640d28ff11bb2390452d934a834b13fc07282fd05f2001c350860d0fce06942618a592452065c0cd833906761c743948d1318ba31143ea83cb0089066e0db860d0dd613fc0fe845b0ee6066a0d2c6a107ee123205bc60d023e16540d98919028a02dc853913f0d9d04e603384ff0d42415c09c8fd303071f9c23281750db63334312847082eb1a8430686eb09fe415c3f3898508ca1b6c49d90a7033619740db87730e5a4fda09cc4ff0b3a1384350856d01ca0be417e8cfd1fa603f630686eb0fce0aac235958306e90396350902d2255019e00c924300cd026601894be80cf0064033809909660b6c08f80170c2e1f2407e8039096622fc28e91b901ca02f4385823881fb12cc08f86170f9200e445f85b10c6a18bc1c782db1f5a014462884a328be151c2a784cb27161cc43d68839105e040422d92612b8503968dc80170a0a03940508f631ede38447b88afb207239aa072c6f3002e14148dc8e3f1fde400c8048d3520722bec74b4099834e1c2c04c4067803203940338017046d039600c870b00cd013e00b804e81371bc47b54099802e2aca03fc6f31bad019e00b8f57009f1bcc7e840499eae45547144045950e024a00cc045001e04e40d38f7300920064033800f008a3d7200ccf73009e3af405e8f691ef63d7425680192756385c28e857f0bee059c9b285a9001a23c433d94cb09f63e1a033c03d017a3c4c7b4404f809e3d72024c00f008a01fc00780451ee636ac0338ebd02723dec1458f5d00921a8c73840499b563af405e8f69096201447bd816b0afe17dc2738ccf034e435c0178c6b108e492428e852111aa1e4c6d984bf098601dc24f8e170a6a24c402481f70b9e02ac0d287d90ef202641dd87a312661bc4a584099a1da09bc0ca8147085e026c970877307be3eb2033c045001e019c03fd1b91eb9019e09c800f008a3d747b98f7b1b560a2c05e8f69034e333c08f84ad0c2e17bc2bf802f02e231ac924851d12561e4c2b9805b00fe151c22d401989b20062022c04500ce004c07e4019895a0064156404581fa46e437e80fd01ca019c0078139198632fc75b8f6f1c22011400380991ec6384427a857f0be612b49d5851d02ce16a49b288f1001a532c0ba84fb1ee905d6708806b10ba21f487b9550808b13d42f9857f22e20114478868d1f2103f637e80fc808b068c2bf917102da23c447d885311aa3e444459305033a02a42e9869103d201149bf8423036903f60078f568133068c04484ed0be615fc999885510b244a44e4890122e2174c00386e322760264735404f91da013a072c00f034e019c37e80c71eae41b415c804f818e09ec01a8617023e32c425993932b26013c34980c080f3060c1aa40678dfa019c00781a70272039403c80fd1eae3adc7b785f31b4a05ac0ba89312456384408881a303ce423495a41759d6e36947b1817507e2384203ccf5723723adc7b785f31b4a05ac2bf8f57019e05d495a802f2766211c924851d20761e4c6728e6b198a0a2c3f290cf0c5236cc26284fd0966517c01c828b1e0a097c15386e71eea082c08e832304ea117c81b883104321b5c03c41759d6e3dbc2f9857f009636940438f6309da4ad442388d51e9a535c7ba40e5801e019c0d381391eae3d847ab8175095e1194662828b0c2e0394a9f41759b4a3d5c7b184ed0c2e047c16d8e11008e05c481c802f25fe39ac0cb942880cf003c0d380670271042e3b484a280cf1bf403380fda3723d5a033c1ed0dfa3d5c16d8da500ce3dbc0ba879f0216024c42688f729a2147442388c90afe03f42f68e1109ea0a2c259811f0ae615ec29a87730dce3dd416491191ec507b637e80671ede369475b857f021617cc07e400f801e4fa20dfc2a1037d07ae089811c83ab4f7c0ea41cf822217dc13941b18fe20c72060c57b0af2143c06040b1816245520d7c5ef0bee3bca072c05123c222c42a08326801f1c2c00740bf84ee18b49e2404988e6538c8b74019895a00fc246848b0c7606c2007c1390dfe003c00c80bf1fda3bac8dc900102ce17cc0098e3d207229ec02440bf9a620914a9d4049aa9e125a009c0bb002500a602885130a1e2cac0154019801e1bfc1eb880d029a060c74a800701aa23b479684b323f240a428e862905a5003e09c86ff201e0064014800f1fda37547758f2d039e09dc14c82690a3a0ba42bf803102d617cc924808726ae211ca6a877b109a221c427889510960a64134873f1a5e34ac81b80050436087428f81eb00920d0a007d1b91baa3bac7968031053240042bf816b0be609a49ab92490a3a213c4268793112a221c2578db304be50dc25f84c521da))))) (q (q (q (ReplayFast.packedGroup 6 0x400b84b30dfa377424b8d8d1b3235940b685fd017a373427d90571bc6068ca658881111a236c47881e9298a105ca6e4287819a49e40d2421da0920a1a0d2c929043a0002090c1210ee900068dc800082eb03249c8400182ea000437880bd051202f469086a7024e135c38381a51ffa1eb416242898e163daa133c2b500721a6c91b85b1058a031417383b4845b05e4ae941918596118425985b1058a51b406294a70321081e1628afb0f6a0f4a0fec5df152107ce30b80cd0072047c25987b70f92564c54b8119236e0b9c1ee919483db09fc65841758de2000405e8174800307cc1978001055a07cc1be405783720ebc06d822524a2101a000c2ad045a00e40f68057095e135c8ed86350c5e18a447a851d24fe48f415681f320ae08b4028810b0072033c0fe80290e62081c0b3870b1e1a3e0c70c924f0e724cbc534868711f200043d6889526a2002c14a8232840f12bc26b91db0c6a18bc156822d00a2042c01c88f5247a07cc06780290e6207f437c86f5034e1eb4160935083db07cc82b86fd03da099c7c341eda0ae07cc0f641fd895e4eac814805121da127c6288fb083e70ab4116802303fa1bf40f941fda0ae0ab437e822d03fa1bc410380231df5081e061802302d601442578e4b203a468428e8db3097e081c24f4023895e135c8ed86350c5e48f447a80510216008c01c82b500520a2439895910aa243bc18c80e90f0e06920fec4af05920ab437e86f11bd2135c116805102160b140fe87ad03490ab602887df00910686157827f095e0144085803904424514a61861b055a06848fe42c9895e032481490f127550ab6257805102164b8c14682e72c2a4b8418c90ee855712bc1139463097e32ea144c64125c6497a143c051095e44da140c4870eaa181a13dc7f9003109ce1d6910c810f1d4c5144057895a11cc2a084d700ae13f4043848c84df52a42dc4267860e1c34007401f803e0104988910a81cb50f4072424d8d36189a122d2c120ee157c217929e83970ad423686172af60cac17282e7207a072c8e48214842747941bb957b06560e5c109420b89b6086a0e5c35d06be185c3b9945882fb13e446981850395021e0be80868397082c0e5423985520fca095c0d5035204acace93a2846f0034938420b82fe163c7c984dd09f2150c3028d4f051244147cc8af88397137427c85430b121f6c49a820b09a624fc21c84a503960dbc311421d802e02f437e8dcc84371efc0d2420b8c0a506a100d261080d041687d938905ce0412085c76b021507f637895fc83e71bc480b41d38f8250d2082c10503a507b637a8018837f005c38380188337135c34c92bd089d017e0bc846105620eb40cd84050ea61f34352805e836b066413541a58d3657220bec49d09ae18d40be41a1898a12b49d2419b82f2543a0bed2d5088505d637e8ff882af1f6489341418042565209dc2b31f16068409d85868227132c24f40fd8afe3e42074c2b50461039655182bf0d36034c1d68291004a0894113830524a20db41ad8435152255d426187c72bea1b1206ec1c31aa60a1c65540b182da17cc05840b7853a0a7c6ea401d84424b0401b83b7003a037408992a0816b4bbc01b83e3031d02c60d18a77192d026e316897280f300bc1774069a0620ecc6314067868a05bc074405fa71a4ab2024c05f049a012202fc05f0e0e012202fc05f1ee61bec024405f8e120122027c0c700f1012602480bd00d2013c00b806720ae026a027c04900ce01a402f804e80ff160c06a922723c616bc07580f1089a0de4457886f270901a6385804880bf1bf4024404f817a415c7b4404980ce0124063804f034e017c063807f00d23d5a03fc60f018e01fc7ab404f8092031c02f804e810f127ca3182e2809f470c0248067009e031c034860f00ff4604476811f096632c49c9902904ce1a4c142904921b9013e37f8fce8093019c0438049034e36947ab80390c1e331405082c5245e16c425987e30f5a3c140178629117e20d428e8465060101260248087002e01fa024c08700ce012402790c72b15013e0248067016a0b0a024c087002e2acc024808700ce183c3e08465166220d43f1804f15460b12027c04f010d01260438067000e005c96f9057009200e491785b1096618a445f851d016200bc14e8095108e214c05b915505de381205bc02f05de3c92058c02f05de3cba024d057000e0a7400b92df07e6211c4298fd100923efa043c087016e02c4373900123723f3a058d00323723f42043c0b7010e069c80786ed2021021e05b815702ea053405b806720ae4b7c0a09579010e37546af8dc91bae02c46b94087810e03f495a4087805e021c8068fef1c7e3a5c150809508f613c42c180e529ca211a058c58308f602c20a0c0b70282001c05b806720ae4b7c0cd4175816e019c82b92df02fa001c0ba814103370a748f680fd236105f605b80670c1a415c96f957908ca429c0cb817d1ee63dd47b18e111cd61a3423d84ef03364cca0bec0670c1a119485381972af202dc82b92df02fa37546af8dc91bae35cc278920b08f61a340cdc33710a905f6033860d08ca429c0cb957925be4ad442388532076489c74b920b1be505d605b81579eea1b9c7b94141aa7a375207ec84710a61bb471e91551fd903968f6884710a600bc0438fef1c7e3a5c23d804701c902de05b80670c1a) (ReplayFast.packedGroup 6 0xf560008d2a87a7000468843cb8002361a1e4c0011ae50f1e0008dd8878b000469c43c3800234da1dec0011a510ed60008c8a8757000462f43a780023cb21d1c0011fd90e860009006873b0004807439b80023baa1cbc0011ee50e5600084aa871b00047ab438b80023dd21c4c0011edd0e1e0008cc4870300046e8437d800240021bcc0011a450dde000900486e300047ff436d8002374a1b4c00120150d960008ee886c700047e7435d80023efa1adc0011f950d660008fcc86af00047e9435580023b421a9c0011c510d3e0008cfe869b00047e8434b800240221a3c00120050d0e0009010867f00047b8433d80023ada19dc0011ddd0ce60008ee6866f000473f4333800237ca198c0011d290cbe0008e9686570004731432780023a4a192c0011d210c8e0008e98863b00047454311800239aa182c0011fdd0c060008fea85f3000479242f580023722178c0011fd10bbe0008f6285d3000468b42e580023fc2171c0011e310b6e0008f2a859b0004782428980023a9a143c0011e5109460008d92849f0004797422f8002327a10ec0011941086e0008dbc842700046d242038002311a0f8c0011c7d07b60008dfc839f000471d41cb800238120d7c0011c7106960008c5c824f00046af410d800238f207dc0011c8102f60008e1080eb00040248eb68003000406180fa80031bc405e8075002e000471840bd8e16069405e81270de2043403a8017035d069605e86f1021a00dc03a8017000206947af40bd817a1bc403a801700023f1a093c70b0de201d400b8001024e4c747af41278de2072c03a40b5a58241dc05a822107de080c128410d821a03ee3788075002e000407d410d839e04340938075002e1bc405e80011f8e3c8482b80311fbe0ad412741278de201d400b80011fb2136c09341cf80ea4c7437881cb802e00046e2410d821a01d400b800105e906fe2368212821b000405e8075002e1bc47e3870720ae04347f341278e0e086c7f3410d8092185c236957b037e0bcc03a931d019a1a9c0938017056a072c19582e724ca04340c981d30f8208020dfc001009201d43538127002e373c23695f9120e57620abca292321050e0cc92fe80ef00d4a0b40758e16000437e81431b861a1405180bd1f8a01440df8ed720ae12c47ee85f7034601d478f930b0222423a03ac6fd0002050c6e18685017a3f1482b8fdd037e3b5c275803100ea3f5c03b80e709f6003433d8fe280eb1bf400080bd1f8a049c0ab8fe5039e125c03a882c839f000437e81431b8600c434281bf1dae02f47e290571fba068c2fb84eb02d20a8c97f90c5001619e457e41bf8dfa00040a18dc30d0a02f47e284eb1eba033482b85bf1fba11e40df8fd70bde05c41d081570cf248747f241bf8dfa00040a18dc30d0a02f47e28f5d019a16fc78f84b128da415c7ee9101092e5134151816f068a408ca448a2e82af000456341438e161bf4000868502ae3b5c05e8fc500a23d7406484eb006a415c2588fdd00fa17dc0d18111028647dc0b38b07001a079c29a8aff23c23f8a0a1c6fd00023d7406480350d0a055c76b80bd1f8a0144258807d0222415c7ee85f702863f5c3d5944f029a23bc74241578dfa00047ae80c90de23f8c38381571fc906be0eb805101460234000905709623f7c0e7930a834b000476c80cd1969055e23682b31a650086183828b0041025e5da8b17012e2a22032c0c909ba41a202ec27f006e518415794c322890006032805d037e0002032d05700c900a627d90ed0caa0144257810b23c200e401440658dfa01740008017017a54da014c4d920524eac31d8029045e07c202ec001002e1bf403284970186017405e8e3700a212bc8f08c6502ad019600091d50002005c02e80c30dfa06940328dff017a38dc02884af23c214d414385fd02d6319413c80391c160cb41518847109a235447b9057023a391c273857f048209a4a6e85cf1c9a14743c987d908b2097c4184119896651b417995f92396064a02ec2890232017402884af021600048f0815784f200e4087811c82330174257800109f6005c02891e10a6a01940d282870b3a1bf424b95dd02323e7402e8051095e042c00091e10dfa09e400b80390e0e13ec8939057023a1fa480f411989f613ac2ce80171d5a415c1968ef7108e06bc2bf88d502ae173a02ec00123aa1bf40008017017a3c9c00080170dfa069405e84eb050e019402e803126ae211c429903b21ee3a3442788951d8e19e43438d1f092e0a8c7c24065850e167437e82790002005c01c80cd03da12bc02884fb0216313491581191326115c087834b092e08740328433224d07b606681ed0002005c37e80bd04f21c1c0f98ffa850f0a240008017050e12bc8dc8a970dfa000400b8051095e042c8f084fb04f200e43839019059304743f49276850f02f400086fd002e46e47f9411d8a8e04720d2c2790186000400b803923720a1c0ba86fd1bba313c6b2808909d6069402884fb20ae03843ef8de30a6a151c6c6857f0702068c482945b10ba00349eb870725660b646f5868b0dc21fa408ed161023906deac9959480430bac35084ff27ca0082087c2b1074e3e2a010c4ff08c2033435082b105d656547c58325004a00843128225074e4584372903d036e043c2ea8214855b068c5834287850e0a268ea8000850f24a414391b90186)) (q (ReplayFast.packedGroup 6 0x58c01c801700b6010c1de83a107be021427d80e10df60da4087811d0fd2449a016c8031a3e00b2042c05b005200848dc816300864ad442688f7108e214c42788bb1222005c1d084b3011a0c049999041032e0b640428195000e0aa43cf8367098613140a38145073e009447e83e7051a00641a282af05b5021695a884710a60c0482082d92666065c1ef83bd004212cc042852f08ee130c94991db0c4209ca042c4b30072122c26184768087005c06c804307e20e8a021c0850085036601080390966468428e848b097e22a40704043a34217cc2bf81a309ea0f741e9802f256a28e4290851f2492211c00680430f2a23542ac81f70d1e09c2042c4f5008e00bc073405b805200848dc81630966023400b80a306f20df41b883f3005e28e4047800b0082011c42382f110a6038402d934d05b203642a892e11b66021426184c5032a0ecc51d40d9811a4c2c877828704ea4d8a042c021011a028c6d984c51006119c016c0cf074900a60168017004222c404284d9005232ea042c0e10a6a00841fc801707960db41f1838102ce13d40d185f315360f241e5838109ea068c0fb88ff2252493c28e8db3098a45c4003890510ba028c156934d02220b649158467019d00b61fc8085005a00848fc801701b207be19e81758dfe0e6a06cc51d002e03641d083a3061e0df206cc017021d00b601084b32052136401c801704f2434c0ba80c9000e483c824802d0e4209f4ab981ef01b1021601084b307f2005c17a804708360f2c1c0816706da021413dc27b0c31106e17a804706da0fe41c083cb004212cc01c945b26ca47dc29a851d0222122c2b98577097e1864410912687f346e401043298d124cca17ec01706c509860b488fc842b235442985590d160852034c54500d1095e23a81f914dd07ae0fc81ea83f7001c0fd829f059907be241845f06f9008600b802082df20a407c414fa0820b6411c40f981aa053c0cc825680d31f9c27f86e1127656a423487732a6100860348020810b516c99c8085265d008601093e9071900861ae836301f2086c130835b03de0d5406691d505c611f4153816f23da001c4238d1f004240ec19b92c706b107be10d826109c200bc0238a3926020d640f7833684c30d8c1308355019a440400391d505c611f40b74261805e011c278816314724bfc1ac8197118e2b1c1ab421589ea068c2f9857f0e464d320ffc4410f3e0f920f5c0070fa611d4241910883bf011c278832501aa053c0cc90c1002a215410c887526460a420c0c37119ca0c92087c6fb003103e64679217097e098206cc61901f22b0a050cd050df60f1a034c10f00d20d8c171905706b20364024838d06aa028410f40d9a0ae0d641b182e3054e408c19b80e10a8e14d431684b107f213ec02881ff08f203641aa80cd023e51b490c91612396077c1d495f906b6001c120835681b3408c19b81631472191c005835b15fa40dc0038275030203620efc457019a047cac9861327be08520dec6fb0675043e03484fb0926028c194847906c6086c17184b120ae03843168035196600cc1ac853506aa068c087838d037a0d6ca2d94cb0016223405f41bda906118c0038337085a06f2087ccb30192043a0a9c41b0849043e258805b09f601440ff81532b2a043c39a41538d42415c25884fb00a207fc0038553068a2d8c42f81df02a502860058a3880d307ac8ea80a10092028c028808d09624c2c02d80e109f607fc69680688143415c24380e10092028c028808d09624c2c02d84fb03fe0284034c06925c107ae27d805103fe124c194803701c2151c0f580698d420bf403490f2892303241c044878e060062241c79b0f3e0dda23ec62d05c50a4e8ea832a83071a840c18846847300bc06a812f242a20ea0b7c2eb0d420a9c57e823902de0d1410c884f0526225445d839f000a0f9c13a879b24060d5a23bc3ad0e8d11ce8ea828888e3147447a446b90c64c1a232c27705f1118e26e87ba88bf1e741ce4459864a1164178443f865e4c0418240f3975e03cc21f445d867a116e376839a886b4bc4a49415582aa05ac1e44419a2aa1064905441b8332106a176c2d9032e10d2082c10505d90686a308307051609fc0d08fac88b300bc980445585961252011c3070516008a202c007080a5002228c6e706c5113e0cb839f1aa5113689d8006801f1bdc007444b8c12012203fc15b00fd11262818614813f0a8c04f442f933210ba223c5bb0fc900a66008028801f0c1c00740618b8a0182009c0c30025110e11292e2849b137c12642238b2e088a04fc02f013d10e663984c884b3135c221425584aa49bc12c443588ce13443a64433906e114441c44318de60e5a217c69b056a53349719208865b0b0c1968006885308341ab442581c60d92033c2a311be213c425889510c61c5439b871300cd108e54a88ca80cf00c4033441f88820a5c18a441b83460c9a20cc19906390576818801da5820ecc00e40b782ba3ef2000c001016d0c8600083208587000416141f9800207e220bc00129e510360008b2e88030004200432980020ca2205c001117101c60008070881300045c844058002562a201c0011a5d0ff6000900c87ef000463b43f5800234c21f9c0011a49001e000800687df000462243ed8002375a1f1c0011ba90f7e0008d2687bb000468a43db8002344a1ebc0011dd9) (q (ReplayFast.packedGroup 6 0x9dc3278b7480ff1bfc1fe4069800e094419a83d0805b116c1eb402980fe546a00fc01f0042013400b802d074200a4198801f004201a41f192c710f2047c02480cd096646e4ac9805f109a0e9caca832c80d3007c2258020805b008400f802d009b012413c875c805b0fe4016808d0052007c01080a300d2001c0c982a90d2e001c00b811f0092033425987df2b26028402687d309062c1404181d5041d0286179804880d3007c010811f0092033425981b680bf1914024404385623e2a016c01f0092007c01086090142008400f927b07f20084014801f0c120e041e4836d20720bd2014c01f0092008400f8043004212cc010802d003e005c8ea802907420e9c022d13106fa0fd4183828b023e033465880c52432472c1d495f9000e09041ce40298042007c014861708da55ec183828b019a00f2014c021003e49ec0168021003e023489880170072047c0668cb12b26486409080c10bda00a402280070fa60b0c2418baf0cee2b32022d13100bd00a60668cb1060e0a2c89883f300520312016c01f005a0122021c4ff0b2a06cc883860d0086031201eccb123964652016c01f004218fc101824b023e03342598cb1018a564c90c8029a3961b5200fc03d0052008482b91b9003e00b411d814105e100b600f8021237200f40168017011211ec023804507360ce419e85650542057c2c18093108e214c0a74045803e00848dc802d007a005c014804504860cc4188870305420c8ca43860b0fce060a022c37d07120c9407082a103c1007e0149057005a005c034802d021e011c278803d028e00a42ca808d005a028c067801702d6007c0a88045074e00c414c809925fe211c0cb885322da410416c847705ae095a022c147007a05ac0a880290b2a008425982a1290e0114423819710a6410416c847702d1007e0a3803d02d613c401091b9011a00b405180cf0052054486b88030442211c003819510a6110400f81b1146505a606c800682a300f4016814702d6011c27880290b2a005c1cb802f25fe065c8b686fb034d051e010802d237204961c4811d802e1bfc1be403d805a005c01e81ee821f0cf400b8174807b005c016802920ae00f4034c2ef0dfe0e8a01ec069004212cc01e810f008e13c409d811d17ca049209dcbe507ed047600b84f1008e008409d93ab0a5e149c28e802909b2141c81484ff24a61a7c30e84d31ade15f416c811c82772f94198411d808e13c405388552252167408e82bd000e10049cd411d88f613c40448047014e215445291291f6e053485e410f808e13c4034803d17ca0f22034c0690052205c01040858dfe084a034c02d0426005c02dc6ff07c5010e2ca81c4807b008401e91b9067100f601484ff0042415c8dc82f107020fcc1bc84d923f2205c293852f064a1a7c0b7402d807a010c2b2802900b60ce42c1802d002e0e6c0449057047611ec02382eb23aa0a249b382a70472211a021c03d004200a4183828b002e0e6c1da8085098a01a40de403d805a0234014803d0086001c205810f023a415c0a0411d805a00a401e8043000e0234205810f002e090c19882a9290e01140cb813a821f008400b80f300420aa4049884710a6415c8dc82f1194e0c92021c03d005a008401480170086043c1988243023a0e8a087c029005a00f40219057021e05060da831c821f00b4014803d008605ac121810f032e04ec9b382928277090c423885320820b641f586fb0645043e02384f1005e4bfa079d1b906f903860a68151064a135486140438042415c8dc8458807b00840148d1f000e00b401e816b0b3a023400b83070516415c02183a305d20aa40429487098a213c42680691176221c17288fd089e262a021c021096600a468f8007005a00f40b5808d002e0c1c14580d907ea02142628069073a1e7402140d982d6167404682a90f3e521c022884f109a065c45d88f71aa60e7c1f281dd01e500f601680210052347c0038169011a005c183828b20ae46e4178837d07e60aa40428093008a1314427819700d222ec6a98377073e0982016c021005200b41da83cb01c2167c26c8507007a005c183828b0a563eaca0784150f0246fc896402d805a036408780210b3a167a087c0d9005a00a408783c8823b0504a15410f8332005c1f19227207623c46828913078d038626c84ff027503660108929002e0f8c016802900420c1c1458203010a131403483c70f32059c82b82f50966347c021406980d21fea042c4b3007215b424585070d39010e2ce8195000e1f4c5208329088a065c5948d532216109ca0c83930d9d00b6010802d0085016e01484ff0f520082021d1b90b3e0e02016c0210052005c25991b909220e0482284d9152e15b2014c029002e010c1b2839b005a054c2b291e705420a9c239833c805b010c014802123720ce40b88017073632241da8365096600e495a884f108e213448888f7264e0cec02d823b09f60384016800705521e7c1b384c505920062016c021011a028c016405b86ca005c1cd88c910a615fc27a80210112011c99994d52082065c34582d900b6001c154879f06f60d9c2e484bf23e9016e01c801708ee200c1d684c322ae483a021c021237212cc01c80290086054c02d832704d60dc202dc08d014607340c6816302a625ec010805b2342147424584bf042a211c95a405ba6320c92021c0290042) (ReplayFast.packedGroup 6 0xdfc01f404582ee4e84421403f88a20082013c2af04423d3c1db80fe803b05e4aaf93cb075a0adc9b88b3d044613448ba814906920b3a00dc57f1a990026022802f0012006c013801d053200fc1aa8163012a211c429915506b900fe022800906aa006c00e8299004e0024022802f02c60254423885320ae014200ec01d00120b8a00ec04500120d548a7822100360114013904f22aa010401f805d07b608ec17480370dda00ac00e80e680bb00fc013801b060e0114033905700b9019e1da8c8902ba117202ec2dd192e0f7c1de815d0dda0382028c355192e0d6201fc0270036482c8aa804502a6415c20c823a804f007c013401b803e006c013c0090699006e004804500360d52011d057064d006e01384f705160024017838d00460b8c00d835d26020cdc01f92b5080a1ef41ad403f8d360ad4004802f26020cdc0238163008a02344278847112a22ec4299041260a029416c8359032e4a6c07480d30b2a009410c839f000e05141518345032a08d41f384db2685006e004802305c60d3c0b184f7008a00bc05180510962415c1ac81a3056a1a6c221803f10aa02a498282d900164a6c074801b21ae213c423889522060cdc06983b3000e4b8415183452426020201fc359005e46ac43a92b5080a33941ad8105066d008e0048163008a023405192330046001c01f835d00a212c482b930b06b204440d1934d10aa21648d58875110e4ad467281e706b60cdc2f6883c807f48cc07b4023801248cc01180f706b9008e1dd8045011a028c02884b10045009e0048450804701749854009807e48bc01f801f008a02340518027008e0024011823a801346e40138047007e007c022808d014600241788023a47a008c0674009804e011c01784b3007e00e445f851d00e616c4314869b02c60024020800b003e011404680a326ae06d457e884b000e218c15f806701d64eec072811121de0c6403e407385f20a1c82b91a105b5009e03984f7007e01140178027051208740b180d923720cac143935725fe211c0cb8853014e0b6421c402780e600fc26b8045004e0ed464485b1096600e41c782c50c5222fc0cd851d00f21bcc00384550679009e8dc8073016e12cc01340b7807e01cc27b80d9008a023403384b3016d03660b1802f028502de01f82bf15461a6c03984f709ae007c05183ad2776039414882d9004a006c11380a7091a48dc42a91ab256a0fcc12c9575040e008c2ef850480cf0afc551818d07ee16c416287b5075e03ba013c03f0d36058c27b84d7008a00bc0468007032a1014151834500ce213c42388bb10a640ec85c904f014a029c0cb81d905b20f841cf80e9004e0c42039c03f003e01141eb8385078616c491784b3007246e4314824f117e0d1c28e81b5234201e4197834b000e2bec99b81fd040d00fe022808d01b616740b880730736435c0da88470662214c05b803f0736039c1cb801f0966038413f82d9055e4f2c8e881a1228a0654a2e842b14c102de03980450736036c86b884710a6039c1cb81b506620e9c05b82a301b2001a073c01f07fa0b7407040b780e6007c1fe80450736036c86b884f074e13dc4238853033a212c43188bb112a06d419883d5080605c42ce802f011a03640038195068a02dc088811501c20b8416f884911a203cc023933301ce065c0ec83a122f2354a079c4b307460e549158fad063e2bda070d34d20820e8482b83a281b312cc00f82b1075a2a5c233829105b20aac82083a2816f078c186871480e7036c373801f008a0f5c0da832f21ae211c42983c3070a00bc04680a3096600e406c80e1019e02dc18284f1008e410499980e705b2065c1a583ad00e616548ab814b24a600949d4848a816f007c2599057016e096c1a540e181b2007c02283d721ae211c42980e106964d3407e82d90d16119a070c0d9003e01141eb90d7108e214c82b80e10609036600f84b3008a0f5c86b884d11ee00bc00391710696415c21f80d90609038682082ed2665036e079801f23721b9c1a340c58a4e49a2010c021069901ce38b8725076e01ca037caa3057e1a6c293805900ae494c99a91bb044e10d202bc2bf0d3614bc3da81b900ae0894250835080b30afc34d84d7299a036c0374045808a005c0248307051601641e1834d09ae017c2d884b300720644245824f0c52042a02cc049019a011400b80a3018a016491e805f009a141408f84b3237216c4183828b056a099c580871f0f924df430b909280b3031408f8049019a011400b834f021e0d74258905728da564c90c8283056a1a6c217829100b2498410680e109c650d41ab410f818a001c022810f05c60a8c1a28049019a005c249864f084651ac253946d0aa6197c15a8bb4821f0d3c024811f060e0a2c06682c72b7503160249101008a03141ad810f094e12c4209835c821f0124ade811f060e0a2c06680170e76564c0dc87f703a610a2062c04905961184880811f060e0a2c066804d0b6212cc0c88cb10ece0fcc3e483bd294e074c0b885ed0afe0f14095822d07ed011608786e700920c1c14583f506c603343ae811f00be12cc06283a12b262a5c1d380450662408c17394c8821f043c00f83fc821f007c0248385069a017c37d81f30685042e003851d00f10386183828b09620144a36810b2395030637383ec81430b5410b408386c2087417482850532)))) (q (q (ReplayFast.packedGroup 6 0xdb401683cb03460f242bf84f70112003403584f3256621744788535192e45c41098007260a02a4999804105b20bd4258811308cd0036004801d0436007c23d82f509660034028836d23ee516c9b281110a6a14747d682472b2100fe01d801d00120144016836d0b3a186403083c6805b007400483c9003a0024028800b005a00ec01f80458de6084a01fc69b0012185c10183ef003e0ad42368443007e0b9c219877306ea06b4afc403f856a11b4922403b80120074b06800a805b007400483c70dde002a013c3c102b1007600e8929003a009c98e8362804f1b9c0054023a4160124071401d804e012419e80230d4e015c19f803503460e1c145801d000e002c27b859d05824bb40c7802d01520b64118838d076e0b12016c69b0be615fc0b98387051621644438901071a04c42e985b1058a069c3ec93370d59008e00e80070092008c1cb800b0d1a0cf40168073067d00b68b880fd11e1008e005801f0dda00b4058805707410076011800b003a0b7401d913b0092159402b8cef06c900ee89d802300ae075c005801d02a6482c42a88750046015c0eb8153082e007c05190a906620fdc19b922f096601bc8fc40278de6002a011c00b0dda007689d8075001613dc188858301aa56fc43e801d072e01ac006805c803b0c441c38023067e33bc1c682d909660162005c01f00120fb4005832f2276007c01d83fd00120fb4003801d07ae002c900832e803b007c01d83fd004e0d2c00e824f00120fb40d185f302da00fc1c58441052e511c4418881116e214c9a682d9058215a4118403f803e00ec1fe8009263a0fb201dc01f004e0d2c00483ed00760f5c01f8021871624a4010403b803e00241f680450c120d32013c01f0016009c197401d803e002c197801d004e0d2a00ec03b003e002c197800907da013400e819f02ce0f5a00ec01f00160cbc1e1838501460e2c01f83d7003a1022026c03b009e013400f800907da41141a6404f8076007c00483ed01920136353801f00160cbc1e1838500120fb42ce80a3071600fc1eb8177003a0ae4110912f000e13143cf829f23224bd45828087223d00fe00f800b065e00241f68317089900ee00f83fd245e0d32005c01f00760d2c00582d919dd002e00f80d502b600ec1a5890b10f2216427a800907da002c2c18089229208dc25e400b803e0d3400f80d502b6093c01d834b121640ec440887b112a06a427a803300120fb426c803f07fa4c7425991db00920e2c31483d704ee17cc5c58cef03d2002c1858232807f007c06a815b049e00ec1a5890b207623c443b886300120fb49938343006647e428e924f01e20f5c1a2804f000d00ee00f8583007e0f5c82b80f90609009e013804d09660082013c01f007e0f5c028913b000e05b402b879f07860e14353859d014600ec15c8221012e49a4013838b08820a7c0f5860b014a0f0c1c292f5098a45d404e876f09d10296874911f0eae07448ba81572211009e00f805107860e1413f90e9223e1d5c013834c812f088402882b9007644ec00f83c3070a015c353859d014a09543aa8096814b007c0228056812f2c64013c4d9018a45d4013404d803e00fc1eb80512276001c02b879f0d4e167412782a5068a008481493ab120618a428e804d056641245db404d849e001c1a28033054a05b43cf838b009a110425d83e9117a16ba013c633004d01ce3738057a0ae008c02883a300ae01cc869836280e7008c034c01f08620ff202bc023007e0e6c02883a700ae44ec003836309b212cc8fc91db12521474314839704ba039a02bc023007e0e6c5708330804700fc028806900e6008c2ce8481007e01440348057263a1bcc19e405780a201a4039931d00ae1bcc166405780a24c7403480730046001c26f869b1a9e007c051834500ae0a5c04b838d263a0e1c34d82c10d5216c41628335081a51741db8bef052219bc1474097a63a001c14b838709be1a6c6a786a9077e10341c685b1058a0cd4a2e83b717cd015e0118007068a014498e816d09be1a6c6a7801f00ae110404b40578046001c1a28051263a137c34d8d4f003e015c04bc38d263a16c419a945d081a025a02bc023000e0d1402884df0d36353c160801f01460b74023835d066a11945d58bb102022dba023d15510aa1b0c45b95a48047014427b82c10d3644ec052801f0b8a015c02080470046160c0cc90a910f22164054920b05b2175c11382251e924c74177402380460c7202bd13b09ee007c051813b17ca0cdc2598059263a1aa48fc80570589029601f82890aca415c0198671047501ce028803f003e1674051806680d31a6c02882c1003e0f0c1c2803f07ae1674051931d006a294c1c5814d00ce093c01084b323f216c4162851d00de18a49658007031e0a5c22082d3068a0edc5d880d104da494414740678582294c01a931d016901765f2831080a3002482b82f5008e086c01f83cb02ce007c1f684f70b3a2f941e480512c1a1654004905705ea12cc00f83ed24fa16c4a2e864f15220172028c009003e0fb427b803f0796415c17a804717ca0f2410d84b302ce080c1f7859d00a20f8c93e85b115f651742ef864f040e01760ca806880a3002400f80c0809b001c0fd879f02e60d14359890f10c622447c440458dfe0e2a01fc04d004200fc004821b09be114201fc0490012086c0659069008a) (q (ReplayFast.packedGroup 6 0x3c419b80d122d239e4131835b06b24b942f98bec8077225404d803a801f001c1a28165006603b43eb8863109a2214007403b8076007a007c01f00960a5c220809503ca086c0cb80bb20b650e42d3800e8083072405c40238dfe0bf2010c6a7090d002600481aa803b008400e80110436030c024835502c6007400880c30046005c1c6802104360d8c1508093108e40ec21e81970082001ca9482e30087010c1cf83ad02520cda021c0110186005c1c6836306064ada020c011004610f40cb82ff0042007400b821b01860e341b182a100920d54049884d110e213c45d83bb0882126489585ed073e07fc1f2835b0f2616f409a818a807f45d48c7403d8de60d32011c01d069a1bcc00880c3003a0e32010c01d00220084011803b8b4e0d8a011c01101863552010d3870021007600880c30092012c01c91b90042008c00e80bb1f724e7c26c906d20b651d411f802b0266063a00ec01100460084912801d0072030c024804b091254a411082ff087a33b4895802b07721c9c06f402d873617cc1d040238072008a010d1f900720084011c4b3117e004406180230de601fa011c3970dce0e2a010c021002e0f8c00880c3010900862598011002e030c02481ef005a00c400b8039091e0c4c3148011087a065c011801d02d64d5c4268887007617142f981e70222008201dc011009600c49ab8847207610f40cb86a105fe00e4061803d067e00eca15850d1add00f6008804b00624d5c4278895087a0bfc01c829904ee08cc10c802b2ada443201dc01101860cfc0e18310805b004406182cd002e1bfc1d34023a37200440618389023a0032010c039096622fc00e91b9004215cc2bd825f0a95008600880c3009209ea00ec01d06de0d7c00880c30096046c1428944803b00442d9804b01864894259811b128a00742b9857702421fe43058018803b040c083837306d60d7c01c848f04924f0200dc205002e005638486fb072d00460048011017a005437f810c802b002400880bd002e1bcc0f8401180120eac0d28011024e0054086801f0072135c2d884b3245e18a424581cb0a3a01e400382c50d32135c22a4015801200540e591d50dce07c200ac00906a6002400a91b9035d0056004801b0022049c01882a7002a05ac04a884f109a244447b801d000e1e7c8b881cf0dce07c468280fb0d72466428e84bb2aee50da00ec0090022049c1538031002a05ac04a884720761b9c37d81f101f6002468f80431a0a0ccc20b839f025a073a00dc00909660d4a008c0c9001200441a94015801200540e581ed00be0d4a00ac00903da005400480fb0036043400e91b9003f00241a9401d80124c7409381a5035e00740038241039e1d741a9401d80120eac0d2819106a5006e00486fb01f5005600481ed00120d4c8dc8009002a0d4c00d8609024d006e00483ab034a023408c40158012005408681af08da03341d581a500ee049c15391ed06a6211c81d95f90c2e065c01e922706650056004846d263a03341d581a50c2e0bcc1a98191007a064a006c00d068d000e036800300620cac98b82da801b1bcc1c48009018606ba005c29506fa0d6c15084210701002600486ff00150026006801f00120fb400f8020801b1b9c005c009001a0f8c004801f07da011400580090702007c1f6820b2c0d0036006801b263a002c00a92430672007c1a38389003a325c8aa802c803b00540058389006a007c1a382dd24860ce442a885b10ea2284160869b003a001c1ff81810066077c011401d84ee107a00ad40b0452062401d86a90d360b0400e800702fe06140a6931d09be007c0518345002a0cbc1fb8311052e110401f804702a605f418e40158312001c1a28033045200ec34d82c1003a05fc0c2931d09be028c0cc803f002a2d5c8dc804116c207e41ec87bf16c900561c386a9003e028c23f81cd0bae05f410c801505dd010623a893d0f7e1b145b290fd079a4de45af403f852e11045ab893d176100ee9658109049900760c4800702fe06140a6931d09be007c05183d719120ed419e856500660d1416e829701aa4a541b2858902fa08ec8aa885510c20b0434d8159008e14747cf81f88037006c1598068803700d4005837d09ba027400f83fd019210c2006c00d0036002c1be800907c60194034401b8076002400583810146007c1f7820307da13dc00d803f003a082201fc2bb0e5618c4af9401d848a0aec34d87c50f664e5c39890a51f2649a4282401b84420aec26d820307de1f2ca1e81b900360f24852801d007e3eac2f6861107960db411e83c6807f184c0c3403b826e007c051906f018e019a016c3710047415c178401da14a1af4852943b04dd006e39587190c620702006c00b050e46e4171400b8076002400e805106da00340d4812307de002c27b801f0b3a489c43c887510b223fc00d83c700460ad4677803f07960334016403f8be61b4c61e402d88da185c8f281bf0326509c0e987c1294e0802011c0090046084a006c009003a00341f1805106da00b41e585f30afe00fc42a91290082059c2d4847104350106004801d00a200341f183c904060fbc00f80a30a0a2bec10d403f8012007400683e3007e01441b6802d0796068c1e4820307de002c27b8c97042602a499982d905ea12c434d82b5088603a494d83b3155a151c595400d80161a34004801d00a2) (ReplayFast.packedGroup 6 0x2c0078001000e008c009800d003e004406983ad0d360afc1488025015e089c3d38aa3018612cc014865b28c6020c1e1400d8046003c013800d003a14740179357109a23dca7b834b0dce0e82009c0230006002c007801101860b3419f80130062004406183870516007428e8001000e05aca7b88fb10a202541538397003e00a6259804b040e2bec02c82bf0f4e10dc05696148047003c1f6801101860112001c00f0006004e013800c8007003c00880c3000601141f6400382aa002c00e851d0026008c20b8003005216a2001c1d711e223ec81d8851000500a600e851d0be60c9c16d80310132212c43180408047007c008850102aa003c00e85b30a4e00bc047884b109a218c47b802307ee0cbc02786e70661008e00e851d006d004e005801d0a3a00440618311059a160c018804721ad002e007801d0a3a004406180230026007c8dc800d0056002c014831121ca0cfa014c011003e003c8dc800d082e00a406184868053007428e81d7005a4eca005c02b0046003c0088013003e46e4006801d02ce1474061800100660e5c198802f0016211c425884d2076218c47b8028806700440618013003e00ac8dc800f001a00740b380230a3a00cc1c5832f054200bc005826b007a05ea019c0110186007c82b802b0046003c8dc800d003a147434686ed05de0c4423d84ef0b0609ac017803503b64eca015c0110026007c8dc800f001a0074011851d018600ac1e183f5070e0a843748269078a0ef430581c32ab500ae0088001088e001a011c001000e008c0088203088d008e00f83c901160044101800f07da16ec00e851d0002001c8dc852f0a4e48bc00683e30b060354346932b06da415c17a847b09de12f443c91e3073e00fa007c0110002001ca948011003a003c0118c9d0879008e0078011003e12cc011801d00e2014c01c82030166149c297869f087a0094008801f0072179c05580df027e04f451d400f8022005c00f802300e2014c128803323720e041f1803909660134025802b043200ec1e4800f032e010c913403b8022007c01c804b00560864011807100a600cc259804d23720e040b3843d002e0f8c00e851d0022070c1b6924f007623e2029c4b328de0fea026c01100e2030c1c383fb0425008e00e8011002e007c8dc851d0186058c0118397071200bc95a884b109a218c47b94f71f4a0cfc0d390d1006e0c42020c26b03b64c1a011c017003e00748dc81630a3a00bc005884b109a218c47b80230dfe0df41988037a60e4d540ed826a8047007400b801f2372058c005884d11ee1474011803706fa53dc1d04037803a004400b801f0a3a46e40b1800b109a23dc0618001000e54a41d692b704320494a7b821f05b5008e6768010801f10f4008400b8022024c95a800a800300740078000802748bc00f400f8a56007a000c0110096030c00781d7002616ec01b80010442437c02a952d05f6007c917961507860fd437683868003003c00980370022012c061801d077602ec020829504420954011863900020e5c15482128083004405d800f0026010400f80110186084c917805a808300440b2800f002616ec00e851d018601041c38389290e09a4427884d067e244447b86b9034e182c00f922f096614bc1cb86e70f3e0e2c1b387e702721122020c165001e004c049884d11ee010400880bb003e48bc00e851d0022030c0eb8489001a1ae400c4041802202ec0b28093109e228422083bb03ae0654007801300a600dc00e80110096030c57a949d009a01041298485003d014e2208011001e004c00e83bb03ae007c28080bb006e16ec02584b30a4e088406e802b01be0d7c1b58373038e046c02991652781004e00e851d0022030c1dd81d7043a08bc166828702ce110400980bb032a094414e91ed04d2213c16d88a10a02007c01c84b30a4e010457a82d7009f018c2d840418a02012c061804d010228dc0209142809b140413a8391062a013423740138022030c1668441050e059c117821d0776075c009819504a228cc1d88011131a25fc229801e80270044009801e801f003c013d1b9003d003e11483bb03ae004400e80c3004e0de41c4800d07e60a5c00b800f09662b7419083fb02ca065416b8af0809b0b64020402782da007400880c304520eec0eb8027017601340ca804f15ba003c02b82d7068a2bc202bc01d0a3a16c4028c62900f1013e1dd81d7032a0044061804d02da08a41a2801f0022030c109804b003a00e4259822b15e20b5c00b86f307d9009e0278051004d013e00881d70026003a013c01d0a3a004402581d7009e34eca1c834500660f240cb802680a30044025805121be0032028d3691096218c00f801d0a3a0044025939302221c52027c1650022012c00e822907760e041b685f3032a0d14007803909664e4c1158561162901361dd8211052e084a023c92f276600f642581db08d500d6045858310d24c1a011c1f50055007e00f80c3071a00f400f80c300460e32007c01f0186003c01e838c801f00d4007404390f600ee44a80be806b0e3400f9387043600c417e829b0122211c81d843d032e010a007c01f001e030c1c6400f800e0a5c1aa801d0a3a00cc0b2800f022200d410d8095109e212c44a886304ee027a01ac01f0a3a012c1a28165006611041838229017600d403e807b0aba0c6c01d886702b2))) (q (ReplayFast.packedGroup 4 0x7401b82d9062a0e0c2e28583025e4a3406b841d0012045c43f4005802a005c00980010085000e00080130876000c00c81750036009c00f83b506760ce41dd800b001e1f0426b802123da00c44278289112a0afc34d86c50c5209dc0028341081e00ac1d6818c80070064003804107361bb41eb80350005001e0238045000e007c00784d724fa22fc24682890a3a0142023c039003d003e00783ca808b12cc00f400d807212cc45f84d7091a149c00693348087008c00c4031949600c2010c021003100d601a84b48007000c00c401b8ff2006a012c001073500660008042802b005400c4021879e0f2a001c003004100460128010801b0034008401580060052021c00300e9006600180188037000c00d4041800607e201fc1bb002100f68688010807750e400840378172004201ac2ff002100ce02580108063135c1688639244a4af4362402da5be0042004c0f5001100ae0b08407000d00a600080130675009626287e70891008e37983d6803b1404008401380060122007c2c1042e0042006c5010821002e00380a10021000e0618010800300040038011000602ec132801e8007003c00080070006002c00885010b2a070c883804b1036415c184801d075a0bec17b95150296422c9708513003e251414084b30cbe0e64493400b8006) (q (ReplayFast.packedGroup 2 0x218c01f803b0006001c2b280d501d6007c28e80390c160034259802509161bb400883d6800f006c002802d000200641da8c89005200f41eb86ed003e00341cd4003803600140168001003200a40018565007a008a001c003004e0234002802d00020084019833902e200bc04a8847207600fc42788a10032) (ReplayFast.packedGroup 1 0x8005005a000c00c800f02e9000e00d8027000a00b400c808d00660004014833919120ed40108171005e0254423884b2076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36241 : (runProg 6 (evenMask 217) (s36241,get4 s36241 0) p36241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h38 h52 h56 h68 h74 h85 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3269 56),(R Z7805 u104 104),(R u1 Z3 1)⟩,⟨Z817,Z4600,Z817,Z817⟩,⟨Z1545,Z5691,Z1545,Z1545⟩,⟨Z2455,Z7083,Z2455,Z2455⟩⟩,⟨⟨(R u68 Z191 68),Z3469,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u68 Z1029 68),(R Z4826 u8 8),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6302,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2663 52),(R Z7356 u34 34),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3754,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1193,Z5097,Z1193,Z1193⟩,⟨(R u101 Z1999 101),(R Z6545 u34 34),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2873 56),(R Z7502 u34 34),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z707,Z4140,Z707,Z707⟩,⟨(R u27 Z1401 27),Z5354,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2281 37),Z6935,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3132 121),Z7679,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4724,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1570 27),Z5808,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2523 121),(R Z7120 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3550,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1111,(R Z4857 u8 8),Z1111,Z1111⟩,⟨Z1814,(R Z6372 u104 104),Z1814,Z1814⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7395,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3858,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1241,Z5133,Z1241,Z1241⟩,⟨(R u10 Z2136 10),Z6596,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2936 121),(R Z7529 u34 34),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z732,Z4260,Z732,Z732⟩,⟨(R Z1468 u21 21),Z5409,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2341,(R Z6972 u34 34),Z2341,Z2341⟩,⟨Z3179,Z7704,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z88,Z3337,Z88,Z88⟩,⟨Z918,(R Z4766 u8 8),Z918,Z918⟩,⟨Z1620,Z6054,Z1620,Z1620⟩,⟨(R Z2590 u116 116),(R Z7151 u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u68 Z384 68),Z3614,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨(R u85 Z1131 85),(R Z4886 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1890 101),(R Z6462 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2802 u120 120),Z7433,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z660,Z3882,Z660,Z660⟩,⟨Z1307,Z5180,Z1307,Z1307⟩,⟨(R u108 Z2198 108),Z6664,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2953 57),Z7564,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z764,Z4420,Z764,Z764⟩,⟨Z1503,Z5453,Z1503,Z1503⟩,⟨Z2380,(R Z6996 u34 34),Z2380,Z2380⟩,⟨Z3199,(R Z7735 u34 34),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3413,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u27 Z954 27),(R Z4793 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,Z6148,Z1646,Z1646⟩,⟨Z2646,(R Z7310 u34 34),Z2646,Z2646⟩⟩,⟨⟨(R u10 Z471 10),Z3696,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1168,Z5079,Z1168,Z1168⟩,⟨(R Z1957 u104 104),(R Z6496 u34 34),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2856 u120 120),Z7456,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z681,(R Z4032 u8 8),Z681,Z681⟩,⟨(R u91 Z1382 91),Z5236,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2262 108),Z6895,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7651 u34 34),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z793,Z4524,Z793,Z793⟩,⟨Z1521,Z5584,Z1521,Z1521⟩,⟨Z2429,Z7026,Z2429,Z2429⟩,⟨Z3239,(R Z7762 u34 34),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3275 56),(R Z7810 u104 104),(R u1 Z9 1)⟩,⟨Z821,Z4624,Z821,Z821⟩,⟨Z1549,Z5750,Z1549,Z1549⟩,⟨Z2465,Z7090,Z2465,Z2465⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3473,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1077 85),(R Z4833 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1759,(R Z6318 u104 104),Z1759,Z1759⟩,⟨(R u52 Z2667 52),(R Z7361 u34 34),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3803,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1202,Z5105,Z1202,Z1202⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6558 u34 34),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7507,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z717,Z4156,Z717,Z717⟩,⟨(R u91 Z1421 91),Z5377,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2304 101),Z6940,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3142 121),Z7686,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3303,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,(R Z4752 u8 8),Z883,Z883⟩,⟨(R u91 Z1584 91),Z5816,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,(R (R Z7129 u34 34) u104 104),Z2541,Z2541⟩⟩,⟨⟨(R Z324 u8 8),Z3579,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1115,(R Z4863 u8 8),Z1115,Z1115⟩,⟨(R u52 Z1824 52),Z6393,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 Z2755 56),Z7405,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z639,Z3862,Z639,Z639⟩,⟨(R Z1250 u120 120),Z5146,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2148,(R Z6612 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2941 121),(R Z7540 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z739,Z4292,Z739,Z739⟩,⟨Z1476,Z5417,Z1476,Z1476⟩,⟨(R Z2351 u38 38),Z6977,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3183,(R Z7710 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z925,(R Z4771 u8 8),Z925,Z925⟩,⟨Z1628,Z6080,Z1628,Z1628⟩,⟨Z2594,Z7165,Z2594,Z2594⟩⟩,⟨⟨(R u68 Z391 68),Z3642,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1135,(R Z4892 u8 8),Z1135,Z1135⟩,⟨(R u101 Z1895 101),Z6472,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2806,Z7438,Z2806,Z2806⟩⟩,⟨⟨(R Z669 u69 69),(R Z3980 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1351,Z5190,Z1351,Z1351⟩,⟨Z2209,Z6684,Z2209,Z2209⟩,⟨(R u121 Z2974 121),(R Z7635 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z770,Z4436,Z770,Z770⟩,⟨Z1507,Z5463,Z1507,Z1507⟩,⟨Z2389,(R Z7001 u104 104),Z2389,Z2389⟩,⟨Z3203,(R Z7740 u34 34),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3420,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u91 Z971 91),(R Z4798 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,Z6238,Z1650,Z1650⟩,⟨(R u52 Z2651 52),(R Z7333 u34 34),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u10 Z480 10),Z3718,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1177 85),Z5083,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1961 37),(R Z6504 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2861 56),(R Z7463 u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z685,Z4052,Z685,Z685⟩,⟨(R u91 Z1387 91),Z5283,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2266 108),Z6900,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7657,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4544,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1526,Z5596,Z1526,Z1526⟩,⟨Z2433,Z7034,Z2433,Z2433⟩,⟨Z3246,(R Z7770 u104 104),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z3279 56),(R Z7817 u104 104),(R u1 Z16 1)⟩,⟨Z826,Z4664,Z826,Z826⟩,⟨Z1553,Z5759,Z1553,Z1553⟩,⟨(R u108 Z2473 108),(R Z7110 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3491,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4840 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1763,Z6338,Z1763,Z1763⟩,⟨(R u37 Z2708 37),(R Z7371 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z565,Z3816,Z565,Z565⟩,⟨(R u56 Z1214 56),Z5116,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2096 121),(R Z6569 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2924 57),(R Z7512 u34 34),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z721,Z4179,Z721,Z721⟩,⟨(R u91 Z1425 91),Z5383,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2313 101),(R Z6949 u34 34),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,(R Z7692 u34 34),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3312 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,(R Z4756 u8 8),Z905,Z905⟩,⟨(R u91 Z1591 91),Z5852,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,(R Z7135 u34 34),Z2574,Z2574⟩⟩,⟨⟨(R Z347 u69 69),Z3594,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1123 85),(R Z4870 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z6450,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2771,Z7423,Z2771,Z2771⟩⟩,⟨⟨Z644,Z3868,Z644,Z644⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5152,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2160,(R Z6620 u104 104),Z2160,Z2160⟩,⟨(R u121 Z2945 121),(R Z7545 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z753,Z4320,Z753,Z753⟩,⟨Z1483,Z5432,Z1483,Z1483⟩,⟨(R Z2355 u38 38),(R Z6982 u34 34),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3188,Z7722,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3380,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z930,(R Z4776 u8 8),Z930,Z930⟩,⟨Z1632,Z6093,Z1632,Z1632⟩,⟨(R u52 Z2601 52),Z7295,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨Z406,Z3660,Z406,Z406⟩,⟨Z1139,Z4906,Z1139,Z1139⟩,⟨(R u101 Z1901 101),Z6485,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2813 56),(R (R Z7445 u34 34) u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z673,(R Z3996 u8 8),Z673,Z673⟩,⟨(R Z1357 u74 74),Z5198,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2253 108),Z6704,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2978 121),Z7641,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z774,Z4460,Z774,Z774⟩,⟨Z1511,Z5479,Z1511,Z1511⟩,⟨Z2404,(R Z7010 u104 104),Z2404,Z2404⟩,⟨Z3207,(R (R Z7746 u34 34) u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3437,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u91 Z982 91),(R Z4803 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1654,(R Z6254 u34 34),Z1654,Z1654⟩,⟨(R u52 Z2655 52),Z7340,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u10 Z484 10),Z3742,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1182,Z5089,Z1182,Z1182⟩,⟨(R u37 Z1971 37),Z6524,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7474,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R u10 Z689 10),Z4084,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1391 91),Z5315,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2270 108),(R Z6922 u34 34),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3094 108),(R Z7662 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z805,Z4564,Z805,Z805⟩,⟨Z1533,Z5606,Z1533,Z1533⟩,⟨Z2438,(R Z7058 u34 34),Z2438,Z2438⟩,⟨Z3258,(R Z7775 u104 104),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3284 56),Z7841,(R u65 Z21 65)⟩,⟨Z830,Z4688,Z830,Z830⟩,⟨(R u27 Z1560 27),Z5780,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2485 u104 104),Z7116,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R Z294 u69 69),Z3531,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1107,(R Z4847 u8 8),Z1107,Z1107⟩,⟨Z1788,Z6356,Z1788,Z1788⟩,⟨(R u101 Z2734 101),(R Z7376 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u68 Z596 68),Z3835,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1233,Z5125,Z1233,Z1233⟩,⟨(R u121 Z2109 121),Z6578,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),(R (R Z7523 u34 34) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z726,Z4204,Z726,Z726⟩,⟨(R u91 Z1429 91),Z5389,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),Z6956,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,(R Z7697 u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3316 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,(R Z4761 u8 8),Z911,Z911⟩,⟨(R u91 Z1598 91),Z6032,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2586,(R Z7146 u104 104),Z2586,Z2586⟩⟩,⟨⟨(R Z352 u69 69),Z3602,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1127 85),(R Z4876 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1881 37),(R Z6456 u34 34),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2797,Z7428,Z2797,Z2797⟩⟩,⟨⟨Z651,Z3876,Z651,Z651⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5162,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2188,(R Z6628 u104 104),Z2188,Z2188⟩,⟨(R u57 Z2949 57),Z7556,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z758,Z4360,Z758,Z758⟩,⟨Z1496,Z5443,Z1496,Z1496⟩,⟨Z2376,Z6991,Z2376,Z2376⟩,⟨Z3195,Z7730,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3386,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z934,(R Z4783 u8 8),Z934,Z934⟩,⟨Z1641,(R Z6131 u34 34),Z1641,Z1641⟩,⟨(R Z2641 u116 116),Z7301,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3670,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,Z5073,Z1148,Z1148⟩,⟨(R u101 Z1938 101),Z6490,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2852,(R Z7451 u34 34),Z2852,Z2852⟩⟩,⟨⟨(R u10 Z677 10),(R Z4016 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1378 91),Z5211,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2258 108),Z6889,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),(R Z7646 u34 34),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z783,Z4488,Z783,Z783⟩,⟨Z1515,Z5500,Z1515,Z1515⟩,⟨Z2421,(R Z7015 u104 104),Z2421,Z2421⟩,⟨Z3211,(R Z7757 u34 34),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3446,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1010 u4 4),(R Z4807 u8 8),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1658,Z6270,Z1658,Z1658⟩,⟨(R u56 (R u52 Z2659 52) 56),(R Z7345 u104 104),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3747,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1187 85),Z5093,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1995 101),(R Z6536 u34 34),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2869 56),Z7482,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z700,Z4112,Z700,Z700⟩,⟨(R u27 Z1397 27),Z5326,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2274 108),Z6929,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3106 57),Z7673,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z811,Z4584,Z811,Z811⟩,⟨Z1539,Z5661,Z1539,Z1539⟩,⟨Z2445,Z7071,Z2445,Z2445⟩,⟨Z3264,Z7794,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3271,(R Z7806 u104 104),(R u1 Z5 1)⟩,⟨Z818,Z4604,Z818,Z818⟩,⟨Z1546,Z5705,Z1546,Z1546⟩,⟨(R Z2458 u44 44),(R Z7085 u34 34),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u68 Z192 68),Z3470,(R u68 Z192 68),(R u68 Z192 68)⟩,⟨(R u68 Z1032 68),(R Z4827 u8 8),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6304,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 (R u52 Z2664 52) 56),(R Z7357 u34 34),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3756,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1194,Z5099,Z1194,Z1194⟩,⟨(R u101 Z2000 101),(R Z6546 u34 34),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2874 56),Z7503,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z711,Z4144,Z711,Z711⟩,⟨(R u27 Z1402 27),Z5360,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2285 37),(R Z6936 u34 34),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),Z7680,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3297,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z866 65),Z4728,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z5809,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2525 121),Z7122,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z300,Z3572,Z300,Z300⟩,⟨Z1112,(R Z4858 u8 8),Z1112,Z1112⟩,⟨Z1815,Z6378,Z1815,Z1815⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7400,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,⟨Z1244,Z5135,Z1244,Z1244⟩,⟨(R (R Z2138 u34 34) u44 44),(R Z6606 u104 104),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u121 Z2937 121),(R Z7530 u34 34),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z733,Z4264,Z733,Z733⟩,⟨(R Z1469 u21 21),Z5410,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2342,Z6973,Z2342,Z2342⟩,⟨Z3180,(R Z7706 u104 104),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z920,(R Z4767 u8 8),Z920,Z920⟩,⟨Z1621,Z6056,Z1621,Z1621⟩,⟨(R Z2591 u116 116),Z7160,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u68 Z385 68),Z3616,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1132,(R Z4887 u8 8),Z1132,Z1132⟩,⟨(R u101 Z1891 101),(R Z6463 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2803 u120 120),(R Z7434 u34 34),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3883,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u10 Z1321 10),Z5181,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2201 108),Z6665,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2954 57),Z7565,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z765,Z4424,Z765,Z765⟩,⟨Z1504,Z5457,Z1504,Z1504⟩,⟨Z2381,(R Z6998 u34 34),Z2381,Z2381⟩,⟨Z3200,(R Z7736 u34 34),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3415,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u91 Z964 91),(R Z4794 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,Z6158,Z1647,Z1647⟩,⟨(R u56 (R u52 Z2648 52) 56),(R Z7312 u104 104),(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨(R u10 Z472 10),Z3707,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1170 u21 21),Z5080,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1958,(R Z6501 u104 104),Z1958,Z1958⟩,⟨(R Z2857 u120 120),Z7458,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4040 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1383 91),Z5241,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2263 108),Z6896,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7652 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z796,Z4528,Z796,Z796⟩,⟨Z1523,Z5587,Z1523,Z1523⟩,⟨Z2430,Z7028,Z2430,Z2430⟩,⟨Z3240,(R Z7766 u34 34),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3276,(R Z7811 u104 104),(R u1 Z10 1)⟩,⟨Z822,Z4632,Z822,Z822⟩,⟨Z1550,Z5751,Z1550,Z1550⟩,⟨(R u108 Z2467 108),Z7092,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3475,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4835 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1760,(R Z6320 u104 104),Z1760,Z1760⟩,⟨Z2700,(R Z7362 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z557 91),Z3805,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1203,Z5112,Z1203,Z1203⟩,⟨(R u57 Z2067 57),(R Z6561 u34 34),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z7509,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R Z718 u74 74),Z4164,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1422 91),Z5379,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2307 101),Z6941,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3143 121),Z7687,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3306,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,(R Z4753 u8 8),Z895,Z895⟩,⟨(R u91 Z1585 91),Z5841,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2552 52),(R Z7131 u34 34),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨Z334,Z3589,Z334,Z334⟩,⟨(R Z1117 u21 21),(R Z4865 u8 8),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R (R Z1840 u4 4) u34 34) u44 44),Z6394,(R (R (R Z1840 u4 4) u34 34) u44 44),(R (R (R Z1840 u4 4) u34 34) u44 44)⟩,⟨(R u56 Z2764 56),Z7406,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z640,Z3863,Z640,Z640⟩,⟨(R Z1251 u120 120),Z5148,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2154 108),(R Z6617 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2942 121),(R Z7541 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z749,Z4296,Z749,Z749⟩,⟨Z1477,Z5418,Z1477,Z1477⟩,⟨Z2352,Z6979,Z2352,Z2352⟩,⟨Z3184,(R Z7711 u104 104),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3375,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z926,(R Z4772 u8 8),Z926,Z926⟩,⟨Z1629,Z6084,Z1629,Z1629⟩,⟨(R u52 Z2595 52),Z7170,(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨Z393,Z3644,Z393,Z393⟩,⟨Z1136,(R Z4896 u8 8),Z1136,Z1136⟩,⟨(R u101 Z1896 101),Z6474,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2808 56),Z7441,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R Z670 u69 69),(R Z3984 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1354 u74 74),Z5191,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2222,Z6688,Z2222,Z2222⟩,⟨(R u121 Z2975 121),Z7637,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z771,Z4444,Z771,Z771⟩,⟨Z1508,Z5471,Z1508,Z1508⟩,⟨Z2392,Z7003,Z2392,Z2392⟩,⟨Z3204,(R (R Z7742 u34 34) u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3425,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u91 Z977 91),(R Z4800 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1651,Z6246,Z1651,Z1651⟩,⟨(R u56 (R u52 Z2652 52) 56),(R Z7335 u104 104),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨(R u10 Z481 10),Z3719,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1178 85),Z5085,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1962 37),Z6514,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2862 56),(R Z7465 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z686,Z4060,Z686,Z686⟩,⟨(R u91 Z1388 91),Z5305,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2267 108),Z6917,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7658,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4548,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1527,Z5598,Z1527,Z1527⟩,⟨Z2434,Z7035,Z2434,Z2434⟩,⟨Z3251,(R Z7771 u104 104),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 Z3281 56),Z7834,(R u1 Z17 1)⟩,⟨Z827,Z4668,Z827,Z827⟩,⟨(R u27 Z1554 27),Z5772,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2474 108),Z7112,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3493,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4842 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1765,Z6340,Z1765,Z1765⟩,⟨(R Z2722 u21 21),(R Z7372 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u10 Z566 10),Z3823,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u56 Z1216 56),Z5117,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2100 121),(R Z6570 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2929 57),(R Z7514 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4180,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1426 91),Z5385,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2316 101),(R Z6951 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,(R Z7694 u34 34),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3313,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z906,(R Z4757 u8 8),Z906,Z906⟩,⟨(R u91 Z1592 91),Z5854,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2577,(R Z7136 u34 34),Z2577,Z2577⟩⟩,⟨⟨(R Z348 u69 69),Z3596,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1124 85),(R Z4873 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z6451,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R Z2778 u38 38),(R Z7424 u34 34),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z645,Z3873,Z645,Z645⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5154,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2168 u74 74),(R Z6621 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2946,Z7552,Z2946,Z2946⟩⟩,⟨⟨Z754,Z4324,Z754,Z754⟩,⟨(R u85 Z1487 85),Z5436,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2365,(R Z6984 u104 104),Z2365,Z2365⟩,⟨Z3192,Z7724,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z931,(R Z4777 u8 8),Z931,Z931⟩,⟨Z1634,Z6094,Z1634,Z1634⟩,⟨(R u52 Z2604 52),Z7296,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3661,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1140,Z4981,Z1140,Z1140⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6486,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2815 56),(R Z7447 u34 34),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z674,(R Z4000 u8 8),Z674,Z674⟩,⟨(R Z1358 u74 74),Z5199,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2255 108),Z6706,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),Z7642,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z775,Z4464,Z775,Z775⟩,⟨Z1512,Z5491,Z1512,Z1512⟩,⟨Z2406,(R Z7011 u104 104),Z2406,Z2406⟩,⟨Z3208,(R (R Z7747 u34 34) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3441,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z985,(R Z4804 u8 8),Z985,Z985⟩,⟨Z1655,Z6258,Z1655,Z1655⟩,⟨(R u52 Z2656 52),Z7341,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u10 Z485 10),Z3743,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1183,Z5090,Z1183,Z1183⟩,⟨(R u37 Z1972 37),Z6525,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7476,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R u10 Z690 10),Z4088,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1392 91),Z5318,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2271 108),(R Z6924 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3097 108),(R Z7664 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z806,Z4568,Z806,Z806⟩,⟨Z1536,Z5610,Z1536,Z1536⟩,⟨Z2439,(R Z7060 u104 104),Z2439,Z2439⟩,⟨Z3259,Z7784,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3291,Z7842,(R u65 Z22 65)⟩,⟨(R u1 Z833 1),Z4700,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1564 27),Z5786,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2488,Z7117,Z2488,Z2488⟩⟩,⟨⟨(R Z295 u69 69),Z3538,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1108,(R Z4849 u8 8),Z1108,Z1108⟩,⟨Z1791,(R Z6362 u34 34),Z1791,Z1791⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7383,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3837,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1235,Z5127,Z1235,Z1235⟩,⟨Z2112,Z6582,Z2112,Z2112⟩,⟨(R u121 Z2933 121),(R Z7525 u34 34),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z728,Z4224,Z728,Z728⟩,⟨(R u91 Z1430 91),Z5401,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2325,Z6957,Z2325,Z2325⟩,⟨Z3173,Z7700,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z913,(R Z4762 u8 8),Z913,Z913⟩,⟨Z1606,Z6038,Z1606,Z1606⟩,⟨Z2587,(R Z7147 u104 104),Z2587,Z2587⟩⟩,⟨⟨(R u68 Z380 68),Z3603,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u85 Z1128 85),(R Z4880 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1885 37),Z6458,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2798,Z7429,Z2798,Z2798⟩⟩,⟨⟨Z654,Z3879,Z654,Z654⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5163,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2193 u44 44),Z6654,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2950 57),Z7558,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z759,Z4364,Z759,Z759⟩,⟨Z1500,Z5447,Z1500,Z1500⟩,⟨Z2377,(R Z6992 u34 34),Z2377,Z2377⟩,⟨Z3196,Z7731,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3388,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z935,(R Z4787 u8 8),Z935,Z935⟩,⟨Z1642,(R Z6132 u34 34),Z1642,Z1642⟩,⟨(R Z2642 u116 116),Z7304,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3689,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1156,Z5074,Z1156,Z1156⟩,⟨(R u101 Z1939 101),Z6491,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2853 u120 120),(R Z7452 u34 34),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4020 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1379 91),Z5219,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2259 108),Z6890,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,(R Z7647 u34 34),Z2998,Z2998⟩⟩,⟨⟨Z784,Z4496,Z784,Z784⟩,⟨Z1517,Z5506,Z1517,Z1517⟩,⟨Z2424,Z7022,Z2424,Z2424⟩,⟨Z3219,(R Z7758 u34 34),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3447,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u68 Z1018 68),(R Z4810 u8 8),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6276,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7347,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨Z534,Z3749,Z534,Z534⟩,⟨(R u85 Z1188 85),Z5094,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1996 101),(R (R Z6537 u34 34) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7486,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z701,Z4123,Z701,Z701⟩,⟨(R u27 Z1398 27),Z5331,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2275 108),Z6930,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3110 57),Z7675,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z813,Z4588,Z813,Z813⟩,⟨Z1540,Z5674,Z1540,Z1540⟩,⟨Z2449,(R Z7072 u34 34),Z2449,Z2449⟩,⟨Z3265,Z7795,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z3272 56),(R Z7807 u104 104),(R u1 Z6 1)⟩,⟨Z819,Z4612,Z819,Z819⟩,⟨Z1547,Z5736,Z1547,Z1547⟩,⟨(R u108 Z2462 108),(R Z7087 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u68 Z193 68),Z3471,(R u68 Z193 68),(R u68 Z193 68)⟩,⟨(R Z1037 u116 116),(R Z4828 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1752,Z6308,Z1752,Z1752⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z7359 u34 34),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3757,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1199,Z5100,Z1199,Z1199⟩,⟨(R Z2009 u104 104),(R Z6550 u34 34),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u56 Z2875 56),(R Z7504 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z712,Z4148,Z712,Z712⟩,⟨(R u27 Z1403 27),Z5361,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),Z6937,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),Z7681,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3300,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4741 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1572 27),Z5814,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2529 121),Z7125,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z322 u8 8),Z3574,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1113,(R Z4860 u8 8),Z1113,Z1113⟩,⟨Z1817,Z6380,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7401 u34 34),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z621,Z3860,Z621,Z621⟩,⟨Z1248,Z5136,Z1248,Z1248⟩,⟨(R u108 Z2144 108),(R Z6608 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2939 121),(R Z7531 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z734,Z4272,Z734,Z734⟩,⟨Z1470,Z5415,Z1470,Z1470⟩,⟨Z2345,(R Z6974 u104 104),Z2345,Z2345⟩,⟨Z3181,(R Z7707 u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3341,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,(R Z4768 u8 8),Z922,Z922⟩,⟨Z1622,(R Z6070 u104 104),Z1622,Z1622⟩,⟨Z2592,Z7161,Z2592,Z2592⟩⟩,⟨⟨Z387,Z3619,Z387,Z387⟩,⟨Z1133,(R Z4888 u8 8),Z1133,Z1133⟩,⟨(R u101 Z1892 101),(R Z6464 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2804,Z7435,Z2804,Z2804⟩⟩,⟨⟨(R Z666 u69 69),Z3886,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u10 Z1324 10),Z5184,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2203 108),Z6668,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2956 57),(R Z7633 u34 34),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z766,Z4428,Z766,Z766⟩,⟨Z1505,Z5461,Z1505,Z1505⟩,⟨Z2382,(R Z6999 u34 34),Z2382,Z2382⟩,⟨Z3201,(R Z7738 u34 34),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3417,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u91 Z967 91),(R Z4796 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,Z6160,Z1648,Z1648⟩,⟨(R u52 Z2649 52),Z7315,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u10 Z475 10),Z3710,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1175 85),Z5081,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1959 37),(R Z6502 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,Z7459,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z683 10),(R Z4044 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1384 91),Z5245,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2264 108),Z6898,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7654,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4532,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1524,Z5591,Z1524,Z1524⟩,⟨Z2431,Z7029,Z2431,Z2431⟩,⟨Z3241,(R Z7767 u34 34),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3277,(R Z7815 u104 104),(R u1 Z11 1)⟩,⟨Z823,Z4644,Z823,Z823⟩,⟨Z1551,Z5752,Z1551,Z1551⟩,⟨(R u108 Z2468 108),Z7107,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z247,Z3488,Z247,Z247⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4836 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1761,Z6328,Z1761,Z1761⟩,⟨(R u37 Z2703 37),Z7367,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3811,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1205 56),Z5113,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u57 Z2076 57),(R Z6562 u34 34),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u56 Z2879 56),Z7510,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z719 u74 74),Z4168,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1423 91),Z5380,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2310 101),Z6943,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3144 121),(R (R Z7689 u34 34) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨Z35,Z3309,Z35,Z35⟩,⟨Z901,(R Z4754 u8 8),Z901,Z901⟩,⟨(R u91 Z1586 91),Z5850,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2554 52),(R Z7132 u34 34),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z336,Z3591,Z336,Z336⟩,⟨(R Z1119 u21 21),(R Z4866 u8 8),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u108 Z1846 108),Z6396,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2766 56),Z7408,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z642,Z3864,Z642,Z642⟩,⟨(R Z1252 u120 120),Z5150,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2155 108),(R Z6618 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2943 121),(R Z7543 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z751,Z4304,Z751,Z751⟩,⟨(R u85 Z1481 85),Z5428,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2353 u38 38),Z6980,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3186,Z7720,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3376,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z927,(R Z4773 u8 8),Z927,Z927⟩,⟨Z1630,Z6090,Z1630,Z1630⟩,⟨(R u52 Z2597 52),Z7171,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u68 Z396 68),Z3645,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨Z1137,(R Z4901 u8 8),Z1137,Z1137⟩,⟨(R u101 Z1898 101),Z6482,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2810 56),Z7443,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z671,(R Z3988 u8 8),Z671,Z671⟩,⟨Z1355,Z5192,Z1355,Z1355⟩,⟨(R u108 Z2250 108),Z6701,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2976 121),Z7638,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z772,Z4448,Z772,Z772⟩,⟨Z1509,Z5474,Z1509,Z1509⟩,⟨Z2401,Z7006,Z2401,Z2401⟩,⟨Z3205,(R (R Z7743 u34 34) u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3432,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u91 Z979 91),(R Z4801 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1652,Z6248,Z1652,Z1652⟩,⟨(R u56 (R u52 Z2653 52) 56),Z7337,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨(R u10 Z482 10),Z3721,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1180,Z5086,Z1180,Z1180⟩,⟨(R u37 Z1969 37),Z6516,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2863 56),(R Z7466 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z687,Z4072,Z687,Z687⟩,⟨(R u91 Z1389 91),Z5312,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2268 108),Z6920,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3075 u44 44),Z7659,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z803 u8 8),Z4556,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1530,Z5601,Z1530,Z1530⟩,⟨Z2435,Z7036,Z2435,Z2435⟩,⟨Z3252,(R Z7773 u104 104),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3282 56),Z7836,(R u1 Z18 1)⟩,⟨Z828,Z4676,Z828,Z828⟩,⟨(R u27 Z1558 27),Z5774,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2477,Z7113,Z2477,Z2477⟩⟩,⟨⟨(R Z272 u38 38),Z3495,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1095,(R Z4843 u8 8),Z1095,Z1095⟩,⟨Z1786,Z6344,Z1786,Z1786⟩,⟨(R u101 Z2729 101),(R Z7374 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u10 Z577 10),Z3830,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R Z1222 u8 8),Z5120,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2102 121),(R Z6571 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),Z7519,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4184,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1427 91),Z5387,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2317 101),Z6953,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3166,(R Z7695 u34 34),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3314 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z908,(R Z4758 u8 8),Z908,Z908⟩,⟨(R u91 Z1596 91),Z5866,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2584,(R Z7137 u104 104),Z2584,Z2584⟩⟩,⟨⟨(R Z349 u69 69),Z3598,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1125 85),(R Z4874 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1879 37),Z6452,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2784,Z7425,Z2784,Z2784⟩⟩,⟨⟨Z647,Z3874,Z647,Z647⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5155,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,(R Z6622 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2947 57),Z7554,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z755,Z4328,Z755,Z755⟩,⟨(R u85 Z1488 85),Z5438,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2374,Z6986,Z2374,Z2374⟩,⟨Z3193,Z7725,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3384,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z932,(R Z4781 u8 8),Z932,Z932⟩,⟨Z1636,Z6096,Z1636,Z1636⟩,⟨Z2632,(R Z7297 u34 34),Z2632,Z2632⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3663,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1141,Z4988,Z1141,Z1141⟩,⟨(R u101 Z1936 101),Z6488,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2816 56),(R Z7448 u34 34),(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨Z675,(R Z4004 u8 8),Z675,Z675⟩,⟨(R u27 Z1363 27),Z5205,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2256 108),Z6709,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),(R Z7643 u34 34),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z776,Z4472,Z776,Z776⟩,⟨Z1513,Z5492,Z1513,Z1513⟩,⟨Z2414,(R Z7013 u104 104),Z2414,Z2414⟩,⟨Z3209,(R Z7754 u34 34),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3443,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z989,(R Z4805 u8 8),Z989,Z989⟩,⟨Z1656,(R Z6262 u104 104),Z1656,Z1656⟩,⟨(R u52 Z2657 52),Z7342,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3745,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1184,Z5091,Z1184,Z1184⟩,⟨(R u37 Z1973 37),(R Z6533 u34 34),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2867 56),Z7478,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z691,Z4096,Z691,Z691⟩,⟨(R u91 Z1393 91),Z5322,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),Z6926,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3100 u116 116),(R Z7665 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z808,Z4572,Z808,Z808⟩,⟨Z1537,Z5636,Z1537,Z1537⟩,⟨Z2443,Z7068,Z2443,Z2443⟩,⟨Z3260,Z7788,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,Z7846,(R u65 Z23 65)⟩,⟨(R u1 Z840 1),Z4704,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1565 27),Z5796,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),(R Z7118 u34 34),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3539,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1109,(R Z4852 u8 8),Z1109,Z1109⟩,⟨Z1812,Z6366,Z1812,Z1812⟩,⟨(R u101 Z2738 101),Z7385,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u68 Z608 68),Z3841,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1238,Z5128,Z1238,Z1238⟩,⟨Z2117,Z6590,Z2117,Z2117⟩,⟨(R u121 Z2934 121),(R Z7526 u34 34),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z729,Z4228,Z729,Z729⟩,⟨Z1446,Z5403,Z1446,Z1446⟩,⟨Z2329,Z6958,Z2329,Z2329⟩,⟨Z3174,Z7702,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z914,(R Z4763 u8 8),Z914,Z914⟩,⟨Z1614,Z6040,Z1614,Z1614⟩,⟨(R Z2588 u116 116),(R Z7149 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z381,Z3604,Z381,Z381⟩,⟨(R u85 Z1129 85),(R Z4882 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6460,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2800 u120 120),Z7431,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z656,Z3880,Z656,Z656⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5172,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2194 u44 44),Z6656,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2951 57),Z7559,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z760,Z4404,Z760,Z760⟩,⟨Z1501,Z5451,Z1501,Z1501⟩,⟨Z2378,(R (R Z6993 u34 34) u104 104),Z2378,Z2378⟩,⟨Z3197,Z7732,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3390,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u27 Z941 27),(R Z4790 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1644,(R Z6138 u104 104),Z1644,Z1644⟩,⟨(R Z2644 u116 116),Z7305,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3690,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1158,Z5076,Z1158,Z1158⟩,⟨(R u101 Z1940 101),Z6492,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2854 u120 120),(R Z7453 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z679,(R Z4024 u8 8),Z679,Z679⟩,⟨(R u91 Z1380 91),Z5233,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2260 108),(R Z6891 u34 34),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7649 u34 34),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z787,Z4516,Z787,Z787⟩,⟨Z1518,Z5507,Z1518,Z1518⟩,⟨Z2427,Z7024,Z2427,Z2427⟩,⟨Z3233,(R Z7760 u34 34),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3449,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨(R u68 Z1021 68),(R Z4811 u8 8),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6282,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2661 52),Z7350,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3750,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1189 85),Z5095,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1997 101),(R (R Z6538 u34 34) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z7488,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z705,Z4124,Z705,Z705⟩,⟨(R u27 Z1399 27),Z5338,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2276,Z6932,Z2276,Z2276⟩,⟨(R u57 Z3112 57),Z7676,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z814,Z4592,Z814,Z814⟩,⟨Z1541,Z5677,Z1541,Z1541⟩,⟨Z2450,(R Z7074 u104 104),Z2450,Z2450⟩,⟨(R u56 Z3266 56),Z7796,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u56 Z3273 56),(R Z7809 u104 104),(R u1 Z7 1)⟩,⟨Z820,Z4616,Z820,Z820⟩,⟨Z1548,Z5737,Z1548,Z1548⟩,⟨Z2464,Z7089,Z2464,Z2464⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3472,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1070 85),(R Z4831 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1755,Z6316,Z1755,Z1755⟩,⟨(R u56 (R u52 Z2666 52) 56),(R Z7360 u34 34),(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3758,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1201,Z5101,Z1201,Z1201⟩,⟨(R u56 Z2028 56),(R Z6552 u34 34),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7506,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z713,Z4152,Z713,Z713⟩,⟨(R u27 Z1404 27),Z5376,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2294 37),(R Z6938 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3138 121),Z7685,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3302,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4751 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),Z5815,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2537,Z7127,Z2537,Z2537⟩⟩,⟨⟨(R Z323 u8 8),Z3575,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1114,(R Z4861 u8 8),Z1114,Z1114⟩,⟨Z1818,Z6390,Z1818,Z1818⟩,⟨Z2753,(R Z7403 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z634,Z3861,Z634,Z634⟩,⟨(R Z1249 u120 120),Z5141,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2145 108),(R Z6610 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2940 121),Z7536,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z735,Z4276,Z735,Z735⟩,⟨(R u85 Z1475 85),Z5416,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2348,Z6976,Z2348,Z2348⟩,⟨Z3182,(R Z7709 u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3372,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z924,(R Z4769 u8 8),Z924,Z924⟩,⟨Z1626,(R Z6072 u104 104),Z1626,Z1626⟩,⟨(R Z2593 u116 116),Z7164,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u68 Z390 68),Z3620,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1134,(R Z4891 u8 8),Z1134,Z1134⟩,⟨(R u101 Z1894 101),Z6470,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2805 u120 120),(R Z7436 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),(R Z3976 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,Z5185,Z1344,Z1344⟩,⟨(R u108 Z2205 108),Z6678,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2973 121),Z7634,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z768,Z4432,Z768,Z768⟩,⟨Z1506,Z5462,Z1506,Z1506⟩,⟨Z2388,(R Z7000 u34 34),Z2388,Z2388⟩,⟨Z3202,(R Z7739 u34 34),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3418,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u91 Z970 91),(R Z4797 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,Z6236,Z1649,Z1649⟩,⟨(R u52 Z2650 52),Z7332,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u10 Z478 10),Z3716,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1176 85),Z5082,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1960 37),(R Z6503 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R Z7462 u104 104),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4048 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1385 91),Z5282,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2265 108),Z6899,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7655,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4536,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1525,Z5593,Z1525,Z1525⟩,⟨Z2432,Z7030,Z2432,Z2432⟩,⟨Z3245,(R Z7768 u34 34),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z3278 56),(R Z7816 u104 104),(R u1 Z15 1)⟩,⟨Z824,Z4656,Z824,Z824⟩,⟨Z1552,Z5754,Z1552,Z1552⟩,⟨Z2471,(R Z7108 u34 34),Z2471,Z2471⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3489,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4838 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1762,Z6332,Z1762,Z1762⟩,⟨(R u37 Z2706 37),Z7368,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z560,Z3813,Z560,Z560⟩,⟨(R u56 Z1210 56),Z5115,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u121 Z2093 121),(R Z6564 u34 34),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),Z7511,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4177,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1424 91),Z5381,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2311 101),Z6947,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3150 121),(R Z7691 u34 34),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z3311 u120 120),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z904,(R Z4755 u8 8),Z904,Z904⟩,⟨(R u91 Z1590 91),Z5851,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2573,(R Z7134 u34 34),Z2573,Z2573⟩⟩,⟨⟨Z346,Z3593,Z346,Z346⟩,⟨(R u85 Z1122 85),(R Z4869 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u68 Z1848 68),Z6449,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2768 56),Z7410,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z643,Z3866,Z643,Z643⟩,⟨(R Z1253 u120 120),Z5151,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2157 108),(R Z6619 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2944 121),(R Z7544 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z752,Z4308,Z752,Z752⟩,⟨(R u85 Z1482 85),Z5431,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2354 u38 38),Z6981,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,Z7721,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3378,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z929,(R Z4774 u8 8),Z929,Z929⟩,⟨Z1631,Z6092,Z1631,Z1631⟩,⟨(R u52 Z2600 52),Z7293,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z403 u104 104),Z3656,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1138,(R Z4902 u8 8),Z1138,Z1138⟩,⟨(R u101 Z1899 101),Z6484,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2811 56),(R Z7444 u34 34),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u10 Z672 10),(R Z3992 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1356 u74 74),Z5193,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2252 108),Z6702,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2977 121),Z7640,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z773,Z4452,Z773,Z773⟩,⟨Z1510,Z5478,Z1510,Z1510⟩,⟨Z2403,Z7007,Z2403,Z2403⟩,⟨Z3206,(R (R Z7745 u34 34) u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3434,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u91 Z980 91),(R Z4802 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,Z6250,Z1653,Z1653⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7338,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R u10 Z483 10),Z3724,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1181,Z5087,Z1181,Z1181⟩,⟨(R u37 Z1970 37),Z6522,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R u52 Z2864 52) 56),(R Z7467 u104 104),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u10 Z688 10),Z4080,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1390 91),Z5314,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2269 108),Z6921,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3090 108),(R Z7661 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z804,Z4560,Z804,Z804⟩,⟨Z1532,Z5603,Z1532,Z1532⟩,⟨Z2437,Z7056,Z2437,Z2437⟩,⟨Z3257,(R Z7774 u104 104),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3283,Z7840,(R u65 Z19 65)⟩,⟨Z829,Z4684,Z829,Z829⟩,⟨(R u27 Z1559 27),Z5776,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2480 108),Z7115,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z287,Z3512,Z287,Z287⟩,⟨Z1106,(R Z4846 u8 8),Z1106,Z1106⟩,⟨Z1787,Z6354,Z1787,Z1787⟩,⟨(R u101 Z2732 101),(R Z7375 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3833,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1232,Z5122,Z1232,Z1232⟩,⟨(R u121 Z2106 121),(R Z6572 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),Z7521,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z724,Z4188,Z724,Z724⟩,⟨(R u91 Z1428 91),Z5388,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),Z6954,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3168,(R Z7696 u34 34),Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3315 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z909,(R Z4759 u8 8),Z909,Z909⟩,⟨(R u91 Z1597 91),Z5872,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,Z7142,Z2585,Z2585⟩⟩,⟨⟨(R Z350 u69 69),Z3599,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1126 85),(R Z4875 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1880 37),(R Z6454 u34 34),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2796,(R Z7426 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z650,Z3875,Z650,Z650⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5159,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2181,(R Z6624 u104 104),Z2181,Z2181⟩,⟨(R u57 Z2948 57),Z7555,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z757,Z4348,Z757,Z757⟩,⟨(R u85 Z1493 85),Z5441,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2375,Z6989,Z2375,Z2375⟩,⟨Z3194,Z7726,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3385,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z933,(R Z4782 u8 8),Z933,Z933⟩,⟨Z1640,Z6122,Z1640,Z1640⟩,⟨Z2639,(R Z7299 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z417 1),Z3666,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1147,Z5066,Z1147,Z1147⟩,⟨(R u101 Z1937 101),Z6489,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2850,(R Z7450 u34 34),Z2850,Z2850⟩⟩,⟨⟨(R u10 Z676 10),(R Z4008 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1377 27),Z5209,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2257 108),Z6887,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),(R (R Z7644 u34 34) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z777,Z4476,Z777,Z777⟩,⟨Z1514,Z5493,Z1514,Z1514⟩,⟨Z2418,(R Z7014 u104 104),Z2418,Z2418⟩,⟨Z3210,(R Z7756 u34 34),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3445,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u52 Z1002 52),(R Z4806 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1657,(R Z6264 u104 104),Z1657,Z1657⟩,⟨(R u56 (R u52 Z2658 52) 56),(R Z7343 u34 34),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3746,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1186 85),Z5092,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1974 37),(R Z6534 u34 34),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2868 56),Z7480,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z699,Z4104,Z699,Z699⟩,⟨(R u27 Z1395 27),Z5325,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2273 108),Z6927,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3105,(R Z7666 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z809,Z4580,Z809,Z809⟩,⟨Z1538,Z5656,Z1538,Z1538⟩,⟨Z2444,Z7070,Z2444,Z2444⟩,⟨Z3263,Z7789,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,Z7847,(R u65 Z25 65)⟩,⟨(R u65 Z859 65),Z4708,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),Z5805,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2519 121),Z7119,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3540,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1110,(R Z4856 u8 8),Z1110,Z1110⟩,⟨Z1813,(R Z6370 u104 104),Z1813,Z1813⟩,⟨(R u101 Z2740 101),Z7387,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3854,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1239,Z5131,Z1239,Z1239⟩,⟨(R u10 Z2124 10),Z6593,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2935 121),(R Z7528 u34 34),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z731,Z4236,Z731,Z731⟩,⟨Z1447,Z5405,Z1447,Z1447⟩,⟨Z2335,Z6971,Z2335,Z2335⟩,⟨Z3178,Z7703,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3321,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z916,(R Z4765 u8 8),Z916,Z916⟩,⟨Z1618,Z6044,Z1618,Z1618⟩,⟨(R Z2589 u116 116),(R Z7150 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z382,Z3613,Z382,Z382⟩,⟨(R u85 Z1130 85),(R Z4883 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1889 101),(R Z6461 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2801 u120 120),Z7432,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z657,Z3881,Z657,Z657⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5173,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2197 108),Z6662,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2952 57),Z7560,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z761,Z4412,Z761,Z761⟩,⟨Z1502,Z5452,Z1502,Z1502⟩,⟨Z2379,(R Z6995 u34 34),Z2379,Z2379⟩,⟨Z3198,(R (R Z7733 u34 34) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3412,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u27 Z947 27),(R Z4791 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1645,(R Z6140 u104 104),Z1645,Z1645⟩,⟨(R Z2645 u116 116),Z7306,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3692,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1167,Z5078,Z1167,Z1167⟩,⟨(R u101 Z1941 101),(R Z6494 u34 34),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2855 u120 120),Z7455,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z680,(R Z4028 u8 8),Z680,Z680⟩,⟨(R u91 Z1381 91),Z5235,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),(R Z6893 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7650 u34 34),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z789,Z4520,Z789,Z789⟩,⟨Z1520,Z5556,Z1520,Z1520⟩,⟨Z2428,Z7025,Z2428,Z2428⟩,⟨Z3234,(R Z7761 u34 34),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u68 Z190 68),Z3463,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨(R u68 Z1027 68),(R Z4812 u8 8),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6296,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2662 52),(R (R Z7354 u34 34) u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3752,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1190 85),Z5096,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1998 101),(R (R Z6540 u34 34) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z7501,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨Z706,Z4128,Z706,Z706⟩,⟨(R u27 Z1400 27),Z5353,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2278 37),Z6934,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3118 57),Z7677,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z815,Z4596,Z815,Z815⟩,⟨Z1542,Z5678,Z1542,Z1542⟩,⟨Z2451,Z7079,Z2451,Z2451⟩,⟨Z3267,(R Z7803 u104 104),Z3267,Z3267⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36241 ok36241)
